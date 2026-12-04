#!/usr/bin/env bash
# scripts/fetch_certs.sh [--git-dir DIR] [--url URL] [--inputs] [--verify-only]
#
# Places the generated certificate modules held in the certificate data repository under certs/,
# at the commit CERTS.lock pins, and verifies every file. Run from anywhere inside the repository.
#   1. every manifest named in CERTS.lock must have the sha256 the lock records;
#   2. DIR (default: certs.git in this repository) is cloned bare from URL (default: the lock's url)
#      if absent; otherwise URL's branches are fetched into DIR's refs/remotes/origin/, which leaves
#      DIR's own branches untouched; the pinned commit must then be present;
#   3. the commit's file list must equal the union of the manifests' paths;
#   4. every `.lean` file of the manifests is written under certs/ (certs/<path in the data
#      repository>), from the pinned commit. With --inputs, every other file of the manifests is
#      written too: the generators' inputs and the build-log archives. A file already under certs/
#      that differs from its manifest is refused and nothing is written;
#   5. every file written is hashed and must match its manifest;
#   6. with --inputs, the census input files that the data repository holds as xz parts are
#      rebuilt under certs/ by scripts/sidecars/lean/tools/unpack_sidecars.py, which checks each
#      against its pin (scripts/sidecars/lean/cert-gen-census/MANIFEST.tsv, and
#      generators/INPUTS.sha256 for the census v2 inputs).
# Only the `.lean` files are needed to check the proof; --inputs is for regenerating certificates.
# --verify-only runs 1, 5 and (with --inputs) 6 without rebuilding anything, with no git access.
# The last line is `FETCH-CERTS OK ...` (exit 0) or `FETCH-CERTS REFUSED <reason>` (exit 1).
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT" || exit 2
G="" URL="" VONLY=0 INPUTS=0
while [ $# -gt 0 ]; do
  case "$1" in
    --git-dir) G="$2"; shift 2 ;;
    --url) URL="$2"; shift 2 ;;
    --inputs) INPUTS=1; shift ;;
    --verify-only) VONLY=1; shift ;;
    *) echo "usage: scripts/fetch_certs.sh [--git-dir DIR] [--url URL] [--inputs] [--verify-only]" >&2; exit 2 ;;
  esac
done
refuse() { echo "FETCH-CERTS REFUSED $*"; exit 1; }
LOCK=CERTS.lock
[ -f "$LOCK" ] || refuse "no $LOCK"
C=$(awk '$1 == "commit" {print $2}' "$LOCK")
[ -n "$URL" ] || URL=$(awk '$1 == "url" {print $2}' "$LOCK")
[ -n "$C" ] && [ -n "$URL" ] || refuse "$LOCK names no commit or url"

# 1. the manifests against the lock
nm=0
while read -r _ h m; do
  [ -f "$m" ] || refuse "manifest $m missing"
  [ "$(sha256sum < "$m" | cut -c1-64)" = "$h" ] || refuse "manifest $m: sha256 differs from $LOCK"
  nm=$((nm + 1))
done < <(awk '$1 == "manifest"' "$LOCK")
[ "$nm" -gt 0 ] || refuse "$LOCK names no manifest"
TMP=$(mktemp -d) || exit 2
trap 'rm -rf "$TMP"' EXIT
awk '$1 == "manifest" {print $3}' "$LOCK" | xargs grep -hv '^#' > "$TMP/all.sha256"
cut -c67- "$TMP/all.sha256" | LC_ALL=C sort > "$TMP/want.txt"
[ "$(uniq -d "$TMP/want.txt" | wc -l)" = 0 ] || refuse "a path is listed twice across the manifests"
n=$(wc -l < "$TMP/want.txt")
# the files to write under certs/
awk -v inputs="$INPUTS" '{
  p = substr($0, 67)
  if (p ~ /\.lean$/ || inputs == 1) print substr($0, 1, 66) "certs/" p
}' "$TMP/all.sha256" > "$TMP/certs.sha256"
cut -c67- "$TMP/certs.sha256" > "$TMP/certs.txt"
nc=$(wc -l < "$TMP/certs.txt")

check() {  # sha256-check the sha256sum lines in $1; prints the failures
  [ -s "$1" ] || return 0
  sha256sum -c --quiet "$1" 2>&1 | grep -v '^sha256sum: WARNING'
  return 0
}

if [ "$VONLY" = 0 ]; then
  # 2. the data repository; a fetch never moves DIR's own branches
  [ -n "$G" ] || G="$ROOT/certs.git"
  if [ ! -d "$G" ]; then
    git clone -q --bare --no-tags "$URL" "$G" || refuse "clone of $URL failed"
  else
    git --git-dir="$G" fetch -q --no-tags "$URL" '+refs/heads/*:refs/remotes/origin/*' || refuse "fetch from $URL failed"
  fi
  G="$(cd "$G" && pwd)"
  git --git-dir="$G" cat-file -e "$C^{commit}" 2>/dev/null || refuse "commit $C not in $G (from $URL)"
  # 3. the commit's file list against the manifests
  git --git-dir="$G" ls-tree -r --name-only --full-tree "$C" | LC_ALL=C sort > "$TMP/have.txt"
  cmp -s "$TMP/have.txt" "$TMP/want.txt" || refuse "commit $C holds $(wc -l < "$TMP/have.txt") paths, the manifests $n"
  # 4. files already under certs/ must match; then write the missing ones
  while IFS= read -r p; do [ -e "$p" ] && printf '%s\n' "$p"; done < "$TMP/certs.txt" > "$TMP/present.txt"
  awk 'NR == FNR {w[$0] = 1; next} (substr($0, 67) in w)' "$TMP/present.txt" "$TMP/certs.sha256" > "$TMP/present.sha256"
  check "$TMP/present.sha256" > "$TMP/bad_present.txt"
  nb=$(grep -c . "$TMP/bad_present.txt")
  [ "$nb" = 0 ] || { head -5 "$TMP/bad_present.txt"; refuse "$nb file(s) under certs/ differ from the manifests (nothing written)"; }
  LC_ALL=C sort "$TMP/certs.txt" | LC_ALL=C comm -23 - <(LC_ALL=C sort "$TMP/present.txt") | sed 's#^certs/##' > "$TMP/todo.txt"
  if [ -s "$TMP/todo.txt" ]; then
    GIT_INDEX_FILE="$TMP/index" git --git-dir="$G" read-tree "$C" || refuse "read-tree $C failed"
    tr '\n' '\0' < "$TMP/todo.txt" | GIT_INDEX_FILE="$TMP/index" git --git-dir="$G" --work-tree="$ROOT" \
      checkout-index -z --stdin --prefix=certs/ || refuse "checkout-index failed"
  fi
  echo "wrote $(grep -c . "$TMP/todo.txt") of $nc files under certs/ ($(grep -c . "$TMP/present.txt") were already present)"
fi
# 5. every certs/ file against its manifest
check "$TMP/certs.sha256" > "$TMP/bad.txt"
ns=$(grep -c . "$TMP/bad.txt")
[ "$ns" = 0 ] || { head -5 "$TMP/bad.txt"; refuse "$ns of $nc file(s) under certs/ differ from the manifests or are missing"; }
# 6. the census inputs held as xz parts
side=""
if [ "$INPUTS" = 1 ]; then
  K=scripts/sidecars
  for f in lean/tools/unpack_sidecars.py lean/cert-gen-census/SIDECARS-xz.tsv lean/cert-gen-census/MANIFEST.tsv; do
    mkdir -p "certs/$(dirname "$f")" && cp "$K/$f" "certs/$f" || refuse "cannot place $f under certs/"
  done
  mkdir -p certs/lean/tools && cp generators/INPUTS.sha256 certs/lean/tools/regen_inputs.sha256 || refuse "cannot place the input pins"
  F6=""; [ "$VONLY" = 1 ] && F6=--verify-only
  out=$(python3 -u certs/lean/tools/unpack_sidecars.py --want "$TMP/want.txt" $F6) || { echo "$out"; refuse "census inputs"; }
  echo "$out"
  side=" sidecars=$(echo "$out" | awk '/^UNPACK-SIDECARS OK/ {for (i = 1; i <= NF; i++) if ($i ~ /^files=/) print substr($i, 7)}')"
fi
echo "FETCH-CERTS OK$([ "$VONLY" = 1 ] && echo ' verify-only') commit=$C certs_files=$nc manifests=$nm$side"
