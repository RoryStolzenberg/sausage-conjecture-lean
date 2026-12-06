#!/usr/bin/env bash
# scripts/restore_build.sh [--jobs N] [--verify-files] DIR [GROUP ...]
#
# Restores the prebuilt build outputs (.lake/build) from the release attachments downloaded into
# DIR. Run from anywhere inside the repository, after `lake exe cache get`.
#   1. every attachment of the chosen groups (release/GROUPS.tsv; all groups if none is named) must
#      be in DIR with the sha256 that release/ASSETS.sha256 records;
#   2. a group restored earlier by this script (recorded in .lake/restored/) is skipped; for the
#      others, .lake/build must not yet hold their files, and the disk must have room;
#   3. every directory the chosen groups write into is created from the per-file manifests
#      (attachment manifests.tar, always required), so that groups unpacked at the same time never
#      race to create a directory; then each group's attachments are concatenated, decompressed and
#      unpacked into .lake/build, with their modes and modification times; the `*.setup.json`
#      members (inputs Lake writes before it compiles a module, not needed to use or check the
#      outputs) are skipped;
#   4. the number of files and bytes written must equal release/GROUPS.tsv;
#   5. with --verify-files, every written file is hashed and compared with its entry in the
#      per-file manifests.
# --jobs N unpacks N groups at a time (default 2; each needs about 2.5 GB of memory).
# The last line is `RESTORE OK ...` (exit 0) or `RESTORE REFUSED <reason>` (exit 1).
set -u -o pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
J=2 VF=0
while [ $# -gt 0 ]; do
  case "$1" in
    --jobs) J="$2"; shift 2 ;;
    --verify-files) VF=1; shift ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) break ;;
  esac
done
[ $# -ge 1 ] || { echo "usage: scripts/restore_build.sh [--jobs N] [--verify-files] DIR [GROUP ...]" >&2; exit 2; }
D="$(cd "$1" && pwd)" || exit 2
shift
refuse() { echo "RESTORE REFUSED $*"; exit 1; }
for t in zstd tar sha256sum; do command -v $t > /dev/null || refuse "$t not found"; done
GT="$ROOT/release/GROUPS.tsv"
AS="$ROOT/release/ASSETS.sha256"
B="$ROOT/.lake/build"
TMP=$(mktemp -d) || exit 2
trap 'rm -rf "$TMP"' EXIT

# the chosen groups
tail -n +2 "$GT" > "$TMP/groups.tsv"
if [ $# -gt 0 ]; then
  for g in "$@"; do awk -F'\t' -v g="$g" '$1 == g' "$TMP/groups.tsv" | grep -q . || refuse "no group $g"; done
  printf '%s\n' "$@" | awk -F'\t' 'NR == FNR {w[$1] = 1; next} ($1 in w)' - "$TMP/groups.tsv" > "$TMP/sel.tsv"
else
  cp "$TMP/groups.tsv" "$TMP/sel.tsv"
fi
M="$ROOT/.lake/restored"
mkdir -p "$M" || refuse "cannot create $M"
: > "$TMP/todo.tsv"
while IFS=$'\t' read -r g rest; do
  if [ -f "$M/$g" ]; then echo "group $g: already restored, skipped"; else printf '%s\t%s\n' "$g" "$rest" >> "$TMP/todo.tsv"; fi
done < "$TMP/sel.tsv"
mv "$TMP/todo.tsv" "$TMP/sel.tsv"
ng=$(wc -l < "$TMP/sel.tsv")
[ "$ng" -gt 0 ] || { echo "RESTORE OK groups=0 (every chosen group was already restored)"; exit 0; }
want_f=$(awk -F'\t' '{s += $4} END {printf "%d", s}' "$TMP/sel.tsv")
want_b=$(awk -F'\t' '{s += $5} END {printf "%d", s}' "$TMP/sel.tsv")

# 1. the attachments
cut -f7 "$TMP/sel.tsv" | tr ',' '\n' > "$TMP/assets.txt"
awk 'NR == FNR {w[$0] = 1; next} ($2 in w)' "$TMP/assets.txt" "$AS" > "$TMP/assets.sha256"
[ "$(wc -l < "$TMP/assets.sha256")" = "$(wc -l < "$TMP/assets.txt")" ] || refuse "release/ASSETS.sha256 does not list every attachment"
while read -r _ a; do [ -f "$D/$a" ] || refuse "attachment $a not in $D"; done < "$TMP/assets.sha256"
echo "checking $(wc -l < "$TMP/assets.sha256") attachments in $D"
(cd "$D" && sha256sum -c --quiet "$TMP/assets.sha256") || refuse "an attachment differs from release/ASSETS.sha256"

# 2. the target and the disk
mkdir -p "$B" || refuse "cannot create $B"
cut -f1 "$TMP/sel.tsv" > "$TMP/gnames.txt"
for g in $(cat "$TMP/gnames.txt"); do
  case "$g" in
    core) for p in "$B/ir/SausageLean" "$B/lib/lean/SausageLean" "$B/lib/lean/Statement"; do
            [ -e "$p" ] && refuse "$p exists (remove .lake/build to restore again)"; done ;;
    P55Rows-*) ;;   # the P55Rows groups share directories; step 4 catches a second restore
    *) for p in "$B/ir/$g" "$B/lib/lean/$g" "$B/ir/$g.c" "$B/lib/lean/$g.olean"; do
         [ -e "$p" ] && refuse "$p exists (remove .lake/build to restore again)"; done ;;
  esac
done
read -r have_f0 have_b0 < <(find "$B" -type f -printf '%s\n' | awk '{n++; s += $1} END {printf "%d %d\n", n, s}')
avail=$(df -B1 --output=avail "$B" | tail -1)
need=$((want_b + want_f * 4096))   # bytes plus one file-system block per file
[ "$avail" -gt "$need" ] || refuse "needs about $need bytes free on the disk of $B, has $avail"
echo "restoring $ng group(s): $want_f files, $want_b bytes (disk needed about $need bytes)"

# 3. unpack. The per-file manifests name every file each group writes; every directory those files
#    need is created first, because GNU tar can fail ("Cannot open: No such file or directory") when
#    two tar processes create the same missing directory at the same moment.
[ -f "$D/manifests.tar" ] || refuse "manifests.tar not in $D"
grep -q ' manifests.tar$' "$AS" && (cd "$D" && grep ' manifests.tar$' "$AS" | sha256sum -c --quiet) || refuse "manifests.tar differs"
tar -C "$TMP" -xf "$D/manifests.tar" || refuse "manifests.tar"
for g in $(cat "$TMP/gnames.txt"); do
  if [ "$g" = core ]; then m="$TMP/kept.tsv.gz"; else m="$TMP/manifest/$g.tsv.gz"; fi
  [ -f "$m" ] || refuse "no manifest for group $g in manifests.tar"
  zcat "$m" | grep -v '^#' | awk -F'\t' '$5 !~ /\.setup\.json$/ {print $5}'
done | sed -n 's|/[^/]*$||p' | sort -u | (cd "$B" && xargs -r mkdir -p) || refuse "cannot create the directories of .lake/build"
one() {  # group, assets (comma-separated)
  local g=$1 a=$2 parts=()
  IFS=, read -ra parts <<< "$a"
  if (cd "$D" && cat "${parts[@]}") | zstd -q -dc --long=31 \
      | tar -C "$B" -xpf - --keep-old-files --exclude='*.setup.json'; then
    echo "  $g done"; echo "$g" >> "$TMP/done"
  else
    echo "  $g FAILED"; echo "$g" >> "$TMP/failed"
  fi
}
export -f one; export D B TMP
cut -f1,7 "$TMP/sel.tsv" | xargs -P "$J" -L 1 bash -c 'one "$0" "$1"'
[ -s "$TMP/failed" ] && refuse "unpacking failed for: $(paste -sd' ' "$TMP/failed")"

# 4. counts
read -r have_f have_b < <(find "$B" -type f -printf '%s\n' | awk '{n++; s += $1} END {printf "%d %d\n", n, s}')
[ $((have_f - have_f0)) = "$want_f" ] || refuse "wrote $((have_f - have_f0)) files, release/GROUPS.tsv says $want_f"
[ $((have_b - have_b0)) = "$want_b" ] || refuse "wrote $((have_b - have_b0)) bytes, release/GROUPS.tsv says $want_b"
echo "wrote $want_f files, $want_b bytes"

# 5. per-file check
if [ "$VF" = 1 ]; then
  : > "$TMP/files.sha256"
  for g in $(cat "$TMP/gnames.txt"); do
    if [ "$g" = core ]; then m="$TMP/kept.tsv.gz"; else m="$TMP/manifest/$g.tsv.gz"; fi
    zcat "$m" | grep -v '^#' | awk -F'\t' '$5 !~ /\.setup\.json$/ {print $1 "  " $5}' >> "$TMP/files.sha256"
  done
  [ "$(wc -l < "$TMP/files.sha256")" = "$want_f" ] || refuse "the manifests list $(wc -l < "$TMP/files.sha256") files, expected $want_f"
  split -n l/"$J" -d "$TMP/files.sha256" "$TMP/chunk."
  ls "$TMP"/chunk.* | (cd "$B" && xargs -P "$J" -n 1 sha256sum -c --quiet) > "$TMP/bad.txt" 2>&1
  [ -s "$TMP/bad.txt" ] && { head -5 "$TMP/bad.txt"; refuse "$(grep -c FAILED "$TMP/bad.txt") file(s) differ from the manifests"; }
  echo "verified $want_f files against the per-file manifests"
fi
for g in $(cat "$TMP/done"); do : > "$M/$g"; done
echo "RESTORE OK groups=$ng files=$want_f bytes=$want_b into .lake/build"
