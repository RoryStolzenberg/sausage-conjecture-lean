#!/usr/bin/env bash
# trk_run.sh -- LANE LEANDEEP.  Kernel-check the generated certificate files of one shard
# directory with P parallel `lake env lean` processes at nice 10; idempotent (a file whose
# status line already reads 0 is skipped), so it can be re-launched after an interruption.
#   trk_run.sh <shard-dir> <P>
# Terminal record: <shard-dir>/STATUS.txt (one line per file: exit code, file, seconds, date),
# per-file logs <shard-dir>/logs/<file>.log.  The verdict of the run is `trk_verdict.sh`.
set -u
D="$(cd "$(dirname "$0")/.." && pwd)"          # lean/
S="$1"; P="${2:-8}"
export PATH="$HOME/.elan/bin:$PATH"
cd "$D" || exit 1
mkdir -p "$S/logs"
touch "$S/STATUS.txt"
ls "$S"/*.lean | sort -V | while read -r f; do
  b="$(basename "$f" .lean)"
  if grep -q "^0 $b " "$S/STATUS.txt"; then continue; fi
  echo "$f"
done > "$S/TODO.txt"
echo "trk_run: $(wc -l < "$S/TODO.txt") files to do in $S with P=$P at $(date +%Y%m%d-%H%M)" >> "$S/STATUS.txt"
cat "$S/TODO.txt" | xargs -P "$P" -I{} bash -c '
  f="{}"; b="$(basename "$f" .lean)"; t0=$(date +%s)
  nice -n 10 lake env lean "$f" > "'"$S"'/logs/$b.log" 2>&1; rc=$?
  if grep -q "error" "'"$S"'/logs/$b.log"; then rc=99; fi
  echo "$rc $b $(( $(date +%s) - t0 )) $(date +%Y%m%d-%H%M)" >> "'"$S"'/STATUS.txt"
'
echo "trk_run: DONE $S at $(date +%Y%m%d-%H%M)" >> "$S/STATUS.txt"
