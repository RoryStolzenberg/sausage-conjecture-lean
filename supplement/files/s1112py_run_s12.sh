#!/usr/bin/env bash
# s1112py_run_s12.sh <kind: pv|rl> <indir> <N> <per> <psi weights> <wk weights> <outdir> <parallel>
# One shard per input file <indir>/<kind>_<start>.json (its leaf list is padded with nulls before <start>, so the
# shard's leaf indices are the global ones).  Run under setsid nice -n 10.  A shard already DONE is skipped; each
# writes <outdir>/<kind>_<start>.jsonl atomically with its terminal line; <outdir>/RUN_DONE when all have exited.
set -u
KIND=$1; IN=$2; N=$3; PER=$4; PSI=$5; WK=$6; OUT=$7; PAR=$8
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
if [ "$KIND" = pv ]; then CMD="$HERE/s1112py_s12.py pv"; else CMD="$HERE/s1112py_rl.py"; fi
ls "$IN" | sed -n "s/^${KIND}_\([0-9]*\)\.json$/\1/p" | xargs -P "$PAR" -I{} bash -c '
  s=$((10#{})); e=$((s+'"$PER"')); [ $e -gt '"$N"' ] && e='"$N"'
  f="'"$OUT"'/'"$KIND"'_{}.jsonl"
  if [ -f "$f" ] && tail -1 "$f" | grep -q "\"status\": \"DONE\""; then exit 0; fi
  python3 -u '"$CMD"' --leaves "'"$IN"'/'"$KIND"'_{}.json" --psi "'"$PSI"'" --wk "'"$WK"'" --start $s --stop $e --out "$f" > "$f.log" 2>&1
'
echo "ALL-SHARDS-EXITED kind=$KIND n=$N per=$PER" > "$OUT/RUN_DONE"
