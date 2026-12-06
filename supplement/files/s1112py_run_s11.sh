#!/usr/bin/env bash
# s1112py_run_s11.sh <leaves.json> <weights.json> <outdir> <per-shard> <parallel>
# Runs every S.11 shard detached-friendly (call under setsid nice -n 10); each shard writes <outdir>/s11_<start>.jsonl
# atomically with its own terminal line; a shard already complete (terminal DONE present) is skipped.
set -u
LEAVES=$1; WEIGHTS=$2; OUT=$3; PER=$4; PAR=$5
HERE=$(cd "$(dirname "$0")" && pwd)
N=$(python3 -c "import json,sys; print(len(json.load(open(sys.argv[1]))['leaves']))" "$LEAVES")
mkdir -p "$OUT"
seq 0 "$PER" $((N-1)) | xargs -P "$PAR" -I{} bash -c '
  s={}; e=$((s+'"$PER"')); [ $e -gt '"$N"' ] && e='"$N"'
  f="'"$OUT"'/s11_$(printf %06d $s).jsonl"
  if [ -f "$f" ] && tail -1 "$f" | grep -q "\"status\": \"DONE\""; then exit 0; fi
  python3 -u "'"$HERE"'/s1112py_s11.py" shard --leaves "'"$LEAVES"'" --weights "'"$WEIGHTS"'" --start $s --stop $e --out "$f" > "$f.log" 2>&1
'
echo "ALL-SHARDS-EXITED n=$N per=$PER" > "$OUT/RUN_DONE"
