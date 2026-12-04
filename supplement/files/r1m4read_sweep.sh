#!/bin/bash
# r1m4read_sweep.sh -- LANE R1M4READ.  Runs the 69 y-slab shards of r1m4read_bnb.py (0.5 deg from
# 20.7 to 55.0, the same tiling r1m4 used) with P workers at nice 10, writing one terminal record
# per shard to r1m4read_logs/bnb_y<Y0>-<Y1>.txt and the manifest r1m4read_logs/sweep_manifest.txt.
# Usage: bash r1m4read_sweep.sh [P]   (run detached: setsid bash r1m4read_sweep.sh 26 > r1m4read_logs/sweep_driver.log 2>&1 &)
set -u
cd "$(dirname "$0")"
P=${1:-26}
MAN=r1m4read_logs/sweep_manifest.txt
echo "# r1m4read sweep manifest: 0.5 deg slabs from 20.7 to 55.0, 69 shards, MAXDEPTH 80" > $MAN
JOBS=()
for k in $(seq 0 68); do
  Y0=$(python3 -c "print(round(20.7 + 0.5*$k, 6))")
  Y1=$(python3 -c "print(min(55.0, round(21.2 + 0.5*$k, 6)))")
  echo "r1m4read_logs/bnb_y${Y0}-${Y1}.txt" >> $MAN
  JOBS+=("$Y0 $Y1")
done
printf '%s\n' "${JOBS[@]}" | nice -n 10 xargs -P "$P" -L 1 bash -c 'python3 -u r1m4read_bnb.py $0 $1 80 > r1m4read_logs/bnb_y$0-$1.txt 2>&1; echo "done $0 $1 $(date +%H:%M:%S)"'
echo "SWEEP-DRIVER-DONE $(date +%Y%m%d-%H%M)"
