#!/usr/bin/env bash
# uni5_sweep.sh <i> <N> -- one soak row: the uniform census re-certification over the classes with index = i mod N
# (chain/uni5_engine.py sweep).  Terminal record: chain/uni5_out/sweep_<i>of<N>.txt (ends with '== SUMMARY').
set -u
cd <work> || exit 1
mkdir -p uni5_out/emit
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
exec python3 -u uni5_engine.py sweep --shard "$1/$2" --fine --emit uni5_out/emit --out "uni5_out/sweep_$1of$2.txt" \
  > "uni5_out/sweep_$1of$2.log" 2>&1
