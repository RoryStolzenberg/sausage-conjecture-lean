#!/bin/bash
# gen5_row.sh <class-name> [extra gen5_census.py args] -- one census closure class as a single-process soak row.
# STATUS: LIVE (lane gen5, 2026-10-09).  Terminal record: chain/gen5_out/logs/<class>.txt (ends with a RESULT line) and
# chain/gen5_out/logs/<class>.err (the timing log; rule 5 keeps wall-clock data out of the result file).
set -u
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMBA_NUM_THREADS=1
CH=<work>
cls="$1"; shift
mkdir -p "$CH/gen5_out/logs" "$CH/gen5_out/rows"
cd "$CH" || exit 1
exec python3 -u "$CH/../lean/cert-gen-census/gen5_census.py" list --only "$cls" --out "$CH/gen5_out/logs/$cls.txt" "$@" \
     > "$CH/gen5_out/logs/$cls.stdout" 2> "$CH/gen5_out/logs/$cls.err"
