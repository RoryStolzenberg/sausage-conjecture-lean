#!/usr/bin/env bash
# Fast check of S.1-S.10 (checksums and source hashes, about 10 s), then, with --rerun, every re-run unit
# (about 1.7 core-hours). Exit status non-zero if anything fails.
set -u
cd "$(dirname "$0")"
args=(); rerun=0
for a in "$@"; do if [[ $a == --rerun ]]; then rerun=1; else args+=("$a"); fi; done
python3 check.py ${args[@]+"${args[@]}"} || rc=1
if (( rerun )); then
  if python3 -c "import gmpy2" 2>/dev/null; then
    echo "gmpy2 is installed; the recorded runs used mpmath without it. Uninstall it first."; exit 1
  fi
  python3 -u rerun.py --all || rc=1
fi
exit ${rc:-0}
