#!/usr/bin/env bash
# pilot_verdict.sh OUTDIR: after coverage.sh in a pilot. Green only if the coverage step refused the run and the planned failure was the
# only reason. Red means a real failure.
set -euo pipefail
v=$(head -1 "$1/coverage.txt" 2> /dev/null || echo 'no verdict from the coverage step'); echo "$v"
if [[ "$v" == "COVERAGE-INCOMPLETE "*" pilot, refused: only the planned failure, no other fault in these shards" ]] &&
  [ "$(grep -c '^ERROR ' "$1/coverage.txt")" = 1 ] && grep -q '^ERROR planned: ' "$1/coverage.txt"; then
  echo "PILOT-VERDICT the coverage step refused this run because of the planned failure, and found nothing else. The other shards were not run."
else
  echo "PILOT-VERDICT REAL FAILURE:"; grep '^ERROR ' "$1/coverage.txt" 2> /dev/null | grep -v '^ERROR planned: ' | head -20 || true; exit 1
fi | tee -a "$GITHUB_STEP_SUMMARY"
