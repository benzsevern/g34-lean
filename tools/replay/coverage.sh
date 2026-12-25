#!/usr/bin/env bash
# coverage.sh LOGDIR AXIOMDIR OUTDIR: the verdict on this run, in OUTDIR/coverage.txt and in the summary of the run. SHA: the archive sum
# of the control job. RESULTS: the results of the other jobs. PILOT: the shard numbers of a pilot, empty in a full run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$3"
pilot=(); [ -z "$PILOT" ] || pilot=(--pilot "$PILOT")
rc=0; python3 "$here/check_coverage.py" . "$1" "$SHA" "$2/counts.txt" "$2/axioms.log" "$3/coverage.txt" --run "$("$here/run_id.sh")" \
  --jobs "$RESULTS" ${pilot[@]+"${pilot[@]}"} || rc=$?
[ ! -f "$3/coverage.txt" ] || { echo '```'; head -20 "$3/coverage.txt"; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
exit "$rc"
