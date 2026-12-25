#!/usr/bin/env bash
# scan.sh: the axiom step, and the count of all declarations from the archive (tools/ScanBuild.lean). Writes replay-logs/axioms.log and
# replay-logs/counts.txt; exit code 0 only with a SCAN-OK line. SCAN_BIN: a finished program to use instead of compiling one.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); mkdir -p replay-logs
bin=${SCAN_BIN:-$RUNNER_TEMP/scan}
[ -x "$bin" ] || { lean -c "$RUNNER_TEMP/scan.c" "$here/ScanBuild.lean"; leanc -O2 -o "$bin" "$RUNNER_TEMP/scan.c"; }
sha=$(cat .lake/build/archive.sha256)
rm -f "$RUNNER_TEMP/counts"
run=$("$here/replay/run_id.sh")
{ echo "BUILD-SHA256 $sha"; echo "REPLAY-RUN $run"; "$bin" HodgeLean "$RUNNER_TEMP/counts" "$(nproc)" || echo "scan: exit code $?"; } 2>&1 | tee replay-logs/axioms.log
{ echo "BUILD-SHA256 $sha"; cat "$RUNNER_TEMP/counts"; } > replay-logs/counts.txt
grep -q '^SCAN-OK ' replay-logs/axioms.log
