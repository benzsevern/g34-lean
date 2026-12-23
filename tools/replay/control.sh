#!/usr/bin/env bash
# Negative control on a set of several modules. The set must pass as it is, and must be refused by the kernel, at
# the named theorem and for a type mismatch, once the proof of that theorem is replaced.
set -euo pipefail
mkdir -p replay-logs
module=HodgeLean.Foundations.Library.Curves.SymmetricCharts.StageTwo.Proofs
name=HodgeLean.Foundations.Curves.SymmetricCharts.StageTwo.degree_zero_aux
R=(lake env lean --run tools/ReplaySet.lean)
echo "BUILD-SHA256 $BUILD_SHA256" | tee replay-logs/control.log
"${R[@]}" plan tools/replay/control.txt "$RUNNER_TEMP/plan" | tee -a replay-logs/control.log
"${R[@]}" replay "$RUNNER_TEMP/plan" | tee -a replay-logs/control.log
grep -q '^REPLAY-OK ' replay-logs/control.log
rc=0; "${R[@]}" replay "$RUNNER_TEMP/plan" --corrupt "$name" > replay-logs/control-corrupt.log 2>&1 || rc=$?
cat replay-logs/control-corrupt.log
[ "$rc" = 1 ] || { echo "CONTROL-FAIL exit code $rc, expected 1"; exit 1; }
grep -qxF "REPLAY-CORRUPT replaced the value of $name" replay-logs/control-corrupt.log
last=$(tail -1 replay-logs/control-corrupt.log)
[[ "$last" == "REPLAY-FAIL module=$module after "*"'$name'"*"(kernel) declaration type mismatch"* ]] ||
  { echo "CONTROL-FAIL not the expected kernel error"; exit 1; }
echo "CONTROL-OK the altered proof was refused by the kernel"
