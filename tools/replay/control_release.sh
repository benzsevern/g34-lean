#!/usr/bin/env bash
# control_release.sh: negative controls on the release build itself. Two modules must pass as they are. With one proof or one exported
# type replaced, the kernel or the interface check must refuse them, at the named constant and for the stated reason.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); mkdir -p replay-logs/control; out=replay-logs/control
export REPLAY_TOOL=$here/ReplayView.lean
read -ra wrap <<< "${REPLAY_RUN-$here/replay/limited.sh}"
A=HodgeLean.Foundations.Library.Curves.SymmetricCharts.StageTwo
AT=HodgeLean.Foundations.Curves.SymmetricCharts.StageTwo.degree_zero_aux
B=HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraid
BT=$B.compact_lift_generator_two_column_in_selected_frame_aux
bad=0
# expect NAME EXITCODE REGEX ARGUMENT...: the exit code, and the last line of the output.
expect() {
  local name=$1 want=$2 re=$3 rc=0 last; shift 3
  ${wrap[@]+"${wrap[@]}"} lean --run "$REPLAY_TOOL" "$@" > "$out/$name.log" 2>&1 || rc=$?
  last=$(tail -1 "$out/$name.log")
  if [ "$rc" = "$want" ] && [[ "$last" =~ $re ]]; then echo "CONTROL-OK $name"; else echo "CONTROL-FAIL $name: exit code $rc, expected $want"; bad=1; fi
  echo "  ${last:0:330}"
}
{
  echo "BUILD-SHA256 $(cat .lake/build/archive.sha256)"
  echo "$A.Proofs" > "$RUNNER_TEMP/a"; echo "${B}Proofs" > "$RUNNER_TEMP/b"
  expect plan-a 0 '^REPLAY-PLAN-OK ' plan "$RUNNER_TEMP/a" "$RUNNER_TEMP/a.plan"
  expect plan-b 0 '^REPLAY-PLAN-OK ' plan "$RUNNER_TEMP/b" "$RUNNER_TEMP/b.plan"
  expect unaltered-a 0 '^REPLAY-OK ' replay "$RUNNER_TEMP/a.plan"
  expect unaltered-b 0 '^REPLAY-OK ' replay "$RUNNER_TEMP/b.plan"
  expect unaltered-interface 0 '^REPLAY-INTERFACE-OK ' interface "$RUNNER_TEMP/b.plan"
  expect altered-proof-a 1 "^REPLAY-FAIL module=$A.Proofs .*'$AT'.*declaration type mismatch" replay "$RUNNER_TEMP/a.plan" --corrupt "$AT"
  expect altered-proof-b 1 "^REPLAY-FAIL module=${B}Proofs .*'$BT'.*declaration type mismatch" replay "$RUNNER_TEMP/b.plan" --corrupt "$BT"
  expect altered-exported-type 2 "^REPLAY-FAIL interface .*the exported $BT is not" interface "$RUNNER_TEMP/b.plan" --corrupt "$BT"
  expect altered-exported-type-mathlib 2 "^REPLAY-FAIL interface Mathlib.*the exported Complex.mulAux is not" interface "$RUNNER_TEMP/b.plan" --corrupt Complex.mulAux
  [ $bad = 0 ] && echo "CONTROLS-OK on the release build" || { echo "CONTROLS-FAIL on the release build"; exit 1; }
} 2>&1 | tee replay-logs/control-release.log
