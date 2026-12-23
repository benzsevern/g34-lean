#!/usr/bin/env bash
# Prints the axiom report and fails unless each of the seven statements has exactly the three standard axioms.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean scripts/Axioms.lean)
printf '%s\n' "$out"
want='depends on axioms: [propext, Classical.choice, Quot.sound]'
good=$(printf '%s\n' "$out" | tr '\n' ' ' | sed 's/  */ /g' | grep -oF "$want" | wc -l)
total=$(printf '%s\n' "$out" | grep -cE 'depends on axioms|does not depend' || true)
if [ "$good" != 7 ] || [ "$total" != 7 ]; then echo "axiom check: FAIL ($good of 7)"; exit 1; fi
echo 'axiom check: OK (6 of 7)'
