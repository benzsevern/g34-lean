#!/usr/bin/env bash
# Build from an empty cache. Only Mathlib's official build cache is downloaded; every
# HodgeLean and HodgeConjecture module is compiled locally.
set -euo pipefail
cd "$(dirname "$0")/.."
rm -rf .lake
lake exe cache get
time lake build
scripts/check-axioms.sh
