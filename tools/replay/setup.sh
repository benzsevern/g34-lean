#!/usr/bin/env bash
# setup.sh ARCHIVE: Lean, the prebuilt packages at the manifest commits, and the compiled files of the full build.
set -euo pipefail
f=$1
nproc; free -g
echo "JOB_T0=$(date +%s)" >> "$GITHUB_ENV"
scripts/free-disk.sh
curl -sSfL -o "$RUNNER_TEMP/elan.tgz" https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $RUNNER_TEMP/elan.tgz" | sha256sum -c
tar -xzf "$RUNNER_TEMP/elan.tgz" -C "$RUNNER_TEMP"
"$RUNNER_TEMP/elan-init" -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
cp lake-manifest.json "$RUNNER_TEMP/manifest"
lake exe cache get
cmp lake-manifest.json "$RUNNER_TEMP/manifest"
rm -rf ~/.cache/mathlib
tools/replay/unpack.sh "$f"
scripts/add-swap.sh 40
# The scripts call the pinned `lean` itself, from any directory, with this search path; they never start a build.
dirname "$(elan which lean)" >> "$GITHUB_PATH"
echo "LEAN_PATH=$(lake env printenv LEAN_PATH)" >> "$GITHUB_ENV"
df -h /
