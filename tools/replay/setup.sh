#!/usr/bin/env bash
# setup.sh ARCHIVE: Lean, the prebuilt packages at the manifest commits, and the compiled files of the full build.
set -euo pipefail
f=$1
nproc; free -g; df -h /
sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /usr/local/.ghcup /opt/hostedtoolcache/CodeQL /usr/share/swift
sudo swapoff -a || true
sudo fallocate -l 20G /swap-replay; sudo chmod 600 /swap-replay; sudo mkswap /swap-replay; sudo swapon /swap-replay
curl -sSfL -o "$RUNNER_TEMP/elan.tgz" https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $RUNNER_TEMP/elan.tgz" | sha256sum -c
tar -xzf "$RUNNER_TEMP/elan.tgz" -C "$RUNNER_TEMP"
"$RUNNER_TEMP/elan-init" -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"; export PATH="$HOME/.elan/bin:$PATH"
cp lake-manifest.json "$RUNNER_TEMP/manifest"
lake exe cache get
cmp lake-manifest.json "$RUNNER_TEMP/manifest"
rm -rf ~/.cache/mathlib
sha=$(sha256sum "$f" | cut -d' ' -f1)
echo "BUILD_SHA256=$sha" >> "$GITHUB_ENV"
# Only the compiled Lean files are needed: *.olean, *.olean.server, *.olean.private.
tar --zstd -xf "$f" -C .lake --wildcards 'build/lib/lean/*.olean' 'build/lib/lean/*.olean.server' 'build/lib/lean/*.olean.private'
rm -f "$f"
echo "compiled modules: $(find .lake/build/lib/lean -name '*.olean' | wc -l), archive sha256 $sha"; df -h /
