#!/usr/bin/env bash
# unpack-build.sh ARCHIVE [TAR OPTION...]: unpack compiled files into .lake and delete the archive. Fails early, with a clear message,
# when the disk is too small for both: a full disk stops the runner without one.
set -euo pipefail
f=$1; shift
size=$(( $(stat -c %s "$f") / 1048576 )); free=$(df --output=avail -BM / | tail -1 | tr -dc 0-9)
need=$(( size * 5 / 2 + 1024 ))
echo "archive ${size} MB, free ${free} MB, needed ${need} MB"
[ "$free" -ge "$need" ] || { echo "::error::not enough disk space to unpack: ${free} MB free, ${need} MB needed"; exit 1; }
mkdir -p .lake
# Lake writes a *.setup.json file before each compile and never reads it again. Together they are several times larger
# than the compiled files.
tar --zstd -xf "$f" -C .lake --exclude='*.setup.json' "$@"
rm -f "$f"
find .lake/build -name '*.olean' | wc -l; df -h /
