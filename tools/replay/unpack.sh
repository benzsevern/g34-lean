#!/usr/bin/env bash
# unpack.sh ARCHIVE: unpack the compiled files of a full build into .lake and delete the archive. The sum of the archive is computed
# here, from the bytes that are unpacked, and kept in .lake/build/archive.sha256: every log takes it from there.
set -euo pipefail
f=$1; here=$(cd "$(dirname "$0")/../.." && pwd)
sha=$(sha256sum "$f" | cut -d' ' -f1)
[ -z "$(find .lake/build -name '*.olean*' 2> /dev/null | head -1)" ] || { echo "REPLAY-FAIL .lake/build holds compiled files already: they would be mixed with those of the archive"; exit 1; }
# Only compiled Lean files are needed: *.olean, *.olean.server, *.olean.private, and *.ir, *.ir.sig, which must hold no constants.
"$here/scripts/unpack-build.sh" "$f" --wildcards 'build/lib/lean/*.olean' 'build/lib/lean/*.olean.server' \
  'build/lib/lean/*.olean.private' 'build/lib/lean/*.ir' 'build/lib/lean/*.ir.sig'
# The archive must hold files of the modules of the shard list and of no other: a module under a trusted name (Mathlib.X) would be
# trusted unread. Names are taken from every unpacked file, whatever its kind.
diff <(cd .lake/build/lib/lean && find . ! -type d | sed -E 's|^\./||; s#\.(olean(\.server|\.private)?|ir(\.sig)?)$##; s|/|.|g' | LC_ALL=C sort -u) \
  <(awk '{print $2}' tools/replay/shards.txt | LC_ALL=C sort) > .lake/build/modules.diff ||
  { echo "REPLAY-FAIL the archive does not hold exactly the modules of the shard list:"; head -5 .lake/build/modules.diff; exit 1; }
echo "$sha" > .lake/build/archive.sha256
echo "archive sha256 $sha"
