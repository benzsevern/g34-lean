#!/usr/bin/env python3
"""Coverage check for the kernel replay: the logs of all shards together must account for every declaration of
every checked module of this repository.

check_coverage.py REPO LOGDIR BUILD_SHA256 REPORT

Expected modules: every .lean file under HodgeLean/, HodgeConjecture/ and Other/, and HodgeLean.lean, read from
the checkout and not from the shard list. The run fails unless
* tools/replay/shards.txt lists each expected module exactly once and nothing else;
* there is exactly one log for each shard, made from the expected build archive, with a finished plan, declaration
  list and replay, and no failure line;
* the modules in the declaration list and in the replay of a shard are exactly the modules of that shard, once each;
* for each module, replayed + duplicates + skipped is its number of declarations, the fingerprint of the replayed
  side equals the one of the declaration list, and each skipped declaration is named with its reason;
* no checked module declares an axiom.
"""
import collections, os, re, sys
repo, logdir, sha, report = sys.argv[1:5]
errs = []
def bad(s): errs.append(s)
expected = {'HodgeLean'}
for top in ('HodgeLean', 'HodgeConjecture', 'Other'):
    for d, _, fs in os.walk(os.path.join(repo, top)):
        for f in fs:
            if f.endswith('.lean'):
                expected.add(os.path.relpath(os.path.join(d, f), repo)[:-5].replace(os.sep, '.'))
shards = collections.defaultdict(list)
for l in open(os.path.join(repo, 'tools/replay/shards.txt')):
    if l.strip():
        n, m = l.split(); shards[int(n)].append(m)
listed = collections.Counter(m for ms in shards.values() for m in ms)
for m, c in listed.items():
    if c > 1: bad(f'{m} is in {c} shards')
for m in sorted(expected - set(listed)): bad(f'{m} is in no shard')
for m in sorted(set(listed) - expected): bad(f'{m} is in a shard but has no source file')
if sorted(shards) != list(range(1, len(shards) + 1)): bad('shard numbers are not 1..n')
have = {f for f in os.listdir(logdir) if re.fullmatch(r'shard-\d+\.log', f)}
want = {f'shard-{n}.log' for n in shards}
for f in sorted(want - have): bad(f'missing log {f}')
for f in sorted(have - want): bad(f'unexpected log {f}')
MOD = re.compile(r'REPLAY-MODULE (\S+) replayed=(\d+) duplicates=(\d+) skipped=(\d+) decls=(\d+) (\d+) ms=(\d+)')
DEC = re.compile(r'REPLAY-DECLS (\S+) (\d+) (\d+)')
SKIP = re.compile(r'REPLAY-SKIP (\S+) (unsafe|partial) (.+)')
OK = re.compile(r'REPLAY-OK replayed_modules=(\d+) constants=(\d+) duplicates=(\d+) skipped=(\d+) ms=\d+')
BADLINE = re.compile(r'REPLAY-(FAIL|COUNT-MISMATCH|BOUNDARY-ERROR|PLAN-ERROR|CORRUPT|AXIOM)')
tot = collections.Counter(); rows = []; skips = []
for n in sorted(shards):
    p = os.path.join(logdir, f'shard-{n}.log')
    if not os.path.exists(p): continue
    dec, mod, sk = {}, {}, collections.Counter(); once = collections.Counter(); ok = None
    for l in open(p, errors='replace'):
        l = l.rstrip('\n')
        if BADLINE.match(l): bad(f'shard {n}: {l[:300]}')
        elif r := DEC.fullmatch(l):
            if r[1] in dec: bad(f'shard {n}: {r[1]} is twice in the declaration list')
            dec[r[1]] = (int(r[2]), r[3])
        elif r := MOD.fullmatch(l):
            if r[1] in mod: bad(f'shard {n}: {r[1]} is replayed twice')
            mod[r[1]] = (int(r[2]), int(r[3]), int(r[4]), int(r[5]), r[6])
        elif r := SKIP.fullmatch(l): sk[r[1]] += 1; skips.append(l[12:])
        elif r := OK.fullmatch(l): ok = tuple(map(int, r.groups())); once['ok'] += 1
        elif l.startswith('REPLAY-PLAN-OK '): once['plan'] += 1
        elif l.startswith('REPLAY-DECLS-OK '): once['decls'] += 1
        elif l == f'SHARD {n}': once['shard'] += 1
        elif l == f'BUILD-SHA256 {sha}': once['sha'] += 1
        elif l.startswith('REPLAY-') and not l.startswith('REPLAY-BASE '): bad(f'shard {n}: unread line {l[:200]}')
    for k in ('shard', 'sha', 'plan', 'decls', 'ok'):
        if once[k] != 1: bad(f'shard {n}: {once[k]} lines of kind "{k}", expected 1')
    ms = set(shards[n])
    for name, got in (('declaration list', set(dec)), ('replay', set(mod))):
        for m in sorted(ms - got): bad(f'shard {n}: {m} is missing from the {name}')
        for m in sorted(got - ms): bad(f'shard {n}: {m} is in the {name} but not in the shard')
    s = collections.Counter()
    for m in sorted(ms & set(dec) & set(mod)):
        a, b, c, k, h = mod[m]
        if a + b + c != k: bad(f'{m}: {a} + {b} + {c} is not {k}')
        if (k, h) != dec[m]: bad(f'{m}: the replayed declarations are not those of the declaration list')
        if sk[m] != c: bad(f'{m}: {c} skipped, {sk[m]} named')
        s.update(modules=1, replayed=a, duplicates=b, skipped=c); rows.append(f'{n}\t{m}\t{a}\t{b}\t{c}')
    if ok and ok != (s['modules'], s['replayed'], s['duplicates'], s['skipped']):
        bad(f'shard {n}: totals {ok} differ from the module lines {dict(s)}')
    tot.update(s)
if tot['modules'] != len(expected): bad(f"{tot['modules']} modules checked, {len(expected)} expected")
verdict = 'COVERAGE-FAIL' if errs else 'COVERAGE-OK'
head = (f"{verdict} modules={tot['modules']} of {len(expected)} shards={len(shards)} replayed={tot['replayed']} "
        f"duplicates={tot['duplicates']} skipped={tot['skipped']} build_sha256={sha}")
with open(report, 'w') as f:
    f.write(head + '\n' + ''.join(f'ERROR {e}\n' for e in errs))
    f.write('\nSkipped declarations (module, reason, name)\n' + ''.join(s + '\n' for s in sorted(skips)))
    f.write('\nshard\tmodule\treplayed\tduplicates\tskipped\n' + ''.join(r + '\n' for r in rows))
for e in errs[:100]: print('ERROR', e)
if len(errs) > 100: print(f'... {len(errs) - 100} more')
print(head)
sys.exit(1 if errs else 0)
