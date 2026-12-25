#!/usr/bin/env python3
"""Coverage check for the kernel replay: the logs of all shards together must account for every declaration of every checked
module of this repository, and agree with a count made from the build archive.

check_coverage.py REPO LOGDIR BUILD_SHA256 COUNTS AXIOMLOG REPORT --run RUN --jobs "NAME=RESULT ..." [--pilot "N N ..."]

BUILD_SHA256: the sum of the archive, computed by another job than the logs. COUNTS, AXIOMLOG: counts.txt and axioms.log of
scan.sh, which reads the compiled files without the replay tool. Expected modules: every .lean file under HodgeLean/,
HodgeConjecture/ and Other/, and HodgeLean.lean, read from the checkout and not from the shard list. The run fails unless
* tools/replay/shards.txt lists each expected module exactly once and nothing else;
* there is exactly one log for each shard, made from the expected build archive, with a finished plan, declaration list, interface
  check and replay, and no failure line;
* the modules in the declaration list and in the replay of a shard are exactly the modules of that shard, once each, each with one
  REPLAY-VIEW line, and the interface check covers all modules of the plan;
* for each module, replayed + duplicates + skipped is its number of declarations, the fingerprint of the replayed side equals the
  one of the declaration list, and each skipped declaration is named with its reason;
* no checked module declares an axiom;
* the axiom step ended with SCAN-OK on the same archive, and COUNTS, made from that archive, lists exactly the expected modules;
* for each module, number and fingerprint of the declarations and the names of the skipped ones are those in COUNTS.
Logs in the form of the first run (all imports in full) are refused: they are not counted.
RUN is the line of run_id.sh for this run: every shard log and the axiom log must carry it. So all logs come from one run at one
commit, and the logs of a pilot or of an earlier run are refused.
--jobs: the results of all jobs before this one. verify, control, axioms and shard must be success; planned_failure must be skipped.

With --pilot only the named shards are expected. The verdict is then COVERAGE-INCOMPLETE and the exit code 1, always: a pilot is never a
full run. A pilot has one job that fails by plan, planned_failure, to show that a failed job is noticed. The verdict line says
"only the planned failure" if nothing else is wrong, and "REAL FAILURE" otherwise, also if the planned failure did not happen.
"""
import collections, os, re, sys
if len(sys.argv) not in (11, 13) or sys.argv[7::2] not in (['--run', '--jobs'], ['--run', '--jobs', '--pilot']): sys.exit(__doc__)
repo, logdir, sha, counts, axiomlog, report = sys.argv[1:7]
run, jobs = sys.argv[8], sys.argv[10]
pilot = {int(n) for n in sys.argv[12].split()} if len(sys.argv) == 13 else None
if pilot is not None and not pilot: sys.exit('--pilot names no shard')
if not re.fullmatch(r'mode=(full|pilot) commit=\S+ run=\S+', run): sys.exit(f'not a run: {run!r}')
errs = []
def bad(s): errs.append(s)
if not re.fullmatch('[0-9a-f]{64}', sha): bad(f'no archive sum from the control job: {sha!r}')
def lines(p):
    if os.path.isfile(p): return [l.rstrip('\n') for l in open(p, errors='replace')]
    bad(f'missing file {os.path.basename(p)}'); return []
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
if (pilot is not None) != run.startswith('mode=pilot '): bad(f'the shard list and the mode of the run do not agree: {run}')
# The jobs before this one: whole logs must not give COVERAGE-OK in a run in which a job has failed.
want_jobs = {'verify': 'success', 'control': 'success', 'axioms': 'success', 'shard': 'success', 'planned_failure': 'skipped' if pilot is None else 'failure'}
got_jobs = dict(j.partition('=')[::2] for j in jobs.split())
by_plan = []
for j in sorted(set(want_jobs) | set(got_jobs)):
    if got_jobs.get(j) != want_jobs.get(j): bad(f'the job {j} ended with {got_jobs.get(j) or "no result"}, expected {want_jobs.get(j)}')
    elif j == 'planned_failure' and pilot is not None: by_plan = ['planned: the job planned_failure ended with failure, so this run is refused']
# The count from the archive, and the axiom step that made it.
cmod, cskip = {}, collections.Counter(); csha = []
for l in lines(counts):
    w = l.split(' ')
    if w[0] == 'MOD' and len(w) == 12:
        if w[1] in cmod: bad(f'counts: {w[1]} is listed twice')
        cmod[w[1]] = (int(w[2]), w[3])
    elif w[0] == 'SKIP' and len(w) >= 5: cskip[(w[1], w[2], ' '.join(w[4:]))] += 1
    elif w[0] == 'BUILD-SHA256': csha += w[1:]
    else: bad(f'counts: unread line {l[:200]!r}')
if csha != [sha]: bad(f'counts: made from archive {csha}, expected {sha}')
for m in sorted(expected - set(cmod)): bad(f'counts: {m} is missing')
for m in sorted(set(cmod) - expected): bad(f'counts: {m} has no source file')
scan = lines(axiomlog)
if [l for l in scan if l.startswith('BUILD-SHA256')] != [f'BUILD-SHA256 {sha}']: bad('axiom step: not made from the expected archive')
if [l for l in scan if l.startswith('REPLAY-RUN')] != [f'REPLAY-RUN {run}']: bad(f'axiom step: not from this run ({run})')
for l in scan:
    if l.startswith('SCAN-FAIL') or 'uncaught exception' in l: bad(f'axiom step: {l[:300]}')
okline = [re.fullmatch(r'SCAN-OK modules=\d+ checked=(\d+) declarations=(\d+) skipped=(\d+) axioms=propext,Classical.choice,Quot.sound ms=\d+', l)
          for l in scan if l.startswith('SCAN-OK')]
if len(okline) != 1 or not okline[0]: bad(f'axiom step: {len(okline)} SCAN-OK lines, expected 1')
elif tuple(map(int, okline[0].groups())) != (len(cmod), sum(k for k, _ in cmod.values()), sum(cskip.values())): bad('axiom step: its totals are not those of the counts')
if pilot is not None:
    for n in sorted(pilot - set(shards)): bad(f'there is no shard {n}')
wanted = {n: ms for n, ms in shards.items() if pilot is None or n in pilot}
have = {f for f in (os.listdir(logdir) if os.path.isdir(logdir) else []) if re.fullmatch(r'shard-\d+\.log', f)}
want = {f'shard-{n}.log' for n in wanted}
for f in sorted(want - have): bad(f'missing log {f}')
for f in sorted(have - want): bad(f'unexpected log {f}')
MOD = re.compile(r'REPLAY-MODULE (\S+) replayed=(\d+) duplicates=(\d+) skipped=(\d+) decls=(\d+) (\d+) ms=(\d+)')
DEC = re.compile(r'REPLAY-DECLS (\S+) (\d+) (\d+)')
SKIP = re.compile(r'REPLAY-SKIP (\S+) (unsafe|partial) (.+)')
OK = re.compile(r'REPLAY-OK replayed_modules=(\d+) constants=(\d+) duplicates=(\d+) skipped=(\d+) ms=\d+')
BADLINE = re.compile(r'REPLAY-(FAIL|COUNT-MISMATCH|BOUNDARY-ERROR|PLAN-ERROR|CORRUPT|AXIOM)')
PLAN = re.compile(r'REPLAY-PLAN-OK loaded=(\d+) \(of these \d+ checked in other runs\) listed=(\d+)')
VIEW = re.compile(r'REPLAY-VIEW (\S+) imports loaded (as exported|in full) in \d+ ms; modules=\d+')
INTF = re.compile(r'REPLAY-INTERFACE-OK modules=(\d+) identical=\d+ standing_for=\d+ ms=\d+')
tot = collections.Counter(); rows = []; skips = []; lskip = collections.Counter()
for n in sorted(wanted):
    p = os.path.join(logdir, f'shard-{n}.log')
    if not os.path.exists(p): continue
    dec, mod, sk = {}, {}, collections.Counter(); once = collections.Counter(); ok = None; view = collections.Counter(); planned = covered = None
    for l in open(p, errors='replace'):
        l = l.rstrip('\n')
        if BADLINE.match(l): bad(f'shard {n}: {l[:300]}')
        elif r := DEC.fullmatch(l):
            if r[1] in dec: bad(f'shard {n}: {r[1]} is twice in the declaration list')
            dec[r[1]] = (int(r[2]), r[3])
        elif r := MOD.fullmatch(l):
            if r[1] in mod: bad(f'shard {n}: {r[1]} is replayed twice')
            mod[r[1]] = (int(r[2]), int(r[3]), int(r[4]), int(r[5]), r[6])
        elif r := SKIP.fullmatch(l): sk[r[1]] += 1; skips.append(l[12:]); lskip[r.groups()] += 1
        elif r := OK.fullmatch(l): ok = tuple(map(int, r.groups())); once['ok'] += 1
        elif r := PLAN.fullmatch(l): once['plan'] += 1; planned = int(r[1]) + int(r[2])
        elif r := VIEW.fullmatch(l): view[r[1]] += 1
        elif r := INTF.fullmatch(l): once['interface'] += 1; covered = int(r[1])
        elif l.startswith('REPLAY-BASE one process per module; '): once['view'] += 1
        elif l.startswith('REPLAY-BASE loaded in '): bad(f'shard {n}: a log of the first run, with all imports in full: not counted')
        elif l.startswith('REPLAY-DECLS-OK '): once['decls'] += 1
        elif l == f'SHARD {n}': once['shard'] += 1
        elif l == f'REPLAY-RUN {run}': once['run'] += 1
        elif l.startswith('REPLAY-RUN'): bad(f'shard {n}: {"the log of a pilot" if "mode=pilot" in l else "the log of another run"}, not counted: {l[:150]}')
        elif l == f'BUILD-SHA256 {sha}': once['sha'] += 1
        elif l.startswith('BUILD-SHA256'): bad(f'shard {n}: another archive: {l[:100]}')
        elif l.startswith('REPLAY-'): bad(f'shard {n}: unread line {l[:200]}')
    for k in ('shard', 'run', 'sha', 'plan', 'decls', 'interface', 'view', 'ok'):
        if once[k] != 1: bad(f'shard {n}: {once[k]} lines of kind "{k}", expected 1')
    ms = set(shards[n])
    if view != collections.Counter(ms): bad(f'shard {n}: the REPLAY-VIEW lines are not those of its modules')
    if covered is None or covered != planned: bad(f'shard {n}: interface check of {covered} modules, {planned} in the plan')
    for name, got in (('declaration list', set(dec)), ('replay', set(mod))):
        for m in sorted(ms - got): bad(f'shard {n}: {m} is missing from the {name}')
        for m in sorted(got - ms): bad(f'shard {n}: {m} is in the {name} but not in the shard')
    s = collections.Counter()
    for m in sorted(ms & set(dec) & set(mod)):
        a, b, c, k, h = mod[m]
        if a + b + c != k: bad(f'{m}: {a} + {b} + {c} is not {k}')
        if (k, h) != dec[m]: bad(f'{m}: the replayed declarations are not those of the declaration list')
        if (k, h) != cmod.get(m): bad(f'{m}: {k} declarations with fingerprint {h} in the log, {cmod.get(m)} in the archive')
        if sk[m] != c: bad(f'{m}: {c} skipped, {sk[m]} named')
        s.update(modules=1, replayed=a, duplicates=b, skipped=c); rows.append(f'{n}\t{m}\t{a}\t{b}\t{c}')
    if ok and ok != (s['modules'], s['replayed'], s['duplicates'], s['skipped']):
        bad(f'shard {n}: totals {ok} differ from the module lines {dict(s)}')
    tot.update(s)
inrun = {m for ms in wanted.values() for m in ms}
cskip = collections.Counter({k: v for k, v in cskip.items() if k[0] in inrun})
for k in sorted((cskip - lskip) + (lskip - cskip)): bad(f'skipped declaration not the same in logs and archive: {" ".join(k)}')
if tot['modules'] != (len(expected) if pilot is None else len(inrun)): bad(f"{tot['modules']} modules checked, {len(expected if pilot is None else inrun)} expected")
name = 'COVERAGE-INCOMPLETE' if pilot is not None else 'COVERAGE-FAIL' if errs else 'COVERAGE-OK'
head = (f"{name} modules={tot['modules']} of {len(expected)} shards={len(wanted)} of {len(shards)} replayed={tot['replayed']} "
        f"duplicates={tot['duplicates']} skipped={tot['skipped']} build_sha256={sha} {run}")
if pilot is not None: head += ' pilot, refused: ' + (f'REAL FAILURE, {len(errs)} errors' if errs else 'only the planned failure, no other fault in these shards')
errs = by_plan + errs
with open(report, 'w') as f:
    f.write(head + '\n' + ''.join(f'ERROR {e}\n' for e in errs))
    f.write('\nSkipped declarations (module, reason, name)\n' + ''.join(s + '\n' for s in sorted(skips)))
    f.write('\nshard\tmodule\treplayed\tduplicates\tskipped\n' + ''.join(r + '\n' for r in rows))
for e in errs[:100]: print('ERROR', e)
if len(errs) > 100: print(f'... {len(errs) - 100} more')
print(head)
sys.exit(1 if errs else 0)
