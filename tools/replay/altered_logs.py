#!/usr/bin/env python3
"""altered_logs.py CHECKER REPO LOGDIR COUNTS AXIOMLOG BUILD_SHA256 WORKDIR: what does the coverage check say about altered logs?

LOGDIR, COUNTS, AXIOMLOG: a set of a full run that the check accepts. Each case copies it, alters it, or alters the results of the jobs,
runs CHECKER and compares the verdict with the expected one: only the unaltered set may be accepted, and it must be. Then the cases of a
pilot, which is never accepted: is the planned failure told from a real one? Exit code 1 if one case is not as expected."""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
checker, repo, logdir, counts, axioms, sha, work = sys.argv[1:8]
base = {f: open(os.path.join(logdir, f), errors='replace').read() for f in os.listdir(logdir) if re.fullmatch(r'shard-\d+\.log', f)}
base['counts'] = open(counts).read(); base['axioms'] = open(axioms).read()
S = sorted((f for f in base if f.startswith('shard-')), key=lambda f: int(f[6:-4]))
MOD = r'^REPLAY-MODULE (\S+) replayed=(\d+) duplicates=0 skipped=0 decls=(\d+) (\d+) ms'
S1 = next(f for f in S if (m := re.search(MOD, base[f], re.M)) and int(m[2]) > 0)
S2 = next(f for f in S if f != S1 and re.search(MOD, base[f], re.M))
M, a = m[1], int(m[2]); me = re.escape(M); other = re.search(MOD, base[S2], re.M)[1]
last = int(S[-1][6:-4]) + 1
def sub(name, pat, rep):
    def go(l):
        l[name], k = re.subn(pat, rep, l[name], count=1, flags=re.M)
        assert k, (name, pat)
    return go
def many(*fs): return lambda l: [f(l) for f in fs]
def lines_of(name, pat): return ''.join(l + '\n' for l in base[name].split('\n') if re.match(pat, l))
RUN = re.search(r'^REPLAY-RUN (mode=full .*)', base[S1], re.M)[1]; PILOT = RUN.replace('mode=full', 'mode=pilot')
JOBS = 'verify=success control=success axioms=success shard=success planned_failure='
def job(name, result): return JOBS.replace(f'{name}=success', f'{name}={result}') + 'skipped'
def as_pilot(l):
    for k in l: l[k] = l[k].replace(f'REPLAY-RUN {RUN}', f'REPLAY-RUN {PILOT}')
total = int(re.search(r'^REPLAY-OK .*constants=(\d+)', base[S1], re.M)[1])
fewer = many(sub(S1, rf'^(REPLAY-MODULE {me} replayed=)\d+( .*decls=)\d+ \d+', rf'\g<1>{a-1}\g<2>{a-1} 1'),
             sub(S1, rf'^(REPLAY-DECLS {me}) \d+ \d+', rf'\g<1> {a-1} 1'),
             sub(S1, r'^(REPLAY-OK .*constants=)\d+', rf'\g<1>{total-1}'))
cases = [
 ('unaltered', lambda l: None),
 ('gap: one log missing', lambda l: l.pop(S1)),
 ('gap: one module line missing', sub(S1, rf'^REPLAY-MODULE {me} .*\n', '')),
 ('gap: one module missing from both lists of its log', many(sub(S1, rf'^REPLAY-MODULE {me} .*\n', ''), sub(S1, rf'^REPLAY-DECLS {me} .*\n', ''))),
 ('gap: one declaration fewer in the replay than in the list', sub(S1, rf'^(REPLAY-MODULE {me} replayed=)\d+( .*decls=)\d+', rf'\g<1>{a-1}\g<2>{a-1}')),
 ('gap: one declaration fewer in list, replay and total alike', fewer),
 ('gap: the same, and one fewer in the count from the archive', many(fewer, sub('counts', rf'^(MOD {me}) \d+ \d+', rf'\g<1> {a-1} 1'))),
 ('double: one module line twice in a log', sub(S1, rf'^(REPLAY-MODULE {me} .*\n)', r'\1\1')),
 ('double: a module of another shard also in this log', lambda l: l.__setitem__(S1, l[S1] + lines_of(S2, rf'REPLAY-(MODULE|DECLS|VIEW) {re.escape(other)} '))),
 ('double: a second log of one shard under another number', lambda l: l.__setitem__(f'shard-{last}.log', l[S1])),
 ('other build: another archive sum in one log', sub(S1, r'^BUILD-SHA256 \S+', 'BUILD-SHA256 ' + '0' * 64)),
 ('other build: a second archive sum in one log', sub(S1, r'^(BUILD-SHA256 \S+)', r'\1\nBUILD-SHA256 ' + '0' * 64)),
 ('other build: other names in one module, the expected sum in the text', many(
     sub(S1, rf'^(REPLAY-MODULE {me} .*decls=\d+) \d+', r'\1 12345'), sub(S1, rf'^(REPLAY-DECLS {me} \d+) \d+', r'\1 12345'))),
 ('other build: the count was made from another archive', sub('counts', r'^BUILD-SHA256 \S+', 'BUILD-SHA256 ' + '0' * 64)),
 ('other build: the axiom step ran on another archive', sub('axioms', r'^BUILD-SHA256 \S+', 'BUILD-SHA256 ' + '0' * 64)),
 ('count: one module missing', sub('counts', rf'^MOD {me} .*\n', '')),
 ('axiom step: no last line', sub('axioms', r'^SCAN-OK .*\n?', '')),
 ('axiom step: failed', sub('axioms', r'^SCAN-OK .*', 'SCAN-FAIL checked=1; AXIOMS used by checked modules: 1')),
 ('no interface line', sub(S2, r'^REPLAY-INTERFACE-OK .*\n', '')),
 ('interface check of one module fewer', sub(S2, r'^(REPLAY-INTERFACE-OK modules=)(\d+)', lambda r: r[1] + str(int(r[2]) - 1))),
 ('one view line missing', sub(S2, r'^REPLAY-VIEW .*\n', '')),
 ('an inserted failure line', sub(S1, r'^(REPLAY-OK )', r'REPLAY-FAIL module=x\n\1')),
 ('an inserted axiom line', sub(S1, r'^(REPLAY-OK )', r'REPLAY-AXIOM x y\n\1')),
 ('a skipped declaration that the archive does not have', many(
     sub(S1, rf'^(REPLAY-MODULE {me} replayed=)\d+ duplicates=0 skipped=0', rf'REPLAY-SKIP {M} partial x\n\g<1>{a-1} duplicates=0 skipped=1'),
     sub(S1, r'^(REPLAY-OK .*constants=)\d+( duplicates=\d+ skipped=)(\d+)', lambda r: f'{r[1]}{total-1}{r[2]}{int(r[3])+1}'))),
 ('pilot: one log of a pilot in a full run', sub(S1, r'^REPLAY-RUN mode=full', 'REPLAY-RUN mode=pilot')),
 ('other run: a log of another run at the same commit', sub(S1, r'^(REPLAY-RUN .* run=).*', r'\g<1>1')),
 ('other run: a log of another commit', sub(S1, r'^(REPLAY-RUN mode=full commit=)\S+', r'\g<1>' + 'f' * 40)),
 ('other run: a log that names no run', sub(S1, r'^REPLAY-RUN .*\n', '')),
 ('other run: the axiom step is from a pilot', sub('axioms', r'^REPLAY-RUN mode=full', 'REPLAY-RUN mode=pilot')),
 *((f'jobs: whole logs, but the job {j} ended with {r}', lambda l: None, job(j, r)) for j, r in
   (('verify', 'failure'), ('control', 'failure'), ('axioms', 'failure'), ('shard', 'failure'), ('shard', 'cancelled'), ('control', 'skipped'), ('shard', ''))),
 ('jobs: whole logs, but one job is not named', lambda l: None, job('shard', 'success').replace('shard=success ', '')),
 ('jobs: the planned failure of a pilot in a full run', lambda l: None, JOBS + 'failure'),
 ('a log in the form of the first run', many(sub(S1, r'^REPLAY-BASE .*', 'REPLAY-BASE loaded in 1 ms'), sub(S1, r'^REPLAY-INTERFACE-OK .*\n', ''),
     lambda l: l.__setitem__(S1, re.sub(r'^REPLAY-VIEW .*\n', '', l[S1], flags=re.M)))),
]
def check(i, l, jobs=JOBS + 'skipped', run=RUN, *more):
    d = os.path.join(work, f'case{i}'); shutil.rmtree(d, ignore_errors=True); os.makedirs(d + '/logs')
    for k, v in l.items(): open(os.path.join(d, 'logs' if k.startswith('shard') else '', k), 'w').write(v)
    r = subprocess.run([sys.executable, checker, repo, d + '/logs', sha, d + '/counts', d + '/axioms', d + '/report', '--run', run, '--jobs', jobs, *more], capture_output=True, text=True)
    shutil.rmtree(d); return r
def run(item):
    i, (name, f, *jobs) = item; l = dict(base); f(l); r = check(i, l, *jobs); out = r.stdout.strip().split('\n')
    accepted = r.returncode == 0 and out[-1].startswith('COVERAGE-OK ')
    refused = r.returncode == 1 and out[-1].startswith('COVERAGE-FAIL ') and out[0].startswith('ERROR ')
    good = accepted if i == 0 else refused
    return good, f"{'as expected' if good else 'NOT AS EXPECTED'}: {'accepted' if accepted else 'refused' if refused else 'neither'}: {name}\n    {(out[-1] if i == 0 else out[0])[:200]}{r.stderr[-300:]}"
few = [S1, S2]; numbers = ' '.join(f[6:-4] for f in few)
only, real = 'only the planned failure', 'REAL FAILURE'
pilots = [  # name, alteration, results of the jobs, what the verdict must say
 ('nothing wrong but the planned failure', lambda l: None, JOBS + 'failure', only),
 ('one declaration fewer in a log', fewer, JOBS + 'failure', real),
 ('one log missing', lambda l: l.pop(S1), JOBS + 'failure', real),
 ('a failed control as well', lambda l: None, job('control', 'failure').replace('skipped', 'failure'), real),
 ('a failed shard as well', lambda l: None, job('shard', 'failure').replace('skipped', 'failure'), real),
 ('the planned failure did not happen', lambda l: None, JOBS + 'skipped', real),
 ('the planned failure passed', lambda l: None, JOBS + 'success', real),
 ('a log of a full run', lambda l: l.__setitem__(S1, base[S1]), JOBS + 'failure', real)]
def pilot(item):
    i, (name, f, jobs, want) = item; l = {k: v for k, v in base.items() if k in (*few, 'counts', 'axioms')}; as_pilot(l); f(l)
    r = check(f'p{i}', l, jobs, PILOT, '--pilot', numbers); out = r.stdout.strip().split('\n')
    good = r.returncode == 1 and out[-1].startswith('COVERAGE-INCOMPLETE ') and want in out[-1] and (only in out[-1]) != (real in out[-1]) and '-OK' not in r.stdout
    return good, f"{'as expected' if good else 'NOT AS EXPECTED'}: refused, {want}: pilot: {name}\n    {out[-2 if len(out) > 1 else -1][:200]}{r.stderr[-300:]}"
def whole(i):  # all logs of a pilot that happened to run every shard, given as a full run
    l = dict(base); as_pilot(l); r = check(f'w{i}', l); good = r.returncode == 1 and 'COVERAGE-OK' not in r.stdout and 'the log of a pilot' in r.stdout
    return good, f"{'as expected' if good else 'NOT AS EXPECTED'}: refused: all shards run as a pilot, given as a full run\n    {r.stdout.split(chr(10))[0][:200]}"
os.makedirs(work, exist_ok=True)
with ThreadPoolExecutor(int(os.environ.get('REPLAY_JOBS', 4))) as ex: res = list(ex.map(run, enumerate(cases))) + list(ex.map(pilot, enumerate(pilots))) + [whole(0)]
for _, s in res: print(s)
n = sum(g for g, _ in res)
print(f"ALTERED-LOGS-{'OK' if n == len(res) else 'FAIL'} {n} of {len(res)} as expected")
sys.exit(0 if n == len(res) else 1)
