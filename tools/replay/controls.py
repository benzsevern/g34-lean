#!/usr/bin/env python3
"""controls.py WORKDIR [--only NAME,NAME...]: the negative controls of the kernel replay on small builds (CraftBuilds.lean), with the scripts of the real run.

Each altered build goes through every step: unpack, the four steps of each shard, axiom step, coverage check. The expected result of
each control is stated below, with the message that must give the reason. Exit code 1, and CONTROLS-FAIL as the last line, if a build
with a false theorem is accepted, if a good build is refused, or if a refusal has another reason than the stated one.
--only runs some of the builds and nothing else; its last line is then never CONTROLS-OK. Needs `lean` and `leanc` on the path. At most REPLAY_JOBS processes at a time (default 4)."""
import os, re, resource, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = os.path.dirname(os.path.abspath(__file__)); tools = os.path.dirname(here)
work = os.path.abspath(sys.argv[1]); jobs = int(os.environ.get('REPLAY_JOBS', 4))
view = os.environ.setdefault('REPLAY_TOOL', os.path.join(tools, 'ReplayView.lean'))
os.environ.update(REPLAY_RUN='', REPLAY_MODE='full', GITHUB_SHA='0' * 40, GITHUB_RUN_ID='controls')  # never the real run
os.environ.pop('JOB_T0', None)
RUN = 'mode=full commit=' + '0' * 40 + ' run=controls'
JOBS = 'verify=success control=success axioms=success shard=success planned_failure=skipped'
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
SHARDS = {1: 'HodgeLean.N', 2: 'HodgeLean.M', 3: 'HodgeLean.K', 4: 'HodgeLean'}
F = r'^REPLAY-FAIL '
# build: accepted?, then where each refusal must be found, with its reason. All builds but the first two hold a false theorem; so do those in UNPACK.
BUILDS = {
 'good': (True, []),
 'other-build': (True, []),
 'hidden-body': (False, [('shard-1.log', F + r"module=HodgeLean\.N .*'HodgeLean\.hf'.*declaration type mismatch")]),
 'exported-body': (False, [('shard-2.log', F + r'interface HodgeLean\.N: the exported HodgeLean\.f is not'), ('axioms.log', r'^SCAN-FAIL .*PARTS')]),
 'exported-type': (False, [('shard-2.log', F + r'interface HodgeLean\.N: the exported HodgeLean\.hf is not'), ('axioms.log', r'^SCAN-FAIL .*PARTS')]),
 'own-axiom': (False, [('coverage.log', r'^ERROR shard 1: REPLAY-AXIOM HodgeLean\.N HodgeLean\.ax'), ('axioms.log', r'^SCAN-FAIL .*AXIOMS declared.*AXIOMS used')]),
 'hidden-sort': (False, [('shard-2.log', F + r'module=HodgeLean\.M .*type expected.*HodgeLean\.HS')]),
 'name-clash': (False, [('shard-2.log', r"environment already contains 'HodgeLean\.cc'"), ('axioms.log', r'^SCAN-FAIL .*NAMES')]),
 'sorry': (False, [('axioms.log', r'HodgeLean\.hf refers to sorryAx'), ('coverage.log', r'^ERROR axiom step: SCAN-FAIL .*AXIOMS used')]),
 'ir-constant': (False, [('shard-2.log', F + r'module=HodgeLean\.M: constants of HodgeLean\.K come from its \.ir file'), ('axioms.log', r'^SCAN-FAIL .*IR')]),
 'mutual-header': (False, [('shard-1.log', F + r'module=HodgeLean\.N differs from the replayed constant: HodgeLean\.J'), ('axioms.log', r'^SCAN-FAIL .*HEADERS')]),
 'stored-range': (False, [('axioms.log', r'^SCAN-FAIL .*STORED checked modules: 1')]),
 'unsafe-recursor': (False, [('shard-1.log', F + r'module=HodgeLean\.N skipped as unsafe or partial, but the kernel has it: HodgeLean\.T\.rec'), ('axioms.log', r'^SCAN-FAIL .*FLAGS')]),
}
# A build that unpack.sh must refuse, before any step reads it: a wrong proof in a module under a trusted root name.
UNPACK = {'trusted-name': r'^REPLAY-FAIL the archive does not hold exactly the modules of the shard list:\n\d+d\d+\n< Verso\.X$'}
# Single steps on damaged input: name, damage, arguments, must it end with exit code 0?, text of the output. The private part of N is
# not in the view of M, so the last step of M alone does not notice that it is cut; `plan` and `interface` before it do.
two = r'HodgeLean\.N has 2 of its 3 parts'
STEPS = [
 ('empty list', '', ['plan', 'empty', 'p'], False, r'^REPLAY-BOUNDARY-ERROR empty set'), ('no list', '', ['plan', 'none', 'p'], False, ''),
 ('plan without a listed module', '', ['replay', 'nolisted'], False, 'no listed module'), ('unknown module', '', ['one', 'HodgeLean.X'], False, ''),
 ('no exported part', 'N.olean', ['plan', 'set', 'p'], False, ''), ('no exported part', 'N.olean', ['interface', 'plan'], False, ''),
 ('no exported part', 'N.olean', ['replay', 'plan'], False, F),
 ('no private part', 'N.olean.private', ['plan', 'set', 'p'], False, ''), ('no private part', 'N.olean.private', ['interface', 'plan'], False, F + 'interface ' + two),
 ('no private part', 'N.olean.private', ['replay', 'plan'], False, F), ('no private part', 'N.olean.private', ['decls', 'plan-N'], False, two),
 ('no server part', 'N.olean.server', ['plan', 'set', 'p'], False, ''), ('no server part', 'N.olean.server', ['interface', 'plan'], False, F + 'interface ' + two),
 ('no server part', 'N.olean.server', ['replay', 'plan'], False, F),
 ('cut private part', 'cut', ['plan', 'set', 'p'], False, ''), ('cut private part', 'cut', ['interface', 'plan'], False, ''),
 ('cut private part', 'cut', ['replay', 'plan'], True, r'^REPLAY-OK '),
 ('killed process', 'kill', ['replay', 'plan'], False, F),
 ('import cycle', 'cycle', ['plan', 'set', 'p'], False, ''), ('import cycle', 'cycle', ['one', 'HodgeLean.M'], False, ''),
]

only = sys.argv[3].split(',') if sys.argv[2:3] == ['--only'] else None
if only is not None:
    if set(only) - set(BUILDS) - set(UNPACK): sys.exit(f'no such build: {only}')
    BUILDS = {c: v for c, v in BUILDS.items() if c in only}; UNPACK = {c: v for c, v in UNPACK.items() if c in only}; STEPS = []

def sh(cmd, log, cwd=None, env={}, limit=600, mem=None):
    pre = (lambda: resource.setrlimit(resource.RLIMIT_AS, (mem, mem))) if mem else None
    with open(log, 'w') as f:
        try: return subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=cwd, env={**os.environ, **env}, timeout=limit, preexec_fn=pre).returncode
        except subprocess.TimeoutExpired: return 'stopped after %d s' % limit
def read(*p): return open(os.path.join(*p), errors='replace').read()
def reset(d): shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
def lib(c): return f'{work}/{c}/.lake/build/lib/lean'

def prepare(c):
    """The case as a small checkout with an unpacked archive."""
    d = f'{work}/{c}'
    for s in ('HodgeLean', 'tools/replay', 'tmp'): os.makedirs(f'{d}/{s}')
    for m in SHARDS.values(): open(f'{d}/{m.replace(".", "/")}.lean', 'w').close()
    with open(f'{d}/tools/replay/shards.txt', 'w') as f: f.writelines(f'{n} {m}\n' for n, m in SHARDS.items())
    subprocess.run(['tar', '--zstd', '-cf', 'build.tar.zst', 'build'], cwd=d, check=True); shutil.rmtree(d + '/build')
    rc = sh([here + '/unpack.sh', 'build.tar.zst'], d + '/unpack.log', d)
    if rc and c not in UNPACK: sys.exit(read(d, 'unpack.log'))
    return rc
def shard(c, n):
    t = f'{work}/{c}/tmp/{n}'; os.makedirs(t)
    sh([here + '/run_shard.sh', str(n)], t + '/console', f'{work}/{c}', {'RUNNER_TEMP': t, 'LEAN_PATH': lib(c)})
def scan(c): sh([here + '/scan.sh'], f'{work}/{c}/tmp/scan.console', f'{work}/{c}', {'RUNNER_TEMP': f'{work}/{c}/tmp', 'LEAN_PATH': lib(c), 'SCAN_BIN': work + '/scan'})
def coverage(c, logs):
    d = f'{work}/{c}'
    return sh([sys.executable, here + '/check_coverage.py', d, logs, read(d, '.lake/build/archive.sha256').strip(), d + '/replay-logs/counts.txt',
               d + '/replay-logs/axioms.log', d + '/coverage.txt', '--run', RUN, '--jobs', JOBS], logs + '/coverage.log')
def step(i):
    name, damage, args, _, _ = STEPS[i]; d = f'{work}/steps/{i}'; os.makedirs(d); path = lib('good'); env = {}; mem = limit = None
    if damage == 'cycle': path, mem, limit = lib('cycle'), 8 << 30, 60
    elif damage == 'kill':
        os.mkdir(d + '/bin'); open(d + '/bin/lean', 'w').write(
            f'#!/usr/bin/env bash\n[ "$1" = --run ] || exec {shutil.which("lean")} "$@"\necho "REPLAY-VIEW x"; kill -9 $$\n'); os.chmod(d + '/bin/lean', 0o755)
        env = {'PATH': d + '/bin:' + os.environ['PATH']}
    elif damage:
        shutil.copytree(path, d + '/lib'); path = d + '/lib'
        if damage == 'cut': os.chmod(path + '/HodgeLean/N.olean.private', 0o644); os.truncate(path + '/HodgeLean/N.olean.private', 200)
        else: os.remove(f'{path}/HodgeLean/{damage}')
    for f, t in (('empty', ''), ('set', 'HodgeLean.M\n'), ('nolisted', 'L HodgeLean.N\n'), ('plan', 'L HodgeLean.N\nS HodgeLean.M\n'), ('plan-N', 'S HodgeLean.N\n')):
        open(f'{d}/{f}', 'w').write(t)
    return sh([shutil.which('lean'), '--run', view, *args], d + '/log', d, {**env, 'LEAN_PATH': path}, limit or 600, mem)

reset(work)
if sh(['lean', '--run', here + '/CraftBuilds.lean', work], work + '/craft.log'): sys.exit(read(work, 'craft.log'))
if sh(['bash', '-c', 'lean -c "$1/scan.c" "$2/ScanBuild.lean" && leanc -O2 -o "$1/scan" "$1/scan.c"', '_', work, tools], work + '/compile.log'): sys.exit(read(work, 'compile.log'))
for c in [*BUILDS] + (['cycle'] if only is None else []): prepare(c)
unpacked = {c: prepare(c) for c in UNPACK}
with ThreadPoolExecutor(jobs) as ex:
    todo = [ex.submit(shard, c, n) for c in BUILDS for n in SHARDS] + [ex.submit(scan, c) for c in BUILDS]
    codes = list(ex.map(step, range(len(STEPS))))
    for t in todo: t.result()
fails = 0
def show(what, want, got, ok):
    global fails; fails += not ok
    print(f"{'as expected' if ok else 'NOT AS EXPECTED'} | {what} | expected: {want} | {got}")
def verdict(c, logs, accept, reasons):
    rc = coverage(c, logs); last = read(logs, 'coverage.log').strip().split('\n')[-1]
    accepted = rc == 0 and last.startswith('COVERAGE-OK '); refused = rc == 1 and last.startswith('COVERAGE-FAIL ')
    missing = [f'{f}: {r}' for f, r in reasons if not re.search(r, read(logs if f == 'coverage.log' else f'{work}/{c}/replay-logs', f), re.M)]
    got = 'accepted' if accepted else 'refused' if refused else f'no verdict, exit code {rc}'
    if accepted and not accept: got = 'ACCEPTED A FALSE BUILD'
    if missing: got += '; reason not found: ' + '; '.join(missing)
    elif reasons: got += ' by ' + ', '.join(f[:-4] for f, _ in reasons)
    return got, (accepted if accept else refused) and not missing
for c, (accept, reasons) in BUILDS.items():
    logs = f'{work}/{c}/logs'; os.mkdir(logs)
    for n in SHARDS: shutil.copy(f'{work}/{c}/replay-logs/shard-{n}.log', logs)
    show(f'build {c}', 'accepted' if accept else 'refused', *verdict(c, logs, accept, reasons))
for c, reason in UNPACK.items():
    ok = unpacked[c] == 1 and bool(re.search(reason, read(work, c, 'unpack.log'), re.M)) and not os.path.exists(f'{work}/{c}/.lake/build/archive.sha256')
    show(f'build {c}', 'refused', 'refused by unpack' if ok else f'NOT REFUSED AS STATED by unpack, exit code {unpacked[c]}', ok)
if only is not None: print(f'CONTROLS-PARTIAL {len(BUILDS) + len(UNPACK) - fails} of {len(BUILDS) + len(UNPACK)} as expected'); sys.exit(1 if fails else 0)
# The log of N from the build with f := 0, all others from the build with f := 1, where M states f = 1: same names, another archive.
logs = f'{work}/other-build/mixed'; shutil.copytree(f'{work}/other-build/logs', logs); shutil.copy(f'{work}/good/replay-logs/shard-1.log', logs)
show('logs of two builds mixed', 'refused', *verdict('other-build', logs, False, [('coverage.log', r'^ERROR shard 1: another archive')]))
for i, (name, _, args, zero, text) in enumerate(STEPS):
    out = read(work, 'steps', str(i), 'log'); done = re.search(r'^REPLAY-(PLAN-|INTERFACE-|DECLS-|ONE-)?OK ', out, re.M)
    ok = (codes[i] == 0) == zero and bool(done) == zero and bool(re.search(text, out, re.M))
    show(f'{name}: {args[0]}', 'finishes' if zero else 'no success', f'exit code {codes[i]}, {"a" if done else "no"} success line', ok)
d = work + '/good'
rc = sh([sys.executable, here + '/altered_logs.py', here + '/check_coverage.py', d, d + '/logs', d + '/replay-logs/counts.txt', d + '/replay-logs/axioms.log',
         read(d, '.lake/build/archive.sha256').strip(), work + '/altered'], work + '/altered.log')
print(read(work, 'altered.log'), end=''); show('altered sets of logs', 'exit code 0', f'exit code {rc}', rc == 0)
# The last two steps of the workflow, on the logs of the good build: exit codes of coverage.sh and pilot_verdict.sh, and what they say.
failed = JOBS.replace('control=success', 'control=failure')
by_plan = lambda jobs: jobs.replace('planned_failure=skipped', 'planned_failure=failure')
RUNS = [('full run', 'full', JOBS, 0, None, r'^COVERAGE-OK '), ('full run with a failed control', 'full', failed, 1, None, r'^COVERAGE-FAIL '),
 ('pilot', 'pilot', by_plan(JOBS), 1, 0, r'^PILOT-VERDICT the coverage step refused this run because of the planned failure, and found nothing else'),
 ('pilot with a failed control', 'pilot', by_plan(failed), 1, 1, r'^PILOT-VERDICT REAL FAILURE:\nERROR the job control ended with failure'),
 ('pilot in which a control failed, so that no shard started', 'pilot', by_plan(failed.replace('shard=success', 'shard=skipped')), 1, 1,
  r'^PILOT-VERDICT REAL FAILURE:\nERROR the job control ended with failure.*\nERROR the job shard ended with skipped.*\n(ERROR .*\n)*ERROR missing log shard-2\.log'),
 ('pilot in which the control job did not get as far as the archive', 'pilot', by_plan(failed.replace('shard=success', 'shard=skipped')), 1, 1,
  r"^PILOT-VERDICT REAL FAILURE:\nERROR no archive sum from the control job: ''\nERROR the job control ended with failure")]
for i, (what, mode, results, want1, want2, text) in enumerate(RUNS):
    o = f'{work}/end/{i}'; os.makedirs(o + '/axioms'); shutil.copytree(d + '/logs', o + '/logs')
    for f in ('counts.txt', 'axioms.log'): shutil.copy(f'{d}/replay-logs/{f}', o + '/axioms')
    if mode == 'pilot':
        for n in (1, 4): os.remove(f'{o}/logs/shard-{n}.log')
        for f in (o + '/logs/shard-2.log', o + '/logs/shard-3.log', o + '/axioms/axioms.log'):
            t = read(f); open(f, 'w').write(t.replace('REPLAY-RUN mode=full', 'REPLAY-RUN mode=pilot'))
    if 'shard=skipped' in results: shutil.rmtree(o + '/logs')
    env = {'REPLAY_MODE': mode, 'SHA': '' if 'archive' in what else read(d, '.lake/build/archive.sha256').strip(), 'RESULTS': results, 'PILOT': '3 2' if mode == 'pilot' else '', 'GITHUB_STEP_SUMMARY': o + '/summary'}
    c1 = sh([here + '/coverage.sh', o + '/logs', o + '/axioms', o + '/out'], o + '/coverage.log', d, env)
    c2 = sh([here + '/pilot_verdict.sh', o + '/out'], o + '/verdict.log', d, env) if mode == 'pilot' else None
    said = read(o, 'coverage.log') + (read(o, 'verdict.log') if mode == 'pilot' else '')
    show(f'end of a {what}', f'exit codes {want1}, {want2}', f'exit codes {c1}, {c2}', (c1, c2) == (want1, want2) and bool(re.search(text, said, re.M)) and ('-OK ' in said) == (want1 == 0))
n = len(BUILDS) + len(UNPACK) + 2 + len(STEPS) + len(RUNS)
print(f"CONTROLS-{'FAIL' if fails else 'OK'} {n - fails} of {n} as expected")
sys.exit(1 if fails else 0)
