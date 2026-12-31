"""Verify cached objects on a hosted runner. Never compile the library here."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import threading
import time
import urllib.request
import zipfile

REPO = 'n-yamaguchi-0729/SawinTotallyRealTowers'
BUILD = '68b7bd83409343645c1030d9ef8137618770311a'
RUN = 52715741998
OBJECTS = 18231932849
ZIP_SHA = '58ea95367f91a7b4f02ac1ce54727e66434a60eb2889067fdb2b25668bc69e99'
OBJECT_SHA = '5d7250b497a3afdc5429dd194840d9bc26fea5917302d468b65aa6f693a4741b'
V = Path('.github/scripts/publication/verification')
TEMP = Path(os.getenv('RUNNER_TEMP', '/tmp'))
OUTPUT = Path('tmp/checks')
SHARD = os.getenv('GROUP_NAME', '')
SHARDS = {f'check-{n:02}' for n in range(1, 8)}


def require(condition, error):
    if not condition:
        raise RuntimeError(error)


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def get(path, file=None):
    url = 'https://api.github.com/repos/' + REPO + ('/' if path == LOSS_ANNOTATIONS else '/actions/') + path
    for i in range(4):
        request = urllib.request.Request(url, headers={'User-Agent': 'Sawin-proof-recovery'})
        request.add_unredirected_header('Authorization', 'Bearer ' + os.environ['GH_TOKEN'])
        try:
            with urllib.request.urlopen(request, timeout=150) as response:
                if file is None:
                    return json.load(response)
                with file.open('wb') as dest:
                    shutil.copyfileobj(response, dest, 4 * 1024 * 1024)
                return
        except OSError:
            if i == 3:
                raise
            time.sleep(3 * (i + 1))


def original_jobs():
    base = f'runs/{RUN}'
    record = get(base)
    require(record['head_sha'] == BUILD and record['head_branch'] == 'main'
            and record['head_repository']['full_name'] == REPO and record['event'] == 'push'
            and record['path'] == '.github/workflows/lean.yml' and record['run_attempt'] == 1,
            'Original run changed')
    rows = get(base + '/jobs?per_page=100')
    jobs = {row['name']: row for row in rows['jobs']}
    require(len(jobs) == rows['total_count'] and all(j['head_sha'] == BUILD and j['run_id'] == RUN
                                                      for j in jobs.values()), 'Incomplete job list')
    for label, job_id in [('audit', 163148784677), ('build', 163149702142)]:
        j = jobs['verify / ' + label]
        require(j['id'] == job_id and j['conclusion'] == 'success', 'Original audit or build changed')
    prefix = 'verify / Full verification '
    scopes = {k[len(prefix):]: v for k, v in jobs.items() if k.startswith(prefix)}
    require(set(scopes) == SHARDS, 'Unexpected matrix')
    return scopes


PRIOR = 52746462328
PRIOR_SHA = '36d6c3651fe9c1fe9f5917acb4a7405fd2d1d16b'
PRIOR_IDS = {'check-01': 163252314117, 'check-02': 163252314223, 'check-03': 163252313646, 'check-04': 163252314227, 'check-05': 163252314267, 'check-06': 163252314193, 'check-07': 163252314041}
INTERRUPTED = ['check-01', 'check-02', 'check-03', 'check-04']
TIMEOUTS = [163252313646, 163252314117, 163252314223, 163252314227]

def prior_checks():
    record = get(f'runs/{PRIOR}')
    require(record['status'] == 'completed'
            and (record['conclusion'] in ('failure', 'timed_out') or
                 (record['conclusion'] == 'cancelled' and bool(TIMEOUTS)))
            and record['run_attempt'] == 1 and record['head_branch'] == 'main'
            and record['head_sha'] == PRIOR_SHA and record['path'] == '.github/workflows/resume-proofs.yml'
            and record['head_repository']['full_name'] == REPO and record['event'] == 'workflow_dispatch',
            'Previous recovery incomplete or changed')
    rows = get(f'runs/{PRIOR}/jobs?per_page=100')
    jobs = {j['name']: j for j in rows['jobs']}
    require(len(jobs) == rows['total_count'] and set(jobs) == (
        {'Recover ' + label for label in SHARDS} | {'Require complete recovery'})
        and all(j['status'] == 'completed' and j['run_id'] == PRIOR and j['head_sha'] == PRIOR_SHA
                for j in jobs.values()), 'Missing, active or unexpected prior job')
    return {label: jobs['Recover ' + label] for label in SHARDS}


def confirmed_timeout(prior):
    from datetime import datetime
    if (prior['id'] not in TIMEOUTS or prior['conclusion'] != 'cancelled'
            or not prior.get('started_at') or not prior.get('completed_at')):
        return False
    elapsed = datetime.fromisoformat(prior['completed_at']) - datetime.fromisoformat(prior['started_at'])
    return 21595 <= elapsed.total_seconds() <= 22200 and any(
        s['name'] == 'Verify the failed scope without recompiling' and s['conclusion'] == 'cancelled'
        for s in prior['steps'])


def choose_source(label, old, prior):
    require(old['status'] == prior['status'] == 'completed' and prior['id'] == PRIOR_IDS[label],
            'Unexpected or unfinished job')
    if old['conclusion'] == 'success':
        return RUN, BUILD, True
    require(old['conclusion'] == 'failure', 'Unknown original outcome')
    if prior['conclusion'] == 'success':
        return PRIOR, PRIOR_SHA, True
    require(label in INTERRUPTED and (prior['conclusion'] in ('failure', 'timed_out') or confirmed_timeout(prior))
            and any(step['name'] == 'Restore the pinned objects and set up independent checkers'
                    and step['conclusion'] == 'success' for step in prior['steps'])
            and any(step['name'] == 'Verify the failed scope without recompiling'
                    and step['conclusion'] != 'success' and step['status'] != 'skipped'
                    and step.get('started_at') and step['conclusion'] != 'skipped'
                    for step in prior['steps']), 'Not a reviewed interruption')
    return RUN, BUILD, False


def verifier_processes(proc=Path('/proc')):
    # Never log command arguments or environment. Inspect only descendant Lean processes.
    found = []
    seen = set()
    queue = [os.getpid()]
    ticks = os.sysconf('SC_CLK_TCK')
    while queue:
        pid = queue.pop()
        if pid in seen:
            continue
        seen.add(pid)
        path = proc / str(pid)
        try:
            for children in path.glob('task/*/children'):
                queue.extend(map(int, children.read_text().split()))
            if (path / 'comm').read_text().strip() != 'lean':
                continue
            fields = (path / 'stat').read_text().rsplit(')', 1)[1].split()
            sample = dict(pid=pid, startTick=int(fields[19]), state=fields[0],
                          cpuSeconds=round((int(fields[11]) + int(fields[12])) / ticks, 2),
                          majorFaults=int(fields[9]))
            for line in (path / 'status').read_text().splitlines():
                if line.startswith(('VmRSS:', 'VmSwap:')):
                    sample[line.split(':')[0] + 'KiB'] = int(line.split()[1])
            found.append(sample)
        except (OSError, IndexError, ValueError):
            continue
    return found


def last_batch(path):
    try:
        with path.open('rb') as log:
            log.seek(max(0, path.stat().st_size - 8192))
            for row in reversed(log.read().splitlines()):
                if row.startswith(b'REPLAY_BATCH ') or row.startswith(b'REPLAY_COMPLETE '):
                    return row[:500].decode('utf8', 'replace')
    except OSError:
        pass
    return None


def extra_swap_gib(free_bytes, swap_bytes):
    # The compiler objects and checker tools are already unpacked. Keep room for export and logs.
    unit = 1024**3
    return max(0, min(40 - (swap_bytes + unit - 1) // unit, free_bytes // unit - 18))


def extend_swap():
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and SHARD == LOST,
            'Unexpected verifier')
    def swap_bytes():
        return next(int(line.split()[1]) * 1024 for line in Path('/proc/meminfo').read_text().splitlines()
                    if line.startswith('SwapTotal:'))
    free = shutil.disk_usage(TEMP).free
    before = swap_bytes()
    amount = extra_swap_gib(free, before)
    print('Available bytes before replay setup:', free, 'swap bytes:', before, 'adding GiB:', amount, flush=True)
    if amount:
        path = TEMP / 'replay-extra.swap'
        require(not path.exists() and not path.is_symlink(), 'Unexpected swap file')
        for command in (['install', '-m', '600', '/dev/null'], ['fallocate', '-l', f'{amount}G'],
                        ['mkswap'], ['swapon']):
            sp.run(['sudo', *command, str(path)], check=True)
        require(swap_bytes() >= before + amount * 1024**3 - 1024**2, 'Swap increment not active')
    print('Active swap bytes:', swap_bytes(), 'remaining disk bytes:', shutil.disk_usage(TEMP).free, flush=True)


ORDERED_RUN = 52809724899
ORDERED_HEAD = 'dc48b5798f45406f6ed7c7a6d760e07322fd179e'
ORDERED_JOBS = {'check-01': 163468069088, 'check-02': 163468068505, 'check-03': 163468068978, 'check-04': 163468069297}
ORIGINAL_FAILURES = {'check-01': 163195115352, 'check-02': 163195115451, 'check-03': 163195115417, 'check-04': 163195115432}


def require_first_dispatch():
    sha = os.environ['GITHUB_SHA']
    require(os.environ['GITHUB_RUN_ATTEMPT'] == '1'
            and os.environ['GITHUB_EVENT_NAME'] == 'workflow_dispatch'
            and re.fullmatch(r'[a-f0-9]{40}', sha), 'Manual first attempt on main required')
    rows = get(f'workflows/resume-proofs.yml/runs?head_sha={sha}&per_page=100')
    runs = rows['workflow_runs']
    require(len(runs) == rows['total_count'] == 1
            and all(r['head_sha'] == sha and r['head_branch'] == 'main' and
                    r['path'] == '.github/workflows/resume-proofs.yml' and
                    r['head_repository']['full_name'] == REPO for r in runs)
            and min(r['id'] for r in runs) == int(os.environ['GITHUB_RUN_ID']),
            'Missing or duplicate dispatch for this recovery commit')


def ordered_checks():
    """Only the reviewed interrupted checks of the superseded run can be replaced."""
    record = get(f'runs/{ORDERED_RUN}')
    require(record['id'] == ORDERED_RUN and record['run_attempt'] == 1
            and record['status'] == 'completed' and record['head_branch'] == 'main'
            and record['head_sha'] == ORDERED_HEAD and record['event'] == 'workflow_dispatch'
            and record['path'] == '.github/workflows/resume-proofs.yml'
            and record['name'] == 'Resume interrupted proofs'
            and record['repository']['full_name'] == record['head_repository']['full_name'] == REPO
            and record['conclusion'] in ('cancelled', 'timed_out', 'failure'),
            'Previous ordered verification is active, successful or changed')
    rows = get(f'runs/{ORDERED_RUN}/jobs?per_page=100')
    jobs = {j['name']: j for j in rows['jobs']}
    # Cancelling a matrix can leave the never-started scopes absent.
    require(len(jobs) == len(rows['jobs']) == rows['total_count']
            and {'Recover ' + k for k in ORDERED_JOBS} <= set(jobs)
            and set(jobs) <= {'Recover ' + k for k in SHARDS} | {'Require complete recovery'}
            and all(j['status'] == 'completed' and j['run_id'] == ORDERED_RUN
                    and j['head_sha'] == ORDERED_HEAD and j['run_attempt'] == 1
                    for j in jobs.values()), 'Active, missing or foreign ordered jobs')
    scopes = {k: jobs['Recover ' + k] for k in SHARDS if 'Recover ' + k in jobs}
    for label, job_id in ORDERED_JOBS.items():
        j = scopes[label]
        require(j['id'] == job_id, 'Unexpected ordered job ID')
        if j['conclusion'] == 'success':
            continue
        require(j['conclusion'] in ('cancelled', 'timed_out', 'failure')
                and any(s['name'] == 'Restore the pinned objects and set up independent checkers'
                        and s['conclusion'] == 'success' for s in j['steps'])
                and any(s['name'] == 'Verify the failed scope without recompiling'
                        and s.get('started_at') and s['status'] == 'completed'
                        and s['conclusion'] in ('cancelled', 'timed_out', 'failure')
                        for s in j['steps']), 'No interrupted ordered verification')
    return scopes


def earlier_source(label, original, previous, ordered):
    require(original['status'] == 'completed' and previous['status'] == 'completed'
            and previous['id'] == PRIOR_IDS[label], 'Unfinished previous check')
    if label not in ORIGINAL_FAILURES:
        require(original['conclusion'] == 'success', 'Original successful check changed')
        return RUN, BUILD, True
    require(original['id'] == ORIGINAL_FAILURES[label] and original['conclusion'] == 'failure',
            'Original failure changed')
    if previous['conclusion'] == 'success':
        return PRIOR, PRIOR_SHA, True
    if label in ordered and ordered[label]['conclusion'] == 'success':
        return ORDERED_RUN, ORDERED_HEAD, True
    require(label in ORDERED_JOBS or label == 'check-05', 'Unreviewed scope')
    return choose_source(label, original, previous)


SCOPED_RUN = 52862955331
SCOPED_HEAD = '22ddd3c9e258bd0e157172ac4a53d6ea5e630794'
SCOPED_GATE = 163669318824
SCOPED_JOBS = {'check-01': 163648857253, 'check-02': 163648857059, 'check-03': 163648856752, 'check-04': 163648857148, 'check-05': 163648857234, 'check-06': 163648857175, 'check-07': 163648856991}
SCOPED_FAILED = ('check-01', 'check-02', 'check-03')
PASSED_RECEIPTS = {'check-04': (18289711628, 'f56534a653b4a5508a8485ffa5a4d8ed5b441b0c850bf8819fb70bb2ea3eb66c'), 'check-05': (18238211144, '55531092f30024df85fab4d5e6b0883a9c772dfa7a71f425efa1a6dd7ca84ec9'), 'check-06': (18238813743, '4796a6463baddd919454c5184dc691a0d4462b4851f079237db93833f3297be8'), 'check-07': (18239333524, '62239b8230871a3c09d540af1d4473ff347c527a69989dfa61cd4469a320d82e')}


def check_scoped_job(label, job):
    expected = 'failure' if label in SCOPED_FAILED else 'success'
    require(job['id'] == SCOPED_JOBS[label] and job['name'] == 'Recover ' + label
            and job['run_id'] == SCOPED_RUN and job['head_sha'] == SCOPED_HEAD
            and job['run_attempt'] == 1 and job['status'] == 'completed'
            and job['conclusion'] == expected, 'Unexpected scoped job ' + label)
    steps = {s['name']: s for s in job['steps']}
    selected = steps['Reuse successful receipts or restore the original build']
    require(selected['conclusion'] == 'success', 'No verified artifact selection')
    verify = steps.get('Verify the failed scope without recompiling')
    if label in ORIGINAL_FAILURES:
        restored = steps['Restore the pinned objects and set up independent checkers']
        require(restored['conclusion'] == 'success' and verify and verify.get('started_at')
                and verify['status'] == 'completed' and verify['conclusion'] == expected,
                'Verification step differs from the reviewed outcome')
    else:
        require(not verify or verify['conclusion'] == 'skipped', 'Unexpected verification of a passed scope')


def scoped_checks():
    record = get(f'runs/{SCOPED_RUN}')
    require(record['id'] == SCOPED_RUN and record['run_attempt'] == 1
            and record['status'] == 'completed' and record['conclusion'] == 'failure'
            and record['head_branch'] == 'main' and record['head_sha'] == SCOPED_HEAD
            and record['name'] == 'Resume interrupted proofs' and record['event'] == 'workflow_dispatch'
            and record['path'] == '.github/workflows/resume-proofs.yml'
            and record['repository']['full_name'] == record['head_repository']['full_name'] == REPO,
            'Previous scoped recovery changed or still active')
    rows = get(f'runs/{SCOPED_RUN}/jobs?per_page=100')
    jobs = {j['name']: j for j in rows['jobs']}
    require(set(SCOPED_JOBS) == SHARDS and set(SCOPED_FAILED) == SHARDS - set(PASSED_RECEIPTS)
            and len(jobs) == rows['total_count'] == len(rows['jobs'])
            and set(jobs) == {'Recover ' + k for k in SHARDS} | {'Require complete recovery'},
            'Incomplete scoped matrix')
    final = jobs['Require complete recovery']
    require(final['id'] == SCOPED_GATE and final['head_sha'] == SCOPED_HEAD and final['run_id'] == SCOPED_RUN
            and final['run_attempt'] == 1 and final['status'] == 'completed' and final['conclusion'] == 'skipped',
            'Previous scoped gate changed')
    scopes = {label: jobs['Recover ' + label] for label in SHARDS}
    for label, job in scopes.items():
        check_scoped_job(label, job)
    return scopes


def select_scope(label, original, previous, ordered, scoped):
    check_scoped_job(label, scoped[label])
    source = earlier_source(label, original, previous, ordered)
    if label not in ORIGINAL_FAILURES:
        require(label in PASSED_RECEIPTS and source == (RUN, BUILD, True), 'Missing original success')
        return source
    require(source == (RUN, BUILD, False), 'An earlier successful verification cannot be replaced')
    if label in PASSED_RECEIPTS:
        return SCOPED_RUN, SCOPED_HEAD, True
    require(label in SCOPED_FAILED, 'No authorization to repeat this scope')
    return source


EXACT_RUN = 52874776692
EXACT_HEAD = '13937c2df661cf52b44fe91ce0b186f648ad978b'
EXACT_JOBS = {'check-01': 163688787066, 'check-02': 163688787260, 'check-03': 163688787432, 'check-04': 163688787365, 'check-05': 163688787409, 'check-06': 163688787404, 'check-07': 163688787410}
EXACT_RECEIPTS = {'check-01': (18295035936, 'b77b6bffaec2059d6b5b4b12cc7c74f2fdfd64610ae456e0c3f63cec9f9665db'), 'check-03': (18296355193, 'ba48206f1204890d335947de20c23512fbb798c4b8df334d71f3bfd81f25bcb8')}

LOST = 'check-02'
LOSS_ANNOTATIONS = 'check-runs/163688787260/annotations?per_page=100'


def exact_checks():
    record = get(f'runs/{EXACT_RUN}')
    require(record['id'] == EXACT_RUN and record['run_attempt'] == 1 and record['head_sha'] == EXACT_HEAD
            and record['status'] == 'completed' and record['conclusion'] == 'failure'
            and record['head_branch'] == 'main' and record['event'] == 'workflow_dispatch'
            and record['name'] == 'Resume interrupted proofs'
            and record['path'] == '.github/workflows/resume-proofs.yml'
            and record['repository']['full_name'] == record['head_repository']['full_name'] == REPO
            and not record['repository']['private'], 'Unexpected or active exact verification')
    data = get(f'runs/{EXACT_RUN}/jobs?per_page=100')
    rows = {j['name']: j for j in data['jobs']}
    require(len(rows) == data['total_count'] == len(data['jobs'])
            and set(rows) == {'Recover ' + k for k in SHARDS} | {'Require complete recovery'}
            and all(j['run_id'] == EXACT_RUN and j['run_attempt'] == 1 and j['head_sha'] == EXACT_HEAD
                    and j['status'] == 'completed' for j in rows.values()), 'Incomplete or active exact matrix')
    final = rows['Require complete recovery']
    require(final['id'] == 163720086934 and final['conclusion'] == 'skipped', 'Unexpected final gate')
    require(set(EXACT_JOBS) == SHARDS and set(EXACT_RECEIPTS) == set(SCOPED_FAILED) - {LOST}
            and set(PASSED_RECEIPTS) == SHARDS - set(SCOPED_FAILED), 'Changed receipt plan')
    exact = {}
    for label, jid in EXACT_JOBS.items():
        j = rows['Recover ' + label]
        require(j['id'] == jid and j['conclusion'] == ('failure' if label == LOST else 'success'),
                'Unexpected outcome for ' + label)
        steps = {s['name']: s for s in j['steps']}
        require(steps['Reuse successful receipts or restore the original build']['conclusion'] == 'success',
                'Missing prior selection')
        verify = steps.get('Verify the failed scope without recompiling')
        if label in SCOPED_FAILED:
            require(steps['Restore the pinned objects and set up independent checkers']['conclusion'] == 'success'
                    and verify and verify.get('started_at'), 'Prior verification did not start')
            if label == LOST:
                require(verify['status'] == 'in_progress' and verify['conclusion'] is None
                        and not verify.get('completed_at')
                        and steps['Preserve resource measurements']['status'] == 'pending'
                        and not any(s['conclusion'] == 'failure' for s in j['steps']),
                        'Prior verification was not interrupted on the runner')
            else:
                require(verify['status'] == 'completed' and verify['conclusion'] == 'success',
                        'Missing successful verification')
        else:
            require(not verify or verify['conclusion'] == 'skipped', 'Unexpected repeated scope')
        exact[label] = j
    notes = get(LOSS_ANNOTATIONS)
    require(any(a['annotation_level'] == 'failure' and a['message'].startswith(
            'The hosted runner lost communication with the server.') for a in notes),
            'Missing runner-loss annotation')
    return exact


def loss_source(label, original, previous, ordered, scoped, exact):
    prior = select_scope(label, original, previous, ordered, scoped)
    job = exact[label]
    require(job['id'] == EXACT_JOBS[label] and job['status'] == 'completed'
            and job['conclusion'] == ('failure' if label == LOST else 'success'), 'Exact job changed')
    if label in PASSED_RECEIPTS:
        require(prior[2] and label not in EXACT_RECEIPTS, 'Original receipt changed')
        return prior
    require(prior == (RUN, BUILD, False), 'Cannot repeat a successful verification')
    if label in EXACT_RECEIPTS:
        return EXACT_RUN, EXACT_HEAD, True
    require(label == LOST and job['id'] == 163688787260, 'Expected only the lost check')
    return prior


def select():
    require(os.environ['GITHUB_REPOSITORY'] == REPO and os.environ['GITHUB_REF'] == 'refs/heads/main'
            and SHARD in SHARDS, 'Invalid recovery target')
    require(sp.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip() == BUILD,
            'Wrong checkout for the saved build')
    require_first_dispatch()
    ordered = ordered_checks()
    scoped = scoped_checks()
    exact = exact_checks()
    job = original_jobs()[SHARD]
    source_run, source_sha, reuse = loss_source(SHARD, job, prior_checks()[SHARD], ordered, scoped, exact)
    require(reuse == (SHARD != LOST), 'Only the lost job may verify')
    label = SHARD if reuse else 'lean-objects'
    rows = get(f'runs/{source_run}/artifacts?name={label}&per_page=100')
    matches = [a for a in rows['artifacts'] if a['name'] == label and not a['expired']]
    require(len(matches) == 1, 'Missing or ambiguous evidence')
    item = matches[0]
    require(item['workflow_run']['head_sha'] == source_sha and item['workflow_run']['id'] == source_run,
            'Artifact not from the pinned build')
    if reuse:
        artifact_id, checksum = (PASSED_RECEIPTS | EXACT_RECEIPTS)[SHARD]
        require(item['id'] == artifact_id and item['digest'] == 'sha256:' + checksum,
                'Receipt differs from the pinned successful artifact')
    else:
        require(item['id'] == OBJECTS and item['digest'] == 'sha256:' + ZIP_SHA, 'Wrong build artifact')
    archive = TEMP / 'original.zip'
    get(f"artifacts/{item['id']}/zip", archive)
    require('sha256:' + digest(archive) == item['digest'], 'GitHub artifact checksum mismatch')
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        if reuse:
            require(len(names) == len(set(names)) and 'final.json' in names, 'Invalid receipt layout')
            OUTPUT.mkdir(parents=True)
            for name in names:
                require(re.fullmatch(r'[A-Za-z0-9_.-]+\.(json|log)', name), 'Unexpected receipt path')
                with z.open(name) as f, (OUTPUT / name).open('xb') as out:
                    shutil.copyfileobj(f, out)
            sys.path.insert(0, str(V.resolve()))
            from check_release import verify_receipt
            verify_receipt(OUTPUT, SHARD, json.loads(Path('tmp/evidence/plan.json').read_bytes()))
        else:
            require(sorted(names) == ['objects.sha256', 'objects.tar.zst'], 'Unexpected archive')
            obj = TEMP / 'objects.tar.zst'
            with z.open(obj.name) as f, obj.open('xb') as out:
                shutil.copyfileobj(f, out, 4 * 1024 * 1024)
            require(digest(obj) == OBJECT_SHA, 'Build content mismatch')
    archive.unlink()
    print('Reusing checked receipt' if reuse else 'Recovering interrupted check from cached objects',
          SHARD, 'original job', job['id'], 'artifact', item['id'], flush=True)
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        print('verify=' + ('false' if reuse else 'true'), file=f)


def snapshot():
    values = {row.split(':')[0]: int(row.split()[1]) * 1024
              for row in Path('/proc/meminfo').read_text().splitlines()
              if row.startswith(('MemAvailable:', 'SwapFree:', 'SwapTotal:'))}
    directory = Path('/sys/fs/cgroup')
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::') and (directory / line[3:].lstrip('/')).is_dir():
            directory = directory / line[3:].lstrip('/')
            break
    for key in ['memory.current', 'memory.high', 'memory.max', 'memory.peak',
                'memory.swap.current', 'memory.events', 'memory.pressure', 'cpu.stat']:
        path = directory / key
        if path.is_file():
            values[key] = path.read_text().strip().replace('\n', ' ')
    values['replayBatch'] = last_batch(OUTPUT / 'replay.log')
    values['lean'] = verifier_processes()
    values['diskFreeBytes'] = shutil.disk_usage(TEMP).free
    values['diskFreeInodes'] = os.statvfs(TEMP).f_favail
    values['utc'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    values['stage'] = next((k for k in ['replay', 'nanoda', 'coverage', 'export', 'selection',
                                         'inventory', 'build'] if (OUTPUT / (k + '.json')).exists()), 'init')
    print('Runner resources:', json.dumps(values), flush=True)
    with Path('tmp/resources.log').open('a') as f:
        print(json.dumps(values), file=f)


def no_build(command):
    require(command[:5] == ['lake', '--no-ansi', '--rehash', '--wfail', 'build']
            and len(command) > 5 and all(x.startswith('+') for x in command[5:]),
            'Unexpected Lake invocation')
    return [*command[:3], '--no-build', *command[3:]]


SOURCE_REPLAY = 'd3f583e9297dd099c8950123d35a29757ff1b28e804504ec1777453690e482c2'
ORDERED_SHA = 'beb1324655341982ac1adcf26afcd62e8985d07ba8a3bead43c82a69650aff07'
ORDERED_REPLAY = r'''      -- Certify the entire private dependency closure before projecting the
      -- exported interface. Recheck all five original bodies in that interface.
      -- Then use only the exact verified constants as the seed for the rest.
      let focus := "Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ParameterCongruence".toName
      let divisor := "Nyll.ClassFieldTheory.LubinTate.FiniteLevel.DivisionPolynomial".toName
      let active := env.header.moduleNames.contains focus
      let seed ← if active then importModules #[{module := focus}] {} (trustLevel := 0)
                 else pure replayEnv
      let seedNames := seed.header.moduleNames
      let names := seedNames ++ env.header.moduleNames
      let mut groups : Array (Array Name) := Array.replicate names.size #[]
      for (n, _) in env.constants.map₁ do
        let some origin := env.getModuleIdxFor? n
          | throw <| IO.userError s!"No origin for imported declaration {n}"
        let slot := match seed.getModuleIdxFor? n with
          | some idx => idx.toNat
          | none => seedNames.size + origin.toNat
        unless slot < names.size do throw <| IO.userError s!"Invalid origin for {n}"
        groups := groups.modify slot (fun xs => xs.push n)
      -- Lean resolves repeated equational theorems in import order. Check
      -- both proofs in separate environments without their names preloaded.
      let mut variants : Std.HashMap Name ConstantInfo := {}
      if active then
        unless seedNames.back? == some focus do throw <| IO.userError "Unexpected module order"
        for (n, sub) in seed.constants.map₁ do
          let some info := env.constants.map₁[n]?
            | throw <| IO.userError s!"Unexpected seedNames constant {n}"
          if info == sub && info.value? true == sub.value? true then continue
          let .thmInfo x := info
            | throw <| IO.userError s!"Changed root declaration kind {n}"
          let .thmInfo y := sub
            | throw <| IO.userError s!"Changed dependency declaration kind {n}"
          unless x.name == n && y.name == n && x.type == y.type &&
              x.levelParams == y.levelParams && x.all == y.all &&
              !info.isUnsafe && !sub.isUnsafe && !info.isPartial && !sub.isPartial &&
              (seed.getModuleIdxFor? n).map (·.toNat) != some (seedNames.size - 1) do
            throw <| IO.userError s!"Mismatched theorem signature or focus proof {n}"
          variants := variants.insert n sub
      if !variants.isEmpty then
        -- Verify every divergent original body with its own dependency
        -- closure before checking the other body in the focus import.
        let mut stack := #["String.ofList".toName, "Char.ofNat".toName, "Eq".toName]
        for (n, _) in variants do stack := stack.push n
        let mut inputs : Std.HashMap Name ConstantInfo := {}
        while !stack.isEmpty do
          let n := stack.back!
          stack := stack.pop
          if inputs.contains n then continue
          let some info := env.constants.map₁[n]?
            | throw <| IO.userError s!"Missing root dependency {n}"
          unless info.name == n do throw <| IO.userError s!"Wrong dependency key {n}"
          inputs := inputs.insert n info
          if !info.isUnsafe && !info.isPartial then
            for dep in info.getUsedConstantsAsSet do
              if !inputs.contains dep then stack := stack.push dep
            if let .inductInfo val := info then
              for dep in val.all do stack := stack.push dep
        IO.println s!"REPLAY_VARIANTS BEGIN count={variants.size} closure={inputs.size}"
        (← IO.getStdout).flush
        let initial ← mkEmptyEnvironment (trustLevel := 0)
        for (n, _) in variants do
          unless (initial.toKernelEnv.find? n).isNone do
            throw <| IO.userError s!"Preloaded root theorem {n}"
        let rootChecked ← Lean.Kernel.Environment.replay inputs initial.toKernelEnv
        for (n, _) in variants do
          let some original := inputs[n]? | throw <| IO.userError s!"Missing original {n}"
          let some (.thmInfo actual) := rootChecked.find? n
            | throw <| IO.userError s!"Missing replayed root theorem {n}"
          unless original == ConstantInfo.thmInfo actual && original.value? true == some actual.value do
            throw <| IO.userError s!"Changed root proof {n}"
          IO.println s!"REPLAY_VARIANTS ROOT {n}"
        (← IO.getStdout).flush
      let mut alternateCount := 0
      let mut didProject := false
      let mut checked := replayEnv.toKernelEnv
      let mut count := 0
      let mut seen : Std.HashSet Name := {}
      let mut todo := #["String.ofList".toName, "Char.ofNat".toName, "Eq".toName]
      let mut pending : Std.HashMap Name ConstantInfo := {}
      let mut start := 0
      for i in [:names.size] do
        todo := todo ++ groups[i]!
        while !todo.isEmpty do
          let n := todo.back!
          todo := todo.pop
          if seen.contains n then continue
          let some original := env.constants.map₁[n]? | continue
          -- The root variant already passed in isolation above.
          let info := variants[n]?.getD original
          if n != info.name then
            throw <| IO.userError s!"Inconsistent entry {n}"
          seen := seen.insert n
          pending := pending.insert n info
          if !info.isUnsafe && !info.isPartial then
            for dep in info.getUsedConstantsAsSet do
              if !seen.contains dep then todo := todo.push dep
            if let .inductInfo val := info then
              for dep in val.all do todo := todo.push dep
        if i + 1 == names.size || pending.size >= 12000 ||
            (names[i]!.getRoot == "Nyll".toName && !pending.isEmpty) then
          if !pending.isEmpty then
            IO.println s!"REPLAY_BATCH {start}-{i} last={names[i]!} checked={count}/{env.constants.map₁.size} next={pending.size}"
            (← IO.getStdout).flush
            if active && i + 1 == seedNames.size then
              unless count + pending.size == seed.constants.map₁.size do
                throw <| IO.userError "Incomplete private dependency seedNames"
              for (n, info) in seed.constants.map₁ do
                unless seen.contains n do throw <| IO.userError s!"Unchecked seedNames constant {n}"
                unless info.isUnsafe || info.isPartial || pending.contains n || (checked.find? n).isSome do
                  throw <| IO.userError s!"No kernel evidence for {n}"
              let api ← importModules #[{module := divisor}] {} (trustLevel := 0) (level := .exported)
              let mut required := #["String.ofList".toName, "Char.ofNat".toName, "Eq".toName]
              for (_, info) in pending do
                for dep in info.getUsedConstantsAsSet do required := required.push dep
              let mut audited : Std.HashSet Name := {}
              while !required.isEmpty do
                let n := required.back!
                required := required.pop
                if audited.contains n || pending.contains n then continue
                audited := audited.insert n
                let some shown := api.constants.map₁[n]?
                  | throw <| IO.userError s!"Missing interface constant {n}"
                let some actual := seed.constants.map₁[n]?
                  | throw <| IO.userError s!"Unverified interface constant {n}"
                unless shown.name == actual.name && shown.type == actual.type &&
                    shown.levelParams == actual.levelParams && !pending.contains n do
                  throw <| IO.userError s!"Interface signature changed for {n}"
                unless (checked.find? n).isSome && !actual.isUnsafe && !actual.isPartial &&
                    !shown.isUnsafe && !shown.isPartial do
                  throw <| IO.userError s!"Unverified public dependency {n}"
                unless (shown == actual && shown.value? true == actual.value? true) ||
                    (shown matches .axiomInfo _) do
                  throw <| IO.userError s!"Interface body changed for {n}"
                for dep in shown.getUsedConstantsAsSet do
                  if !audited.contains dep then required := required.push dep
              let mut localEnv := api.toKernelEnv
              let order := #[
                "LubinTate.standardLubinTatePolynomial_map_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePolynomialIterate_map_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePrimitivePolynomial_map_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePrimitivePolynomial_eval₂_eq_of_parameter_eq",
                "LubinTate.standardLubinTatePrimitivePolynomial_eval₂_sub_mem_of_parameter_sub_mem"]
              unless pending.size == order.size do
                throw <| IO.userError "Unexpected ParameterCongruence batch"
              for label in order do
                let n := label.toName
                let some info := pending[n]?
                  | throw <| IO.userError s!"Missing focus theorem {n}"
                unless info.isTheorem && !info.isUnsafe && !info.isPartial && (localEnv.find? n).isNone do
                  throw <| IO.userError s!"Unexpected focus entry {n}"
                for dep in info.getUsedConstantsAsSet do
                  if pending.contains dep && (localEnv.find? dep).isNone then
                    throw <| IO.userError s!"Out-of-order dependency {dep} of {n}"
                let single : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert n info
                IO.println s!"REPLAY_FOCUS BEGIN {n}"
                (← IO.getStdout).flush
                localEnv ← Lean.Kernel.Environment.replay single localEnv
                if (localEnv.find? n).isNone then
                  throw <| IO.userError s!"Missing replayed focus theorem {n}"
                IO.println s!"REPLAY_FOCUS END {n}"
                (← IO.getStdout).flush
              for (n, original) in pending do
                let some (.thmInfo t) := localEnv.find? n
                  | throw <| IO.userError s!"Missing checked theorem {n}"
                unless original == ConstantInfo.thmInfo t && original.value? true == some t.value do
                  throw <| IO.userError s!"Replayed proof changed for {n}"
              checked := seed.toKernelEnv
              didProject := true
              IO.println s!"REPLAY_SCOPED certified={seed.constants.map₁.size} focus={pending.size}"
              (← IO.getStdout).flush
            else
              for (n, _) in pending do
                if variants.contains n && (checked.find? n).isSome then
                  throw <| IO.userError s!"Preloaded dependency theorem {n}"
              checked ← Lean.Kernel.Environment.replay pending checked
            for (n, info) in pending do
              if !info.isUnsafe && !info.isPartial && (checked.find? n).isNone then
                throw <| IO.userError s!"Missing replayed declaration {n}"
              if let some expected := variants[n]? then
                let some (.thmInfo actual) := checked.find? n
                  | throw <| IO.userError s!"Missing replayed dependency theorem {n}"
                unless !didProject && expected == ConstantInfo.thmInfo actual &&
                    expected.value? true == some actual.value do
                  throw <| IO.userError s!"Changed dependency proof {n}"
                alternateCount := alternateCount + 1
                IO.println s!"REPLAY_VARIANTS DEPENDENCY {n}"
            count := count + pending.size
            pending := {}
          start := i + 1
      unless didProject == active && pending.isEmpty && seen.size == count && count == env.constants.map₁.size && count > 0 do
        throw <| IO.userError s!"Incomplete kernel replay {count}/{env.constants.map₁.size}"
      unless alternateCount == variants.size do
        throw <| IO.userError "Incomplete duplicate proof coverage"
      IO.println s!"REPLAY_VARIANTS END count={alternateCount}"
      IO.println s!"REPLAY_COMPLETE {count}/{env.constants.map₁.size}"
'''

def replay_driver(base, target):
    require(digest(base) == SOURCE_REPLAY, 'Unrecognized Lean kernel wrapper')
    text = base.read_text(encoding='utf-8')
    a = text.index('      let constants : Std.HashMap')
    b = text.index('      IO.println <| Json.compress', text.index('      discard <| Lean.Kernel.Environment.replay', a))
    with target.open('xb') as stream:
        stream.write((text[:a] + ORDERED_REPLAY + text[b:]).encode('utf-8'))
    require(digest(target) == ORDERED_SHA, 'Exact replay driver mismatch')
    return target


def audit_batches(path):
    checked = 0
    sizes, end = [], []
    for row in path.read_text(encoding='utf-8').splitlines():
        if row.startswith('REPLAY_BATCH '):
            m = re.fullmatch(r'REPLAY_BATCH [0-9]+-[0-9]+ last=.+ checked=([0-9]+)/([0-9]+) next=([0-9]+)', row)
            require(m and not end and int(m[1]) == checked and int(m[3]) > 0, 'Wrong replay batch')
            sizes.append(int(m[2]))
            checked += int(m[3])
        if row.startswith('REPLAY_COMPLETE '):
            end.append(row)
        if row.startswith('{'):
            item = json.loads(row)
            if item['phase'] == 'inventory':
                sizes.append(item['constant_count'])
    require(checked > 0 and len(sizes) >= 2 and set(sizes) == {checked}
            and end == [f'REPLAY_COMPLETE {checked}/{checked}'], 'Incomplete replay accounting')
    return checked


def verify():
    """Use all seven upstream stages. Require cached objects and exact official kernel replay."""
    sys.path.insert(0, str(V.resolve()))
    from verify import Pipeline

    class CachedPipeline(Pipeline):

        def inputs(self):
            super().inputs()
            self.driver = replay_driver(V / 'ReplayKernel.lean', TEMP / 'ReplayExact.lean')
            self.sealed[str(self.driver)] = ORDERED_SHA
            self.sealed[__file__] = digest(Path(__file__))

        def check_replay(self):
            detail = super().check_replay()
            detail['replayDriver'] = 'ReplayExact.lean'
            detail['replayDriverSha256'] = ORDERED_SHA
            detail['recoveryScriptSha256'] = self.sealed[__file__]
            detail['submittedConstants'] = audit_batches(self.out / 'replay.log')
            return detail

        def stage(self, name, command=None, **options):
            if name == 'build':
                command = no_build(command)
                print('Read-only Lake check:', command[:6], flush=True)
            if name == 'replay':
                expect = ['lake', 'env', str(self.lean), '-j1', '-s65536', '-DautoImplicit=false',
                          '--run', str((V / 'ReplayKernel.lean').resolve()), *self.manifest['roots']]
                require(command == expect and self.phase == 'full', 'Changed kernel replay or roots')
                command = [*expect[:7], str(self.driver), *expect[8:]]
            result = super().stage(name, command, **options)
            if name == 'coverage':
                import gc
                self.inventory = {}
                self.summary = {}
                gc.collect()
            return result

    tools = TEMP / 'tools'
    args = argparse.Namespace(package_root=Path.cwd(), manifest=Path('tmp/evidence/modules.json'),
                              config=Path('.github/scripts/proof-manifest-config.json'),
                              output=OUTPUT, shard=SHARD, phase='full', nanoda_threads=1,
                              exporter_checkout=tools / 'lean4export',
                              nanoda_checkout=tools / 'nanoda_lib',
                              nanoda_binary=tools / 'nanoda_lib/target/release/nanoda_bin')
    stop = threading.Event()

    def monitor():
        while not stop.wait(30):
            snapshot()

    snapshot()
    watcher = threading.Thread(target=monitor, daemon=True)
    watcher.start()
    try:
        return CachedPipeline(args).execute()
    finally:
        stop.set()
        watcher.join()
        snapshot()


def isolation_available():
    controllers = Path('/sys/fs/cgroup/cgroup.controllers')
    return (Path('/run/systemd/system').is_dir() and controllers.is_file()
            and 'memory' in controllers.read_text().split())


def run_isolated():
    """Reserve memory for the hosted runner and keep diagnostics outside the verifier."""
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and SHARD in SHARDS,
            'Expected a hosted runner and a valid group')
    total = int(Path('/proc/meminfo').read_text().splitlines()[0].split()[1]) * 1024
    cmd = [sys.executable, str(Path(__file__).resolve()), 'verify']
    snapshot()
    # Limit the unprivileged verifier separately so the runner can report failures.
    if isolation_available():
        high = total * 78 // 100
        hard = total - 2 * 1024**3
        require(hard > high, 'Insufficient runner memory')
        unit = 'proof-' + SHARD
        options = ['sudo', 'systemd-run', '--quiet', '--wait', '--pipe', '--collect',
                   '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                   '--working-directory=' + str(Path.cwd()), '-p', 'MemoryAccounting=yes',
                   '-p', 'LimitSTACK=67108864', '-p', 'Nice=5']
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'RUNNER_TEMP', 'GROUP_NAME',
               'LANG', 'ELAN_HOME', 'MATHLIB_CACHE_DIR', 'PYTHONDONTWRITEBYTECODE',
               'RUST_BACKTRACE', 'LEAN_NUM_THREADS', 'GITHUB_WORKSPACE') if k in os.environ}
        options += ['--setenv=' + key + '=' + value for key, value in env.items()]
        probe = ('cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); '
                     'test "$(cat "$cg/memory.high")" = "$1" && test "$(cat "$cg/memory.max")" = "$2"')
        page = os.sysconf('SC_PAGE_SIZE')
        high -= high % page
        hard -= hard % page
        options.extend(['-p', 'MemoryHigh=' + str(high), '-p', 'MemoryMax=' + str(hard)])
        if sp.run([*options, '/bin/sh', '-ec', probe, 'probe', str(high), str(hard)]).returncode == 0:
            print('Isolated verifier; memory.high', high, 'memory.max', hard, flush=True)
            rc = sp.run([*options, '--unit=' + unit, *cmd]).returncode
            sp.run(['sudo', 'journalctl', '--no-pager', '-u', unit + '.service', '-n', '15'])
            return rc
    print('Memory isolation unavailable; using low priority with host telemetry.', flush=True)
    return sp.run(['nice', '-n', '5', *cmd]).returncode


if __name__ == '__main__':
    if sys.argv[1:] == ['select']:
        select()
    elif sys.argv[1:] == ['reserve']:
        extend_swap()
    elif sys.argv[1:] == ['isolate']:
        sys.exit(run_isolated())
    elif sys.argv[1:] == ['verify']:
        sys.exit(verify())
    else:
        raise SystemExit('Expected select, isolate or verify')
