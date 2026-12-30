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
    url = 'https://api.github.com/repos/' + REPO + '/actions/' + path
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


def select():
    require(os.environ['GITHUB_REPOSITORY'] == REPO and os.environ['GITHUB_REF'] == 'refs/heads/main'
            and SHARD in SHARDS, 'Invalid recovery target')
    require(sp.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip() == BUILD,
            'Wrong checkout for the saved build')
    for _ in range(350):
        job = original_jobs()[SHARD]
        if job['status'] == 'completed':
            break
        print('Original verification still running:', job['id'], flush=True)
        time.sleep(45)
    require(job['status'] == 'completed' and job['conclusion'] in ('success', 'failure'),
            'Do not duplicate an active or unknown job')
    reuse = job['conclusion'] == 'success'
    label = SHARD if reuse else 'lean-objects'
    rows = get(f'runs/{RUN}/artifacts?name={label}&per_page=100')
    matches = [a for a in rows['artifacts'] if a['name'] == label and not a['expired']]
    require(len(matches) == 1, 'Missing or ambiguous evidence')
    item = matches[0]
    require(item['workflow_run']['head_sha'] == BUILD and item['workflow_run']['id'] == RUN,
            'Artifact not from the pinned build')
    if not reuse:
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
                'memory.swap.current', 'memory.events', 'memory.pressure']:
        path = directory / key
        if path.is_file():
            values[key] = path.read_text().strip().replace('\n', ' ')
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


def verify():
    """Use all seven upstream stages. The only command change forbids compilation."""
    sys.path.insert(0, str(V.resolve()))
    from verify import Pipeline

    class CachedPipeline(Pipeline):
        def stage(self, name, command=None, **options):
            if name == 'build':
                command = no_build(command)
                print('Read-only Lake check:', command[:6], flush=True)
            return super().stage(name, command, **options)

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


def run_isolated():
    """Reserve memory for the hosted runner and keep diagnostics outside the verifier."""
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and SHARD in SHARDS,
            'Expected a hosted runner and a valid group')
    total = int(Path('/proc/meminfo').read_text().splitlines()[0].split()[1]) * 1024
    cmd = [sys.executable, str(Path(__file__).resolve()), 'verify']
    snapshot()
    # Limit the unprivileged verifier separately so the runner can report failures.
    if Path('/run/systemd/system').exists() and Path('/sys/fs/cgroup/memory.current').exists():
        high = total * 78 // 100
        hard = total - 2 * 1024**3
        require(hard > high, 'Insufficient runner memory')
        unit = 'proof-' + SHARD
        options = ['sudo', 'systemd-run', '--quiet', '--wait', '--pipe', '--collect',
                   '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                   '--working-directory=' + str(Path.cwd()), '-p', 'MemoryAccounting=yes',
                   '-p', 'MemoryHigh=' + str(high), '-p', 'MemoryMax=' + str(hard),
                   '-p', 'LimitSTACK=67108864', '-p', 'Nice=5']
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'RUNNER_TEMP', 'GROUP_NAME',
               'LANG', 'ELAN_HOME', 'MATHLIB_CACHE_DIR', 'PYTHONDONTWRITEBYTECODE',
               'RUST_BACKTRACE', 'LEAN_NUM_THREADS', 'GITHUB_WORKSPACE') if k in os.environ}
        options += ['--setenv=' + key + '=' + value for key, value in env.items()]
        if sp.run([*options, '/usr/bin/true']).returncode == 0:
            print('Isolated verifier; memory.high', high, 'memory.max', hard, flush=True)
            rc = sp.run([*options, '--unit=' + unit, *cmd]).returncode
            sp.run(['sudo', 'journalctl', '--no-pager', '-u', unit + '.service', '-n', '15'])
            return rc
    print('No service manager available; using low priority with host telemetry.', flush=True)
    return sp.run(['nice', '-n', '5', *cmd]).returncode


if __name__ == '__main__':
    if sys.argv[1:] == ['select']:
        select()
    elif sys.argv[1:] == ['isolate']:
        sys.exit(run_isolated())
    elif sys.argv[1:] == ['verify']:
        sys.exit(verify())
    else:
        raise SystemExit('Expected select, isolate or verify')
