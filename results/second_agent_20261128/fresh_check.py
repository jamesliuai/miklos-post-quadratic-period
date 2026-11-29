#!/usr/bin/env python3
"""Rebuild this proof from source into isolated output; never use project oleans."""
import datetime, hashlib, json, os, pathlib, re, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT = pathlib.Path(__file__).resolve().parent
BUILD = OUT / 'build'
BUILD.mkdir(exist_ok=True)
LEAN = ROOT / '.tools/elan/toolchains/leanprover--lean4---v4.19.0/bin/lean'
LAKE = LEAN.with_name('lake')

def run(cmd, **kw):
    return subprocess.run([str(x) for x in cmd], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kw)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

sources = {p.stem: p for p in ROOT.glob('*.lean') if p.name != 'lakefile.lean'}
imports = {m: [s for s in re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
               if s in sources] for m, p in sources.items()}
order, visited = [], set()
def visit(m):
    if m in visited: return
    visited.add(m)
    for n in imports[m]: visit(n)
    order.append(m)
visit('GeneralSeeded')

original_path = run([LAKE, 'env', 'printenv', 'LEAN_PATH'])
assert original_path.returncode == 0, original_path.stdout
paths = [pathlib.Path(p).resolve() for p in original_path.stdout.strip().split(':')]
project_cache = (ROOT / '.lake/build/lib/lean').resolve()
paths = [p for p in paths if p != project_cache]
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(str(p) for p in [BUILD, *paths])
manifest = {
    'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'root': str(ROOT),
    'lean': str(LEAN), 'lean_sha256': digest(LEAN),
    'lean_version': run([LEAN, '--version']).stdout.strip(),
    'mathlib_commit': run(['git', '-C', ROOT / '.tools/mathlib4', 'rev-parse', 'HEAD']).stdout.strip(),
    'mathlib_status': run(['git', '-C', ROOT / '.tools/mathlib4', 'status', '--short']).stdout,
    'LEAN_PATH': env['LEAN_PATH'],
    'excluded_project_cache': str(project_cache),
    'module_order': order,
    'sources_before': {str(p.relative_to(ROOT)): digest(p) for p in sources.values()},
    'config_hashes': {n: digest(ROOT / n) for n in ['lean-toolchain', 'lakefile.lean', 'lake-manifest.json']},
    'checks': []
}
for m in order:
    cmd = [LEAN, '-o', BUILD / (m + '.olean'), sources[m]]
    start = time.monotonic()
    result = run(cmd, env=env)
    log = OUT / (m + '.log')
    log.write_text(result.stdout)
    record = {'module': m, 'command': [str(x) for x in cmd], 'exit_code': result.returncode,
              'seconds': round(time.monotonic() - start, 3), 'log': log.name}
    manifest['checks'].append(record)
    print(json.dumps(record), flush=True)
    (OUT / 'fresh_check.json').write_text(json.dumps(manifest, indent=2) + '\n')
    if result.returncode != 0: break
manifest['sources_after'] = {str(p.relative_to(ROOT)): digest(p) for p in sources.values()}
manifest['sources_unchanged'] = manifest['sources_before'] == manifest['sources_after']
manifest['completed_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest['all_proof_modules_passed'] = len(manifest['checks']) == len(order) and all(c['exit_code'] == 0 for c in manifest['checks'])
(OUT / 'fresh_check.json').write_text(json.dumps(manifest, indent=2) + '\n')
sys.exit(0 if manifest['all_proof_modules_passed'] and manifest['sources_unchanged'] else 1)
