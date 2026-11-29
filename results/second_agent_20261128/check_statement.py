#!/usr/bin/env python3
"""Check the independently authored statement against the isolated rebuild."""
import hashlib, json, os, pathlib, subprocess, sys, time
out = pathlib.Path(__file__).resolve().parent
manifest = json.loads((out / 'fresh_check.json').read_text())
env = os.environ.copy()
env['LEAN_PATH'] = manifest['LEAN_PATH']
source = out / 'IndependentStatement.lean'
cmd = [manifest['lean'], '-o', str(out / 'build/IndependentStatement.olean'), str(source)]
start = time.monotonic()
result = subprocess.run(cmd, cwd=manifest['root'], env=env, text=True,
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(out / 'IndependentStatement.log').write_text(result.stdout)
record = {'command': cmd, 'exit_code': result.returncode,
          'seconds': round(time.monotonic() - start, 3), 'LEAN_PATH': env['LEAN_PATH'],
          'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest()}
(out / 'statement_check.json').write_text(json.dumps(record, indent=2) + '\n')
print(result.stdout)
print(json.dumps(record, indent=2))
sys.exit(result.returncode)
