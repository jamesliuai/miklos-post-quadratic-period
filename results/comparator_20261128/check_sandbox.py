"""Positive and negative controls for the explicit macOS sandbox transport."""
from pathlib import Path
import json
import subprocess
import sys

out = Path(__file__).resolve().parent
protected = out / "protected_control.txt"
allowed = out / "project/.lake/allowed_control.txt"
protected.write_text("unchanged\n")
child = r'''
import errno,json,socket,sys
protected,allowed=sys.argv[1:]
result={}
try:
 with open(protected,"a") as f: f.write("sandbox failed\n")
 result["protected_write_denied"]=False
except OSError as e:
 result["protected_write_denied"]=e.errno in (errno.EPERM,errno.EACCES)
with open(allowed,"w") as f: f.write("allowed\n")
result["build_write_allowed"]=True
try:
 with socket.socket() as s: s.bind(("127.0.0.1",0))
 result["network_denied"]=False
except OSError as e:
 result["network_denied"]=e.errno in (errno.EPERM,errno.EACCES)
print(json.dumps(result))
assert all(result.values())
'''
cmd = [str(out / "bin/landrun"), "--rwx", str(allowed.parent),
       sys.executable, "-c", child, str(protected), str(allowed)]
p = subprocess.run(cmd, text=True, capture_output=True)
result = {"command": cmd, "exit_code": p.returncode,
          "stdout": p.stdout, "stderr": p.stderr,
          "protected_content_unchanged": protected.read_text() == "unchanged\n"}
(out / "sandbox_controls.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
assert p.returncode == 0 and result["protected_content_unchanged"]
