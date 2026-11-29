"""Independent clean-output rebuild; does not reuse project .olean files."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
BUILD = OUT / "olean"
BUILD.mkdir(exist_ok=True)
MODULES = [
    "QuadraticPeriod", "ExactCover", "SeedBridge", "AdditiveLocal",
    "AdditiveConnected", "AdditiveAlgebra", "AdditivePeriod", "AdditiveLift",
    "AdditiveSeeded", "GeneralConnected", "GeneralFinite", "GeneralLocal",
    "GeneralCyclicBridge", "GeneralCommutation", "GeneralSnakeProduct",
    "GeneralBounds", "GeneralStructure", "GeneralSeeded",
]

def command(args, **kwargs):
    return subprocess.run(args, cwd=ROOT, text=True, capture_output=True, **kwargs)

def get(args):
    p = command(args)
    p.check_returncode()
    return p.stdout.strip()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

lean = get(["sh", "scripts/lean.sh", "env", "which", "lean"])
old_path = get(["sh", "scripts/lean.sh", "env", "printenv", "LEAN_PATH"])
paths = [str(Path(lean).parent.parent / "lib/lean")]
paths += [str((ROOT / p).resolve()) for p in old_path.split(":")
          if (ROOT / p).resolve() != (ROOT / ".lake/build/lib/lean").resolve()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(BUILD)] + paths))
report = {"status": "running", "lean": lean,
          "lean_version": get([lean, "--version"]), "lean_sha256": sha(Path(lean)),
          "mathlib_commit": get(["git", "-C", ".tools/mathlib4", "rev-parse", "HEAD"]),
          "lean_path": env["LEAN_PATH"], "modules": {}}
started = time.monotonic()
try:
    for module in MODULES:
        source = ROOT / (module + ".lean")
        target = BUILD / (module + ".olean")
        before = sha(source)
        args = [lean, "--trust=0", "-o", str(target), str(source)]
        t = time.monotonic()
        p = command(args, env=env)
        log = p.stdout + p.stderr
        (OUT / (module + ".log")).write_text(log)
        report["modules"][module] = {
            "command": args, "exit_code": p.returncode,
            "elapsed_seconds": time.monotonic() - t,
            "source_sha256": before, "source_unchanged": sha(source) == before,
            "output": log,
        }
        if target.exists():
            report["modules"][module]["olean_sha256"] = sha(target)
        print(f"{module}: exit {p.returncode}", flush=True)
        p.check_returncode()
        assert sha(source) == before
        assert "sorryAx" not in log and "Lean.ofReduceBool" not in log
        (OUT / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    report["status"] = "passed"
finally:
    report["elapsed_seconds"] = time.monotonic() - started
    (OUT / "build.json").write_text(json.dumps(report, indent=2) + "\n")
    (OUT / "environment.json").write_text(json.dumps({"lean": lean, "LEAN_PATH": env["LEAN_PATH"]}, indent=2) + "\n")
