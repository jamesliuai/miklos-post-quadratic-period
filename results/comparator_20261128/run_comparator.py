"""Run unchanged official Comparator code with the recorded macOS sandbox adapter."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
PROJECT = OUT / "project"
name = sys.argv[1] if len(sys.argv) > 1 else "config"
if name not in {"config", "mismatch_control", "axiom_control"}:
    raise SystemExit("Unknown configuration")
lean_bin = ROOT / ".tools/elan/toolchains/leanprover--lean4---v4.19.0/bin"
path_parts = [OUT / "bin", lean_bin, ROOT / ".tools/lean4export/.lake/build/bin",
              ROOT / ".tools/nanoda/target/release"]
env = dict(os.environ, PATH=os.pathsep.join(map(str, path_parts)) + os.pathsep + os.environ["PATH"])
tool_libs = [ROOT / ".tools/comparator/.lake/build/lib/lean",
             ROOT / ".tools/lean4export/.lake/build/lib/lean",
             ROOT / ".tools/lean4checker/.lake/build/lib/lean"]
env["LEAN_PATH"] = os.pathsep.join(map(str, tool_libs))
args = [str(lean_bin / "lake"), "env", str(ROOT / ".tools/comparator/.lake/build/bin/comparator"),
        str(OUT / (name + ".json"))]
source_paths = list(PROJECT.glob("*.lean")) + [OUT / (name + ".json"), OUT / "bin/landrun", OUT / "bin/lean4export", OUT / "run_comparator.py"]
def hashes():
    return {str(p.relative_to(OUT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
before = hashes()
started = time.monotonic()
with (OUT / (name + ".log")).open("w") as log:
    process = subprocess.Popen(args, cwd=PROJECT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True, bufsize=1)
    for line in process.stdout:
        log.write(line)
        log.flush()
        if line.startswith(("Building ", "Build completed", "Exporting ", "Running ",
                            "Nanoda ", "Lean default ", "Your solution", "uncaught",
                            "deep recursion", "Success", "error:", "thread ")):
            print(line, end="", flush=True)
    code = process.wait()
report = {"command": args, "cwd": str(PROJECT), "exit_code": code,
          "elapsed_seconds": time.monotonic()-started,
          "source_hashes_before": before, "sources_unchanged": hashes() == before,
          "sandbox": "macOS sandbox-exec adapter; not Linux Landrun",
          "external_kernel": "nanoda", "configuration": name}
(OUT / (name + "_result.json")).write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: report[k] for k in ["configuration", "exit_code", "elapsed_seconds", "sources_unchanged"]}), flush=True)
raise SystemExit(code)
