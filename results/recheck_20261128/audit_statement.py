"""Check the independent statement against the fresh build and audit dependencies."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
e = json.loads((OUT / "environment.json").read_text())
env = dict(os.environ, LEAN_PATH=e["LEAN_PATH"])
build = json.loads((OUT / "build.json").read_text())
assert build["status"] == "passed"
allowed = {"propext", "Classical.choice", "Quot.sound"}

def run(args):
    return subprocess.run(args, cwd=ROOT, env=env, text=True, capture_output=True)

def get(args):
    r = run(args)
    r.check_returncode()
    return r.stdout.strip()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

spec = importlib.util.spec_from_file_location("source_scanner", ROOT / "scripts/verify_all.py")
scanner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scanner)
scan, axioms, imports = {}, {}, {}

def check_axioms(log):
    assert "sorryAx" not in log and "Lean.ofReduceBool" not in log
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        found = {x.strip() for x in match[2].split(",") if x.strip()}
        assert found <= allowed, (match[1], found)
        axioms[match[1]] = sorted(found)

for module, record in build["modules"].items():
    path = ROOT / (module + ".lean")
    assert sha(path) == record["source_sha256"]
    assert sha(OUT / "olean" / (module + ".olean")) == record["olean_sha256"]
    scan[module] = scanner.source_scan(path.name)
    code = scanner.lean_code_only(path.read_text())
    assert not re.search(r"\b(unsafe|opaque|elab|macro|initialize|implemented_by|extern|run_tac|run_elab)\b", code)
    check_axioms(record["output"])
    deps = get([e["lean"], "--deps", str(path)])
    imports[module] = deps.splitlines()
    for imported in re.findall(r"^import (\w+)$", code, re.M):
        if imported in build["modules"]:
            assert str(OUT / "olean" / (imported + ".olean")) in deps

source = OUT / "PaperStatementAudit.lean"
args = [e["lean"], "--trust=0", "-o", str(OUT / "olean/PaperStatementAudit.olean"), str(source)]
started = time.monotonic()
p = run(args)
log = p.stdout + p.stderr
(OUT / "PaperStatementAudit.log").write_text(log)
p.check_returncode()
check_axioms(log)
assert "PaperStatementAudit.original_integer_recurrence" in axioms
assert "PaperStatementAudit.every_seed_has_original_recurrence" in axioms
imports["PaperStatementAudit"] = get([e["lean"], "--deps", str(source)]).splitlines()
assert str(OUT / "olean/GeneralSeeded.olean") in imports["PaperStatementAudit"]

packages = {}
for pkg in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
    path = ROOT / pkg.get("dir", ".lake/packages/" + pkg["name"])
    revision = get(["git", "-C", str(path), "rev-parse", "HEAD"])
    assert not get(["git", "-C", str(path), "status", "--porcelain", "--untracked-files=no"])
    if pkg["type"] == "git":
        assert revision == pkg["rev"]
    else:
        assert revision == "c44e0c8ee63ca166450922a373c7409c5d26b00b"
    packages[pkg["name"]] = {"revision": revision, "tracked_tree_clean": True}

report = {
    "status": "passed", "fresh_modules": len(scan), "source_scan": scan,
    "axioms": axioms, "packages": packages, "resolved_imports": imports,
    "independent_statement": {"source_sha256": sha(source), "command": args,
                              "exit_code": p.returncode, "output": log,
                              "elapsed_seconds": time.monotonic() - started},
    "fresh_project_imports_confirmed": True,
}
if (OUT / "paper.pdf").exists():
    report["paper_pdf_sha256"] = sha(OUT / "paper.pdf")
(OUT / "checks.json").write_text(json.dumps(report, indent=2) + "\n")
print(f"Passed: {len(scan)} rebuilt modules, {len(axioms)} axiom reports, {len(packages)} clean pinned dependencies.")
print("Independent integer recurrence and arbitrary-seed existence: passed.")
