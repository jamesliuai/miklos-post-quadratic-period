#!/usr/bin/env python3
"""Build the complete proof, audit trust dependencies, and check exact cycles.

The final audit type-checks the two named theorems against the unrestricted
Conjecture4 and PublishedConjecture4 propositions. Source scans supplement,
but never replace, Lean's proof checking and final dependency reports.
"""
from datetime import datetime, timezone
import argparse
import time
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from verify import verify

MATHLIB_COMMIT = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0-rc2"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = [
    "QuadraticPeriod", "ExactCover", "SeedBridge",
    "AdditiveLocal", "AdditiveConnected", "AdditiveAlgebra",
    "AdditivePeriod", "AdditiveLift", "AdditiveSeeded",
    "GeneralConnected", "GeneralFinite", "GeneralLocal",
    "GeneralCyclicBridge", "GeneralCommutation", "GeneralSnakeProduct",
    "GeneralBounds", "GeneralStructure", "GeneralSeeded",
    "PaperStatementAudit", "Solution",
]
FINAL_AUDIT = """module
import Solution
example : MiklosPost.Conjecture4 := MiklosPost.conjecture4_proved
example : MiklosPost.PublishedConjecture4 := MiklosPost.published_conjecture4_proved
#print axioms MiklosPost.conjecture4_proved
#print axioms MiklosPost.published_conjecture4_proved
#print axioms MiklosPostOriginal.quadratic_period
#print axioms MiklosPostOriginal.every_seed_realized
"""
FORBIDDEN_SOURCE = re.compile(
    r"\b(?:sorry|admit|axiom|axioms|constant|constants|native_decide)\b"
    r"|\bLean\.ofReduceBool\b"
)


class VerificationFailure(RuntimeError):
    def __init__(self, message, **details):
        super().__init__(message)
        self.details = {"message": message, **details}


def run(args):
    process = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
    if process.returncode:
        raise VerificationFailure("Command failed", command=args,
                                  exit_code=process.returncode,
                                  output=process.stdout)
    return process.stdout


def lean_code_only(source):
    """Remove nested Lean comments and strings while preserving line positions."""
    out = []
    i = 0
    depth = 0
    in_string = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                out.extend("  "); depth += 1; i += 2
            elif source.startswith("-/", i):
                out.extend("  "); depth -= 1; i += 2
            else:
                out.append("\n" if source[i] == "\n" else " "); i += 1
        elif in_string:
            if source[i] == "\\" and i + 1 < len(source):
                out.extend("  "); i += 2
            elif source[i] == '"':
                out.append(" "); in_string = False; i += 1
            else:
                out.append("\n" if source[i] == "\n" else " "); i += 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0:
                end = len(source)
            out.extend(" " * (end - i)); i = end
        elif source.startswith("/-", i):
            out.extend("  "); depth = 1; i += 2
        elif source[i] == '"':
            out.append(" "); in_string = True; i += 1
        else:
            out.append(source[i]); i += 1
    return "".join(out)


def source_scan(name):
    path = ROOT / name
    if not path.is_file():
        raise VerificationFailure("Required proof source is missing", file=name)
    source = path.read_text()
    code = lean_code_only(source)
    # '#print axioms' is an audit command, not a new axiom declaration.
    code = re.sub(r"#print\s+axioms\b", "#print dependencies", code)
    match = FORBIDDEN_SOURCE.search(code)
    if match:
        raise VerificationFailure("Forbidden proof shortcut or axiom declaration",
                                  file=name, token=match.group(),
                                  line=code[:match.start()].count("\n") + 1)
    return {"sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "source_scan": "passed"}


def audit_dependencies(name, output):
    if "sorryAx" in output or "Lean.ofReduceBool" in output:
        raise VerificationFailure("Unexpected trust dependency", file=name,
                                  compiler_output=output)
    reports = []
    for match in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", output, re.S):
        axioms = {x.strip() for x in match.group(1).split(",") if x.strip()}
        unexpected = axioms - ALLOWED_AXIOMS
        if unexpected:
            raise VerificationFailure("Nonstandard theorem dependency", file=name,
                                      axioms=sorted(axioms),
                                      unexpected=sorted(unexpected))
        reports.append(sorted(axioms))
    return reports


def audit_challenge_imports(manifest):
    """Resolve every transitive header with Lean, allowing only the pinned closure."""
    package_roots = {
        (ROOT / manifest["packagesDir"] / p["name"]).resolve(): p["name"]
        for p in manifest["packages"]
    }
    mathlib_root = next(p for p, name in package_roots.items() if name == "mathlib")
    upstream = json.loads((mathlib_root / "lake-manifest.json").read_text())
    actual = {p["name"]: (p["url"].removesuffix(".git"), p["rev"]) for p in manifest["packages"]}
    expected = {p["name"]: (p["url"].removesuffix(".git"), p["rev"]) for p in upstream["packages"]}
    if {k: v for k, v in actual.items() if k != "mathlib"} != expected:
        raise VerificationFailure("Dependencies differ from canonical Mathlib's exact manifest closure")
    if (mathlib_root / "lean-toolchain").read_text().strip() != LEAN_TOOLCHAIN:
        raise VerificationFailure("Mathlib and project toolchains differ")
    lean_root = Path(run(["sh", "scripts/lean.sh", "env", "lean", "--print-prefix"]).strip()).resolve()
    search = [Path(p).resolve() for p in run(["sh", "scripts/lean.sh", "env", "printenv", "LEAN_SRC_PATH"]).strip().split(os.pathsep)]
    search.append(lean_root / "src/lean")
    pending = {ROOT / "Challenge.lean"}
    visited = set()
    provenance = {}
    while pending:
        batch = sorted(pending - visited)[:64]
        if not batch:
            break
        pending.difference_update(batch)
        visited.update(batch)
        entries = json.loads(run(["sh", "scripts/lean.sh", "env", "lean", "--deps-json", *map(str, batch)]))["imports"]
        if len(entries) != len(batch):
            raise VerificationFailure("Lean returned an incomplete header audit")
        for path, entry in zip(batch, entries):
            if entry["errors"]:
                raise VerificationFailure("Lean rejected an import header", file=str(path), errors=entry["errors"])
            if path == ROOT / "Challenge.lean" and not entry["result"]["isModule"]:
                raise VerificationFailure("Challenge is not a Lean module")
            for item in entry["result"]["imports"]:
                suffix = Path(*item["module"].split(".")).with_suffix(".lean")
                resolved = next(((p / suffix).resolve() for p in search if (p / suffix).is_file()), None)
                if resolved is None:
                    raise VerificationFailure("Unresolved Challenge import", module=item["module"])
                if resolved.is_relative_to(lean_root):
                    origin = "Lean core"
                else:
                    origin = next((name for root, name in package_roots.items() if resolved.is_relative_to(root)), None)
                if origin is None:
                    raise VerificationFailure("Challenge imports a project-specific or unapproved source", file=str(resolved))
                provenance[item["module"]] = origin
                if resolved not in visited:
                    pending.add(resolved)
    return {"status": "passed", "source_count": len(visited), "modules": dict(sorted(provenance.items())),
            "mathlib_manifest_closure": "exact match", "toolchain_match": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("results/local-verification.json"))
    args = parser.parse_args()
    report_path = ROOT / args.output
    report_path.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    records = {"verification_status": "running", "started_at_utc": datetime.now(timezone.utc).isoformat(), "module_order": MODULES,
               "final_audit_source": FINAL_AUDIT}
    try:
        toolchain = (ROOT / "lean-toolchain").read_text().strip()
        if toolchain != LEAN_TOOLCHAIN:
            raise VerificationFailure("Unexpected Lean toolchain", actual=toolchain)
        commit = run(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"]).strip()
        if commit != MATHLIB_COMMIT:
            raise VerificationFailure("Unexpected Mathlib commit", actual=commit)
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        records["dependencies"] = {}
        for package in manifest["packages"]:
            if package["type"] != "git" or not re.fullmatch(r"[0-9a-f]{40}", package["rev"]):
                raise VerificationFailure("Dependency is not pinned to a Git commit", package=package["name"])
            directory = str(ROOT / manifest["packagesDir"] / package["name"])
            actual = run(["git", "-C", directory, "rev-parse", "HEAD"]).strip()
            changes = run(["git", "-C", directory, "status", "--porcelain", "--untracked-files=no"])
            if actual != package["rev"] or changes.strip():
                raise VerificationFailure("Dependency differs from pinned source", package=package["name"], actual=actual, changes=changes)
            records["dependencies"][package["name"]] = actual
        records["mathlib_commit"] = commit
        records["challenge_import_closure"] = audit_challenge_imports(manifest)
        records["lean_version"] = run(["sh", "scripts/lean.sh", "env", "lean", "--version"]).strip()
        records["tooling_sha256"] = {
            name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            for name in ["lakefile.lean", "lake-manifest.json", "lean-toolchain",
                         "scripts/verify_all.py", "scripts/lean.sh", "scripts/setup_lean.sh"]
        }
        # Scan every required source before compiling any part of the proof.
        for module in MODULES:
            records[module + ".lean"] = source_scan(module + ".lean")
        build_dir = ROOT / ".lake/build/lib/lean"
        build_dir.mkdir(parents=True, exist_ok=True)
        for module in MODULES:
            name = module + ".lean"
            target = str(build_dir / (module + ".olean"))
            module_started = time.monotonic()
            output = run(["sh", "scripts/lean.sh", "env", "lean", "-o", target, name])
            dependencies = audit_dependencies(name, output)
            records[name].update(compiler_output=output, exit_code=0,
                                 dependency_reports=dependencies, elapsed_seconds=time.monotonic()-module_started,
                                 olean_sha256=hashlib.sha256(Path(target).read_bytes()).hexdigest())
            print(f"Compiled {name}", flush=True)
        # The final audit prevents a theorem with extra hypotheses or a weaker
        # conclusion from being mistaken for the original conjecture.
        with tempfile.TemporaryDirectory(prefix="miklos_post_final_audit_") as temp:
            audit_file = Path(temp) / "FinalConjectureAudit.lean"
            audit_file.write_text(FINAL_AUDIT)
            output = run(["sh", "scripts/lean.sh", "env", "lean", str(audit_file)])
        final_reports = audit_dependencies("FinalConjectureAudit.lean", output)
        if len(final_reports) != 4:
            raise VerificationFailure("Missing final theorem axiom reports", compiler_output=output)
        records["final_theorems"] = {
            "compiler_output": output,
            "dependency_reports": final_reports,
            "exact_statement_typecheck": "passed",
            "exit_code": 0,
        }
        for name in ["results/sat_2_26_28_2862.json",
                     "results/perturb_best_cycle.json",
                     "results/additive_sharpness_t10.json"]:
            records[name] = verify(json.loads((ROOT / name).read_text()))
            print(f"Verified {name}: least period {records[name]['least_period']}; "
                  f"counterexample={records[name]['counterexample']}", flush=True)
        records["verification_status"] = "passed"
        records["conjecture4_exact_statement"] = "proved"
    except (VerificationFailure, OSError, ValueError, KeyError, AssertionError) as exc:
        records["verification_status"] = "failed"
        records["failure"] = exc.details if isinstance(exc, VerificationFailure) else {"message": str(exc), "type": type(exc).__name__}
        records["finished_at_utc"] = datetime.now(timezone.utc).isoformat()
        records["elapsed_seconds"] = time.monotonic()-started
        report_path.write_text(json.dumps(records, indent=2) + "\n")
        print(json.dumps(records["failure"], indent=2), file=sys.stderr)
        raise SystemExit(1)
    records["finished_at_utc"] = datetime.now(timezone.utc).isoformat()
    records["elapsed_seconds"] = time.monotonic()-started
    report_path.write_text(json.dumps(records, indent=2) + "\n")
    print("Verified both unrestricted conjecture statements with standard Lean axioms.", flush=True)


if __name__ == "__main__":
    main()
