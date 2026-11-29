"""Produce the final audit receipt only when all required evidence passes."""
from pathlib import Path
import hashlib
import json

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]

def read(name):
    return json.loads((OUT / name).read_text())

positive = read("config_result.json")
log = (OUT / "config.log").read_text()
assert positive["exit_code"] == 0 and positive["sources_unchanged"]
for message in ["Nanoda kernel accepts the solution", "Lean default kernel accepts the solution",
                "Your solution is okay!"]:
    assert message in log

controls = {}
expected = {
    "mismatch_control": "Challenge and solution theorem statement do not match: 'MiklosPostOriginal.quadratic_period'",
    "axiom_control": "Illegal axiom detected: 'MiklosPostOriginal.forbidden_assumption'",
}
for name, message in expected.items():
    result = read(name + "_result.json")
    output = (OUT / (name + ".log")).read_text()
    assert result["exit_code"] != 0 and result["sources_unchanged"]
    assert message in output and "Build completed successfully." in output
    controls[name] = {"passed": True, "rejection": message,
                      "exit_code": result["exit_code"]}

integrity = read("source_integrity.json")
assert integrity["passed"]
for name, expected_hash in read("source_hashes.json").items():
    original = ROOT / name if name != "PaperStatementAudit.lean" else ROOT / "results/recheck_20261128" / name
    assert hashlib.sha256(original.read_bytes()).hexdigest() == expected_hash
    assert hashlib.sha256((OUT / "project" / name).read_bytes()).hexdigest() == expected_hash

sandbox = read("sandbox_controls.json")
assert sandbox["exit_code"] == 0 and sandbox["protected_content_unchanged"]
assert all(json.loads(sandbox["stdout"]).values())
agent = json.loads((ROOT / "results/second_agent_20261128/audit.json").read_text())
assert agent["verdict"] == "PASS" and agent["sources_unchanged"]
addendum = json.loads((ROOT / "results/second_agent_20261128/execution_addendum.json").read_text())
assert addendum["verdict"] == "PASS" and not addendum["material_proof_checking_bypass_found"]
for name, expected_hash in addendum["evidence_sha256"].items():
    assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected_hash

verdict = {
    "date": "2026-11-28", "timezone": "America/Los_Angeles",
    "verdict": "PASS for intended Conjecture 4, subject to documented interpretation and trust assumptions",
    "comparator_pass": True, "nanoda_replay_pass": True, "lean_kernel_replay_pass": True,
    "independent_second_agent_pass": True, "negative_controls": controls,
    "independent_agent_review_of_comparator_execution_pass": True,
    "sandbox_controls_pass": True, "proof_sources_unchanged": True,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "platform": "Official pre-v25 Comparator algorithm compiled with Lean 4.19.0; custom macOS sandbox-exec adapter",
    "stock_linux_sandbox_workflow": False,
    "paper_interpretation": "Recurrence (1), negative-index seeds, and positive least eventual periods; equation (3) contains an indexing typo",
    "unconditional_100_percent_certification": False,
}
(OUT / "verdict.json").write_text(json.dumps(verdict, indent=2) + "\n")

report = f"""FINAL VERIFICATION AUDIT — 2026-11-28 (America/Los_Angeles)

VERDICT
PASS for the intended Miklós–Post Conjecture 4 (arXiv:2312.02426v1).
Both specifically requested checks are complete: Comparator and a fresh,
separate AI-agent audit. No missing case, strengthened hypothesis, weakened
conclusion, sorryAx dependency, or unauthorized axiom was found in the proof.
This is a formal-verification verdict under the documented trust assumptions,
not an unconditional assertion of 100% certainty.

COMPARATOR CHECK — PASS
Official Comparator algorithm sources are unchanged at commit
97ef939c9fe3f8abf93e4adb654517476da7a66f (pre-v25 branch).
The trusted challenge imports only Mathlib.Data.Nat.GCD.Basic. It states:
  * all natural triples 0<a<b<c with gcd(gcd(a,b),c)=1;
  * every integer-index Boolean word satisfying the losing-position iff
    in paper recurrence (1) at every n>=0;
  * a positive least eventual period p strictly below c^2;
  * separately, existence of such a word for every seed on -c,...,-1.
The second declaration prevents vacuous coverage of arbitrary seeds.
The solution has exactly these statements and proves them from the project.
The independently reviewed challenge and solution hashes match the run.

Comparator compared theorem statements and their mathematical dependencies,
checked the axiom closure against only propext, Classical.choice, Quot.sound,
and sent the exported solution to both Nanoda and Lean's default kernel.
The official replay implementation uses a fresh Lean environment and
addDeclCore with trust level zero. The recorded successful output is:
  Nanoda kernel accepts the solution
  Lean default kernel accepts the solution
  Your solution is okay!
Process exit code: 0. Elapsed time: {positive['elapsed_seconds']:.3f} seconds.
All recorded source hashes were unchanged during the run.

The two sorry terms in Challenge.lean are designated challenge holes only.
They are absent from accepted solution dependencies. The deliberately invalid
control files are audit fixtures, not part of the original proof.

NEGATIVE CONTROLS — PASS
Both controls compiled successfully before Comparator rejected them:
  * MismatchSolution changed p<c^2 to p<c^2+1. Rejected for theorem mismatch.
  * AxiomSolution used forbidden_assumption : False with the exact original
    statement. Rejected for the unauthorized axiom.
Exact error messages and process results are in the control logs and JSON.

INDEPENDENT SECOND-AGENT CHECK — PASS
The separate agent read the original paper and all 17 local proof dependency
modules (3,603 source lines), freshly rebuilt them in an isolated output
directory, authored and checked its own integer-index statement bridge, and
reviewed the Comparator challenge. It reported no mathematical gap or extra
hypothesis. Its independently checked statement uses only the three permitted
standard axioms. See ../second_agent_20261128/audit_report.txt and audit.json.
The same agent separately reviewed the completed Comparator run, both negative
controls, official checking code, source/binary hashes, and the adapter. It
confirmed mathematical checking PASS with no material proof-checking bypass,
while explicitly declining to certify Linux-equivalent sandbox isolation.
See ../second_agent_20261128/execution_addendum.txt and execution_addendum.json.

PAPER INTERPRETATION
Equation (3) in the paper has an indexing typo: with coordinates v_1,...,v_c,
the recurrence-consistent update retains v_2,...,v_c and reads v_(c+1-x).
The printed expression omits a retained coordinate and can refer to v_0.
The proof matches recurrence (1), the stated seed convention, and intended
Conjecture 4. It is not a literal formalization of that malformed display.
Positive period length is explicit, as required by the paper's intended use.
Primary source: https://arxiv.org/html/2312.02426v1

PLATFORM AND TRUST LIMITATIONS
This was a compatible official Comparator branch, not the current stock
Linux sandbox workflow. The build configuration was adapted to Lean 4.19.0
and matching official exporter/checker versions. A macOS linker compatibility
flag, -Wl,-no_data_const, fixed executable loading. No comparison or proof
checking algorithm was changed. Exact versions, diffs, executable hashes,
and native link arguments are in tooling.json and native_link.json.

The macOS sandbox-exec adapter restricts direct source writes, network access,
and direct writes outside designated build paths. Its controls
confirmed protected writes and network access were denied, while build writes
were allowed. It is a custom adapter, not Linux Landrun or a claim of identical
security hardening. In particular, it broadly permits process operations and
Mach service lookups instead of implementing Linux executable-path restrictions;
the direct denial controls do not certify an adversarial isolation boundary.
No fake-landrun or unsandboxed child fallback was used.
The parent had to run outside Codex's sandbox to launch the explicit child
sandbox. This platform substitution is disclosed rather than hidden.

Standard axioms, trusted challenge interpretation, tool/compiler correctness,
the operating system, and hardware remain part of the assurance boundary.
An independent external kernel reduces reliance on a single implementation;
it does not logically eliminate every possible implementation failure.

REPRODUCTION AND EVIDENCE
Run from the workspace root in an environment allowed to launch sandbox-exec:
  python3 results/comparator_20261128/run_comparator.py
  python3 results/comparator_20261128/run_comparator.py mismatch_control
  python3 results/comparator_20261128/run_comparator.py axiom_control
  python3 results/comparator_20261128/finalize_report.py
Expected process exits are 0, 1, 1, 0 respectively.
config.log / config_result.json: positive comparison and dual-kernel replay.
mismatch_control.log / axiom_control.log: rejection controls.
sandbox_controls.json: operating-system sandbox checks.
source_hashes.json / source_integrity.json: original and copied proof identity.
tooling.json / native_link.json: official source provenance and platform changes.
project/Challenge.lean / project/Solution.lean: compared theorem statements.
../second_agent_20261128/: independent mathematical and formal audit.
Earlier interpreter runs stopped at a resource limit; they are retained as
attempt_interpreter*.log and are superseded by the native successful run.
"""
(OUT / "audit_report.txt").write_text(report)
print(json.dumps(verdict, indent=2))
