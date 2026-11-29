#!/usr/bin/env python3
"""Run pinned Palomar validators and guard the published theorem signatures.

This is preparation, not a Palomar submission or editorial decision.
The official pipeline and upstream schema paths are supplied explicitly.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parent.parent
PIPELINE_COMMIT = "351a8fde2398f75215fc3e4ada37061d0ef4f151"
BASELINE_COMMIT = "6674abe8cbaf5a80036ffbd2b8667e29df43e802"
# SHA-256 of whitespace-normalized declaration signatures in v1.0.0 Challenge.
SIGNATURES = {
    "quadratic_period": "5b8082a395f721b58d1b0b32db7225b5790a0753684e3299dd18959803853a92",
    "every_seed_realized": "d345a648087b8d4f24a67dcc38cd85a0cdce73718fa471a479b4288496b55399",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pipeline", type=Path, required=True)
    parser.add_argument("--schema", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=ROOT / "results/local-submission-check.json")
    args = parser.parse_args()
    pipeline = args.pipeline.resolve()
    actual = subprocess.check_output(["git", "-C", str(pipeline), "rev-parse", "HEAD"], text=True).strip()
    assert actual == PIPELINE_COMMIT, f"Unexpected Palomar verifier revision: {actual}"
    sys.path.insert(0, str(pipeline))
    from scripts.source_requirements import inspect_lean_sources
    from scripts.submission_contract import load_formalization_metadata, normalized_provenance
    from scripts.verify_submission import load_comparator_config, manifest_packages, supported_toolchain

    metadata = load_formalization_metadata(ROOT / "formalization.yaml")
    jsonschema.validate(yaml.safe_load((ROOT / "formalization.yaml").read_text()),
                        json.loads(args.schema.read_text()))
    config = load_comparator_config(ROOT / "comparator.json")
    assert config["theorem_names"] == [f"MiklosPostOriginal.{name}" for name in SIGNATURES]
    assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    supported_toolchain((ROOT / "lean-toolchain").read_text().strip())
    dependencies = manifest_packages(ROOT)
    assert len(dependencies) == 9 and all(p["repository"].count("/") == 1 for p in dependencies)

    for filename in ("Challenge.lean", "Solution.lean"):
        declarations = {}
        for match in re.finditer(r"(?ms)^theorem (quadratic_period|every_seed_realized)\b.*? := by",
                                 (ROOT / filename).read_text()):
            declarations[match[1]] = hashlib.sha256(" ".join(match[0].split()).encode()).hexdigest()
        assert declarations == SIGNATURES, f"Published theorem signatures changed in {filename}"
    challenge = (ROOT / "Challenge.lean").read_text()
    assert len(challenge.encode()) <= 100 * 1024 and len(challenge.splitlines()) <= 1000
    assert re.findall(r"^public import (.+)$", challenge, re.M) == ["Mathlib.Data.Nat.GCD.Basic"]

    # Inspect the submitted source set, not ignored local compilers/caches.
    tracked = subprocess.check_output(["git", "ls-files", "--stage", "-z"], cwd=ROOT).split(b"\0")
    total_bytes = 0
    suffixes = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
    with tempfile.TemporaryDirectory(prefix="palomar-source-check-") as directory:
        snapshot = Path(directory)
        for entry in filter(None, tracked):
            info, filename = entry.decode().split("\t", 1)
            mode = info.split()[0]
            assert mode != "160000", f"Submodule: {filename}"
            path = ROOT / filename
            if not path.exists():  # Pending removals are absent from the next snapshot.
                continue
            assert not (path.suffix == ".lean" and path.is_symlink()), filename
            assert path.suffix not in suffixes, f"Compiled artifact: {filename}"
            content = path.read_bytes()
            assert not content.startswith(b"version https://git-lfs.github.com/spec/v1"), filename
            total_bytes += len(content)
            if path.suffix == ".lean":
                target = snapshot / filename
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)
        source_report, issues = inspect_lean_sources(snapshot)
        assert not issues, "\n".join(map(str, issues))
    assert total_bytes <= 500 * 1024 * 1024
    report = {
        "status": "passed", "palomar_verifier_commit": PIPELINE_COMMIT,
        "baseline_release_commit": BASELINE_COMMIT, "signature_sha256": SIGNATURES,
        "source_requirements": source_report, "tracked_bytes": total_bytes,
        "metadata_contract": "passed", "upstream_schema": "v0.4",
        "schema_sha256": hashlib.sha256(args.schema.read_bytes()).hexdigest(),
        "result_origin": normalized_provenance(metadata)["result_origin"],
        "dependencies": dependencies,
        "limitations": "Preparatory checks; not Palomar admission, editorial review, or registration.",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Palomar metadata, source, dependency pins, and original signatures passed ({source_report['files_checked']} Lean files).")


if __name__ == "__main__":
    main()
