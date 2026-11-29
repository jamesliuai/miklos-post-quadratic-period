# Reproducing the proof verification

The submission branch uses Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. Every Git dependency is pinned in
`lake-manifest.json`; the eight transitive pins match Mathlib's own manifest.
The original Lean 4.19 release remains at
`6674abe8cbaf5a80036ffbd2b8667e29df43e802` (v1.0.0).

## Proof and axioms

On Linux or macOS, with Git, curl, Python 3.10+, and several gigabytes free:

```sh
sh scripts/setup_lean.sh
python3 scripts/verify_all.py
sh scripts/lean.sh build
```

The setup uses the committed manifest without `lake update`. It installs a
workspace-local Elan toolchain and downloads the canonical Mathlib cache.
The runner checks all nine dependency revisions and tracked-source cleanliness,
checks that Mathlib uses the same Lean toolchain, compares Mathlib's transitive
pins, and recursively parses the Challenge import closure with Lean. Every
resolved import must belong to Lean core or the pinned Mathlib closure; a
project-specific Challenge import fails the check.

It then freshly compiles all 18 research modules plus `PaperStatementAudit`
and `Solution`, and checks the final declarations against the unrestricted
`Conjecture4` and `PublishedConjecture4` propositions. All four endpoint axiom
reports must be present and may contain only `propext`, `Classical.choice`,
and `Quot.sound`. `sorryAx`, `Lean.ofReduceBool`, custom axioms, and proof
shortcuts fail verification. Three historical finite-cycle certificates are
also rechecked; those computations are not premises of the proof.

The default report is `results/local-verification.json`. This verification
uses the distributed Lean compiler and Mathlib caches; it is not a bootstrap
rebuild of the compiler or all Mathlib from source.

## Official Comparator and independent kernels

Run the same script used by the official starter, on Linux with `bubblewrap`:

```sh
export ELAN_HOME="$PWD/.tools/elan"
export PATH="$ELAN_HOME/bin:$PATH"
bash scripts/verify-comparator.sh
```

The script is an unchanged copy from PalomarTemplate commit
`2891de4c48955af824969a263d31b25e7a9a1406`. It invokes the toolchain's
`lake comparator` and supplies a generated configuration registering the
bundled NanoDa and con-ron executables. The submitted `comparator.json` does
not supply external kernels or a sandbox replacement. Comparator compares the
Challenge and Solution declarations, checks their axiom dependencies, and
replays the proof using Lean and the independent kernels. CI uses the stock
Linux bubblewrap sandbox; no historical macOS adapter is used.

The two compared declarations are:

- `MiklosPostOriginal.quadratic_period`: the strict least-positive-eventual-period
  bound for every sequence satisfying the integer-heap recurrence, with joint
  gcd one and unrestricted negative values.
- `MiklosPostOriginal.every_seed_realized`: every length-c binary seed has a
  recurrence sequence. It requires no gcd premise.

Challenge contains two deliberate specification holes. Solution imports the
proved bridge, never Challenge. Both theorem signatures are checked against
whitespace-normalized SHA-256 digests of the v1.0.0 Challenge signatures.
This guards the original statement independently of comparisons between two
newly edited files. Comparator supplies the stronger elaborated comparison.

## Metadata, source, license, and CI

CI's metadata job checks the upstream v0.4 schema at commit
`99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, and calls PalomarSubmission's
actual metadata, configuration, source, manifest, and toolchain validators at
`351a8fde2398f75215fc3e4ada37061d0ef4f151`. It also checks the MIT license
using Palomar's pinned `licensee` dependency. Source checks include every
submitted Lean file, not just build targets; the Lakefile alone is exempt
from the module header. The original project's MIT license is unchanged.
Two copied official scripts retain their Apache-2.0 license, documented in
`THIRD_PARTY_NOTICES.md`.

The proof CI job freshly checks the sources, builds the proof, audits its
axioms/imports, and runs the official Comparator script. Inspect the run for
the exact submitted SHA at:
https://github.com/jamesliuai/miklos-post-quadratic-period/actions/workflows/verify.yml

Artifacts named `lean-verification-<SHA>` and `palomar-metadata-<SHA>` contain
the verification JSON, Comparator log, source/metadata report, and license
report. GitHub retains those artifacts for 90 days; public run logs and the
pinned source remain available. Local generated outputs are ignored.
These checks are technical preparation, not Palomar's own admission run,
editorial review, or registration. Palomar will recheck the exact submitted
commit using its then-current policy.

## Statement fidelity and historical evidence

The source is Miklós and Post, *Superpolynomial period lengths of the winning
positions in the subtraction game*, arXiv:2312.02426v1, recurrence (1),
Definitions 2–3, and Conjecture 4. The original paper's displayed state map
(3) has an indexing typo; this development follows recurrence (1), seeds at
`-c, ..., -1`, and positive eventual periods. The mathematical statement keeps
all seeds, ordered positive moves, joint gcd one, and the strict bound. No
pairwise-coprimality or additive-move restriction has been added.

The historical AI statement audit explains the correspondence in
`results/second_agent_20261128/audit_report.txt`. Historical Comparator logs
record a compatible Lean 4.19 algorithm, NanoDa/Lean replay, and rejection
controls with a custom macOS adapter. Those records do not verify the new
sources. Original fixture files and their old environment remain together at:
https://github.com/jamesliuai/miklos-post-quadratic-period/tree/6674abe8cbaf5a80036ffbd2b8667e29df43e802/results

The current snapshot removes those redundant historical Lean projects and
audit-source copies, while retaining their logs and source hashes. Reproduce
historical scripts at the historical commit. No old report has been changed
to imply that it checked the new source. Review by separate AI agents is
explicitly distinguished from external human peer review in `AUTHORSHIP.md`.
