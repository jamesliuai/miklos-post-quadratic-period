# Reproducing the proof verification

The original 18 research modules are unchanged from the archived audits.
The publication package also builds `PaperStatementAudit.lean` and
`Solution.lean`, copied without changes from the successful Comparator project.

## Requirements and pinned environment

Use a Linux or macOS machine with Git, curl, a POSIX shell, and Python 3.10 or
newer. Initial setup needs internet access and several gigabytes of disk
space. The core proof verification has no Python package dependencies.

- Lean: `leanprover/lean4:v4.19.0`, fixed by `lean-toolchain`.
- Mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- Transitive dependencies: exact Git revisions in `lake-manifest.json`.
- Elan bootstrap script: commit
  `3cc76985a1becb3c03cd65c1c5007e6f186ae474`; the installed Lean release is
  selected by the toolchain file.

## Fresh checkout

```sh
git clone https://github.com/jamesliuai/miklos-post-quadratic-period.git
cd miklos-post-quadratic-period
git checkout v1.0.0
sh scripts/setup_lean.sh
python3 scripts/verify_all.py
sh scripts/lean.sh build
```

For a review, record `git rev-parse HEAD` and use that full commit SHA in
citations and external submissions. The setup creates a local Elan installation
under `.tools/` and fetches dependencies into `.lake/packages/`. It uses the
committed lockfile and does not call `lake update`. If Elan and the pinned Lean
toolchain are already available, the project also supports ordinary `lake`
commands; `scripts/lean.sh` prefers the local installation when present.

The verification runner checks every dependency checkout against the lockfile,
rejects tracked dependency changes, scans the proof sources, rebuilds all 20
proof and statement modules in dependency order, and type-checks the final
declarations. It requires all four endpoint axiom reports and rejects any
dependency outside `propext`, `Classical.choice`, and `Quot.sound`. Upstream
Mathlib compiled artifacts are obtained from its cache; this is not a rebuild
of the Lean compiler or all Mathlib sources.

Fresh results go to ignored `results/local-verification.json`, preserving the
historical reports. To choose another location:

```sh
python3 scripts/verify_all.py --output /tmp/quadratic-period-verification.json
```

## What to inspect

| Question | Entry point |
|---|---|
| What is the mathematical argument? | [general_proof.md](general_proof.md) |
| What exactly is formalized? | [QuadraticPeriod.lean](QuadraticPeriod.lean) and [Challenge.lean](Challenge.lean) |
| Where does the unrestricted proof end? | [GeneralSeeded.lean](GeneralSeeded.lean) |
| How does it match integer heap positions? | [PaperStatementAudit.lean](PaperStatementAudit.lean) and [Solution.lean](Solution.lean) |
| What was independently checked by AI? | [second-agent report](results/second_agent_20261128/audit_report.txt) and [execution addendum](results/second_agent_20261128/execution_addendum.txt) |
| What did Comparator establish? | [Comparator report](results/comparator_20261128/audit_report.txt) and [verdict](results/comparator_20261128/verdict.json) |
| What was checked for publication? | [publication verification](results/publication_20261128/verification.json) and GitHub Actions |

The main declarations are `MiklosPost.conjecture4_proved` and
`MiklosPost.published_conjecture4_proved`. The expanded independent endpoints
are `MiklosPostOriginal.quadratic_period` and
`MiklosPostOriginal.every_seed_realized`.

The original paper's equation (3) has a state-indexing typo. The statement
correspondence uses recurrence (1), seeds on `-c, ..., -1`, and positive
eventual periods. Details and the corrected indexing are in the
[separate audit](results/second_agent_20261128/audit_report.txt).

## Challenge holes and negative controls

`Challenge.lean` intentionally has two `sorry` placeholders: it specifies
what Comparator is asked to check. It imports only Mathlib and is excluded
from the default proof build. `Solution.lean` proves the identically named
statements without importing Challenge. The proof's axiom closure contains
no `sorryAx`.

The historical Comparator archive additionally includes an intentionally
weakened statement and a deliberately forbidden axiom as negative controls.
Those fixtures must be rejected. A repository-wide text search for `sorry`
or `axiom` therefore finds test fixtures and challenge holes; those are not
proof dependencies.

## Comparator reproduction and limitations

`comparator.json` is the configuration used by the archived compatible
Comparator run. Root Challenge, Solution, and statement-bridge sources are
byte-identical to its inputs. The archived run passed Nanoda and Lean replay
and both rejection controls. It used the official pre-v25 Comparator algorithm
at `97ef939c9fe3f8abf93e4adb654517476da7a66f`, adapted build configuration,
and a custom macOS `sandbox-exec` adapter.

The historical runner requires separately built tools under `.tools/`; the
basic setup script does **not** install that toolchain. Its original
configurations, source revisions, build diffs, link command, scripts, hashes,
and logs are preserved under `results/comparator_20261128/`. Historical
absolute paths describe that run and are not portable installation paths.
The macOS adapter is not equivalent to the stock Linux sandbox. See
[tooling.json](results/comparator_20261128/tooling.json) and the audit report
before attempting to reconstruct that environment.

CI runs fresh Lean verification and the ordinary Lake build; it does not
claim to rerun Comparator or Nanoda. Current Palomar submission requirements
need a separately verified migration; see [PUBLICATION.md](PUBLICATION.md).

## Exploratory computations

The verifier also rechecks three archived cyclic certificates. These finite
checks are not premises of the theorem. Search programs and results remain
available for provenance; some searches need a C++ compiler, Z3, or NumPy as
described in their original notes. They are not required for the Lean proof.
