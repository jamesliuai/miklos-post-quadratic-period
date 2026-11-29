# Evidence and research archive

This directory preserves the computational exploration and historical audits.
The proof does not depend on a successful counterexample search or on a finite
enumeration of seeds.

| Record | Meaning |
|---|---|
| `publication_20261128/verification.json` | Fresh verification of the published package, including the root statement bridge and solution. |
| `formal_verification.json`, `lake_build.json` | Original full 18-module verification and Lake-build evidence. |
| `final_independent_audit.json` | Earlier statement-alignment and dependency review. |
| `recheck_20261128/` | Later reconstruction and expanded paper-statement audit. |
| `second_agent_20261128/` | Separate AI review, fresh proof rebuild, independent integer statement, and Comparator review. |
| `comparator_20261128/` | Successful comparison, dual-kernel replay, deliberate rejection controls, platform adaptations, and attempt logs. |
| Other JSON, JSONL, TXT, and log files | Exploratory computations, exact cycle certificates, candidate data, and search outcomes. |

The Comparator archive includes copied proof inputs so its source hashes can
be checked against the original run. It also includes intentional failing
fixtures. Some reports contain original absolute filesystem paths; these are
historical provenance, not instructions to use those paths on another machine.
Compiled proof objects, downloaded tools, and copies or rendered pages of the
third-party paper are excluded. Consult the linked original paper instead.

Some search logs describe intermediate conjectures, unsuccessful approaches,
timeouts, or weaker results. Read the root README and final mathematical proof
for the completed result. `attempt_interpreter*` Comparator logs are superseded
by the successful native run, as the accompanying report explains.

Normal verification writes `local-verification.json`, which is ignored by Git,
so reproducing the checks does not overwrite the published evidence.

## Migration boundary

All reports above describe the Lean 4.19 research/publication snapshot unless
explicitly marked otherwise. The old Lean fixture files and nested Comparator
project were removed from the current submission source tree rather than
rewritten under their historical hashes. Their original contents, configurations,
and reproduction scripts remain together at
https://github.com/jamesliuai/miklos-post-quadratic-period/tree/6674abe8cbaf5a80036ffbd2b8667e29df43e802/results

Current runs produce `local-verification.json`, `local-submission-check.json`,
`local-comparator.log`, and `local-license.json`. These local outputs are ignored;
GitHub Actions publishes them as artifacts named with the exact source SHA.
