# Reviewing or contributing

For mathematical questions, start with [general_proof.md](general_proof.md)
and [VERIFYING.md](VERIFYING.md). Please identify the precise theorem, lemma,
or source line when reporting a suspected gap, and distinguish a statement
alignment issue from a Lean build failure.

For a build report, include the full repository commit, operating system,
Lean version, command, and relevant error output. Run
`python3 scripts/verify_all.py` and `sh scripts/lean.sh build` before proposing
proof changes. Do not introduce unproved assumptions, `sorry`, or
`native_decide` into the proof dependency closure.

Keep historical verification records intact. Put new evidence in a new dated
directory or attach it to the proposed change, and explain any changes to the
statement, dependencies, or trust assumptions. Do not upgrade Lean or Mathlib
without a complete verification run. Disclose substantial AI assistance in
contributions. Contributions to original project material use the repository's
MIT license.
