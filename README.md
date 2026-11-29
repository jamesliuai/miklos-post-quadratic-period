# A proof of the Miklós–Post quadratic period conjecture

**James Liu** · [AI assistance and authorship](AUTHORSHIP.md) ·
[Reproduce the checks](VERIFYING.md) · [Publication record](PUBLICATION.md) ·
[Citation metadata](CITATION.cff) · [MIT license](LICENSE)

[![Verify Lean proof](https://github.com/jamesliuai/miklos-post-quadratic-period/actions/workflows/verify.yml/badge.svg)](https://github.com/jamesliuai/miklos-post-quadratic-period/actions/workflows/verify.yml)

**Conjecture 4 is proved.** The complete proof is in [general_proof.md](general_proof.md), with an independently checked Lean formalization in [GeneralSeeded.lean](GeneralSeeded.lean). The final theorems prove the original unrestricted statement, including every seed and the paper's indexing. No counterexample was found. The targeted searches that led to the proof remain archived below; their outcomes are not premises of the proof.

The work was developed with substantial AI assistance. The recorded independent
reviews are AI-agent audits; mechanical checks were performed by Lean and, in
the historical Comparator run, Lean and Nanoda. No external human peer review,
novelty certification, or endorsement by the original authors is claimed.
The paper's state-map indexing typo and the verification history are documented
in [VERIFYING.md](VERIFYING.md). This branch migrates the proof to Lean
4.35.0-rc2 and the current Palomar starter workflow, including Lean, NanoDa,
and con-ron replay. The original v1.0.0 release remains unchanged. See
[PALOMAR.md](PALOMAR.md) for the submission fields and remaining personal steps.
The submission portal is https://submit.palomar-registry.org/.

The target is the statement that, for every positive triple `a < b < c` with `gcd(a,b,c)=1` and every binary seed of length `c`, the least eventual period of the winning sequence is strictly less than `c²`. The recurrence is `w(n)=1-w(n-a)w(n-b)w(n-c)`. See [Conjecture 4 in the original paper](https://arxiv.org/html/2312.02426#S7) and [the published version](https://link.springer.com/article/10.1007/s00182-024-00911-5). The latter numbers the independent-lane construction as Theorem 23.

## Mathematical results

[general_proof.md](general_proof.md) gives the complete argument. Three permutations of the losing residues act transitively. A finite balance identity and a local propagation argument show that a failure of their step flags to commute forces a short period. In the remaining case, primitive-period rigidity makes the action a direct product of three cyclic actions. Positive displacement bounds and disjoint translates of the losing set then yield the strict quadratic bound. The proof uses only the whole-set condition `gcd(a,b,c)=1`, with no pairwise coprimality or seed restriction.

Detailed arguments are in [general_snake_transitivity.md](general_snake_transitivity.md), [general_commutation.md](general_commutation.md), and [general_snake_product.md](general_snake_product.md). [final_independent_audit.md](final_independent_audit.md) checks the final theorem against the expanded original statement and records the scope of the formal result.

[additive_transitivity.md](additive_transitivity.md) proves the additive subclass `c=a+b`, for all seeds, with the stronger bound

\[
\operatorname{Per}(A,S)\le \frac{(a+2b)(2a+b)}3\le \frac34(a+b)^2.
\]

The proof constructs two commuting permutations of losing positions on the square lattice, proves their joint action is transitive using local covering sets, and turns the deck translation `(b,-a)` into a bounded positive period. The complete theorem for arbitrary seeds is kernel-checked in [AdditiveSeeded.lean](AdditiveSeeded.lean), including least eventual periods and the paper's original heap indexing. The final unrestricted formal proof uses this theorem for its additive branch.

[exact_cover.md](exact_cover.md) proves the bound for cycles satisfying the additional condition that the four translated losing sets form an exact cover. A Fourier argument bounds their period by twice the least common multiple of three explicit gcds. Thus every counterexample must have losing density strictly greater than one quarter. Only the central complex-algebra and numerical lemmas are currently formalized in Lean.

[theory_cyclic.md](theory_cyclic.md) records the exact cyclic reformulation and an obstruction to changing the moves while leaving Theorem 23's word fixed. [sat_notes.md](sat_notes.md) gives the CNF, primitivity clauses, directed-kernel interpretation, period-range SAT, and inverse realization methods.

## Lean verification

[QuadraticPeriod.lean](QuadraticPeriod.lean) contains:

- the unrestricted length-`c` seed recurrence and the exact least-eventual-period conjecture;
- an equivalent formulation indexed exactly as the paper's nonnegative heap sizes;
- finite-prefix invariance and the equivalence with arbitrary valid recurrence sequences;
- a soundness theorem converting finite cyclic recurrence and mismatch certificates into `¬ Conjecture4`;
- the exact Boolean CNF equivalence.

The additive proof is split into explicit modules:

| Module | Scope |
|---|---|
| [SeedBridge.lean](SeedBridge.lean) | Eventual periodicity for every seed, exact extraction and integer extension of cyclic tails, transfer back to seeded eventual periods, and equivalence of the original conjecture with its cyclic formulation. |
| [AdditiveLocal.lean](AdditiveLocal.lean) | The exact lifted recurrence, covering sets, snake permutations, commutation, and bounds on integer powers. |
| [AdditiveConnected.lean](AdditiveConnected.lean) | The full covering-connectivity argument and transitivity of the two snakes on the infinite lattice. |
| [AdditiveAlgebra.lean](AdditiveAlgebra.lean) | The commuting-action argument, deck displacement identities, projection to integer periods, and numerical inequalities. |
| [AdditivePeriod.lean](AdditivePeriod.lean) | A bounded zero-set translation derived from the actual lattice recurrence and its deck invariance. |
| [AdditiveLift.lean](AdditiveLift.lean) | The original Boolean recurrence lifted to the lattice, the exact gcd reduction, Bézout surjectivity, and the integer additive-period bound. |
| [AdditiveSeeded.lean](AdditiveSeeded.lean) | The complete all-seeds additive theorem, concluding bounds for the least eventual period with the explicit extra premise `c=a+b`. |

[ExactCover.lean](ExactCover.lean) proves the complex antipodal lemma and arithmetic inequalities used in the exact-cover proof. It does **not** claim to formalize the full Fourier argument.

The unrestricted proof adds these modules:

| Module | Scope |
|---|---|
| [GeneralConnected.lean](GeneralConnected.lean) | Local covering connectivity for three arbitrary moves, invariant-label constancy, and generation from the exact three-way gcd hypothesis. |
| [GeneralFinite.lean](GeneralFinite.lean) | Finite balance and invariant-orbit arguments used to propagate a bad local square. |
| [GeneralLocal.lean](GeneralLocal.lean) | The three permutations of losing residues, their step flags, and the complete local square identities. |
| [GeneralCyclicBridge.lean](GeneralCyclicBridge.lean) | The exact cyclic configuration from a seeded tail and translation rigidity from its least eventual period. |
| [GeneralCommutation.lean](GeneralCommutation.lean) | A bad square forces a global pair-sum period; primitive long cycles therefore preserve all cross flags. |
| [GeneralSnakeProduct.lean](GeneralSnakeProduct.lean) | Rectangular stabilizers, the product formula for orbit cardinality, and the final numerical inequalities. |
| [GeneralBounds.lean](GeneralBounds.lean) | Losing-set density, positive-step order bounds, and the nontrivial order of the first snake in the nonadditive case. |
| [GeneralStructure.lean](GeneralStructure.lean) | Application of the abstract action and product theorems to the three concrete snake permutations. |
| [GeneralSeeded.lean](GeneralSeeded.lean) | Assembly of the unrestricted all-seeds result and the original paper-indexed conjecture. |

The final declarations are:

```lean
MiklosPost.conjecture4_proved : MiklosPost.Conjecture4
MiklosPost.published_conjecture4_proved : MiklosPost.PublishedConjecture4
```

[formal_audit.md](formal_audit.md) audits equivalence with the published conjecture. The current environment is Lean 4.35.0-rc2 and Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. CI checks all 20 proof and statement modules, the Lake build, and the official Comparator workflow; inspect the run for the exact submitted SHA. The final theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, `admit`, custom axiom, or `native_decide` is used in the proof sources.

To reproduce the environment and checks:

```sh
sh scripts/setup_lean.sh
python3 scripts/verify_all.py
sh scripts/lean.sh build
```

The verification script checks every pinned dependency, scans the proof sources, freshly compiles all 18 research modules plus the expanded statement bridge and Solution, audits theorem dependencies, and separately type-checks both final declarations against the unrestricted conjecture propositions. It also checks three archived cycles with the independent Python verifier. The publication run is recorded in [results/publication_20261128/verification.json](results/publication_20261128/verification.json); the earlier 18-module run remains in [results/formal_verification.json](results/formal_verification.json). Fresh runs write ignored `results/local-verification.json`, including the transitive Challenge import audit. CI artifacts are indexed by the exact source SHA. Any failed compilation or unexpected axiom fails verification. Tooling and dependencies live in ignored `.tools` and `.lake` directories.

[Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean), and
[comparator.json](comparator.json) expose the independently stated comparison
used by both the historical and current checks. A signature-hash guard confirms
that both theorem signatures match v1.0.0. Challenge's deliberate holes are
excluded from the proved dependency closure. Historical Lean fixtures remain
available at the immutable v1.0.0 commit; the migrated source tree contains only
the current Lean project.
See the [evidence index](results/README.md) for the complete research archive.

The historical Lean 4.19 full verification passed in 66.1 seconds. The subsequent Lake build passed in 17.9 seconds; its output and timing are in [results/lake_build.log](results/lake_build.log) and [results/lake_build.json](results/lake_build.json). These timings describe the recorded local runs and will vary on another machine.

## Computational evidence

[perturb_notes.md](perturb_notes.md) records the targeted perturbation, evolutionary, exceptional-cycle, and multiple-of-sum experiments. These searches do not repeat the authors' exhaustive enumeration of all seeds for `c≤25`. Search cutoffs and solver timeouts are distinguished from completed exact checks. Negative searches do not prove the conjecture.

[verify.py](verify.py) is an independent Python standard-library verifier. It checks every cyclic recurrence equation, checks primitivity by prime-quotient shifts, independently computes the least period with the prefix-function algorithm, and checks the original coprimality and strict-bound conditions.

```sh
python3 verify.py results/perturb_best_cycle.json
python3 verify.py results/sat_2_26_28_2862.json
python3 additive_sharpness.py 100 --output /tmp/additive-t100.json
```

The first certificate has moves `{93,97,190}` and least period `24233<36100`. The second has period `2862>28²` but gcd 2, so it does not meet the conjecture's hypotheses. Both are explicitly reported as **not counterexamples**.

[additive_sharpness_proof.md](additive_sharpness_proof.md) proves a family with moves `{a,a+3,2a+3}`, for every positive `a` not divisible by 3, and exact least period `a(3a+5)`. The ratio approaches `3/4`, so the additive theorem's leading constant is sharp. This is an ordinary mathematical proof, independently audited in [sharpness_audit.md](sharpness_audit.md), and has not been formalized in Lean. The generator implements the subfamily `a=3t+1`; selected values through `t=100` have also been checked exactly, including least period.

The search archive also includes structured four-move scaffolds, exact inverse-realization tests, and losing-position snake audits. Some historical notes describe intermediate obstacles and unsuccessful approaches. The final status is determined by the complete mathematical proof and the checked declarations above. The conjecture is resolved by a general proof; the computational searches alone would not establish it.
