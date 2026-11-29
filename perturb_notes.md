# Targeted perturbation experiments and exact structural follow-up

No counterexample was found. Search results below are computational observations, not proofs of Conjecture 4. The separate file `additive_transitivity.md` contains a mathematical proof for the additive subclass `c=a+b`.

## Exact period detection

The C++ programs implement Brent cycle detection on the complete `c`-bit state. A 64-bit rolling polynomial hash is only a comparison filter; every matching hash is followed by a full state comparison. Consequently hash collisions cannot create an incorrect detected cycle. Once a state repeats in a deterministic recurrence, the orbit is periodic. Brent's first detected return length is the least state-cycle length, which equals the least eventual sequence period.

The mutation programs retain a state lying on the detected cycle. Their JSONL seed records can therefore be expanded through exactly the recorded period and checked directly, independently of Brent or hashes. `perturb_snakes.py` performs this expansion. The full best-cycle certificate `results/perturb_best_cycle.json` passes the independent `verify.py` recurrence and two least-period checks.

## Completed searches

| Search | Scope | Candidates | Distinct triples (where logged) | Result |
|---|---|---:|---:|---|
| Literal perturbations | `n=2..24`, `b=4n-1+{0,2,6,14}`, offsets independently in `[-2,2]` on `{n,nb,n(b+1)}`, gcd1, c>25; 16 lane/phase/mutation seed modes | 144,304 | — | No counterexample; all55 initial cutoffs subsequently resolved exactly |
| Evolutionary search | c26..300; scaled printed exceptional triples, additive neighbors, random triples; move and seed mutations from long cycles | 1,000,000 | 91,279 | No cutoff; maximum ratio `24233/190²≈0.671274` at `{93,97,190}` |
| Nonadditive sampling | c26..512; excludes every `c` divisible by `a+b` | 1,000,000 | 367,570 | No cutoff; no retained period above2.2c; evolutionary pool stayed empty |
| Exceptional-cycle genealogy | Starts from seven correctly transcribed printed exceptional cycles; move and seed mutations, plus fresh candidates | 1,000,000 | 102,676 | No cutoff; no new retained exceptional orbit |
| Multiple-of-sum evolution | `c=k(a+b)`, initial k2..10, mutations preserve this condition and can expand k; c<=1200 | 1,000,000 | 26,982 | No cutoff; highest ratio about0.3072, at `{62,97,318}`, period31063 |

The literal perturbation run initially capped each orbit at `min(5,000,000,8c²+10c)` transitions. The final55 unresolved cases arose for n24 and b101/109. `perturb_cutoffs.cpp` regenerates the same candidate stream, identifies those cases, and raises the limit to `8c²+10c`. All55 return exact periods below c²; their states and exact periods are saved in `results/perturb_cutoffs.jsonl`.

These failures informed subsequent work. Random coprime perturbation almost always destroys the independent-lane behavior. Unrestricted long-period selection concentrates on `c=a+b`. Excluding all multiples of `a+b` instead left no long-period population; following known rare exceptional seeds also did not cross into a new rare orbit. Preserving the exact `c=k(a+b)` surfaces recovered long cycles, but the observed ratio decreased with k. We therefore stopped broad stochastic search and investigated the geometry of additive cycles.

## Reproduction and a corrected seed transcription

All PRNG seeds are hard-coded in the source files. Compile with a C++17 compiler and optimization, for example:

```
clang++ -O3 -std=c++17 perturb_search.cpp -o /tmp/perturb_search
/tmp/perturb_search 24 16 > results/perturb_search.log
clang++ -O3 -std=c++17 perturb_cutoffs.cpp -o /tmp/perturb_cutoffs
/tmp/perturb_cutoffs > results/perturb_cutoffs.log
```

One of the eight printed exceptional seeds, for `{16,21,25}`, was initially transcribed with an extra1. The correct short seed is

```
001011110111011
```

The initial genealogy run verified each seed before retaining it, so it retained seven of the eight advertised exceptional orbits; no mathematical conclusion relies on the malformed eighth seed. The current main sources contain the corrected seed. For exact reproduction of the already-recorded original stochastic streams, the three `*_historical.cpp` files preserve the original extra1:

```
clang++ -O3 -std=c++17 perturb_evolve_historical.cpp -o /tmp/perturb_evolve
/tmp/perturb_evolve 1000000 > results/perturb_evolve.log
clang++ -O3 -std=c++17 perturb_nonadditive_historical.cpp -o /tmp/perturb_nonadditive
/tmp/perturb_nonadditive 1000000 > results/perturb_nonadditive.log
clang++ -O3 -std=c++17 perturb_exception_walk_historical.cpp -o /tmp/perturb_exception_walk
/tmp/perturb_exception_walk 1000000 > results/perturb_exception_walk.log
clang++ -O3 -std=c++17 perturb_multiples.cpp -o /tmp/perturb_multiples
/tmp/perturb_multiples 1000000 > results/perturb_multiples.log
```

`python3 perturb_seed_audit.py` independently verifies the exact periods of all eight correctly transcribed seeds, with results in `results/perturb_exception_seed_audit.json`. No corrected broad search was rerun: the source correction and exact audit suffice, and stochastic negative information was already saturated.

## Exact additive-cycle audit

`python3 perturb_snakes.py` audits all228 high-period additive cycle records. For each it checks:

- the cyclic recurrence;
- uniqueness and bijectivity of the two zero-successor maps;
- commutation as lifted integer maps and modulo the period;
- transitivity of their joint action on cyclic zeros;
- the first positive common successor and its step counts.

All228 cycles have a single joint component and observed deck winding1. These observations motivated the proof in `additive_transitivity.md`; the proof itself does not assume this experimental regularity.

For `{93,97,190}`, the exact cycle length is24233, with7656 zero sites. S has88 cycles of length87, each with4 short and83 long steps and physical winding1. T has87 cycles of length88, each with11 short and77 long steps and winding1. The first common successor displacement is24233. The full certificate includes only the original moves and explicit binary word, making it directly usable by `verify.py`.
