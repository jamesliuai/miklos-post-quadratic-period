# Nonadditive research notes

These historical research notes preserve partial results, failed approaches, and the leads that produced the final proof. The exact original conjecture is now proved in `GeneralSeeded.lean`; see `general_proof.md` for the complete mathematical argument. The diagonal-rod question below was not needed for that proof.

## The multiple-of-the-sum family

For `c=k(a+b)`, let `s=a+b` and let `z` be the losing indicator of a finite cyclic solution. Whenever `z(i)=1`, both `z(i+a)` and `z(i+b)` vanish. Applying the recurrence at `i+s` therefore gives the exact identity

\[
z(i+s)=1-z(i-(k-1)s).
\]

Write `B={i:z(i)=1,z(i-s)=0}` for diagonal run starts and `E={i:z(i)=1,z(i+s)=0}` for ends. Every `i in E` gives `i-(k-1)s in B`: the displayed identity supplies the zero, and zero exclusion at distance `ks` supplies the preceding nonzero. The map is injective. On each finite orbit of translation by `s`, starts and ends occur in equal numbers, so it is bijective. Consequently

\[
E=B+(k-1)s.
\]

If `u(t)=z(i+ts)` and `b(t)` is the corresponding start indicator, then

\[
u(t)-u(t-1)=b(t)-b(t-k).
\]

Thus `sum_{j=0}^{k-1} b(t-j)-u(t)` is constant on each diagonal orbit. Its value is nonnegative: runs have length at most `k` by exclusion at distance `ks`. Value zero is equivalent to every nonempty diagonal zero run having length exactly `k`. This supplies a potential compression into diagonal rods. Proving that this constant always vanishes requires additional information from the other two move directions.

The diagonal identity alone does **not** prove the rod assertion. For odd `k`, an alternating one-dimensional `u` satisfies the displayed diagonal identities and has short runs. Such an alternating pattern cannot extend to a full NOR configuration with directions `a,b,ks` if it makes the entire word antiperiodic under `s`: axial independence then gives an immediate contradiction. The general exclusion of positive diagonal constants remains unproved here.

`nonadditive_theory.py` analyzes existing stored cycles rather than generating new seeds. It verified the original recurrence and the start/end identity for 320 selected records from `results/perturb_multiples.jsonl`. All 320 had diagonal runs of length exactly `k`; their detailed statistics are in `results/nonadditive_diagonal.json`. This is computational evidence only.

## The three general pair maps

For any cyclic three-move solution, define `U_ab(i)` to be the unique zero among

\[
i+a+b,\qquad i+a+b-c.
\]

Existence and uniqueness follow by applying NOR at `i+a+b` when `i` is a zero. The other two predecessor values are zero because they are direct successors of `i`. The analogous maps `U_ac,U_bc` are defined by permutation of the moves.

Each map is injective on losing residues: its two possible preimages differ by the omitted move, so they cannot both be losing. Finiteness makes it a permutation. This establishes the maps rigorously without any commutation assumption.

For `c=k(a+b)`, `U_ab` moves forward one diagonal step inside a length-`k` rod and moves back `k-1` steps at its end. Thus the proposed rod structure would imply `U_ab^k=id` as an integer lift.

## Why lifted commutation is delicate

In the universal three-dimensional NOR lift with moves the coordinate vectors, the following zeros form a locally plausible noncommuting diamond:

\[
(0,0,0),\ (2,0,0),\ (1,1,0),\ (1,-1,1),\ (2,1,1).
\]

The two compositions involving pair maps sharing the first direction can land at `(2,0,0)` and `(2,1,1)`, whose projected difference is the sum of the other two moves. Pure local reasoning must account for this alternative.

The SAT agent found that it is actually realized by the valid primitive word `01011110101` for `{1,3,8}`, with period `11=3+8`. Its two integer-lift compositions differ by 11, while the corresponding residue permutations commute. Thus universal lifted commutation is false. This is not a counterexample to Conjecture 4.

In the potential counterexample regime `p>=c^2`, a commutator difference bounded in absolute value by a pair sum is strictly less than `p` (for the permitted triples). Consequently commutation of the residue permutations would imply lifted commutation. The stronger statement suggested here—that a bad lifted diamond forces the third pair map to be uniformly the pure pair-sum translation—is now proved in `general_commutation.md` and compiled as `Config.badUV_period` in `GeneralCommutation.lean`.

## Local propagation experiment

`nonadditive_closure.py` performs exact unit propagation of the NOR clauses on bounded integer-lattice patches. For the bad diamond, propagation fixes only 28 vertices, including five zeros, and then stops; increasing the enclosing radius from 3 through 30 does not produce a contradiction. A forced reverse-NOR violation with a selected predecessor similarly stops at 33 assigned vertices, including six zeros. This shows that straightforward unit propagation from these motifs is insufficient. It does not prove that either motif extends to an infinite solution or to a large-period cyclic solution.

The SAT agent separately found satisfiable finite patches of growing radius, while cyclic models found so far with the bad diamond have a short pair-sum period. Periodicity therefore appears essential to the desired commutation reduction.
