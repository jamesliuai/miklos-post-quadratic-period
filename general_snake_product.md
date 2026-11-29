# Rectangular stabilizers for the three cyclic snakes

This document proves the rectangular-stabilizer lemma and its numerical consequence. Joint transitivity is proved in `general_snake_transitivity.md`; the necessary large-period commutation and cross-flag invariance are proved in `general_commutation.md`. These inputs are now kernel checked in `GeneralConnected.lean`, `GeneralLocal.lean`, and `GeneralCommutation.lean`. The product argument is compiled in `GeneralSnakeProduct.lean` and `GeneralStructure.lean`, and the exact original conjecture is proved in `GeneralSeeded.lean`. The experiments below motivated the argument and are not used as proof premises.

Universal commutation of the integer lifts is **false**. For moves `{1,3,8}`, the primitive period-11 word `01011110101` has `Uac(Uab(0))=2` but `Uab(Uac(0))=13`. They agree modulo11; this example lies below the proposed quadratic bound. In general the absolute difference between these two lifted compositions is at most the sum of their omitted moves, hence at most `b+c<2c`. Thus quotient commutation implies exact lifted commutation whenever `p>2c`, in particular under `p>=c²` for an ordered positive triple.

## Setup

Let `0<a<b<c`, and let `w: Z -> {0,1}` be a nonconstant periodic solution of

\[
w(n)=1-w(n-a)w(n-b)w(n-c)
\]

with **least** positive period `p`. Let `Z={n:w(n)=0}`, and write `K=Z/(p Z)` for its losing residues.

Define, on integer losing positions,

\[
\begin{aligned}
U_0(n)&=n+a+b-c\varepsilon_0(n),\\
U_1(n)&=n+a+c-b\varepsilon_1(n),\\
U_2(n)&=n+b+c-a\varepsilon_2(n),
\end{aligned}
\qquad \varepsilon_i(n)\in\{0,1\},
\]

choosing the unique losing target in each displayed pair. Put

\[
(s_0,s_1,s_2)=(a+b,a+c,b+c),\qquad (d_0,d_1,d_2)=(c,b,a).
\]

Each choice exists uniquely: for example, the two predecessors `n+a,n+b` of `n+a+b` are winning because `n` is losing, so the recurrence makes `n+a+b` and `n+a+b-c` have opposite Boolean values. The other pairs are identical arguments.

Each induced map on K is injective, hence bijective. If two distinct source residues have the same target, the two branch formulas make their difference equal to the omitted move, contradicting independence of the losing set. The maps have bijective lifts to Z, commuting with translation by p: surjectivity of the lift follows by adjusting the chosen source by an integer multiple of p.

Assume for the following structural lemma that:

1. the three integer lifts commute exactly: `Ui(Uj(n))=Uj(Ui(n))`;
2. their induced permutations act jointly transitively on K.

Let `Li` denote the order of `Ui` as a permutation of K.

## Lemma 1: each branch label is invariant under the other snakes

Lifted commutation gives

\[
d_i\bigl(\varepsilon_i(U_jn)-\varepsilon_i(n)\bigr)
=d_j\bigl(\varepsilon_j(U_in)-\varepsilon_j(n)\bigr).
\]

Both parenthesized differences lie in `{-1,0,1}`. Since `di,dj` are positive and distinct, equality forces both differences to vanish. Thus

\[
\varepsilon_i\circ U_j=\varepsilon_i\quad(i\ne j).
\]

Bijectivity also gives invariance under every positive or negative power of `Uj`.

## Lemma 2: every mixed stabilizer splits into pure stabilizers

Suppose a mixed product

\[
G=U_0^{m_0}U_1^{m_1}U_2^{m_2}
\]

is the identity permutation of K. Fix i and let `R=Ui^{mi}` be its integer lift. Because the other two factors preserve `epsilon_i`, the identity of G on K implies

\[
\varepsilon_i(Rn)=\varepsilon_i(n).
\]

Moreover `epsilon_j(Rn)=epsilon_j(n)` for `j!=i` by Lemma 1. Consequently R preserves all three branch labels.

Define its lifted displacement

\[
\Delta_R(n)=R(n)-n.
\]

For every j, lifted commutation and branch-label invariance imply

\[
\begin{aligned}
\Delta_R(U_jn)
&=U_j(Rn)-U_j(n)\\
&=R(n)-n-d_j\bigl(\varepsilon_j(Rn)-\varepsilon_j(n)\bigr)\\
&=\Delta_R(n).
\end{aligned}
\]

The displacement is also p-periodic, because R commutes with translation by p. Joint transitivity on K therefore makes it a **single integer constant** `delta` on all losing integers. Since R is a bijection of Z, this gives

\[
Z+\delta=Z.
\]

The least-period hypothesis now forces `p | delta`: reduce delta modulo p; any nonzero residue would be a smaller positive period of the binary word. Thus R acts trivially on K.

This works separately for i=0,1,2. Hence any mixed relation implies that **each of its pure factors is already the identity**.

A relation fixing only one losing residue is enough: because the action is abelian and transitive, a group element fixing one point fixes every point.

## Corollary: the finite action is a direct product

The orbit map

\[
\mathbb Z/L_0\mathbb Z\times\mathbb Z/L_1\mathbb Z\times
\mathbb Z/L_2\mathbb Z\longrightarrow K,
\qquad (r,s,t)\longmapsto U_0^rU_1^sU_2^t(n_0)
\]

is surjective by transitivity and injective by Lemma 2. Therefore

\[
\boxed{|K|=L_0L_1L_2.}
\]

Also each `Ui` has uniform cycle length Li: if `y=Gx`, commutation and invertibility of G identify their return times. In particular the Li above are actual orbit lengths, not merely least common multiples of unrelated component lengths.

## Quadratic-bound consequence

The two snakes U1 and U2 have strictly positive integer steps, respectively at most `a+c` and `b+c`. On a complete finite orbit of length L1 or L2, the integer lift returns to the same residue with a positive multiple of p as displacement. Thus

\[
p\le L_1(a+c),\qquad p\le L_2(b+c).
\]

Independence gives `Z intersect (Z+a)=empty`, so

\[
2|K|\le p.
\]

Assume for contradiction that `p>=c²` and `c!=a+b`. Original move ordering implies `c>=3`, hence `p>=2c`. The two possible displacements of U0 are `a+b` and `a+b-c`; both have absolute value less than p, and neither is zero. Therefore U0 cannot fix even one residue, so `L0>=2`.

Using the direct-product cardinality,

\[
4L_1L_2\le 2L_0L_1L_2=2|K|\le p.
\]

Combining the two positive-snake inequalities yields

\[
4p^2\le4L_1L_2(a+c)(b+c)\le p(a+c)(b+c).
\]

Since p is positive,

\[
4p\le(a+c)(b+c)<4c^2,
\]

contradicting `p>=c²`.

For completeness, the additive case also follows from the same structural inputs. When `c=a+b`, U0 is the identity, so L0=1. The three sets `Z,Z+a,Z+c` are pairwise disjoint, because their differences are a,b,c; hence `3|K|<=p`. The identical argument gives

\[
3p\le(a+c)(b+c)=(2a+b)(a+2b)\le\frac94c^2,
\]

or `p<=3c²/4`. This agrees with the independently completed additive proof.

The large-period commutation and joint-transitivity inputs are now proved separately. Coprimality is used for generation by the three move directions. Noncoprime interleaved examples can have multiple joint components and are not excluded by this lemma. Together with the exact seed-to-cycle bridge, the argument proves the original conjecture; the complete Lean theorem is `MiklosPost.conjecture4_proved` in `GeneralSeeded.lean`.

## Exact experimental audit

`scaffold_snakes.cpp` audited 4,107 saved cycles: 4,087 nonadditive `c=k(a+b)` records, twelve additive controls, and the eight printed exceptions. Across 32,106,621 losing residues, all three maps were uniquely defined permutations, all integer lifted commutation checks passed, and every joint action was transitive. Each snake had one uniform `(cycle length, winding, branch count)` type, and the product of the three cycle lengths equaled the losing count in every case.

For example `{62,97,318}` with period 31063 has 12300 losing residues and lengths `(2,82,75)`. The corresponding pure-power displacements are `(0,p,p)`. For the exceptional `{11,16,20}` with period61, the lengths are `(3,3,2)` and the losing count is18.

These checks motivated the lemmas. The connectivity, large-period commutation, and product proofs are independent of the experiments.
