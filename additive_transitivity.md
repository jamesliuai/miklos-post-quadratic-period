# A proof for the additive subclass of Conjecture 4

This proves a subclass, not the original conjecture for arbitrary triples.
The arguments below were developed jointly in this research session. They apply to every bi-infinite binary solution of the subtraction recurrence with moves `{a,b,a+b}`. No experimental assertion is used in the proof.

**Theorem.** Let `0<a<b`, `gcd(a,b)=1`, and let `w: Z -> {0,1}` satisfy

\[
w(n)=1-w(n-a)w(n-b)w(n-a-b).
\]

Then `w` has a positive period `sigma` satisfying

\[
\sigma\leq\frac{(a+2b)(2a+b)}3
\leq\frac34(a+b)^2<(a+b)^2.
\]

Consequently every eventually periodic seeded sequence for this move set has least eventual period below `(a+b)^2`: extend its eventual cycle periodically to all integers and apply the theorem.

## 1. Lift to the square lattice

Write `e=(1,0)`, `f=(0,1)` and let

\[
Z=\{(x,y)\in\mathbb Z^2:w(ax+by)=0\}.
\]

The recurrence gives the following two exact properties.

1. If `z in Z`, then none of `z+e,z+f,z+e+f` belongs to `Z`.
2. Every lattice point `x` is covered by at least one zero:
   \[C(x):=Z\cap\{x,x-e,x-f,x-e-f\}\neq\varnothing.\]

Equivalently, a point is a zero if and only if all three of its predecessors in directions `e,f,e+f` are nonzeros.

## 2. The two snake permutations

For every `z in Z` exactly one of `z+2e,z+2e+f` is a zero. Indeed `z+e` and `z+e+f` are nonzeros; applying the recurrence at `z+2e+f` makes its zero status opposite to that of `z+2e`.

Define `S(z)` to be this unique zero. Symmetrically define `T(z)` as the unique zero among `z+2f,z+e+2f`.

Both maps are bijections of `Z`. For example, the possible predecessors under `S` of `z` are `z-2e,z-2e-f`. They cannot both be zeros because they differ by `f`. They cannot both be nonzeros either: `z-e` is a nonzero, and its covering-zero set has no zero at `z-e` or `z-e-f` (both forbidden by the zero at `z`), so one of the two possible predecessors must be a zero. This establishes existence and uniqueness of the inverse. The argument for `T` is symmetric.

The maps commute. Write

\[
S(z)=z+2e+\delta f,\qquad
T(z)=z+\varepsilon e+2f,\qquad \delta,\varepsilon\in\{0,1\}.
\]

The point `r=z+(2+epsilon)e+(2+delta)f` is a zero. For completeness, the following table lists a known zero forcing each of `r-e,r-f,r-e-f` to be nonzero; coordinates are relative to `z`.

| delta | epsilon | r | witness for r-e | witness for r-f | witness for r-e-f |
|---|---|---|---|---|---|
| 0 | 0 | (2,2) | (0,2) | (2,0) | (0,0) |
| 0 | 1 | (3,2) | (1,2) | (2,0) | (2,0) |
| 1 | 0 | (2,3) | (0,2) | (2,1) | (0,2) |
| 1 | 1 | (3,3) | (1,2) | (2,1) | (2,1) |

Every witness differs from the indicated predecessor by one of `e,f,e+f`. Thus all three predecessors are nonzeros, and `r` is a zero. Uniqueness in the definitions of the snakes now gives

\[
S(T(z))=T(S(z))=r.
\]

## 3. Local covering proves transitivity

Declare two zeros equivalent when they lie in the same undirected component of the `S,T` edges. Since `S,T` are bijective and commute, these components are exactly their group orbits.

First, all zeros in `C(x)` lie in the same component. Among its four potential members, the only pair not forbidden by property 1 is

\[
u=x-e,\qquad v=x-f.
\]

If both are zeros, the zero at `v` forces `u+2e=x+e` to be a nonzero, and the zero at `u` forces `v+2f=x+f` to be a nonzero. Therefore

\[
S(u)=x+e+f=T(v),
\]

so they belong to the same component. Define `F(x)` to be this well-defined component label.

For any zero `z`, the points `z,z+e,z+f,z+e+f` all have label `[z]`, since `z` belongs to their covering-zero sets.

We also claim

\[
F(z+2e)=F(z+2e+f)=[z].
\]

For `z+2e+f`, this follows immediately from the definition of `S`: either it equals `S(z)` or it is `S(z)+f`.

For `z+2e`, if it is a zero then it is `S(z)` and the assertion follows. Otherwise `S(z)=z+2e+f`. Neither `z+2e` nor `z+e` is a zero, so the covering property at `z+2e` supplies a zero `q` at one of

\[
q=z+2e-f\quad\hbox{or}\quad q=z+e-f.
\]

In the first case `q+2f=S(z)`, so `T(q)=S(z)`. In the second, `q+2f=z+e+f` is a nonzero and `q+e+2f=S(z)`, again giving `T(q)=S(z)`. Hence every covering zero in question lies in `[z]`, proving the claim.

By symmetry,

\[
F(z+2f)=F(z+e+2f)=[z].
\]

Now choose any `x` and a zero `z in C(x)`. The displacement `x-z` is one of `0,e,f,e+f`. The preceding six boundary checks imply

\[
F(x+e)=F(x)=F(x+f).
\]

Since the full square lattice is connected by `e,f` steps, `F` is constant. In particular, **the lifted snake action is transitive on all of `Z`**. This lattice statement needs no coprimality assumption.

## 4. Freeness of the lifted action

For positive integers `r,q`, the displacement of `S^r` has the form `(2r,d)` with `0<=d<=r`, while that of `T^q` has the form `(k,2q)` with `0<=k<=q`.

Therefore `S^r(z)=T^q(z)` is impossible: it would imply `2r<=q` and `2q<=r`. A relation whose two exponents have the same sign is also impossible because all forward steps have nonnegative coordinates and positive coordinate sum; invert a relation if both signs are negative. A relation with just one nonzero exponent is similarly impossible.

It follows that the action of the free abelian group generated by `S,T` on `Z` is free as well as transitive. Every zero is uniquely `S^m T^n(z0)` for a fixed zero `z0` and integers `m,n`.

## 5. The deck translation gives a period

The deck translation

\[
\tau(x,y)=(x+b,y-a)
\]

preserves `Z` and commutes with `S,T`. By transitivity choose unique integers `m,n` with `tau(z0)=S^m T^n(z0)`. Commutation and transitivity imply this equality as maps on all zeros.

The translation vector `(b,-a)` has positive first and negative second coordinates. Hence necessarily `m=beta>0` and `n=-alpha<0`: both nonnegative exponents cannot give negative second coordinate, both nonpositive cannot give positive first coordinate, while `m<0<n` would have displacement first coordinate at most `n-2|m|` and second coordinate at least `2n-|m|`; positivity of the former would force positivity of the latter. The cases with one exponent zero are excluded directly by the step-coordinate bounds.

Thus, for all zeros `z`,

\[
S^\beta(z)=\tau(T^\alpha(z)).
\]

Write the respective displacements as

\[
S^\beta(z)-z=(2\beta,d_z),\qquad
T^\alpha(z)-z=(k_z,2\alpha).
\]

Comparison shows that

\[
k_z=2\beta-b=:k,\qquad d_z=2\alpha-a=:d
\]

are independent of `z`. Therefore `S^beta` is the fixed translation by `(2beta,d)` on the entire zero set. Because it is bijective, that vector is a period of the zero set.

Put

\[
e=\beta-d\ge0,\qquad l=\alpha-k\ge0.
\]

All four numbers `e,d,k,l` are nonnegative integers; they count short and long steps on the two snakes. The coordinate identities give

\[
2e+3k+4l=b+2a.
\]

Under the projection `(x,y)->ax+by`, the zero-set period gives the positive integer

\[
\sigma=2a\beta+bd=(a+2b)k+2bl.
\]

Coprimality ensures that this projection maps the lattice onto **every integer**, so `w(n+sigma)=w(n)` for every `n`. This is the exact place where the gcd hypothesis matters. With a common gcd, the argument separately controls residue subsequences, whose periods may have a very large least common multiple.

Finally,

\[
\begin{aligned}
\sigma&=(a+2b)k+2bl\\
&\le\frac{a+2b}{3}(3k+4l)\\
&\le\frac{(a+2b)(2a+b)}3.
\end{aligned}
\]

The first inequality uses `2b<=4(a+2b)/3`; the second uses `e>=0`. Also

\[
\frac34(a+b)^2-\frac{(a+2b)(2a+b)}3=\frac{(a-b)^2}{12}\ge0,
\]

which proves the theorem.

## Exact high-period example

For the independently verified cycle with moves `{93,97,190}` and least period `24233`, the snake counts are

\[
(e,d,k,l)=(4,83,77,11),\quad (\beta,\alpha)=(87,88).
\]

Here `2e+3k+4l=283=b+2a` and `(a+2b)k+2bl=24233`. Its full certificate is `results/perturb_best_cycle.json`; `python3 verify.py results/perturb_best_cycle.json` verifies the recurrence and least period exactly. It is **not** a counterexample to Conjecture 4.

The complete all-seeds theorem is kernel-checked in `AdditiveSeeded.lean`, including the passage from an eventual cycle to the lattice and back to the least eventual period. The independently audited family in `additive_sharpness_proof.md` shows that the leading constant `3/4` is sharp; that construction proof is not yet formalized.

Related work on snake actions and toric independent-set toggling appears in [Defant, Joseph, Macauley and McDonough, Torsors and Tilings from Toric Toggling](https://arxiv.org/abs/2305.07627). The proof above is self-contained and does not use that paper's theorems as assumptions. No claim of priority over the existing literature is made here.
