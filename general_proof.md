# A proof of the Miklós–Post quadratic period conjecture

**Verification status: the final exact theorem has compiled in Lean 4 and passed an independent expanded-statement audit.** Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. See `final_independent_audit.md` and `results/final_independent_audit.json` for the statement correspondence, source hashes, and reproducibility record. No counterexample was found; the resolution is a general proof.

The source is [Miklós and Post, *Superpolynomial period lengths of the winning positions in the subtraction game*, arXiv:2312.02426v1](https://arxiv.org/html/2312.02426v1), Definition 3 and Conjecture 4.

## Exact statement and reduction to a primitive cycle

Let `0<a<b<c` be integers with `gcd(a,b,c)=1`. Give arbitrary Boolean values to the seed positions `-c,...,-1`, and for every `n>=0` define

\[
w(n)=1-w(n-a)w(n-b)w(n-c).
\]

The assertion is that the **least positive eventual period** of this sequence is strictly less than `c²`, for every seed. No restriction on the preperiod or pairwise gcds is imposed.

The recurrence is a deterministic map on the finite set of length-`c` Boolean windows. Some window repeats, so every seeded sequence is eventually periodic. Let `p` be its least positive eventual period. Sample a periodic tail far enough past the preperiod that all predecessors used by the recurrence are also in the tail. Extending this sampled period in both directions gives a function on the integers satisfying the same recurrence everywhere. Its least positive period is exactly `p`: a smaller period of the tail would be a smaller eventual period of the original sequence, and conversely.

We shall prove `p<c²` by contradiction. Henceforth assume `p>=c²`. Since `c>=3`, this implies

\[
p>2c.
\]

Let `L` be the set of losing residues in the cyclic group `G=Z/pZ`. The recurrence becomes

\[
x\in L\quad\Longleftrightarrow\quad
x-a,x-b,x-c\notin L.\tag{1}
\]

In particular, losing residues cannot differ by any move, and every residue has a losing member in its cover

\[
C(x)=\{x,x-a,x-b,x-c\}\cap L.\tag{2}
\]

The cover is nonempty, so `L` is nonempty. Because `p` is the least period, a translation preserving `L` is zero in `G`:

\[
L+\delta=L\quad\Longrightarrow\quad\delta=0\text{ in }G.\tag{3}
\]

Indeed, any nonzero representative `0<d<p` of such a translation would be a smaller positive period of the Boolean word.

## Three permutations of the losing residues

For `x in L`, the points `x+a` and `x+b` are winning. Apply (1) at `x+a+b`: exactly one of

\[
x+a+b,\qquad x+a+b-c
\]

is losing. Let `U(x)` be that point. Likewise, let `V(x)` choose the unique losing point among `x+a+c,x+a+c-b`, and let `W(x)` choose among `x+b+c,x+b+c-a`.

All three maps are permutations of `L`. For example, the two possible preimages of a point under `U` differ by `c`; both cannot be losing. Thus `U` is injective, and finiteness makes it bijective.

Define the forward-step flags `u,v,w:L->{0,1}` by

\[
\begin{aligned}
U(x)&=x+a+b-c(1-u(x)),\\
V(x)&=x+a+c-b(1-v(x)),\\
W(x)&=x+b+c-a(1-w(x)).
\end{aligned}\tag{4}
\]

A flag of 1 means the unsubtracted pair-sum destination. Formula (4) also defines canonical integer lifts on the infinite periodic losing set. We distinguish exact integer-lift equality from equality in `G` whenever necessary.

## Connectivity, without any commutation assumption

Join each losing point to its three snake successors by undirected edges. We first prove that this graph is connected.

Assign a component label to every losing point. All losing coverers of any residue `x` have the same label. If `x` itself is losing, its three predecessors are winning. Otherwise, take two losing coverers, say `x-a` and `x-b`. The back alternative for `V(x-a)` is `x+c-b`, which is the winning `c`-successor of `x-b`. Therefore

\[
V(x-a)=x+c=W(x-b).
\]

The same reasoning treats any pair of coverers. Thus define `F(x)` as the common component label of its coverers.

If `z` is losing, then

\[
F(z)=F(z+a)=F(z+b)=F(z+c)=[z].\tag{5}
\]

Also `U(z)` covers `z+a+b`, regardless of its branch. Hence

\[
F(z+a+b)=[z],\tag{6}
\]

and similarly for the other two mixed sums.

We need the double boundary `r=z+2a`.

* Suppose `r` is losing. If `U(z)=B=z+a+b-c`, then the targets of `V(B)` are `r+b` and `r`. The former is winning, so `V(B)=r`, connecting `r` to `z`. Otherwise `U(z)=B=z+a+b`. Set `R=r+b+c`. Its three predecessors are winning: `R-a=B+c`, `R-b=r+c`, and `R-c=r+b`. Thus `R` is losing. It is the forward target of both `V(B)` and `W(r)`, again connecting `r` to `z`.
* Suppose `r` is winning. Its cover cannot use `r` or `r-a=z+a`, so some covering zero is `q=r-b` or `q=r-c`. By symmetry take `q=r-b`. If `V(z)=D=z+a+c`, the targets of `W(q)` are `r+c=D+a` and `D`; the first is winning, so `W(q)=D`. If instead `V(z)=B=z+a+c-b`, then `D=z+a+c` is winning. The targets of `U(B)` are `r+c` and `r`, so `U(B)=r+c`. The targets of `W(q)` are `r+c` and `D`, so `W(q)=r+c` too. In either case `q` connects to `z`.

Therefore in all cases

\[
F(z+2a)=[z],\tag{7}
\]

and the analogous statement holds for `2b,2c`.

For arbitrary `x`, choose a losing coverer `z`. Then `x` is either `z` or one of `z+a,z+b,z+c`. Equations (5)–(7) show that

\[
F(x+a)=F(x+b)=F(x+c)=F(x).
\]

Bézout and `gcd(a,b,c)=1` imply that `a,b,c` generate `G`, so `F` is constant. The losing graph is connected, or equivalently the group generated by the permutations `U,V,W` acts transitively on `L`.

## Local squares and a finite balance identity

For the pair `U,V`, consider the input pair `(u(x),v(x))` and the output pair `(u(Vx),v(Ux))`. The complete table is

| Input | Output | Integer-lift compositions |
|---|---|---|
| `(1,1)` | `(1,1)` | both `x+2a+b+c` |
| `(0,0)` | `(0,0)` | both `x+2a` |
| `(0,0)` | `(1,1)` | `U(Vx)=x+2a+c`, `V(Ux)=x+2a+b` |
| `(1,0)` | `(1,0)` | both `x+2a+c` |
| `(1,0)` | `(0,1)` | `U(Vx)=x+2a`, `V(Ux)=x+2a+b+c` |
| `(0,1)` | `(0,1)` | both `x+2a+b` |
| `(0,1)` | `(1,0)` | `U(Vx)=x+2a+b+c`, `V(Ux)=x+2a` |

Here is a direct derivation. For two forward inputs, all three predecessors of `x+2a+b+c` are winning, so both output flags are 1. For two back inputs, the two snakes have the common back candidate `x+2a`, so their output flags agree. For the mixed input `(1,0)`, the forward candidate of `U(Vx)` and the back candidate of `V(Ux)` are the same point `x+2a+c`; hence their flags are opposite. The other mixed case is symmetric. These facts give exactly the rows displayed. They remain valid if some arithmetic residues coincide.

Since `U,V` are permutations of the finite set `L`,

\[
\sum_{x\in L}[u(Vx)+v(Ux)]
 =\sum_{x\in L}[u(x)+v(x)].\tag{8}
\]

Every row preserves the summand except `(0,0)->(1,1)`, which increases it by two. Therefore that row occurs nowhere. Equivalently, we have the closure rule

\[
x,x+a+b-c,x+a+c-b\in L
\quad\Longrightarrow\quad x+2a\in L.\tag{9}
\]

Apply the same argument to every permutation of the moves. This is where finiteness is essential; (9) is not being inferred from a finite local patch alone.

Call either of the remaining flag-swapping mixed rows a **bad square**. We shall show that a bad square forces a short period.

## A bad square forces a global pair-sum period

Suppose `(1,0)->(0,1)` occurs for `U,V` at `x`. Then all of

\[
x,\quad Ux=x+a+b,\quad Vx=x+a+c-b,\quad x+2a,\quad x+2a+b+c
\]

are losing.

First `x+2c` is winning. Otherwise apply (9) at `Vx`, with shared move `b` and other moves `a,c`. Its two back targets are `x+2c` and `x+2a`, so it would force `x+a+b+c` losing. That point is winning because it is `Ux+c`.

If `W` were back at `x`, the two-back closure for `V,W` would force `x+2c` losing. Thus `w(x)=1`. At `Vx`, the back target of `W` is `x+2c`, so `w(Vx)=1`. The two-forward `U,W` square at `x` gives `w(Ux)=1`. Finally `w(x+2a)=1`, because its forward target `x+2a+b+c` is losing.

The bad square propagates along `W`. Indeed, the two-forward `U,W` square gives `u(Wx)=1`. The `V,W` square has inputs `(0,1)`; its bad output would require `w(Vx)=0`, already excluded. Hence `v(Wx)=0`. Its new central point

\[
Wx+2a=x+2a+b+c
\]

is losing, so the original `U,V` mixed square is bad at `Wx` as well. Induction shows that `w=1` throughout the finite `W`-cycle containing `x`.

Let `H` be the union of all `W`-cycles on which `w` is identically 1. Thus `H` is nonempty. We show it is invariant under the other two snakes.

Fix such a cycle `O`. If `u=1` at one point of `O`, the two-forward square forces `u=1` at its successor. Since `O` is a finite cycle, `u` is then identically 1 on `O`; otherwise it is identically 0. When this constant is 1, every `U,W` square on `O` is the two-forward square. When it is 0, a bad mixed square would change `u` to 1 at the successor, impossible. Therefore for every `y in O`,

\[
U(Wy)=W(Uy),\qquad w(Uy)=1.
\]

Hence `U(O)` is an entire all-forward `W`-cycle. It follows that `U(H) subset H`; identically, `V(H) subset H`. These inclusions are equalities because the maps and sets are finite. Also `W(H)=H` by construction. Joint transitivity now forces `H=L`.

Thus `W` is translation by `b+c` on all losing residues. Its bijectivity yields `L+(b+c)=L`. Consequently the word has period `b+c`, so its least period satisfies `p<=b+c<2c`, contradicting our assumption. The other bad orientation follows by exchanging `b,c`; the other snake pairs follow by permuting the moves.

We conclude that, in the regime `p>2c`, every square preserves both flags. In particular,

\[
UV=VU,\quad UW=WU,\quad VW=WV,\tag{10}
\]

and each of `u,v,w` is invariant under the other two snakes. These equalities also hold for the canonical integer lifts, because the preserved flags make their two step sums identical.

## Rectangular stabilizers and an exact product formula

Let `L0,L1,L2` be the orders of `U,V,W` as permutations of the finite nonempty set `L`. We claim

\[
|L|=L_0L_1L_2.\tag{11}
\]

Write `dU,dV,dW:L->G` for their displacements from (4). Each displacement is invariant under the other two snakes, by flag invariance.

Suppose a mixed product `U^r V^s W^t` fixes one point. Since the action is abelian and transitive, it fixes every point, so it is the identity permutation. Take `R=U^r`. Because `V,W` preserve `dU`, the relation `R=(V^s W^t)^(-1)` implies that `R` preserves `dU`. It also preserves `dV,dW` by their invariance under `U`. Thus `R` preserves all three displacement labels.

Define `Delta(x)=R(x)-x` in `G`. Commutation and preservation of `dU` give

\[
\begin{aligned}
\Delta(Ux)&=R(Ux)-Ux=U(Rx)-Ux\\
&=Rx+dU(Rx)-x-dU(x)=\Delta(x).
\end{aligned}
\]

The same holds for `V,W`. Transitivity makes `Delta` a constant `delta`. Therefore `R` acts on all losing residues as a fixed translation. Bijectivity gives `L+delta=L`, and primitive-period rigidity (3) forces `delta=0`. Hence `U^r` is the identity. The same reasoning applies to `V^s` and `W^t`.

Thus every mixed stabilizer splits into three pure stabilizers. The orbit map

\[
\mathbb Z/L_0\mathbb Z\times\mathbb Z/L_1\mathbb Z\times
\mathbb Z/L_2\mathbb Z\longrightarrow L,
\qquad(r,s,t)\longmapsto U^rV^sW^t(x_0)
\]

is surjective by transitivity and injective by this splitting result. This proves (11). In particular no assumption of independent clock behavior is hidden in the product formula.

## Positive winding and the quadratic contradiction

The canonical integer steps of `V` are `a+c` and `a+c-b`, both positive and at most `a+c`. Iterating `V` for `L1` steps returns to the original residue. The sum of the positive integer steps is therefore a positive multiple of `p`, so

\[
p\le L_1(a+c).
\]

Similarly,

\[
p\le L_2(b+c).\tag{12}
\]

Independence makes `L` and `L+a` disjoint, whence

\[
2|L|\le p.\tag{13}
\]

First suppose `c!=a+b`. The two integer displacements of `U` are `a+b` and `a+b-c`. Both are nonzero and have absolute value less than `p`, because `p>2c`. Thus `U` fixes no losing residue, and in particular `L0>=2`. By (11) and (13),

\[
4L_1L_2\le 2L_0L_1L_2=2|L|\le p.
\]

Multiplying the two inequalities in (12) gives

\[
p^2\le L_1L_2(a+c)(b+c).
\]

Consequently

\[
4p^2\le p(a+c)(b+c),
\qquad
4p\le(a+c)(b+c)<4c^2,
\]

contradicting `p>=c²`.

For the additive case `c=a+b`, the back target of `U` is the source itself, so `U` is the identity and `L0=1`. Now the three translates `L,L+a,L+c` are pairwise disjoint: their pairwise differences are the moves `a,c,b`. Hence `3|L|<=p`. Using (11) and (12) instead gives

\[
3p\le(a+c)(b+c)=(2a+b)(a+2b).
\]

Finally

\[
4(2a+b)(a+2b)\le9(a+b)^2
\]

because the difference of the right and left sides is `(a-b)²`. Thus

\[
4p\le3c^2<c^2\cdot4,
\]

again contradicting `p>=c²`.

Both cases are impossible. Therefore every original seeded sequence has least positive eventual period strictly less than `c²`, exactly as Conjecture 4 states.

## Formal correspondence and limitations of the evidence

The proof uses no computational classification of triples or seeds. The numerical searches served to identify the structure, and are not premises of the argument. In particular, the finite balance identity, connectivity, and the short-period alternative are mathematical statements proved for arbitrary configurations.

`QuadraticPeriod.lean` defines the exact seeded conjecture and proves equivalence under the seed-index shift. `SeedBridge.lean` proves finite-state eventual periodicity and the exact tail/cyclic/integer equivalences. `GeneralConnected.lean`, `GeneralLocal.lean`, `GeneralFinite.lean`, and `GeneralCommutation.lean` implement connectivity, the local table, finite balance, and bad-square collapse. `GeneralSnakeProduct.lean` implements the rectangular-stabilizer argument; `GeneralCyclicBridge.lean` supplies the primitive-period rigidity from the original least eventual period; `GeneralBounds.lean` supplies winding and density. `GeneralSeeded.lean` assembles these results into `MiklosPost.conjecture4_proved : Conjecture4` and the literal paper-indexed theorem `MiklosPost.published_conjecture4_proved : PublishedConjecture4`. Both have compiled and passed an independent expanded-statement type check. The formal proof uses the already completed `AdditiveSeeded.lean` theorem in the additive branch, rather than repeating the short additive argument above.

The standard classical axioms admitted by these Lean developments are `propext`, `Classical.choice`, and `Quot.sound`. The final assembled theorem compiles without `sorry`, custom axioms, or unchecked evaluation; the independent audit confirms its exact original statement. The numerical searches are not part of the proof’s trusted premises.
