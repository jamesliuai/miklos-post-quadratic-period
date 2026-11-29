# Finite three-snake commutation, with its short-period exception

This commutation argument has been formalized in `GeneralLocal.lean`, `GeneralFinite.lean`, and `GeneralCommutation.lean`, independently audited, and incorporated into the compiled full theorem in `GeneralSeeded.lean`. For the complete proof and final statement audit, see `general_proof.md` and `final_independent_audit.md`. This document preserves the detailed commutation component and its necessary short-period exception.

Let `a,b,c` be three positive moves and let `L` be a periodic losing set in the integers, of least period `p`, satisfying

\[
n\in L\quad\Longleftrightarrow\quad n-a,n-b,n-c\notin L.
\]

Write `K=L mod p`. The argument below is valid with repetitions among the move residues; it only uses the NOR rule and finiteness. The conclusion requiring joint transitivity uses `gcd(a,b,c)=1`.

## Three permutations and the flag convention

For each `n in L`, exactly one of `n+a+b` and `n+a+b-c` is losing. Indeed, the NOR rule at `n+a+b` has its other two predecessors `n+a` and `n+b` winning. Define `U(n)` to be that losing point. Similarly define `V(n)` using `n+a+c` and `n+a+c-b`, and `W(n)` using `n+b+c` and `n+b+c-a`. These definitions commute with translation by `p` and induce maps on `K`.

Each map is injective on `K`: the two possible preimages of a point under `U` differ by `c`, and losing points cannot differ by a move. Thus all three maps are permutations of the finite set `K`.

Use the flags `u,v,w in {0,1}`, with **1 meaning the forward pair-sum step**, so

\[
 U(n)=n+a+b-c(1-u(n)),\quad
 V(n)=n+a+c-b(1-v(n)),\quad
 W(n)=n+b+c-a(1-w(n)).
\]

These equations specify integer lifts, not merely equalities modulo `p`.

## The complete local two-snake table

For `U,V`, the ordered input flags are `(u(n),v(n))`, and the ordered output flags are `(u(V(n)),v(U(n)))`. The only possibilities are

| Input | Output | Compositions |
|---|---|---|
| `(1,1)` | `(1,1)` | both `n+2a+b+c` |
| `(0,0)` | `(0,0)` | both `n+2a` |
| `(0,0)` | `(1,1)` | `U(Vn)=n+2a+c`, `V(Un)=n+2a+b` |
| `(1,0)` | `(1,0)` | both `n+2a+c` |
| `(1,0)` | `(0,1)` | `U(Vn)=n+2a`, `V(Un)=n+2a+b+c` |
| `(0,1)` | `(0,1)` | both `n+2a+b` |
| `(0,1)` | `(1,0)` | `U(Vn)=n+2a+b+c`, `V(Un)=n+2a` |

The first row follows because the two candidates `n+a+b` and `n+a+c` are losing and hence the relevant one-move successors are winning. For the other rows, the pair-complement identity at each of these two losing points identifies the output flags by the common central condition `n+2a in L`; straightforward applications of the NOR rule exclude all unlisted combinations. The same table holds under permutation of `a,b,c`.

For explicit checking, the two-back row has potential destinations `n+2a` and `n+2a+c` from `V(n)`, and `n+2a` and `n+2a+b` from `U(n)`. In the mixed `(1,0)` row, the competing destinations are `n+2a`, `n+2a+c`, and `n+2a+b+c`; the first and third are simultaneously losing exactly in the bad case. These are statements on the integer lift even when some residues coincide.

## Finite balance eliminates the two-back exceptional row

Because `U,V` are permutations,

\[
 \sum_{n\in K}(u(Vn)+v(Un))=\sum_{n\in K}(u(n)+v(n)).
\]

Every row of the local table preserves the summand, except `(0,0)->(1,1)`, which increases it by two. Consequently this exceptional row never occurs. In particular, for each permutation of the moves we have the closure rule

\[
 n,n+a+b-c,n+a+c-b\in L\quad\Longrightarrow\quad n+2a\in L.
\]

This is a genuinely finite argument; the local NOR rule alone does not force this closure on arbitrary infinite three-dimensional configurations.

## A bad mixed square forces the third map forward

Suppose the `(1,0)->(0,1)` row occurs at `n`. Then

\[
 n,\ n+a+b,\ n+a+c-b,\ n+2a,\ n+2a+b+c\in L.
\]

We prove that `W` takes its forward step at all four points `n,U(n),V(n),n+2a`.

First, `n+2c` is winning. Otherwise apply the no-two-back closure at the losing point `V(n)=n+a+c-b`, with shared move `b` and other moves `a,c`. The two back destinations are `n+2c` and `n+2a`, so it would force `n+a+b+c` losing. That point is winning because it is the `c`-successor of the losing point `U(n)=n+a+b`.

If `W` were back at `n`, then `V,W` would both be back there. Their closure (shared move `c`) would force `n+2c` losing, a contradiction. Thus `w(n)=1`.

At `V(n)`, the back destination of `W` is `n+2c`, now known winning; hence `w(V(n))=1`. At `U(n)`, apply the first row of the table to `U,W` at `n`: both initial flags are 1, so `w(U(n))=1`. Finally `w(n+2a)=1` because its forward destination `n+2a+b+c` is losing.

The other bad mixed orientation is identical after exchanging `b,c`.

## The bad square propagates along the third permutation

Continue with the same orientation. The `U,W` square at `n` has two forward inputs, so it commutes and `u(Wn)=1`. The `V,W` square has inputs `(0,1)`. Its bad output would require `w(Vn)=0`, already excluded. Therefore it commutes and `v(Wn)=0`.

Moreover `W(n+2a)=n+2a+b+c` is losing, so the central point `Wn+2a` is losing. The local table now shows that the original bad `(1,0)->(0,1)` square occurs at `Wn` as well. Induction proves this at every nonnegative iterate of `W`; in particular `w=1` throughout the entire finite `W`-cycle containing `n`.

## The union of forward cycles is invariant

Let `H` be the union of those cycles of the permutation `W` on which `w` is identically 1. A bad `U,V` square makes `H` nonempty by the preceding paragraph.

Fix any `W`-cycle `O` contained in `H`. If `u` equals 1 at a point of `O`, the two-forward row for `U,W` forces `u` to equal 1 at its successor. Since `O` is a finite cycle, `u` is then 1 throughout `O`. Otherwise `u` is 0 throughout `O`. Thus `u` is constant on `O`.

If that constant is 1, every `U,W` square based on `O` is the two-forward square. If it is 0, a bad mixed square would change `u` to 1 at the next `W`-point, contrary to constancy. Hence in either case

\[
 U(Wx)=W(Ux),\qquad w(Ux)=1\quad(x\in O).
\]

It follows that `U(O)` is an entire `W`-cycle on which `w=1`; therefore `U(H) subset H`. The identical argument gives `V(H) subset H`. Also `W(H)=H` by definition. Since the three maps are finite permutations, these inclusions also give invariance under their inverses.

The separately proved losing-graph connectivity theorem says that `U,V,W` act jointly transitively when `gcd(a,b,c)=1`. Therefore nonempty `H` is all of `K`.

## Consequence for long primitive cycles

If there is any bad mixed `U,V` square, the preceding argument gives `w=1` on all losing points. Thus `W` is everywhere translation by `b+c`, and its bijectivity gives

\[
 L+(b+c)=L.
\]

The whole Boolean word has period `b+c`, and its least period satisfies `p<=b+c`. The analogous statements hold for the other pairs.

Consequently, if `p>2c` and `0<a<b<c`, every pair has only the flag-preserving rows. All three integer lifts commute, and each flag is invariant under the other two permutations. This is the precise statement needed in the hypothetical counterexample regime `p>=c^2` (where `c>=3`).

The restriction is necessary: for moves `{1,3,8}`, the primitive word `01011110101` has period 11, and the lifted `U,V` compositions differ by 11. Its third map is uniformly forward, exactly as the theorem predicts. Confusing quotient commutation with lifted commutation would invalidate the long-period argument.
