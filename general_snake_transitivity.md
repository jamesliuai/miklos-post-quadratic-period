# Connectivity of the three-snake graph in three dimensions

This is the mathematical proof of the connectivity input used in `general_snake_product.md`, now kernel checked in `GeneralConnected.lean`. It makes no commutation assumption. The separate large-period commutation input is proved in `general_commutation.md`; the full original conjecture is compiled in `GeneralSeeded.lean`.

Let `e1,e2,e3` be the coordinate basis of `Z³`. Let `Z` be a set of lattice points such that

1. a zero has no zero neighbor one positive unit step away;
2. every point x has a covering zero in
   `C(x)={x,x-e1,x-e2,x-e3} intersect Z`;
3. equivalently, `x in Z` exactly when all three negative unit neighbors are outside Z.

For distinct indices i,j,k define `Uij(z)` as the unique zero among

\[
z+e_i+e_j,\qquad z+e_i+e_j-e_k.
\]

Existence and uniqueness follow by applying the recurrence at the first point: its i- and j-predecessors are the forbidden neighbors of z, so the first point is a zero exactly when the second is not.

Join every z to its three U-successors by undirected edges. We prove this graph is connected.

## Covering zeros have one component label

If x itself is zero, all three other members of C(x) are forbidden. Otherwise any two covering zeros have the form

\[
u=x-e_i,\qquad v=x-e_j.
\]

For the remaining index k, the alternate target of `Uik(u)` is `v+ek`, which is forbidden. Therefore

\[
U_{ik}(u)=x+e_k.
\]

Similarly `Ujk(v)=x+ek`. Thus any two covering zeros merge after one snake step and belong to the same component. Let F(x) be this well-defined component label.

Every zero z covers itself and its three positive unit neighbors, so their labels all equal `[z]`.

## Mixed boundary

For distinct i,j,k, `Uij(z)` is either `z+ei+ej` or that point minus ek. In either case it covers `z+ei+ej`. Consequently

\[
F(z+e_i+e_j)=[z].
\]

## Double boundary: r=z+2ei is a zero

Fix distinct i,j,k and suppose r is zero.

If `Uij(z)=z+ei+ej-ek`, call this point B. The two possible targets of `Uik(B)` are `r+ej` and r. The former is forbidden by r, so `Uik(B)=r`. Hence r is connected to z.

The same argument with j,k interchanged handles the case where `Uik(z)` uses its subtracted target.

It remains that both use their unsubtracted targets:

\[
B=z+e_i+e_j,\qquad D=z+e_i+e_k.
\]

Set `R=r+ej+ek`. The alternate target of `Uik(B)` is `r+ek`, forbidden by r, so `Uik(B)=R`. The alternate target of `Ujk(r)` is `z+ei+ej+ek=B+ek`, forbidden by B, so `Ujk(r)=R`. Therefore r and B, and hence r and z, belong to the same component.

## Double boundary: r=z+2ei is not a zero

The cover of r cannot use r or `r-ei=z+ei`. It therefore supplies a zero at `q=r-ej` or at `r-ek`. By symmetry consider `q=r-ej`.

If `Uik(z)=B=z+ei+ek` uses its unsubtracted target, the targets of `Ujk(q)` are `r+ek=B+ei` and B. The former is forbidden by B, so `Ujk(q)=B`, connecting q to z.

Otherwise

\[
U_{ik}(z)=B=z+e_i+e_k-e_j.
\]

Then `D=z+ei+ek` is a nonzero by uniqueness. The targets of `Uij(B)` are `r+ek` and r; since r is not a zero, `Uij(B)=r+ek`. The targets of `Ujk(q)` are `r+ek` and D; since D is not a zero, `Ujk(q)=r+ek`. Again q connects to B and then to z.

Thus every covering zero needed at r belongs to `[z]`, and in all cases

\[
F(z+2e_i)=[z].
\]

## Global connectivity

For arbitrary x, choose a covering zero z. Either x=z or `x=z+ej` for some j. For every i, `x+ei` is respectively a unit, a mixed boundary, or a double boundary point of z. All such points have label `[z]`. Hence

\[
F(x+e_i)=F(x)\quad\text{for each }i.
\]

The full integer lattice is connected by these unit steps. Therefore F is constant, proving that the full lifted zero graph is connected.

## Consequence for the original subtraction recurrence

Given an integer periodic winning sequence for moves `{a,b,c}`, lift it by declaring `(x,y,z)` a zero exactly when `w(ax+by+cz)=0`. The recurrence gives precisely the three-dimensional conditions above, and every lifted snake edge projects to its corresponding integer snake edge.

If `gcd(a,b,c)=1`, Bézout makes the projection onto every integer surjective. Thus every losing residue modulo p has a lifted losing representative, and a path between representatives projects to a path between the residues. The finite three-snake graph is therefore connected. Since its three snake maps are permutations, this is joint transitivity of the group they generate.

No pairwise-coprimality condition, assumption of commutation, or experimental regularity is used in this connectivity proof.
