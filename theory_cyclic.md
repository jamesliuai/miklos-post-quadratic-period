# Cyclic characterization and arithmetic obstruction

Status: proved reductions and an obstruction to one proposed construction, not a resolution of Conjecture 4.

## Exact conjecture and cyclic witnesses

Fix positive integers `a < b < c`, with `gcd(a,b,c)=1`. A seed specifies the Boolean values on `[-c,-1]`, and for every `n >= 0` the recurrence is

\[
w(n)=1-w(n-a)w(n-b)w(n-c).
\]

The original statement requires the **least eventual period**, for every seed, to be strictly less than `c^2`. Thus a counterexample may have period equal to `c^2`; replacing strict inequality by a non-strict bound changes the conjecture.

For a candidate positive period `p`, introduce `p` Boolean variables `z_i=1-w_i`, with all subscripts interpreted modulo `p`. The exact local constraints are

\[
(\neg z_i\lor\neg z_{i-a})\land
(\neg z_i\lor\neg z_{i-b})\land
(\neg z_i\lor\neg z_{i-c})\land
(z_i\lor z_{i-a}\lor z_{i-b}\lor z_{i-c}).
\]

These constraints say that the set `Z={i:z_i=1}` is independent in the circulant with edge offsets `a,b,c`, and that every vertex outside `Z` is in `Z+a`, `Z+b`, or `Z+c`. Equivalently

\[
Z\cap(Z+A)=\varnothing,\qquad Z\cup(Z+A)=\mathbb Z/p\mathbb Z.
\]

This is a kernel if the directed edges are oriented from `i` to `i-a`, `i-b`, and `i-c`; specifying orientation matters because domination is one-sided. It is an independent dominating set in the underlying graph only as a necessary condition, not an equivalent one.

A primitive cyclic solution with `p >= c^2` is exactly a counterexample. The seed is `S_j=w((j-c) mod p)` for `0 <= j < c`. Induction on nonnegative time proves that its entire future is the cyclic word. Primitivity means no smaller positive translation fixes that word. Such a word has least eventual period exactly `p`: if its future has eventual period `q`, fix any integer `t` and choose `k` large enough that both `t+kp` and `t+kp+q` are beyond the eventual-period threshold. Periodicity then gives `w(t)=w(t+q)`, so `q` is a global period and primitivity gives `p <= q`.

Conversely, a seeded sequence with least eventual period `p` yields a cyclic solution by taking a block beginning at time `N+c` where eventual periodicity already holds at `N`. Every recurrence predecessor then lies at or beyond `N`. If this cyclic word had a smaller period, the original sequence would eventually have that period too. Thus it is primitive.

For SAT, exact primitivity can be enforced by requiring, for each prime divisor `ell` of `p`, at least one inequality `z_i != z_(i+p/ell)`. This is sufficient because every proper divisor of `p` divides `p/ell` for at least one prime `ell|p`. More generally if a word has period `q` that is not assumed to divide `p`, then it also has period `gcd(p,q)`, by the subgroup of cyclic translations; so restricting the primitivity checks to divisors loses nothing.

## Why unchanged Theorem 23 words cannot acquire a coprime move set

Let `n >= 2`, `b=4n-1`, and use the interleaving construction from Theorem 23 (HTML Theorem 6.2). The lane indexed by `i=0,...,n-1` has period

\[
P_i=2(i+1)b+1,
\]

and contains at least one losing position. Let `W` denote its bi-infinite periodic interleaving, `W(nm+i)=u_i(m)`. We prove that every admissible subtraction offset for `W` is divisible by `n`.

First, two lanes with coprime periods cannot be connected by an admissible subtraction offset: any fixed phase shift between the lanes still permits their selected zero positions to coincide by the Chinese remainder theorem. That would give two zeros whose index difference is the offset, violating independence.

Now fix an offset `s` not divisible by `n`, and put `r=min(s mod n,n-(s mod n))`, so `1 <= r <= n/2`. The lane permutation induced by adding `s` connects pairs separated by `r`, possibly with reversed orientation and a fixed temporal shift. For `0 <= i < n-r`,

\[
\gcd(P_i,P_{i+r})=\gcd(P_i,2br)=\gcd(P_i,r),
\]

because `gcd(P_i,2b)=1`. Among any `r` consecutive values of `i`, at least one makes `P_i` coprime to `r`: for each prime `q|r`, if `q|2b` then `P_i=1 mod q`; otherwise exactly one residue of `i mod q` is excluded, and one can choose an allowed residue. The Chinese remainder theorem produces an allowed `i mod rad(r)`, hence an allowed `i mod r`. There are at least `r` candidate indices because `n-r >= r`. Consequently some pair linked by the offset has coprime periods. The preceding argument rules out the offset.

Thus for these specific words, merely replacing a move by another valid extension, or choosing a different covering triple of extensions, cannot remove the common factor `n`. A successful perturbation must change the periodic word itself.

## Relabeling obstruction

For any period `p`, multiplication of indices by a unit `u mod p` sends offsets to `uA mod p` and preserves cyclic solutions and primitivity. However,

\[
\gcd(p,a,b,c)=\gcd(p,ua,ub,uc).
\]

In particular, if every move and the period are divisible by `n>1`, every integer representative of every transformed move is still divisible by `n`. Therefore this direct cyclic automorphism cannot turn the known noncoprime examples into counterexamples to the coprime conjecture.

The stronger extension obstruction above does not require assuming the displayed interleaving period is least or that it is divisible by `n`; it uses the actual lane sequences and their periods.

## Source

Miklós and Post, *Superpolynomial period lengths of the winning positions in the subtraction game*, arXiv:2312.02426, https://arxiv.org/html/2312.02426, Sections 2.1, 6, 7. The reductions and obstructions above are independent derivations from its recurrence and construction.


## Shared-factor lane search

To test whether the CRT obstruction could be bypassed using other source cycles, `inverse_lanes.cpp` sampled 1,000 seeds for each odd `b` from 27 through 125 in `{1,b,b+1}`. It detected cycles by exact 128-bit state equality, reconstructed their words, and canonicalized rotations. For each pair with periods `p0,p1`, shared divisor `d=gcd(p0,p1)>1`, and `2*lcm(p0,p1) >= [2(b+1)]^2`, it projected each zero set modulo `d` and checked every relative phase for disjointness. This is a necessary condition for any odd admissible move of the interleaving, by CRT. Across 3,722,937 qualifying sampled pairs, none had disjoint projections. This is a finite negative search result, not a proof of general rigidity. The run is reproducible as `clang++ -std=c++17 -O3 inverse_lanes.cpp -o inverse_lanes && ./inverse_lanes 1000` and the recorded output is `results/inverse_lanes.log`.

A second search in `inverse_general.cpp` sampled 300 seeds for each primitive triple `{a,2a+q,3a+q+delta}` with `a` in `{3,5,7,11,13,17,23,29,31,37}`, `q` in `{1,3,5,7,9}`, and `delta` in `{-2,-1,0,1,2}`, retaining maximum move at most 126. It screened 293,946 qualifying shared-factor pairs and again found no compatible zero projections. Its log is `results/inverse_general.log`; this search also explicitly aborts with a witness if a sampled source cycle itself violates the quadratic bound. No such witness was reported.

## Toggle interpretation when c=a+b

For a cyclic solution with `c=a+b`, store the last `c` losing bits at ring positions modulo `c`. The ring graph joins positions differing by `a`; because `b=c-a`, these are precisely the two predecessor-neighbor positions. On a state that is an independent set of this graph, the recurrence changes the bit at the next updated position according to

`new = (1-old) * (1-neighbor1) * (1-neighbor2)`.

This is the usual independent-set toggle: an occupied vertex is removed, an unoccupied vertex with empty neighbors is inserted, and an unoccupied vertex with an occupied neighbor stays empty. Each toggle preserves independent sets and is an involution. The recurrence's sweep through positions is thus a product of independent-set toggles. The graph has `gcd(a,c)` connected components; in the coprime case it is one cycle. This gives a structural explanation for the independent residue-class clocks in scaled constructions. It is only a reduction, not a period bound for the toggle dynamics. For arbitrary initial seeds the graph-independent-set condition need not hold initially; the interpretation here applies directly to valid cyclic words, where pairwise zero exclusion supplies it.
