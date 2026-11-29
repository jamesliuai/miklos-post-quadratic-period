# A quadratic bound for the exact-cover subclass

This is a proof of a proper subclass of Conjecture 4, not a proof of the original conjecture.

Let `0<a<b<c`, with `gcd(a,b,c)=1`, and let `z: Z → {0,1}` be the losing-position indicator of a periodic solution of the subtraction recurrence. Thus, with `A={a,b,c}`,

\[
z(n)=1\quad\Longleftrightarrow\quad z(n-a)=z(n-b)=z(n-c)=0.
\]

Write `p` for the least positive period. Assume in addition that the four translates form an exact cover:

\[
z(n)+z(n-a)+z(n-b)+z(n-c)=1 \qquad(n\in\mathbb Z). \tag{1}
\]

We prove `p<c²`.

## The finite Fourier reduction

Set

\[
g_1=\gcd(a,c-b),\qquad
 g_2=\gcd(b,c-a),\qquad
 g_3=\gcd(c,b-a),\qquad
 L=2\operatorname{lcm}(g_1,g_2,g_3).
\]

All three gcd arguments are positive. We first show that `L` is a period of `z`.

For a complex `p`th root of unity `u`, define the Fourier coefficient

\[
\widehat z(u)=\sum_{n=0}^{p-1}z(n)u^{-n}.
\]

Multiplying (1) by `u^{-n}` and summing over a complete period gives, for `u≠1`,

\[
(1+u^{-a}+u^{-b}+u^{-c})\widehat z(u)=0. \tag{2}
\]

If this coefficient is nonzero, put `v=u^{-1}`. Then `v` is a root of unity and

\[
1+v^a+v^b+v^c=0. \tag{3}
\]

We use a simple algebraic fact: if complex numbers `x,y,t` have absolute value one and `1+x+y+t=0`, then at least one of `x,y,t` equals `-1`. Indeed, complex conjugation and multiplication by `xyt` give

\[
xyt+yt+xt+xy=0,
\]

because each number times its conjugate is one. Adding this identity to `1+x+y+t=0` yields

\[
(1+x)(1+y)(1+t)=0.
\]

Since the complex numbers form a field, one factor vanishes. The other two of the four summands must then be negatives of one another.

Apply this to (3). There are three possibilities:

1. `v^a=-1` and `v^(c-b)=-1`;
2. `v^b=-1` and `v^(c-a)=-1`;
3. `v^c=-1` and `v^(b-a)=-1`.

In the first case, the order of `v` divides both `2a` and `2(c-b)`, hence divides `2g₁`. The other two cases give the corresponding divisibility by `2g₂` or `2g₃`. Therefore every nonconstant Fourier character with nonzero coefficient has order dividing `L`. The constant character has order one and also satisfies this condition. Translation by `L` consequently fixes every nonzero Fourier component. Fourier inversion on the finite cyclic group proves `z(n+L)=z(n)` for all `n`. Thus `p≤L` (and in fact `p|L`).

## Bounding L

The integers `g₁,g₂,g₃` are pairwise coprime. For example, a common divisor of `g₁` and `g₂` divides `a,b,c-b`, hence divides `a,b,c`; similarly, a common divisor of `g₁` and `g₃` divides `a,c,c-b`, and a common divisor of `g₂` and `g₃` divides `b,c,c-a`. Each such divisor is one. Therefore

\[
L=2g_1g_2g_3. \tag{4}
\]

First suppose `d=c-a-b≠0`, where `d` is an integer. Then

\[
g_1=\gcd(a,|d|),\qquad g_2=\gcd(b,|d|).
\]

Both divide `|d|`, and they are coprime, so `g₁g₂≤|d|`. Also `g₃≤b-a`. Put `x=|d|` and `y=b-a`. Both are positive and

\[
x+y=
\begin{cases}
c-2a,&d>0,\\
2b-c,&d<0,
\end{cases}
\quad\text{so}\quad x+y<c.
\]

Using (4) and `4xy≤(x+y)²`,

\[
p\le L\le2xy\le\frac{(x+y)^2}{2}<\frac{c^2}{2}<c^2.
\]

Now suppose `d=0`, so `c=a+b`. Coprimality of the triple gives `gcd(a,b)=1`. Hence

\[
g_1=a,\qquad g_2=b,\qquad
 g_3=\gcd(a+b,b-a)\mid 2.
\]

It follows that

\[
p\le L=2abg_3\le4ab<(a+b)^2=c^2,
\]

where strictness uses `a<b`, since `(a+b)²-4ab=(b-a)²>0`. This completes the subclass proof.

## Consequence for counterexample searches

Every cyclic solution of the original recurrence satisfies

\[
z(n)+z(n-a)+z(n-b)+z(n-c)\ge1.
\]

Consequently its losing-position density is at least `1/4`. If that density is exactly `1/4`, summing the inequalities over one period yields equality in each of them, so (1) holds. Conversely (1) immediately gives density `1/4`.

Thus an exact counterexample to Conjecture 4 must have losing-position density **strictly greater than one quarter**. Equivalently, some winning position must be reachable by at least two of the three moves from losing positions. The exact-cover subclass cannot contain a counterexample, so search strategies restricted to disjoint translates or perfect tilings necessarily miss any counterexample.

This argument is an independent deduction from the recurrence in Miklós–Post, https://arxiv.org/html/2312.02426. Its additional exact-cover hypothesis is explicit and has not been substituted into the original conjecture.
