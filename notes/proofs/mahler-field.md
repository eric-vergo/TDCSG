# The coefficient field determines the first missed Mahler chain

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At base $512=2^9$ the modes $1+9j$ first miss a nonzero chain at four
different degrees. Write $z=\exp(-2\pi i/9)$ and $\omega=z^3$.

| Coefficient field | Distinct conjugates of $z$ | First failure |
|---|---:|---:|
| $\mathbb C$ | 1 | 2 |
| $\mathbb R$ | 2 | 4 |
| $\mathbb Q(\omega)$ | 3 | 8 |
| $\mathbb Q$ | 6 | 64 |

Over $E=\mathbb Q(\omega)$ the modes $1,10,19,28$ recover every positive
chain total through degree seven. Yet $X^8-\omega X$ has total one on
the chain starting at eight and vanishes in the samples for every integer
$j$. Adding the row $4+9j$ gives no new conjugates. The
[public examples](../../scripts/continuation/MahlerField.lean) prove the four thresholds
in `separation`, the four-sample result in `recover` and the obstruction and
overlap in `missed` and `redundant`.

## Exact test

Let $K$ be any field with a specified embedding into $\mathbb C$. Take
$b=a^h$ with integers $a\ge2$ and $h>0$. In each row $(k,d)$ of a finite
menu take $k\ge0$, $d>0$, $g=\gcd(h,d)$ and assume that $a$ is not a
$q$th power for any prime $q\mid d/g$. For $p\in K[X]$ of degree at most $D$ with
$p(0)=0$, use the embedded coefficients in
$$
R_p(t)=\frac1{\log b}\sum_{n>0}p_n\exp(-2\pi i t\log n/\log b),
\qquad H_p(m)=\sum_{j\ge0}p_{mb^j}\quad(m>0,\ b\nmid m).
$$
Sample $t=k+dj$ for $0\le j<(h/g)(D-\lfloor D/a\rfloor)$ on each row.
Collect the indices $k+dj\bmod h$ for one period $0\le j<h/g$ on each
row into $I$. Put $u=\exp(-2\pi i/h)$. Count each index $0\le r<h$ once
if $u^r$ has the same minimal polynomial over $K$ as some $u^i$ for $i\in I$.
Call the count $C$.

**The samples determine all positive chain totals exactly when**
$$
C=h\quad\text{or}\quad D<a^C.
$$
The [Lean criterion](../../TDCSG/Continuation/MahlerField.lean) is
`Phase.Relative.orbit_iff`, with pairwise recovery in `total_eq_of_samples`.
The restriction to algebraic integers in $K$ has exactly the same cutoff
by `integral_iff`.

## Proof

Take the product $A$ of the distinct minimal polynomials. Each factor
divides $Y^h-1$ and splits into precisely the linear factors indexed by its
conjugacy class. The classes are disjoint, so $\deg A=C$.
See [`map_annihilator` and `degree_annihilator`](../../TDCSG/Continuation/MahlerFieldRoots.lean).
For a single observed index $i$, `card_singleton` gives $C=[K(u^i):K]$.
When $K\subseteq\mathbb Q(u^i)$, `card_mul_degree` gives
$C[K:\mathbb Q]=\varphi(h/\gcd(h,i))$. In the example,
$\mathbb Q\subsetneq E\subsetneq\mathbb Q(z)$ has successive degrees
two and three. Hence the cubic $Y^3-\omega$ is the minimal polynomial of $z$.

By [phase interpolation](mahler-phase.md) a zero sample vector forces
each block $\sum_{r<h} H_p(ma^r)Y^r$ for $1\le m\le D$, $a\nmid m$,
to vanish on the observed phases. The block coefficients lie in the
embedded field. Consequently the same zeros hold throughout the conjugacy
classes, and divisibility by $A$ is equivalent to invisibility
(`tests_iff_dvd`). A nonzero block requires $C<h$ and $ma^C\le D$.

Conversely, for $C<h$, `obstruction` sends $A=\sum A_rY^r$ to
$\sum A_r X^{a^r}$ in $K[X]$. Its coefficients are algebraic integers
because the roots are roots of unity. The top exponent $a^C<b$ starts
a chain with total one. The sample on any row is $A(u^{k+dj})/\log b=0$.
The theorem `blind` proves all these assertions for this specific
polynomial, even for negative $j$ and without the stride hypothesis.

## Scope and comparisons

The finite-field analogue in cyclic coding takes the union of cyclotomic
cosets to describe the zeros of a generator polynomial. See
[Entanglement-Assisted Quantum Codes from Cyclic Codes, §2](https://www.mdpi.com/1099-4300/25/1/37).
Here the coefficient field has characteristic zero and the geometric
exponents turn the conjugate count into the degree $a^C$. The proof uses
no coding theorem.

The sample lengths suffice. Their minimality, noise tolerance and effective
computation of minimal polynomials for an arbitrary embedding remain open
here. These results concern chain totals only. The
[value theorem](holonomy-mahler-value.md) retains its rational hypotheses.
For [whole-row distance](mahler-distance.md), removing an entire
progression has a cost dictated by the remaining conjugacy classes.
The rows at one and four above provide a control where losing either
row preserves the count.
