# What one calibrated entry misses

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Even with known labels and probability conservation, one fixed
ordinary entry at $q=1/2$ can identify two different stride laws as
equal.** We give examples at 2716 and 3783 and a lift to every multiple.
For a *paired* character reading, in contrast, a first difference at
$p$ gives a gap between $q^p/16$ and $2q^p$ for $0<q\le1/2$.
The same bounds hold for the calibrated Euclidean operator.
With the labels removed, even a first difference fixed at seven
allows the best matching distance to tend to zero at one half.

[Lean](../../TDCSG/Continuation/EntryCollision.lean) checks the general
shift criterion, both examples, their spectral distinction and the
paired and operator bounds. The lift to multiples, Dirichlet zero
analysis and unordered matching results below are written proofs.
The [replay](../../scripts/continuation/EntryCollision.lean) separates exact finite
checks from floating-point controls.

## Measurements

As in [Stable stride spectra](holonomy-stable-stride.md), write
$U=(\mathbb Z/N)^\times$ and require $B_{ij}=B_iB_j$ with
$B_u f(x)=f(xu)$ for $u\in U$. Strides are residues, including zero.
For a stochastic law the row $B_j(x,y)=(B_j\mathbf1_y)(x)$ has
nonnegative entries of sum one. The observation is
$$
 W_B(q)(1,w)=\frac{\sum_{j=1}^N B_j(1,w)q^j}{1-q^N}.
$$
This is a periodic ordinary generating function. It is distinct from
the Dirichlet series $\sum_{j\ge1}B_j(1,w)j^{-s}$ and from the
eigenvalue on a specified character vector. Throughout a comparison
we keep the level, calibration $(1,w)$ and setting fixed.

## A shift by whole auxiliary periods

Take $N=dpr$, where $p,r$ are distinct primes coprime to $d$.
Assume $0<k<r$, $d\mid k$ and $(k,pr)=1$. Take any unit $w$
with $w\equiv-k\bmod p$ and $w\equiv k\bmod r$.
Use the three Chinese remainder coordinates on $U$.

* On each coordinate multiply by the stride if it is a unit there.
  Otherwise replace the label by an independent uniform unit.
* In law $B$ also randomize the $d$ coordinate at multiples of $r$.
  In law $C$ instead do so at multiples of $p$.

Multiplication retains a coordinate precisely when both factors
retain it. On the lost coordinates uniform averaging absorbs
translations on either side and is idempotent. Tensoring gives
composition and preserves row sums and nonnegativity. In particular
the nonunit two modulo four causes complete loss on that coordinate.
[Law](../../TDCSG/Continuation/EntryCollisionLaw.lean) checks
the tensor, its relabelling and its complex linear action.
[CRT](../../TDCSG/Continuation/EntryCollisionCRT.lean) identifies the
unit basis, proves the regular action and computes the selected entry.

Write $D_j=(B_j-C_j)(1,w)$ and
$$
 t(j)=\mathbf1_{(j,d)=1}
   \left(\mathbf1_{j\equiv w\bmod d}-1/\varphi(d)\right).
$$
Then
$$
 D_j =
 \frac{t(j)}{p-1}\mathbf1_{p\mid j,\ j\equiv w\bmod r}
 -\frac{t(j)}{r-1}\mathbf1_{r\mid j,\ j\equiv w\bmod p}.
$$
Indeed only loss of exactly one of the two prime factors can
distinguish the gates. Its uniform probability is the reciprocal
of its unit count. The other prime factor must hit the prescribed
unit. This explains both signs.

In $1,\ldots,N$, translation by $k$ takes the second progression
onto the first. The last multiple of $r$ in the second is at most
$N-r$. A member of the first at most $k$ would equal $k$, excluded
by $p\nmid k$. The contrast is periodic modulo $d$, so
$$
 \sum_{j=1}^N D_j q^j=
 \left(\frac{q^k}{p-1}-\frac1{r-1}\right)
 \sum_{\substack{1\le j\le N\\r\mid j,\ j\equiv w\bmod p}}t(j)q^j.
$$
If $\varphi(d)>1$ then some $t(j)\ne0$ in the second progression,
by imposing $j\equiv w\bmod d$ as well. This proves a collision
whenever $q^k(r-1)=p-1$. In particular, at reduced $q=a/b$ the
prime pair has form $p=1+c a^k$, $r=1+c b^k$ for an integer $c>0$.
This is a sufficient construction. We do not assume a simultaneous
prime theorem. The [shift proof](../../TDCSG/Continuation/EntryCollisionShift.lean)
and **collision_of_shift** allow arbitrary auxiliary $d$ and ask for
a concrete nonzero witness.

For the following exact tests $w\equiv1\bmod d$. With $m=\varphi(N)$
these are all nonzero differences in one period.

| $d,p,r,k$ | $N$ | $w$ | $m$ | $(j,mD_j)$ |
|---|---:|---:|---:|---|
| $4,7,97,4$ | 2716 | 101 | 1152 | $(1067,6),(1071,-96),(2425,-6),(2429,96)$ |
| $3,13,97,3$ | 3783 | 2428 | 2304 | $(1843,-12),(1846,96),(3104,12),(3107,-96)$ |

An exact search in this construction through $N=3783$ gives just
these parameter quadruples. It suffices to consider $3\le k\le11$
since $d\ge3$, $d\mid k$ and $r\ge2^k+1$. This does not exclude
other stochastic constructions below 2716. The initial attempt with
just $p,r$ and zero operators on one prime loses probability mass.
The extra coordinate replaces that loss by a centred difference of
two probability laws.

**Every multiple (written).** Let $N\mid L$ and reduce units by
$\pi:U_L\to U_N$. This map is onto by the Chinese remainder theorem.
Let $I$ pull functions back by $\pi$ and let $P$ average uniformly
on each fibre of size $h$. Then $PI=1$. Use true translations on
units of level $L$ and $IB_{j\bmod N}P$ on all nonunits. Both maps
intertwine translation with translation by the reduced unit, so
these prescriptions compose, including mixed products. They preserve
probabilities. For any lift of $w$ the difference at every stride is
$D_j/h$, including units where both differences vanish. Thus both the
ordinary collision and its entire sequence of scaled coefficients
persist. This also works when $L$ and $N$ have exactly the same primes.

## One simple Dirichlet collision per example (written)

In each row of the table put $j$ equal to its first index and $a$ equal
to the distance to the third. Up to a nonzero constant the ordinary
difference at $q=e^{-t}$ is
$$
 K(t)=\frac{e^{-jt}(1-e^{-at})(2^k e^{-kt}-1)}{1-e^{-Nt}}.
$$
It has a unique simple zero at $t_0=\log2$, is positive before the
zero and negative afterwards. The means agree, as do the zero-stride
entries. The common mean is $1/m$ by the exact block sums. The
ordinary difference is bounded at $t=0$.

For $s>1$ the corresponding Dirichlet difference, with the same
constant removed, is $F(s)=2^k A_{j+k}(s)-A_j(s)$ where
$$
 A_b(s)=\sum_{l\ge0}\big((b+lN)^{-s}-(b+a+lN)^{-s}\big).
$$
The Mellin integral of $K$ gives $\Gamma(s)F(s)$ there and continues
it to $\Re s>0$ by boundedness at zero and exponential decay at infinity.
This subtracts the common pole. The derivative of
$t_0^{-s}\Gamma(s)F(s)$ has integrand
$t_0^{-s}t^{s-1}\log(t/t_0)K(t)$, strictly negative off $t_0$.
Differentiation follows by the same bounds with a logarithmic factor
on compact subintervals. Thus there is at most one positive real zero
and any zero is simple.

Since $0<a<N$, telescoping bounds $A_b$ strictly between
$b^{-s}-(b+a)^{-s}$ and $b^{-s}$. The replay checks by integer
cross multiplication that the lower bound on $2^k A_{j+k}$ exceeds
the upper bound on $A_j$ at the left endpoints below, with reversed
strict bounds at the right endpoints.

| $N$ | $j,a,k$ | Unique positive real zero |
|---|---|---|
| 2716 | $1067,1358,4$ | $(740,741)$ |
| 3783 | $1843,1261,3$ | $(1278,1279)$ |

Thus even one positive real Dirichlet value can tie, but adding the
derivative always separates these pairs. At one compare regular parts
after subtracting the identical singular term. This is a two-candidate
test, distinct from [general jet recovery](holonomy-real-jet.md).

## Paired line and operator bounds

Let $b_n,c_n$ be eigenvalues on the same unit character line of
two complex extensions. They are completely multiplicative. At
each stride they are zero or a common unit phase, by the stable
lift formula. Thus $|b_n-c_n|\le1$. The first differing positive
index $p$ must be prime by multiplicativity, and divides $N$ by
the prescribed unit action. Write $D=\sum_{n\ge1}(b_n-c_n)q^n$.
For $0<q\le1/2$ the upper bound is $2q^p$. For odd $p$ the rows
agree at $p+1=2((p+1)/2)$, so the remaining tail after division
by $q^p$ costs at most $2q^2\le1/2$.

For $p=2$ orient the difference with $b_2=z$, $|z|=1$, $c_2=0$.
Put $b_3=u$, $c_3=v$ and $R=|1+q^2 z|\ge1-q^2$.
Group the contributions at $2,4$ and $3,6$ after removing $q^2$.
The first group has modulus $R$. The second is
$q(u-v)+q^4zu$. If $u=0$ or $u=v$ it costs at most $q$.
Otherwise $v=0$ and its modulus is at most
$$
 q|1+q^3 z|\le q(1-q)+q^2 R
$$
by writing $1+q^3z=(1-q)+q(1+q^2z)$. In all cases the two groups
together have modulus at least $1-q-q^2\ge1/4$. Stride five costs
at most $1/8$ and strides seven onward at most $2q^5\le1/16$.
Consequently
$$
 q^p/16\le |D|\le2q^p .
$$
A geometric tail alone gives zero at the dyadic endpoint.
[The sixth term](../../TDCSG/Continuation/EntryCollisionTwo.lean)
and [paired_gap](../../TDCSG/Continuation/EntryCollisionGap.lean)
check this argument. In the formal statement $q$ is rational, in line
with the public spectrum interface. The argument works for real $q$.

The characters are orthogonal in the Euclidean unit coordinates.
Hence the operator norm of $W_B-W_C$ equals the maximum of the
paired differences. Take $p$ now to be the first differing operator
index. At least one line first differs there and none differ earlier.
This gives the very same bounds. [operator_gap](../../TDCSG/Continuation/EntryCollisionNorm.lean)
uses the Euclidean norm explicitly, as the default function norm would
measure a different quantity.

## Unordered readings (written)

Measure two unordered spectra by the minimum, over bijections,
of the largest absolute difference of matched eigenvalues.
At fixed $N$ exact equality still forces identical laws by
[spectrum recovery](holonomy-stable-stride.md). That theorem does
not require approximate matching to preserve the character labels.

**An exact change of partners.** At twelve use the ordinary independent
averages on factors four and three. Compare with the extra loss of four
at multiples of three. Only the sign modulo four changes. Write the
characters in the order principal, sign modulo three, sign modulo four,
product. At $q=1/2$ the spectra in this order, multiplied by 4095, are
$$
 (4095,1170,1638,1890),\qquad (4095,1170,2142,1890).
$$
The paired cost is 504 in these units. Matching the last two across
the labels costs 252, optimal by the distance from 1638 to the second
set. The replay checks all 24 assignments.

**Arbitrarily large loss of resolution.** Let $\ell>11$ be prime
and $N=28\ell$. On all units use translations. On all even strides
and all multiples of $\ell$ average over the whole group. At remaining
multiples of seven, one law averages over the whole group, the other
randomizes the $7,\ell$ factors but retains the translation modulo four.
These prescriptions compose by the same loss rule. They differ only
on the lifted sign $\chi_4$ modulo four. The first differing stride
is seven. Its paired gap is at least $2^{-7}/16$.

Put $a_\ell$ for the sign reading when retained at seven and $b_\ell$
when killed. Their limits $a,b$ are sums of $\chi_4(n)2^{-n}$ over
all $n$, respectively over $7\nmid n$. Terms at multiples of $\ell$
have vanishing tail. In particular
$$
 0<b-a<1/64
$$
by the first term $2^{-7}$ and the tail from $14$. We supply
unchanged labels arbitrarily close to each point of $[a,b]$.

For real $\theta,\phi$ put
$$
 Z(\theta,\phi)=\sum_{7\nmid n}\chi_4(n)2^{-n}
  e^{i(v_3(n)\theta+v_5(n)\phi)},
$$
where $v_j$ is the prime exponent. Every such value can be
approximated by common readings on $\chi_4\lambda$ with $\lambda$
a nonprincipal character modulo $\ell$, for every sufficiently large
prime $\ell$. Indeed truncate the uniformly convergent sum and prescribe
the phases on all primes up to the truncation. The character values on
these primes become jointly uniform on the product of unit circles.
For each fixed nonconstant Laurent monomial their average is zero for
large $\ell$, by orthogonality and unique factorization. The numerator
and denominator of the associated rational number are then distinct
modulo $\ell$. Trigonometric polynomial approximation proves the claim
by testing a continuous nonnegative bump inside any chosen open box.
Removing the principal character changes the average by a vanishing
amount. Each box in fact contains unboundedly many labels, so finitely
many target values can be approximated by distinct labels.

To verify that the image contains the interval, let
$\alpha=\arcsin(3/10)$ and $0\le\phi\le\pi/2$. The imaginary part
is $-\sin\theta/8+\sin\phi/32$ plus a tail bounded by
$\sum_{n\ge9}2^{-n}=1/256$. Thus it has opposite signs at
$\theta=-\alpha,\alpha$. Its derivative in $\theta$ is strictly
negative throughout, since $\cos\theta>19/20$ and the derivative
tail is bounded by $\sum_{n\ge9}n2^{-n}=10/256$. Hence a unique
continuous choice of $\theta$ gives imaginary part zero. It starts
at $\theta=0$ with $Z=b$. At $\phi=\pi/2$ the change in real part
is bounded above by
$$
 (1-\cos\theta)/8-1/32+2/256 < -1/64 .
$$
The intermediate value theorem now gives every point of $[a,b]$.

Choose a finite fine mesh from $a$ to $b$ and approximate its interior
points by distinct common labels. Match $a_\ell$ to the first such
reading, each to its successor, and the last to $b_\ell$. Leave every
other label fixed. Both mesh size and approximation errors can be
made arbitrarily small. **The unordered cost tends to zero, even at a
fixed first prime of disagreement and a fixed weight.**

Floating-point checks use a generator $g$ modulo $\ell$, send $g$ to
$\exp(2\pi i k/(\ell-1))$ and truncate past 60 (tail at most $2^{-60}$
per reading before rounding). These are costs of specific permutations,
without an optimality claim.

| $\ell$ | $g$ | Intermediate exponents $k$ | Approximate cost |
|---|---|---|---:|
| 101 | 2 | none | 0.007812 |
| 1009 | 11 | 860, 356 | 0.004290 |
| 10007 | 5 | 8716, 8931, 860, 430 | 0.002536 |

## Controls, context and next tests

For the [determinant ties](holonomy-stride-mellin.md) the replay
finds different dyadic entries. At 14 and $w=1$ the principal and
quadratic choices give $3034/5461$ and $9010/16383$. The quadratic
projection can have negative entries. At 24 and $w=5$ the two
stochastic signs give $3284087/44739240$ and $4660343/44739240$.
Both pairs therefore differ as matrices and as unordered spectra.
Our two larger collisions require no claim about equality of
determinants.

Scalar multiplicative rows belong to the semigroup theory of
[Hewitt and Zuckerman](https://msp.org/pjm/1960/10-4/pjm-v10-n4-p20-p.pdf).
Uniform subgroup averaging is the finite case of the idempotent
probability theorem discussed by [Salmi](https://arxiv.org/abs/1209.0314).
The character approximation uses the finite-prime independence mechanism
in [Kowalski, §3.4](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf#page=61).
The required finite calculations and limiting argument are given above.

Replay with `lake build TDCSG.Continuation.EntryCollision`
and `lake env lean scripts/continuation/EntryCollision.lean`.

1. The minimum stochastic collision level is open. Test subgroups
   that mix several coordinates, beyond the independent loss rules.
2. At fixed level the unordered spectrum separates exactly. Quantify
   the smallest gap in terms of the level and compare the bound with
   the explicit permutations above. The limiting argument gives no rate.
3. For multiple calibrated entries determine which sets of ratios
   block the shift cancellation. A second distinct ordinary setting
   in $(0,1)$ already separates each displayed pair by the factorization.
