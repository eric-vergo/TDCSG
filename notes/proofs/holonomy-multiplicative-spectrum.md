# Recognizing a regular polygon by complete multiplication

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $Z_1,\ldots,Z_N$ be complex sites centered at zero and normalized by
$N^{-1}\sum_j |Z_j|^2=1$. Write $D_{ij}=|Z_i-Z_j|^2$ and let $\mathbb E$
average over all $N^2$ ordered pairs, including the diagonal. Thus
$\mathbb E D=2$. Fix a nonprincipal even Dirichlet character $\chi$ modulo
$N$, with its usual zero values on nonunits. For $x=1-D/2$, define

$$
 w_\chi(D)=2\sum_{k=1}^{\lfloor N/2\rfloor}\chi(k)T_k(x),\qquad
 a(n)=\mathbb E[w_\chi(D)T_n(x)].
$$

Here $T_k(\cos\theta)=\cos(k\theta)$, with polynomial evaluation at
all real $x$. For positive indices these are Taylor coefficients of the centered weighted
germ $\mathbb E[w_\chi(D)((1-xt)/(1-2xt+t^2)-1)]$ in the variable $t$.
At a distance above four the rational summand can have a pole inside
$|t|=1$, and its Taylor coefficients retain the same formula. Both the
character and the weights are part of the measurement design. A trajectory
can supply the sites. The definition asks for neither an orbit order nor a
character extracted from the dynamics.

## The prime theorem

For a prime $p\ge5$ and $N=p$, the following are equivalent, with repeated
entries allowed at the input.

1. The normalized sites are the vertices of a regular $p$-gon.
2. $a(n)=\chi(n)$ for every $n\ge1$.
3. $a(1)=1$ and $a(mn)=a(m)a(n)$ for every $m,n\ge1$.
4. $a(1)=1$ and the multiplication equation holds for
   $1\le m,n\le 2p(p-1)$.

The cutoff concerns the two *factors*. Filling the table can require
coefficients at their products, as high as $4p^2(p-1)^2$.

### Forward evaluation

For $\zeta=e^{2\pi i/N}$ write $d_j=2-\zeta^j-\zeta^{-j}$. At these
squared distances, evenness gives
$w_\chi(d_j)=\sum_{k\bmod N}\chi(k)\zeta^{jk}$. For even $N$ the
midpoint index $k=N/2$ has character value zero. The value at $D=0$ is
zero because the sum of a nonprincipal character vanishes. Indeed,
multiplication by a unit $u$ with $\chi(u)\ne1$ permutes the residues and
multiplies the sum by $\chi(u)$.

Every difference $j$ occurs in exactly $N$ ordered pairs of the regular
polygon. Averaging the displayed Fourier sum against
$T_n(1-d_j/2)=(\zeta^{jn}+\zeta^{-jn})/2$ gives
$\tfrac12(\chi(n)+\chi(-n))=\chi(n)$. This calculation is valid at every
order and includes the matched-weight extensions below. Conditions 2, 3
and 4 then follow in sequence from complete multiplication of $\chi$.

### From the finite test to a period

At any real distance $D\ge0$ choose a nonzero root $\lambda$ of
$X^2-(2-D)X+1$. The other root is $\lambda^{-1}$, with multiplicity at
$D=0$ or $D=4$. The Chebyshev recurrence gives
$2T_n(1-D/2)=\lambda^n+\lambda^{-n}$. Therefore every unordered pair
of distinct indices contributes
$w_\chi(D)(\lambda^n+\lambda^{-n})/p^2$. Summing, combining equal frequencies,
and dropping zero coefficients gives $a(n)=\sum_{z\in S}c_z z^n$ with
$|S|\le p(p-1)$. This count includes both frequencies of each pair, even
when they coincide. The diagonal and any repeated sites contribute zero.
Frequency $1$ is absent because it arises only at $D=0$. In any given
frequency fiber the weights of contributing pairs agree, since $z+z^{-1}$
determines the distance. In particular, a pair with nonzero weight supplies
a frequency that survives grouping.

For distinct nonzero $z$, the evaluation matrix at positive indices
$1,\ldots,|S|$ is a Vandermonde matrix with each frequency column multiplied
by $z$. Thus a table with at most $L$ distinct frequencies whose first $L$
positive entries vanish has every coefficient zero. Holding $m$ fixed,
$B(m,n)=a(mn)-a(m)a(n)$ is a sum on at most $2|S|$ frequencies in $n$,
from $S$ and $\{z^m:z\in S\}$. Apply the observation in $n$ for the
first $2p(p-1)$ choices of $m$, then in $m$ for every fixed $n$.
The defect vanishes at every positive pair. Normalization comes from the
separate measurement at one.

Choose a prime $b$ larger than two and the orders of all finite-order
ratios $z/v$ with $z,v\in S$. Powering by $b$ is injective on $S$, since a
nontrivial ratio cannot have order dividing $b$. The equality
$a(bn)=a(b)a(n)$ compares two frequency tables. By Vandermonde uniqueness
the support of the left table, the image of $S$ under $b$th powers, lies in
$S$. The image and $S$ have the same cardinality. Iterating this permutation
returns each $z$ to itself, so some $z^{b^k-1}=1$ with $k>0$.

Write $Q=\operatorname{lcm}_{z\in S}\operatorname{ord}(z)$. A shift by
$h$ is a period precisely when $z^h=1$ on $S$, by another application of
Vandermonde uniqueness. Hence $Q$ is the least positive period. It exceeds
one, since $a(1)=1$ and frequency one is absent. Periodicity also extends
multiplication to index zero by replacing factors with positive congruent
integers. For any $\ell\mid Q$ with $\ell>1$, $a(\ell)$ must be zero.
Otherwise $a(\ell)a(n+Q/\ell)=a(\ell n+Q)=a(\ell)a(n)$ gives a smaller
positive period. For $b$ coprime to $Q$ its inverse modulo $Q$ gives
$a(b)a(b^{-1}\bmod Q)=1$. Considering powers of an index modulo $Q$ shows
$|a(n)|$ is zero or one. For a unit $b$ the map $z\mapsto z^b$ permutes $S$,
and comparison at the frequency $z^b$ gives
$c_z=a(b)c_{z^b}$. Coefficient moduli are constant on each such orbit.

### The denominator and the prime power

The weights $p^2c_z$ are algebraic integers. For a contributing distance,
$w_\chi(D)=\sum_k\chi(k)(z^k+z^{-k})$, and each summand is a product of
algebraic integers. The character values are zero or roots of unity. The
pair multiplicities are integers. This is why the measured $a(1)$ is
required to equal one before the arithmetic test.

For a prime $\ell\mid Q$, choose a cyclotomic ring $R=\mathbb Z[\omega]$
containing every frequency and scaled coefficient. The ideal $(\ell)$ is
proper, since $1/\ell$ is a rational noninteger and so cannot belong to $R$.
A maximal ideal containing it yields a residue field of characteristic
$\ell$. Let $Q=\ell^e Q'$ with $\ell\nmid Q'$. The residue of every $z$
satisfies $(\bar z^{Q'}-1)^{\ell^e}=\bar z^Q-1=0$, so $\bar z^{Q'}=1$.
The residue sequence of $p^2a(n)$ thus has period $Q'$. Take a positive
multiple of $\ell$ congruent to $1$ modulo $Q'$, which exists also for
$Q'=1$. Its residue must be both $0$ and $p^2$. This is impossible for
$\ell\ne p$. The same proof for an arbitrary integer denominator $D_0$
shows that every prime divisor of the least period divides $D_0$ if all
$D_0c_z$ are algebraic integers and $a(1)=1$. Here $Q=p^e$, $e\ge1$.

### Counting and the chord histogram

Some frequency has order $p^e$, since otherwise every order divides
$p^{e-1}$. It has all $p^{e-1}(p-1)$ primitive $p^e$th roots in its unit
orbit. The count $|S|\le p(p-1)$ forces $e\le2$. For $e=2$ equality forces
every unordered pair to contribute two distinct frequencies, each arising
from exactly one pair. The whole support is one unit orbit, with common
coefficient modulus $r$. Parseval for roots of unity and the values on
units and nonunits give

$$
 p(p-1)r^2=\sum_{z\in S}|c_z|^2
   =\frac1Q\sum_{n=0}^{Q-1}|a(n)|^2=1-\frac1p.
$$

The finite Parseval identity follows by summing $(z\overline v)^n$ over
a complete period, giving $Q$ for $z=v$ and zero otherwise. Thus
$r=1/p$. A single pair, however, has weight at most $p-1$ in modulus,
since it is the sum of $p-1$ terms each of modulus at most one. Its
coefficient is at most $(p-1)/p^2<1/p$. Hence $e=1$.

At $Q=p$, the support is exactly the $p-1$ nonidentity $p$th roots.
The same Parseval calculation gives modulus $1/\sqrt p$ for every
coefficient. On the reference polygon, each of the $(p-1)/2$ nonzero chord
length classes has exactly $p$ unordered pairs, and the reference sequence
is $\chi$. Since $\chi(n)$ has least period $p$, the same calculation
shows $|w_\chi(d_j)|=\sqrt p$ for $j\ne0\bmod p$. A measured frequency
$\zeta^j$ determines its distance $d_j$, so its coefficient can have modulus
$1/\sqrt p$ only if exactly $p$ unordered pairs realize $d_j$. The
$p(p-1)/2$ pairs are exhausted by these counts, so there are no repeated
sites or hidden off-grid distances. With $\mathbb E D=2$, the odd case of
the [chord-grid theorem](walls-chord-grid.md#odd-orders) now proves regularity.

[Bell, Bruin and Coons](https://arxiv.org/abs/1003.2221) give a wider
classification of algebraic generating functions with multiplicative
coefficients. The argument here uses only finite exponential support and
complete multiplication. Its additional denominator and histogram steps
use the observer’s fixed weights.

## A modified observer at composite orders

Let $N\ge3$ and assume the normalized sites are distinct. Fix any
nonprincipal even character modulo $N$, which exists if $\varphi(N)>2$
by taking a nontrivial character of the unit group modulo the image of
$\{1,-1\}$. Use the polynomial

$$
 w_*(D)=w_\chi(D)+C\eta\,G_N(D),\qquad
 G_N(D)=2-2T_N(1-D/2),\qquad
 \eta=\begin{cases} i & \chi\text{ real},\\ 1 & \chi\text{ nonreal}.
 \end{cases}
$$

For $0\le D\le4$, $G_N(D)=0$ exactly on the grid by the cosine formula.
For $D>4$, the roots $\lambda,\lambda^{-1}$ are real negative and
$|\lambda|\ne1$. Their $N$th powers sum to a number of modulus greater
than two, so $G_N$ is nonzero there as well. If $w_*$ has an off-grid real
zero then $\Im(\bar\eta w_\chi)$ vanishes there. This is a nonzero polynomial
of degree at most $\lfloor N/2\rfloor$, since the $T_k$ have distinct
degrees and at least one coefficient has nonzero imaginary part after
multiplication by $\bar\eta$. Each of its off-grid real zeros excludes
at most one value of $C$. It follows that an integer $C>N^2+N$ with the
desired property exists among the first $N+1$ such integers. It is chosen
once, before measuring the sites.

The regular evaluation is still $a(n)=\chi(n)$ and the same finite test
through $2N(N-1)$ applies. If it passes, the sequence is periodic and each
of its values has modulus at most one. Fourier inversion therefore bounds
each coefficient by one in modulus. Suppose an occupied $z$ has $z^N\ne1$
and let $r>1$ be the order of $z^N$. There is a unit residue $h$ between
$r/6$ and $r/2$. At odd $r$ take $(r-1)/2$, which is coprime to $r$ since
$2h=r-1$. At $r=2$ take one. At $r=2m$ with even $m$ take $m-1$,
which is odd and coprime to $m$. At $r=2m$ with odd $m\ge3$ take $m-2$,
which is odd and coprime to $m$ as well. Choose an exponent coprime to
$r$ taking $z^N$ to $\exp(2\pi i h/r)$. Lift it to a unit exponent $b$
modulo $Q$ by matching the chosen exponent modulo $r$ and one modulo
the product of prime powers in $Q$ supported on primes outside $r$.
The resulting exponent is coprime to every prime in $Q$.

Then $\mu=z^b$ is occupied, and $G_N(2-\mu-\mu^{-1})=2-2\Re(\mu^N)\ge1$.
At that distance $|w_\chi|\le2\lfloor N/2\rfloor\le N$, by the cosine
formula, so $|w_*|>N^2$. At least one unordered pair contributes to $c_\mu$,
and all contributing weights are identical. This gives $|c_\mu|>1$,
a contradiction. Every visible pair is on the grid because it supplies
an occupied frequency, and every invisible pair is on the grid by the
choice of $C$. Apply the [all-order chord-grid theorem](walls-chord-grid.md)
with the normalized mean. This proves the same four-way equivalence for
$w_*$ at all these orders. The argument also applies at primes with this
modified weight. The prime theorem above uses $w_\chi$ itself.

## Two scalar combinations with a known target character

At prime $p$, return to $w=w_\chi$, set $m=(p-1)/2$, and compute

$$
 A=2\sum_{k=1}^{m}\overline{\chi(k)}a(k),\qquad
 B=2A-2\sum_{k=1}^{m}\overline{\chi(k)}(a(p-k)+a(p+k)).
$$

The product identity $2T_p T_k=T_{p-k}+T_{p+k}$ and realness of $T_n(x)$
give $A=\mathbb E|w|^2$ and $B=\mathbb E[|w|^2G_p(D)]$. For $D>4$,
$T_p(x)<-1$ by oddness and the negative real roots, so $G_p(D)>0$.
On $[0,4]$ it is nonnegative with zero set the chord grid. Consequently
$B=0$ says every visible distance is on the grid. All nonzero grid
weights have squared modulus $p$ by the reference calculation, and the
diagonal vanishes. The condition $A=p-1$ now forces all $p(p-1)$ off-diagonal
terms to be visible and hence positive grid distances. The odd grid theorem
proves regularity. Conversely the reference polygon gives $A=p-1$ and
$B=0$. Agreement of the specified coefficients with $\chi$ therefore determines
the entire germ, even for input configurations with repeated entries.

These combinations use $3(p-1)/2$ positive coefficient readings,
with indices $1$ through $(3p-1)/2$ except $p$. They are two *linear
combinations* of readings. The finite multiplication test is available
when exact agreement with a prescribed target is not part of the test.

## Exact controls and conditioning

| Configuration and observer | Readings |
| --- | --- |
| Regular pentagon, $\chi=(0,1,-1,-1,1)$ on residues $0,\ldots,4$ | $w(D)=D(3-D)$. The two nonzero distances $(5\mp\sqrt5)/2$ have weights $\pm\sqrt5$. The short modes $1,2,3,4,6,7$ give $1,-1,-1,1,1,-1$. Here $(A,B)=(4,0)$. |
| A square and its center, using the same five-site observer | The sites are $0,\pm\sqrt5/2,\pm i\sqrt5/2$. The unordered counts at $5/4,5/2,5$ are $4,4,2$. Direct substitution gives $a(1)=41/16$ and $A=577/32$. Both normalization and the short test reject this array. |
| Regular heptagon, even cubic character with $\chi(1),\chi(2),\chi(3)=1,\omega,\omega^2$, where $\omega^3=1\ne\omega$ | The paired residues $\pm1,\pm2,\pm3$ carry these same values. The short modes $1,2,3,4,5,6,8,9,10$ give $1,\omega,\omega^2,\omega^2,\omega,1,1,\omega,\omega^2$. Here $(A,B)=(6,0)$. |
| Regular octagon with the even character $\chi(1)=\chi(7)=1$, $\chi(3)=\chi(5)=-1$ and $\chi(2j)=0$ | $w_*=2(T_1-T_3)+73iG_8$ has no off-grid real zero and agrees with the canonical observer on the grid. For both designs the output is the periodic character itself. |
| Scalar table $a(n)=(1-(-1)^n)/2$ | Complete multiplication holds and the least period is two. The denominator two supplies its only prime, as the denominator obstruction permits. |

The separate normalization is important. Dividing an arbitrary output by
its own $a(1)$ changes the denominator used in the proof. Coprime
multiplication alone also does not imply the period argument. The scalar
sequence $a(n)=1$ for odd $n$, $a(n)=-1$ for even $n$ is multiplicative on
coprime factors, has $a(1)=1$, and fails at $2\cdot 2$. This is an arithmetic
control, with no claim about its realization by the chord observer.

If each short coefficient has absolute error at most $\epsilon$, the
errors in $A$ and $B$ are bounded by $(p-1)\epsilon$ and
$4(p-1)\epsilon$, by the triangle inequality. The site response is
quadratic near the regular orbit. At each nonzero regular distance,
$G_p$ has a positive quadratic leading term because its angle is
strictly between zero and $\pi$ and $\cos(p\theta)$ is at a maximum.
The leading form of $B$ is therefore a positive weighted sum of squared
first variations of off-diagonal distances. The common kernel of those
variations consists of infinitesimal rigid motions. To see this, the
velocities at three noncollinear anchors determine an affine velocity
field. Vanishing of their three distance variations forces its symmetric
linear part to vanish, since its associated quadratic form vanishes on
three distinct edge directions. Every other velocity then agrees with
that field by its edge equations to the anchors. After centering and
quotienting by rotation, this form is positive definite. The first
variation of $A$ on the normalized configurations vanishes. Invariance
under cyclic permutation combined with rotation makes its gradient at
regularity a sum of a single radial and a single tangential pattern.
Rotation invariance removes the tangential component, and fixed root mean
square radius removes the radial component. Thus near the orbit both
$B$ and $|A-p+1|+B$ are comparable to squared distance from the regular
orbit. Compactness at fixed $p$ and the exact zero set give global
comparability for the latter residual. The proof supplies no uniform
constants as $p$ grows.

For the multiplication table, if the three coefficients of one defect
have absolute errors at most $\epsilon$, its error is bounded by
$\epsilon(1+|a(m)|+|a(n)|)+\epsilon^2$. High Taylor indices can be poorly
conditioned off-grid, especially for $D>4$. The modified observer also
has a large off-grid gain by design. The Vandermonde proof establishes
exact identification. It yields no uniform estimate for the inverse as
frequencies approach each other. The characterized property is formal
complete multiplication of Taylor coefficients. On the regular orbit
one obtains the Dirichlet character and its usual Dirichlet series. An
off-grid germ may have exponential coefficient growth, so a formal
Mellin comparison requires separate convergence hypotheses.

## Lean scope and replay

The [finite test](../../TDCSG/Continuation/MultiplicativeSpectrumBasic.lean)
checks the Vandermonde cutoff with positive indices. The
[period theorem](../../TDCSG/Continuation/MultiplicativeSpectrumPeriod.lean)
proves the root-of-unity reduction, the least-period formula and vanishing at
nontrivial divisors. The
[denominator theorem](../../TDCSG/Continuation/MultiplicativeSpectrumDenominator.lean)
reduces in the integral closure of $\mathbb Z$ in $\mathbb C$ by taking an
ideal over the kernel of reduction to $\mathbb Z/\ell\mathbb Z$.
The [Fourier lemmas](../../TDCSG/Continuation/MultiplicativeSpectrumFourier.lean)
prove inversion, Parseval, the unit orbit count and the coefficient norm
bound. The [prime-period theorem](../../TDCSG/Continuation/MultiplicativeSpectrumPrime.lean)
excludes the square by bounding the entire Parseval sum under the saturated
count. At least period $p$, it gives the exact primitive support and squared
coefficient modulus $1/p$. The [distance expansion](../../TDCSG/Continuation/MultiplicativeSpectrumObserver.lean)
groups the actual weighted Chebyshev readings over off-diagonal ordered
pairs. Its explicit fibers account for coincident reciprocal roots and
show why equal-frequency contributions cannot cancel. The
[character bridge](../../TDCSG/Continuation/MultiplicativeSpectrumChord.lean)
proves the zero diagonal weight and applies the denominator, cardinality
and individual weight bounds to the folded coefficients. Its
`chord_prime_period` concludes least period $p$ and puts every visible pair
on the $p$th root grid. The reference Gauss modulus, exhaustion of all
pairs, polygon geometry, composite extension and short-test equivalence
are supplied by the written proofs above.

The [replay script](../../scripts/continuation/MultiplicativeSpectrum.lean) imports the
public modules, checks the exact five-site controls and prints the axioms
of the main results. Run it after the targeted build.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.MultiplicativeSpectrumChord
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/MultiplicativeSpectrum.lean
```
