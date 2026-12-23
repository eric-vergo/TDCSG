# Which exit laws are reciprocal?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A starting point drawn from a continuous distribution cannot give
weighted reciprocity at any scale. Every reciprocal law comes from
finitely many odd cuts on an even grid. If the scale is known and
the grid has size $M$, exactly $M/2$ positive readings of the exit
transform decide reciprocity. This holds even if the experimenter
can adapt each frequency to all previous readings. Every smaller
design admits a smooth alternative to a reciprocal law.

Among reciprocal laws, coprime multiplicativity allows precisely
the four primitive character examples and one more law. At six
bins the midpoint is essential and its mass can be read from the
first three positive samples.

**Scope.** The Lean results cover the equally spaced support test
and inversion for arbitrary probability measures, the finite sine
test, positive examples at every size, an explicit noise bound and
the [arithmetic classification at every grid size](holonomy-clock-classification.md).
The Fourier arguments, arbitrary frequencies, adaptive lower bound
and transport estimates are written proofs. One implication about
complex zeros uses an external theorem. The final section gives
the exact Lean references.

## 1. From an arbitrary starting law to the grid

Fix $L>0$, a probability measure $\mu$ on $(0,1)$, and a positive
random variable $X$ satisfying
$$
 \phi(u)=\mathbb E e^{-\pi X u^2}
 =\int_0^1 K_t(u)\,d\mu(t),\qquad
 K_t(u)=\frac{\cosh((1-2t)Lu)}{\cosh(Lu)}.
$$
For example, standard Brownian motion starting at $t$ and killed at
zero or one gives $X=2L^2\tau/\pi$ from its exit time $\tau$. The
two-boundary differential equation for the transform is
$f''=4L^2u^2 f$ with both boundary values one. Only the transform
identity is needed here. The [finite walk](holonomy-exit-walk.md)
and [marked inverse](holonomy-return-resolvent.md) give the same
kernel at a discrete cut. With $M$ bins, $t=a/M$ and $w=e^{-L/M}$,
it is the marked reading at $w^u$. That identity concerns the
generating function of stopped paths. A disk seed does not have to
be a Brownian path.

Write $M=2L^2/\pi^2$ for now as a real number. Call the law reciprocal
when
$$
 \mathbb E g(X)=\mathbb E[X^{-1/2}g(1/X)]
$$
for every bounded Borel function $g$.

**Grid theorem.** Reciprocity holds if and only if $M=2r$ with
$r$ a positive integer, $\mu$ is carried by the odd cuts $a/M$,
$0<a<M$, and the finite sine equation in §2 holds. The reflected
pair containing $1/M$ has positive mass. No regularity or separation
of the starting law from the endpoints is required.

Use the Fourier convention with kernel $e^{-2\pi iuv}$.
Reciprocity at $g=1$ and the Gaussian integral give
$\int_{\mathbb R}\phi(u)\,du=1$ by Tonelli. Fubini and the Gaussian
Fourier transform now give
$$
 \widehat\phi(v)=\mathbb E[X^{-1/2}e^{-\pi v^2/X}]=\phi(v).
$$
Conversely, if $\phi$ is integrable and self Fourier, its value at
zero gives the same normalization. The two finite measures on the
two sides of reciprocity then agree by Laplace uniqueness. For a
direct proof, push them forward by $x\mapsto e^{-x}$ to $[0,1]$ and
compare all nonnegative integer moments. Polynomial density gives
equality there and the inverse map recovers the measures.

For fixed $0<t<1$ put
$$
 G_t(v)=\frac{2\pi}{L}\sum_{n\ge1,\ n\ {\rm odd}}
    \sin(n\pi t)e^{-n\pi^2|v|/L}\qquad(v\ne0).
$$
This function is positive. For $z=e^{i\pi t-\pi^2|v|/L}$ the sum is
$\operatorname{Im}(z/(1-z^2))=(1+|z|^2)\operatorname{Im}z/|1-z^2|^2$.
For each fixed $t$, partial sums of odd sines have absolute value at
most $1/\sin(\pi t)$ by geometric summation. Summation by parts
bounds every partial density by $(2\pi/L)e^{-\pi^2|v|/L}/\sin(\pi t)$.
Transform term by term. The coefficient of $\sin(n\pi t)$ for odd $n$
is $4\pi n/(n^2\pi^2+4L^2u^2)$. These are precisely the sine
coefficients of $K_t(u)$ as a function of $t$. Integrating twice by
parts uses the differential equation above and gives zero at even
indices. The odd periodic extension is piecewise smooth, so its
Fourier series converges at every interior point. Thus
$\widehat G_t=K_t$ and $\int G_t=1$.

Mix the positive densities by Tonelli to obtain an integrable $G$
of mass one with $\widehat G=\phi$. This step avoids integrating the
possibly unbounded estimate $1/\sin(\pi t)$ over $\mu$. Under
reciprocity, Fourier uniqueness gives $\phi=G$ almost everywhere.
The odd series converges uniformly on every $v\ge c>0$, uniformly
in $t$, so the equality holds for each $v>0$.

Multiply both representations by $1+e^{-2Lv}$. The first becomes
the Laplace transform of the sum of the distributions of $2Lt$
and $2L(1-t)$. The second is the transform of atoms of weight
$(2\pi/L)\int\sin(n\pi t)\,d\mu(t)$ at both rates
$$
 n\pi^2/L,\qquad 2L+n\pi^2/L,\qquad n>0\ \text{odd}.
$$
The signed sum need only have finite total variation after weighting
each rate $s$ by $e^{-s}$. This follows from the geometric majorant.
Use polynomial density as above, now comparing the transforms at
$v=1,2,\ldots$, then undo the positive weight on bounded intervals.
The rates in $(0,2L)$ are all from the first list. Positivity of
each of the two starting distributions forces $Mt$ and $M(1-t)$ to
be positive odd integers almost surely. Adding proves $M=2r$.
The first coefficient is strictly positive because
$\sin(\pi t)>0$ throughout the open interval.

## 2. The remaining finite calculation

Let $N=2M=4r$, so $L=\pi\sqrt r$. Use the lower odd table
$$
 b_a=\mu\{a/M\}+\mu\{1-a/M\},\qquad a=1,3,\ldots,M-1.
$$
The midpoint is counted twice. Set $b_a=0$ on even residues and
extend by $b_{a+M}=-b_a$. The lower entries sum to two. Reflection
forces $b_a=b_{M-a}$. Expanding $1/(1+e^{-2Lv})$ shows that for
$v>0$ the coefficient of $e^{-n\pi^2v/L}$ in $\phi(v)$ is $b_n$.
For odd $n$ the corresponding coefficient in $G(v)$ is
$$
 \frac{2}{\sqrt r}\int\sin(n\pi t)\,d\mu(t)
   =\frac{1}{\sqrt r}\sum_{a=1,3,\ldots,M-1} b_a\sin(\pi na/M).
$$
Both sequences change sign upon shifting odd indices by $M$.
Their even entries vanish. Comparing the lower odd entries therefore
suffices. In zero-based indices $B_i=b_{2i+1}$ put
$$
 W_{ij}=\sin\!\left(\frac{\pi(2i+1)(2j+1)}{2r}\right),\qquad
 0\le i,j<r.
$$
The equation is $WB=\sqrt r\,B$. Equivalently the full $N$-periodic
table is fixed by $N^{-1/2}\sum_{j\bmod N} b_j\sin(2\pi nj/N)$.
Conversely this equation gives $\phi=G$ off zero. The grid ensures
exponential decay of $\phi$, hence integrability. The relation
$\widehat G=\phi$ gives self Fourier symmetry and proves the converse
in §1.

**Every even size occurs.** If $e_i$ is the $i$th coordinate vector,
then
$$
 B=We_0+\frac{\sqrt r}{2}(e_0+e_{r-1})
$$
is fixed and strictly positive, including when $r=1$. Indeed the
first and last columns agree. Product to sum gives
$W^2e_0=r(e_0+e_{r-1})/2$. To see this, the odd cosine sum at angle
$k\pi/r$ for $k=0,\ldots,r$ equals $r$ at zero, $-r$ at $r$,
and zero in between. In the interior, multiply by $2\sin(k\pi/r)$
and telescope adjacent sines. The required row of $W^2e_0$ is half
the difference at $k=i,i+1$. Normalize $B$ to sum two, and use
probabilities $B_i/2$ at the individual odd nodes. Reflected rows
of $W$ agree. Its first row is strictly positive, so every
nonnegative nonzero fixed table has a positive first entry.

## 3. Exactly $r$ raw readings

We know $L$, the total mass one and the absolute calibration. A
reading is one value $\phi(u)$ at a positive real frequency. The
reflected laws give identical readings at all frequencies. Folding
means sending $t$ to $\min(t,1-t)$ and keeping its probability mass.

### Equally spaced frequencies

Take $u=jh$, $h>0$, $1\le j\le r$. Write $H=Lh$ and
$x(t)=\cosh((1-2t)H)$. The data
$d_j=\cosh(jH)\phi(jh)$ are the expectations of $T_j(x(t))$,
where $T_j(\cosh y)=\cosh(jy)$. Supply $d_0=1$ for free.
For each strict left odd node $s<1/2$ put two copies of $x(s)$
in a list $A$. Include one copy of $1$ if the midpoint is an odd
node. Thus $|A|=r$. For $P_A(x)=\prod_{a\in A}(x-a)$,
$$
 P_A(x(t))\ge0,\qquad P_A(x(t))=0
 \quad\Longleftrightarrow\quad t\ \text{is an odd grid point}.
$$
This holds on the closed interval, even if endpoint atoms are
admitted for the sampling problem.

The recurrence in Lean computes $D(A,j)=\int P_A(x(t))T_j(x(t))\,d\mu$
directly. Start with $D(\varnothing,j)=d_j$ and use
$$
 D(a::A,j)=\tfrac12[D(A,j+1)+D(A,|j-1|)]-aD(A,j).
$$
The cosh addition formula proves it by induction. The highest index
used is $j+|A|$. A zero value of $D(A,0)$ is equivalent to grid
support by nonnegativity. After that test remove every copy of
$z$ from $A$ to obtain $A_z$. The folded mass at coordinate $z$ is
$$
 D(A_z,0)/P_{A_z}(z).
$$
On the support the normalized polynomial is the indicator of that
coordinate. This recovers a midpoint once. Double it only when
forming $B$ in §2. Thus the support test and the finite sine test
use precisely the stated information.

For a rational check take $r=3$, $H=3\log 2$.
The list is $[17/8,17/8,1]$. The law of $x$ giving equal weight to
$1,17/8$ and the law giving weights $81/106,25/106$ to
$5/4,103/40$ have the same first two cleared readings
$25/16,289/64$. All four coordinates lie in $[1,\cosh H)$.
The third reading separates them through $D(A,0)$.
The equal-weight law passes the support test and fails the sine
test. This collision illustrates support recovery. The lower bound
for reciprocity needs the positive reciprocal law of §2.

### Distinct frequencies without spacing

For any $s$ distinct positive frequencies the constant and the $s$
kernels form an independent family. A nonzero linear combination
has at most $2s$ real zeros counted with multiplicities. Indeed
the expansion has at most $2s+1$ exponentials with distinct real
rates. Independence follows by successively removing the largest
rate at $+\infty$. For the zero bound, divide by the exponential
of the least rate and differentiate. This preserves zeros before
differentiating and removes one term afterwards. Any finite list
of zeros of total multiplicity $m$ contributes at least $m-1$
zeros to the derivative, using Rolle between successive distinct
zeros and the derivative orders at each zero. Induct on the number
of terms, with a single nonzero exponential as base case.

For $s=r$, impose a zero at each folded grid node and zero derivative
at every strict left node. There are $r$ homogeneous conditions
on $r+1$ coefficients. Reflection forces double zeros at every
unfolded node, including the midpoint when present. The bound is
saturated. Every zero is exactly double and there are no others.
Choose the sign to make the resulting function $P(t)$ positive
elsewhere. Its expectation tests grid support.

For $d$ folded nodes, the constant and any $d-1$ kernels have an
invertible evaluation matrix. A null combination would have at
least $2d$ zeros by reflection and the automatic midpoint derivative,
contradicting the bound $2(d-1)$. Thus the same readings recover
all the folded probabilities.

### Why adaptation cannot shorten the test

Run a deterministic decision rule on the fully occupied reciprocal
law of §2. Suppose it stops with $s<r$ distinct positive readings,
ignoring repeats and any free value at zero. Let $C(t)\in\mathbb R^s$
be the vector of kernels in the resulting design. For $s>0$ the
closed convex hull of $C((0,1))$ has full dimension by independence.
The observed vector $y$ is interior. Otherwise a supporting
hyperplane through $y$ yields a nonzero affine combination
nonnegative on the curve and vanishing at every odd node, since
each has positive probability. All these interior zeros have
multiplicity at least two, exceeding $2s$.

In fact there is a smooth strictly positive density with exactly
that transcript. Expectations of $C$ under smooth strictly positive
probability densities on $(0,1)$ form a convex set dense in the
closed hull. Approximate a point mass by smooth probability bumps
near it mixed with a vanishing positive fraction of the uniform law.
Convexity handles finite mixtures. Choose a small full-dimensional
simplex in the hull with $y$ strictly inside. Move its vertices into
the dense set, sufficiently little that all barycentric coordinates
of $y$ stay positive. Their convex combination realizes $y$ exactly.
For $s=0$ use the uniform law directly. By §1 this second law fails
reciprocity. Matching each reading forces exactly the same next
query and stopping decision. This proves the worst-case lower bound
even for rules with no continuity assumption.

## 4. How errors move the law

Let the $r$ readings differ from those of a specified reciprocal
law by at most $\epsilon$ each. All constants below may depend
on the scale and the fixed design. Write $d_U(t)$ for distance to
the nearest unfolded odd cut. For arbitrary distinct frequencies
the positive function in §3 satisfies $P(t)\ge cd_U(t)^2$ on $[0,1]$
by its exact double zeros and compactness. Its expectation is at
most $\epsilon$ times the sum of the absolute nonconstant kernel
coefficients. Hence $\mathbb E d_U^2=O(\epsilon)$.

For equally spaced samples the recurrence bounds the error explicitly.
Every new root multiplies the bound for a difference in $D(A,j)$
by at most $1+|a|$, starting at $\epsilon\cosh(rH)$. Thus
$$
 0\le \int P_A(x(t))\,d\mu(t)
 \le \epsilon\cosh(rH)\prod_{a\in A}(1+|a|).
$$
There is also an explicit lower bound. Write $U$ for the unfolded
odd grid. The list $A$ contains $x(s)$ once for each $s\in U$.
The cosh difference formula and $|\sinh v|\ge |v|$ give
$$
 |x(t)-x(s)|\ge 2H^2 |t-s|\,|t-(1-s)|.
$$
Multiplying and using reflection of $U$ gives a lower bound of
$(2H^2)^r\prod_{s\in U}|t-s|^2$ for $P_A(x(t))$. Apart from a
nearest point, every distance is at least $1/(2r)$ by the spacing.
Consequently
$$
 \mathbb E d_U^2\le
 \frac{(2r)^{2r-2}\cosh(rH)\prod_{a\in A}(1+|a|)}
      {(2H^2)^r}\,\epsilon.
$$

**Rounded masses are more accurate than individual locations.**
For each folded node choose a linear combination $J$ of the constant
and $r-1$ of the kernels, with value one there, zero at the other
folded nodes and derivative zero at each strict left node. These
$r$ conditions are independently solvable. A homogeneous solution
would have $2r$ zeros against a bound of $2r-2$. The midpoint
derivative vanishes automatically. Round each observation of $t$
to its nearest odd node with a fixed tie rule, then fold. Taylor's
theorem at the selected node bounds the difference between $J(t)$
and the corresponding cell indicator by $\|J''\|_\infty d_U(t)^2/2$.
The expectation of $J$ differs from the target mass by $O(\epsilon)$
using the readings. Thus every rounded folded probability differs
from its target by $O(\epsilon)$, even if some target entries vanish.

The Wasserstein distance $W_p$ is the least root mean $p$th-power
displacement over couplings. For $1\le p\le2$, rounding has cost
$O(\sqrt\epsilon)$ by the second moment bound. For $p\ge2$ use
$d_U^p\le d_U^2$ to get $O(\epsilon^{1/p})$. The rounded law can be
coupled to the target by moving only $O(\epsilon)$ total mass over
bounded distances. Folding cannot increase distances. The triangle
inequality gives, for $0<\epsilon\le1$,
$$
 W_p(\text{folded observed law},\text{folded target})
   = O\!\left(\epsilon^{1/\max(2,p)}\right)
   \qquad (1\le p<\infty).
$$
Both regimes are sharp for every fixed design. Replace one occupied
atom of weight $m$ by two equal parts at displacements $\pm d$.
All readings change by $O(d^2)$ while the folded grid is at distance
$d$ from each new point for small $d$, even at the midpoint. This
costs at least $m^{1/p}d$. Alternatively move a fraction $\epsilon$
of the law to one fixed off-grid interior point. Every reading
changes by at most $\epsilon$ and that point costs at least a
constant times $\epsilon^{1/p}$. The estimates do not give
conditioning uniform in $r$, $L$ or the frequency spacing.

## 5. When does the periodic series have an Euler product?

For a reciprocal law put $c_n=b_n/b_1$ and
$F(s)=\sum_{n\ge1}c_n n^{-s}$. This normalization is legitimate
by §1. Periodicity gives absolute convergence for $\Re s>1$.
The following five conditions are equivalent.

1. $c_{mn}=c_m c_n$ whenever $m,n$ are coprime.
2. The restriction of $c$ to units modulo $N$ is a character.
3. $F$ is a finite ordinary Dirichlet polynomial times one Dirichlet
   $L$-function.
4. $F$ is zero-free in $\Re s>1$.
5. The normalized table is one of the following. The cut weights
   are folded probabilities up to a common factor.

| Period $N$ | Bins $M$ | Cuts | Weights | $F(s)$ |
|---:|---:|:---|:---|:---|
| 4 | 2 | 1 | 1 | $L(s,\chi_{-4})$ |
| 8 | 4 | 1 | 1 | $L(s,\chi_{-8})$ |
| 12 | 6 | 1, 3 | $1,(\sqrt3-1)/2$ | $(1+\sqrt3\,3^{-s})L(s,\chi_{-4})$ |
| 20 | 10 | 1, 3 | $1,1$ | $L(s,\chi_{-20})$ |
| 24 | 12 | 1, 5 | $1,1$ | $L(s,\chi_{-24})$ |

Here $\chi_D$ is the quadratic character of fundamental discriminant
$D$. Condition 1 is equivalent to the absolutely convergent product
with local series $\sum_{k\ge0}c_{p^k}p^{-ks}$ by unique
factorization and uniqueness of ordinary Dirichlet coefficients.
Complete multiplicativity would further require geometric local
series.

**Restriction to units.** Under 1 take a unit $m$ and any $n$,
choose $k\equiv1\bmod m$, $k\equiv n\bmod N$ by the Chinese
remainder theorem, and apply 1 to $m,k$. Periodicity gives
$c_{mn}=c_m c_n$ for every $n$. Applied to inverses this proves 2.
Under 3 write $F=P L(s,\chi)$, allowing an arbitrary character
modulus. Uniqueness of coefficients forces the coefficient at one
in $P$ to be one. Each unit modulo $N$ lifts to a positive integer
avoiding every prime in the modulus of $\chi$ and in the indices
of $P$. Primes dividing $N$ are avoided automatically. At the
others impose residue one by the Chinese remainder theorem.
At these lifts and their products the convolution is just $\chi$.
This proves 2, too.

**Size reduction.** A real unit character takes values $\pm1$.
The lower half is nonnegative and translation by $M$ reverses
sign. Thus lower units have value one and upper units minus one.
The lower units form a subgroup. To apply the
[clock size argument](physics-return-clock.md#global-size-bound),
extend the unit character by zero, temporarily discarding the
actual nonunit entries. Since $M$ is even, adding $M$ preserves
coprimality with $2M$. This auxiliary table is completely
multiplicative and still reverses sign.

For completeness, let $m=\varphi(N)$. On unit frequencies the
unnormalized discrete Fourier transform of this auxiliary table
has constant absolute value, by permutation. Parseval bounds it
by $\sqrt N$. At frequency one the imaginary part is the sum of
absolute sines over units, at least the sum of their squares,
$m/2-\mu_{\rm Möb}(M)$. Indeed every unit modulo $M$ has two
unit lifts, and the primitive $M$th roots sum to the Möbius
function by divisor inversion. If $N>60$ this forces
$m^2/N\le4(1+1/\sqrt N)^2<6$. For $N=2^k\prod_{p>2}p^{e_p}$,
$k\ge2$, the factors in $m^2/N$ are $2^{k-2}$ and
$p^{e_p-1}(p-1)^2/p$ for the odd primes present. All are at least
one. A prime at least eleven is impossible. Seven permits only
$28$, five permits $20,60$, three alone permits $12,24,36,48$,
and pure powers of two give $4,8,16$. This contradicts $N>60$.
Below that bound the [finite product witnesses](physics-return-clock.md#global-size-bound)
leave precisely $4,8,12,20,24$. At sixteen the coprime pair
$3,19$ already gives $-1=c_{57}=c_3^2$.

**Restore the nonunits.** At four and eight there are no lower odd
nonunits. At twenty, evaluate the finite sine equation at frequency
five. The unit entries cancel and the remaining equation is
$c_5=\sqrt5\,c_5$. At twenty-four, reflection gives $c_3=c_9$.
At frequency three the unit entries cancel and
$\sqrt2\,c_3=\sqrt6\,c_3$. Hence all these odd nonunit entries vanish.
The resulting unit signs are the four primitive character tables
in the [exit guide](holonomy-exit-walk.md), which also verifies
their finite sine equations.

At twelve the lower odd values are $1,h,1$. The first and third
frequencies require
$$
 1+h=\sqrt3,\qquad 2-h=\sqrt3\,h.
$$
Both hold exactly at $h=\sqrt3-1$, and reflection supplies the last
row. The midpoint weight is $h/2$ relative to weight one at the
first cut. On the full period,
$$
 c_n=\chi_{-4}(n)
 \begin{cases}1-\sqrt3&3\mid n,\\1&3\nmid n,\end{cases}
 \qquad
 c_n=\chi_{-4}(n)+\mathbf1_{3\mid n}\sqrt3\,\chi_{-4}(n/3),
$$
with the second term read as zero unless $3\mid n$. Coprime
arguments cannot both carry the correction. Complete multiplication
fails since $c_9=1-\sqrt3<0<c_3^2$. Summation gives the factor
in the table. Its extra zeros are
$1/2+(2k+1)\pi i/\log 3$ for integer $k$. This reciprocal example
differs from the single-cut clock at the same size, which erases
multiples of three.

This proves 2 implies 5. The displayed formulas and the absolutely
convergent character Euler products give 1, 3 and 4 from 5.

**External implication.** For 4 implies 3 use
[Saias and Weingartner, Theorems 1(ii) and 2](https://arxiv.org/pdf/0807.0783#page=2).
The periodic series decomposes into a sum of primitive character
series with ordinary Dirichlet polynomial coefficients. If 3 fails,
at least two distinct primitive components survive. Their theorem
gives at least a positive constant times $T$ distinct zeros in
each fixed strip $1<\sigma_1<\Re s<\sigma_2<1+\eta(F)$ with
$|\Im s|\le T$, for all sufficiently large $T$. This contradicts 4.
No assertion about zeros of the individual primitive series in the
critical strip follows.

## 6. Reproduction and boundaries

All four modules use the namespace `TDCSG.Continuation.ReciprocalGrid`.
The two leaf imports below expose the other two modules.

| Module | Machine-checked statements |
|:---|:---|
| [ReciprocalGrid](../../TDCSG/Continuation/ReciprocalGrid.lean) | `raw_dirac` connects to the marked inverse. `decode_eq_integral`, `decode_congr`, `length_nodes`, `test_iff`, `recover_eq` and `identify_grid` prove the recurrence, sample budget, support and inversion for arbitrary probability measures on the closed interval. |
| [ReciprocalGridSine](../../TDCSG/Continuation/ReciprocalGridSine.lean) | `finite_test` is equivalent to grid support and the sine equation. `Fixed.reflect` and `Fixed.first_pos` give reflection and first occupancy for the finite table. `family_fixed` proves strict positivity and the equation for every size. |
| [ReciprocalGridNoise](../../TDCSG/Continuation/ReciprocalGridNoise.lean) | `decode_bound` and `noisy_test` give the explicit upper bound on the expected polynomial from raw errors. |
| [ReciprocalGridArithmetic](../../TDCSG/Continuation/ReciprocalGridArithmetic.lean) | `CoprimeMul.unit_mul`, `CoprimeMul.unit_sign` and `CoprimeMul.bounded` handle the unit reduction and sizes $M\le30$ for normalized alternating tables with nonnegative lower half. `Fixed.twenty` and `Fixed.twentyFour` eliminate the odd nonunits under the indicated unit equalities. `six_bins_iff`, `twelve_factor`, `twelve_coprime` and `twelve_not_complete` classify the six-bin sequence. `eight_not_coprime` is a negative control. |

The formal arithmetic predicate includes zero among natural arguments.
The tables under consideration have $c_0=0$ and $c_1=1$, so this
adds only trivial coprime cases. The finite Lean tests work at any
$L,h>0$. Their interpretation as reciprocity uses $L=\pi\sqrt r$
and the written equivalence in §§1–2. Lean makes no claim here
about existence of a Brownian model, arbitrary-frequency designs,
optimality or transport.

The [clock classification](holonomy-clock-classification.md) in the
same namespace proves the equivalence of conditions 1, 2, 3 and 5
in section 5 at every size, using an elementary obstruction in place of
the Fourier size estimate. It gives the finite test from raw data
and proves the entire factorization at six bins. The separate
[comparison import](../../TDCSG/Continuation/ClockClassificationComparison.lean)
proves nonvanishing on $\Re s\ge1$ for all five rows. The direction
from 4 to 3 still uses the external theorem.
[Independent review](referee-report-triangle-clock.md)

From the repository root run

```sh
lake build TDCSG.Continuation.ReciprocalGridArithmetic TDCSG.Continuation.ReciprocalGridNoise
lake env lean scripts/continuation/ReciprocalGrid.lean
```

The [exact checks](../../scripts/continuation/ReciprocalGrid.lean) exercise the
rational collision, the interpolated masses, the failed and successful
six-bin sine tests and the different treatment of a midpoint for two
and eight bins. The cost of clearing denominators grows with spacing.
A next design problem is to minimize the explicit certificate bound
over $H$ and compare it with the best design of distinct frequencies
at fixed absolute reading error.
