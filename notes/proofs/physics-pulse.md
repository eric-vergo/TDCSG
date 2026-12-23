# Arithmetic from one disk flag

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## The experiment and the theorem

At every common radius $R>1$ and left order $N\ge3$ there is a
seed strictly inside the left disk for which all clockwise left turns
avoid both rims and the binary record of right membership has just
one rise per period. Write $s_i$ for that record and
$e_i=(1-s_{i-1})s_i$. Index by residues modulo $N$ and set
$$
 H_n(i,j)=e_{i+nj},\qquad P_n=H_1^{\mathsf T}H_n.
$$
Then $P_n(i,j)=[i=nj]$ and $P_nP_m=P_{nm}$, including stride zero.
An unknown time origin and reversal of the observation order give
the same matrices. The integer determinant $D(n)=\det P_n$ is a
real Dirichlet character modulo $N$. For every odd prime $p=N$,
$D(n)=(n/p)$, including at zero. Hence the detector weights in the
spin germ and the coefficients on both sides of its functional
equation can be obtained from the one binary record.

[Lean entry point](../../TDCSG/Physics/Pulse.lean) ·
[Independent calculation](../../scripts/physics/Pulse.lean) ·
[Plate 18](../figures/physics/18-pulse.svg)

![Seven clockwise sites, rising edge and matched columns for stride three](../figures/physics/18-pulse.svg)

Here and below **Lean** refers to the linked modules in
`TDCSG.Physics.Pulse`. The strict seed, multiplication and prime
claims above are Lean theorems. We give written proofs for the general
composite sign formula and the completeness of the local factors.
An additional Lean inverse explains why translating the detector
matters, even with exact data on five sites.

## What has to be measured

Place the centers at $-1,1$. Only the left generator acts. At every
tick, including the initial position, read whether the point lies
strictly inside the right disk. The right order is immaterial.
At distance $\rho>0$ from the left center and angle $\theta$ relative
to the line toward the right center the squared right distance is
$$
 4+\rho^2-4\rho\cos\theta .
$$
Thus for any strict nonconstant placement the ones form a single
cyclic interval. A constant record is possible and useless.

**Existence and timing (Lean).** The
[placement theorem](../../TDCSG/Walls/MarkedMeanGeometry.lean)
gives a strict left orbit avoiding the right rim. Its calibrated
flag accepts the indices $0,\ldots,k-1$ for $1\le k\le N/2$.
Through radius two that is right membership. Above two it is the
complement. Away from two one can take $k=1$, and at two one can
take $k=\lfloor N/2\rfloor$.
[PulseRecord](../../TDCSG/Physics/PulseRecord.lean) uses the actual
iterates of `genA` at all natural times. On the initial interval
the unique rise is at zero, and on its complement at $k$.
Reversal uses the opposite transition. A shift preserving the
word must fix the unique rise, hence is zero modulo $N$.
Consecutive observed rises therefore determine $N$ if it was unknown.
Once a whole period is available all later computations can reuse it.

**Local persistence (written).** Let $\delta$ be the minimum over
the period of the left clearance and the absolute right clearance.
It is positive. Moving the start by less than $\delta$ preserves
every test forever by induction, since each active turn is an
isometry. For a perturbed turn angle with absolute error at most
$\eta$ per step about the same center, motion on the same circle
stays within $m\rho\eta$ at step $m$. Thus $m\rho\eta<\delta$
suffices for agreement through that step. There is no uniform
infinite-time conclusion from this latter bound.

## Which operation supplies multiplication?

**Column matching (Lean).** In column $j$ of $H_n$ the pulse is at
row $a-nj$ where $a$ is the rise. It meets the pulse of column $i$
of $H_1$ exactly when $i=nj$. This eliminates $a$ even if reading
the original flags backward changed the edge. Consequently
$P_n$ sends the $j$th basis vector to the $(nj)$th basis vector.
This proves composition, and $H_1^\mathsf T H_1=I$ gives
$$
 D(n)\det H_1=\det H_n,\qquad (\det H_1)^2=1 .
$$
If a stride is a nonunit, multiplication cannot be injective on
this finite set, since surjectivity would supply an inverse. Two
columns then coincide. On units the determinant is the permutation
sign on **all** residues.
[PulseMatrix](../../TDCSG/Physics/PulseMatrix.lean) packages
these results as a self-inverse Dirichlet character.

The timing convention is essential. Counting ticks supplies addition,
and taking the $j$th sample at spacing $n$ supplies repeated addition.
For example, in the figure the rising edge occurs at tick one.
Column two of $H_3$ and column six of $H_1$ both have their one at
row two. Another oscillator with one pulse per period gives all the
same $P_n$. Even the binary interval width disappears. A record
of exact period $N$ with many rises can instead use equality to
its initial length-$N$ block as the pulse. A shorter true period
aliases the columns.

**Why use the edge (written).** Replacing $e$ by $s$ still gives
$H_n=H_1P_n$ with the same multiplication matrix. Recovering it by
$H_1^{-1}H_n$ requires invertibility. For width $k$, row reversal
and shifts reduce $H_1$ to cyclic convolution with a block. The
Fourier eigenvalues are $k$ at one and $(1-x^k)/(1-x)$ at the other
$N$th roots. The absolute determinant is $k$ when raising to $k$
permutes the roots and zero otherwise. This recovers the coprimality
test for [translated means](walls-marked-mean.md). At eight, four
consecutive ones give a singular raw matrix.

## The arithmetic of the sign

The arithmetic identification is classical. See
[Zolotarev’s lemma and Lerch’s theorem, Theorem 1.1](https://doi.org/10.1017/S000497271900073X)
and the [quadratic character conventions](https://dlmf.nist.gov/27.9).
The disk construction supplies the data for these tests.

**Odd prime (Lean).** Enumerate the $p$ field elements $x_i$ in
any order. For a unit $u$, multiplication permutes them. Thus
$\prod_{i<j}(x_i-x_j)$ changes by the sign of that permutation,
and directly by $u^{p(p-1)/2}$. The product is nonzero. Since
$u^p=u$, the sign reduces to $u^{(p-1)/2}$ in the field.
Euler’s criterion and $1\ne-1$ there identify it over the integers.
At zero the column collision already gives zero.
[PulsePrime](../../TDCSG/Physics/PulsePrime.lean) proves this
and primitivity, since the character takes $-1$ and its conductor
divides the prime. In particular the tables starting at zero are
$$
 (0,1,-1,-1,1),\qquad (0,1,1,-1,1,-1,-1)
$$
at five and seven.

**Whole composite clock (written).** For a unit $u$ on an odd
prime power $q^b$, lift the permutation modulo $q^{b-1}$ to
blocks of size $q$. Each fiber map is $x\mapsto ux+c$ modulo
$q$. Translation has positive sign, so each fiber contributes
$(u/q)$. Permuting the blocks contributes the previous sign to
the $q$th power. Induction gives $(u/q)^b$. At $2^b=2m$ with
$b\ge2$ the base sign is squared away. In the fiber over
$0\le x<m$ the swap bit is $\lfloor ux/m\rfloor\bmod2$ for
a positive representative $u$. The sum of those floors is
$(u-1)(m-1)/2$ by permutation of remainders. Its parity is that
of $(u-1)/2$. At two the sign is positive. For coprime factors
$A,B$ the Chinese remainder theorem gives the product of the
two signs raised to $B,A$ respectively, by acting one coordinate
at a time. Hence the full sign is Jacobi at odd $N$, positive
on units for $N\equiv2\pmod4$, and $\chi_{-4}(u)$ on units
for $4\mid N$. At nine the sign has already lost all distinction
among units.

**Local determinants (Lean).** At each divisor $d$ keep the
rows and columns labelled $iN/d$, $0\le i<d$. Cancelling $N/d$
in the congruence gives the exact action modulo $d$, even at
strides singular upstairs. At an odd prime divisor use the previous
determinant. At four the only possible unit swap is $1,3$,
giving $\chi_{-4}$. At eight merge the rows of opposite residues,
retaining one column per class. The five classes have labels
$0,1,2,3,4$. Even strides identify zero and four. Odd strides fix
$0,2,4$ and swap $1,3$ exactly at $\pm3$ modulo eight.
This gives $\chi_8$, and multiplying by $\chi_{-4}$ gives
$\chi_{-8}$. See [PulseSubgroup](../../TDCSG/Physics/PulseSubgroup.lean).

**Completeness (written).** These factors, multiplied at distinct
primes, give every nontrivial primitive real character of conductor
dividing $N$. Indeed the Chinese remainder theorem separates unit
groups. At an odd prime power reduction to the prime has kernel
of odd order, killed by any sign. The field units modulo squares
have order two because squaring has kernel $\{1,-1\}$. At higher
powers of two the odd squares are exactly $1\bmod8$. Starting
at eight, switching a root $x$ to $x+2^{b-1}$ changes its square
by $2^b\bmod 2^{b+1}$ for $b\ge3$. Thus each sign factors
through eight. The four odd residues modulo eight form a group
of exponent two, so the three distinct signs above exhaust the
nontrivial cases, with only $\chi_{-4}$ descending to four.
Include just the factors of the desired conductor, which ensures
the correct zeros. Omitting all factors gives the constant one
of conductor one. Compare [Primitive characters and Gauss sums](https://personal.science.psu.edu/rcv4/568s20/568chapter9.pdf).

The determinant taken separately at each stride differs from the
determinant of a matrix Dirichlet series. Restricting to units and
averaging permutations agreeing on eventual images changes the
operator at nonunits. At prime order $P_0$ sends every column to
the zero label. Averaging all unit permutations on the unit labels
instead gives the constant projection there. The disk record alone
does not select a rule for extending that action.

## Two observations of a second law

**Translated inverse (Lean).** Fix the clock at an odd prime $p$.
For an independent real mass array $w$ in registered coordinates,
ask for the means $B(a)=\sum_jD(a+j)w_j$. Then
$$
 \sum_a D(a+i)D(a+j)=p[i=j]-1,\qquad
 \sum_a D(a+i)B(a)=p w_i-\sum_jw_j.
$$
The diagonal is immediate. Off the diagonal put $x=a+j$ and
$c=i-j$. For $x\ne0$ the product is $D(1+c/x)$. Inversion
extended by $0^{-1}=0$ makes $1+c/x$ a permutation, with the
term at zero contributing one too much. Since the sign sums
to zero the correlation is $-1$. This proves the inverse by
summing against $w_j$. In particular known total mass suffices.
With errors bounded by $\epsilon$ on the means, the displayed
formula gives coordinate error at most $(p-1)\epsilon/p$ for
exact total mass, by the triangle inequality (written).

**A failed detector at five (Lean).** For the two
[isospectral pentagon laws](physics-blind-spectrum.md), the
opposite masses sum to $2/5$ at each label, since their nonconstant
Fourier modes are odd. Our sign is even and centered. Consequently
$B(0)=0$ for **both** laws. By the inverse, some translated
reading separates them. [PulseRecovery](../../TDCSG/Physics/PulseRecovery.lean)
proves the failure and separation together with the common weighted
Gram characteristic polynomial. This tests the ambiguity in
[prime Fourier cuts](physics-prime-tensor.md) with a different
observable. Translation here means changing the assignment of
detector weights to known sites. Merely starting the flag clock at
another time leaves every determinant unchanged.

A related constraint on finite preparations is immediate in writing.
Uniform lists on these five sites have rational masses. In fact
neither pentagon law has a uniform finite realization there.
Otherwise doubling or undoing doubling would give rational masses
for the first law. Its first Fourier mode $-i/10$ would lie in
$\mathbb Q(\zeta_5)$. Adjoining $i$ would then leave that
degree-four field unchanged, yet $\mathbb Q(\zeta_{20})$
has degree eight. Thus the translated means and total mass
also exclude exact uniform preparation of those readings on these
sites. This exact finite test is separate from the high-energy
[minimum purity estimates](physics-purity-list.md).

## From the coefficients to the germ

**Lean.** Let $D$ again come from an odd prime, put
$r=p^{-1}\sum_j D(j)e^{-2\pi i j/p}$, $c=2\pi/p$, and use
the [signed interpolation](physics-spin-clock.md) with detector
weights $D$ and nonzero real gain $\epsilon$. Its readout $A(t)$
uses the site array in [SpinGerm](holonomy-spin-germ.md).
For a probability interpretation take $(p-1)|\epsilon|\le1$.
The selected interpolation and gain are additional choices. The
permutation sign itself comes from a determinant. No spin sheet
is required to compute it.

At $u>0$ the [imaginary-time identity](../../TDCSG/Physics/Pulse.lean)
becomes
$$
 \frac{A(-iu)}{2\epsilon\sinh(\pi u)r}
 =\sum_{n\ge1}D(n)e^{-cnu}.
$$
Self-duality puts the very same table on both sides. At integral
$n$ the sample is $\epsilon(-1)^nD(-n)$. For a path starting in
$\Re z>1$, the series with coefficients
$e^{-2\pi i mn/p}\operatorname{residue}(D)(-m)$ at positive
integer $m$ continues along it exactly when $p\mid n$ or the
path misses one. Here $\operatorname{residue}(D)$ is the normalized
positive-exponent transform. This is `Single.path`, about the
translated **dual** series.

Let $L(z)$ be the ordinary partial-sum limit of $\sum D(n)n^{-z}$
for $\Re z>0$. With $C(z)=\cos(\pi z/2)$ and $b=1$ when
$D(-1)=1$, or $C(z)=\sin(\pi z/2)$ and $b=-i$ otherwise,
$$
 r(c^{-1})^z\Gamma(z)L(z)=\frac{b}{2C(z)}L(1-z)
 \qquad(0<\Re z<1).
$$
[PulseOrdinary](../../TDCSG/Physics/PulseOrdinary.lean) proves
ordinary convergence and specializes the two
[direct Mellin evaluations](holonomy-cotangent-spectrum.md).
The separate `Single.equation` gives the entire identity
$2C(z)r(c^{-1})^z L(z)=b L(1-z)/\Gamma(z)$ using Mathlib’s
continued L-function. This construction supplies no spectral
operator with the zeros as eigenvalues.

## Controls and reproduction

Run from the repository root.

```sh
lake build TDCSG.Physics.Pulse
lake env lean --run scripts/physics/Pulse.lean --check
```

The [script](../../scripts/physics/Pulse.lean) computes clockwise sites by
floating-point trigonometry, checks clearance, then uses integer
delay matrices and fraction-free elimination. It independently
compares signs to trial division and square enumeration. The
geometry checks are numerical. The integer checks cover the stated
finite inputs. The general theorems use the Lean modules above.

* At radius two the plotted sites are
  $-1+1.5\exp(2\pi i(2-j)/7)$. The bits are $0111000$.
  Reducing the turn rate to $0.99$ of nominal reproduces these bits
  on the first two blocks of seven and differs on the block starting
  at tick 70. This tests the effect of a constant rate at one radius,
  well short of a [smooth two-center passage law](smoothing-signed-cap.md).
* At seven the radii $1.5,2,2.7$ give respective widths $1,3,6$
  and the same signed table. The first lies below the certified
  [sevenfold infinitude threshold](critical-switch-substitution.md)
  and the others above it for equal orders. The table alone cannot
  diagnose that transition.
* At 24 a single disk record supplies the local factors at three,
  four and eight. The product of the first and the folded sign at
  eight is primitive of conductor 24. At stride seven this product
  is positive while the full determinant is negative.
* For interval words of orders 3 through 15 the script checks
  every stride, composition through order nine, and the recovery
  formula for sample integer masses at the odd primes. It checks
  stride three at all initial phases in both directions. A repeated
  two-tick word falsely labelled as six has singular reference.

The [fivefold local observer](walls-golden-local.md) needs a
registration between sites and colors. A global five-tick phase
change leaves the complete family $P_n$ unchanged. Thus deriving
these matrices alone cannot choose among five cyclic registrations
of a residue label. Testing a mark at each site would require an
additional relation between its local placement and the arithmetic
class. The same missing registration is visible in the translated
mass experiment.
