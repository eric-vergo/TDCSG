# Independent review of collar crossings and detuned pulses

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The finite-word bounds and detuned decoding theorems pass. The written
regular-band estimates give a lower passage scale of $1/(R^3\eta^2)$
from a fixed compact set and many collar crossings before entry for
bounded area densities. The pulse controls give both tolerance of a
finite disagreement and a collision at every reading length in the
uncalibrated model. [Proofs and rational controls](smoothing-collar-transport.md)

## First hits and marked transitions

Changing variables through each area-preserving twist puts the inverse
letter on the cutoff and retains that letter's original probability.
Testing the inverse drift against any measurable $h\in[0,1]$ bounds the
forward increment by its $L^1$ norm $J$. Because the cutoff vanishes on
the target, this gives one charge $J$ per tick for the ordinary first-hit
probabilities. The constant-weight finite recursion also handles a
transition that enters the target from a marked patch. The loss of
weight there is $p(1-\sigma)$ times the continuation value at its
successor. Monotonicity in the number of ticks makes the remaining term
nonnegative and gives the bound independent of horizon for the
discounted integral on the successor patch. [Lean bounds](../../TDCSG/Smoothing/CollarTransport.lean)

For the compact transfer, use density of the *inverse* forward orbit
at the limiting rates to cover the initial compact set by forward
images of the successor patch. Strict membership in the open patch and
continuity in the row parameter preserve a finite cover. Its finitely
many intermediate sets are uniformly bounded because one letter can
increase distance from zero by at most two. On those sets the cutoff
is one. The nonnegative forward drift off the target bounds the cost
of propagating the discounted integral by $J$ per letter. The same
finite-cover argument with forward words gives almost-sure entry in
each row by hitting the open exterior $|z|>R$. A bound on the initial
area density converts the integrated estimate into a probability
bound. The argument controls fixed patches, with patch-dependent
constants. [Compact transfer and crossing patches](smoothing-collar-transport.md#2-area-balance-and-transfer-to-a-compact-set)

I checked both directions of the crossing using the indicated rational
unit vectors. For $.89\le\alpha\le1$, the logistic angle is at least
$2(.89)/(1+11/4)>.47$ and the exponential angle is at most
$2/(8/3)=.75$. With these common angle bounds, the first vector moves
from $\ell\ge.49$ to $\ell<-1/20$. The second moves from $\ell\le-.44$
to $\ell>1/20$. The strict bounds give open balls independent of the
row. The left turn keeps the radius there below the guard.

## Guard geometry and the pointwise bound

On the guard, $A=R/c$ and $R\ell(g,0)\to-D-\log c$. The guard value
tends to $(D+\log c)/c>1$ at its forward point, a minimum on that
circle. The axial log ratio decreases outside the guard because
$g>1/(1-\alpha)$ eventually. The target has positive potential there
and the regular transition band has one root per ray at each of its
levels. In the forward angular sector, the potentially subtractive
term in $-F_t$ is at most $(1+o(1))/c$. Outside that sector it is
exponentially small. This is the derivative bound needed for the
cutoff and its angular correction. [Cutoff construction](smoothing-collar-transport.md#3-a-cutoff-with-inverse-drift-of-order-r3eta2)

With the stated signs the mean field is $-i\nabla V/2$ and its flow
derivative of $\chi(F)$ vanishes. This cancels the first-order drift
for both forward and inverse averages. In the narrow sector write
$w=R|\theta|$. The bound $A\lesssim R/(1+w^2)$ and $y^2\le w^2$
give the second-order integrand $O(\eta^2 R^4/(1+w^2)^3)$.
Integration in angle saves one factor of $R$. Out of that sector
$A,B$ are bounded and contribute at most $O(\eta^2R^2)$. Any exact
one-letter arc meeting the band has speed fixed by its own preserved
radius. The radii therefore vary too little to leave the polynomial
derivative estimates needed for the third-order remainder. This gives
$J=O(R^3\eta^2)$.

For point starts the forward correction uses angular velocity
$\lambda=-V_t$. The weighted mean of the residual uses weight
$1/\lambda$, so the primitive of $(b-B_2)/\lambda$ is periodic. It
is flat at the edges of the level band because the cutoff derivatives
are flat there. The angular integral bounds its size by $O(R^3\eta)$.
Adding this correction to the cutoff reduces its forward drift
uniformly to $O(R^3\eta^2)$. The nonnegative stopped test then gives
$\Pr_z(T\le N)\le C R^3(\eta+N\eta^2)$ on a fixed compact set.
For a bounded area density the integrated argument gives the bound
$CMNR^3\eta^2$. [Point-mass proof](smoothing-collar-transport.md#4-point-masses) ·
[Stopped inequality](../../TDCSG/Smoothing/RandomTwistWords.lean)

I separately solved the two scalar root equations at $R=100$ with
60-digit decimal arithmetic. The Lean script checks rigorous rational
brackets for these same roots and the threshold signs.

| Gap $d$ | Maximum axial value | Value on the axis at $B/A=\alpha$ | Strict guard | Forward maximizers |
| ---: | ---: | ---: | :---: | ---: |
| $-.054$ | $0.7740938636$ | $0.5695924319$ | no | 2 |
| $-.058$ | $1.1498355759$ | $0.8460700633$ | yes | 2 |
| $-.061$ | $1.5470716505$ | $1.1383636407$ | yes | 1 |

The axial maximum compares with the guard target. At fixed abscissa
the derivative in $y^2$ has the sign of $B/A-\alpha$. The second
threshold compares with the optimized forward support and explains
why the first row can lose its guard while the support stays split.
[Rational replay](../../scripts/smoothing/CollarTransport.lean)

## Flag comparison and collision

The distance bound compares equal ticks on the very same turning
circle. It can charge a rim equality, regardless of the sign of the
detuning. Taking a union of susceptible ticks with the raw substitution
set covers every hard error, so the existing hard certificate applies
when each candidate fits the combined budget. The directed angular
bound allows full wraps by bounding the candidate count for a wrapped
interval by the number of grid sites in its block.
[Lean detuning and decoding](../../TDCSG/Smoothing/CollarTransportPulse.lean)

An independent Cartesian iteration at order eight gives tick 26 as
the only disagreement and the only radially susceptible tick, with
every radial comparison more than $0.0042$ from equality. Enumerating
all 86 admissible triples at orders three through eight gave minimum
cross-order Hamming distances of six at 30 ticks and seven at 31.
The 31-tick comparison therefore leaves two additional substitutions
after the detuning charge.

With the tuned logistic angles of the six and seven order
collision, the three inside phases of the common eight-grid have
$2\cos\theta\ge1.11114$ and the other five have
$2\cos\theta\le0.39019$. These separate the entire range of seed radii
in the construction and prove equality of the infinite smooth
records. The hard reference grids each have one rising edge and hence
their own distinct least periods. The running radius differs between
the two candidates. [Pulse proofs](smoothing-collar-transport.md#5-susceptible-ticks-at-physical-radius-two)

## Verification and replay

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/smoothing/CollarTransport.lean
~~~

The library and all 23 example modules built in 11,842 jobs. The 20
unused-tactic warnings were from the existing eightfold and twelvefold
critical-radius modules. All 4,654 self-tests passed. The engine
reported no errors in 16 animations and no labels closer than three
pixels. The rational replay passed. Fresh clients used each of the two
topic modules, `TDCSG.Smoothing` and `TDCSG`. They specialized the mark
bound to zero discount and horizon zero, the early bound to seven
ticks, the tuned periods to the six/seven pair, and decoding to orders
four and eight with the 31-tick certificate.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [public root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

~~~lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Smoothing.CollarTransport"
~~~

All 35 public roots passed `#check` and `#print axioms`. The export
matched 17 theorems, 15 definitions, one inductive type, one constructor
and one recursor by name and kind. Lean 4.36.0 accepted the
209,458,644-byte export in the default kernel from an empty environment.
The closure contained 27,385 theorems, 7,917 definitions, 877 inductive
types, 961 constructors, 879 recursors and two opaque constants. Its
axioms were `propext`, `Classical.choice` and `Quot.sound`. The two
modules and the script contain no proof placeholders, native decision
shortcuts or new axioms. All eleven project roles parsed. I verified
local links and anchors in the guides and report and compared the
portable goal byte for byte.

The regular-band proof uses a fixed positive fold margin and the
crossing estimate uses fixed patches of positive area. A matching
upper passage bound, a limiting time law and control of a shrinking
core collar remain open. Estimating the inverse-word cover as a patch
shrinks would test whether the crossing argument can reach that scale.
