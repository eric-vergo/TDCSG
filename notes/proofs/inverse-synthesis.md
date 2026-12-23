# Recovering the radius from one fivefold photograph

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**One nonempty, calibrated photograph determines the disk radius
to within $C/N$**, where $N\ge1$ is the radius of the photograph.
It suffices to keep the set of squared distances between points.
A bound on the disk radius gives a fixed error allowance on those
numbers. The seed, rotation index, crop centre, pair labels, directions
and multiplicities may all be unknown.
The full distance set determines the radius exactly. Even that set
can miss a triple of points occurring just once.

## What the photograph contains

Take the two closed disks about $-1,1$ with turns of order five.
Let $T(x)$ be the first radius giving $x$ an infinite orbit,
$R=\sqrt{3+\varphi}$ the first radius for any infinite orbit, and
$K_r=\{p:T(p)\le r\}$. Require $T(x)\le r$, allowing $r=R$.
For $\zeta=\exp(2\pi i/5)$ and $a\in\mathbb Z^5$ of sum zero put
$$
P(a)=\sum_k a_k\zeta^k,\qquad I(a)=\sum_k a_k\zeta^{2k},\qquad
p_i(a)=\zeta^i(x+1)-1+2P(a).
$$
Choose one index $i$. The [internal chart](walls-star-model.md)
$S_r$ consists of $I(a)$ for which $p_i(a)$ belongs to the **actual
closed orbit** of $x$. For $r>R$ this is equivalent to $p_i(a)\in K_r$.
At $R$ we use only the forward implication. The photograph contains
every point of $S_r\cap\overline B(w,N)$ in these internal units.
There is no cutoff on the number of disk turns.

For a set $S$ let $L(S)=\{\|u-v\|^2:u,v\in S\}$, including zero
when $S$ is nonempty. Let $P_\infty(S)$ consist of the numbers in
$L(S)$ whose possible starting sites $u$ have bounded gaps, meaning
that some fixed radius around every internal point reaches such a site.
We call these numbers persistent.

## Finite resolution

The following results are proved in Lean in
[StarMeter](../../TDCSG/Walls/StarMeter.lean). A second chart $S_s$
may use an unrelated infinite seed and index.

* **Separation.** If $s-r>C/N$, every radius-$N$ photograph at $s$
  exhibits a persistent squared distance $d$ with
  $$
  |d-l|\ge\frac5{(1+s)^2}\qquad(l\in L(S_r)).
  $$
  This compares one crop to the entire competing chart.
* **Noise.** Suppose two nonempty photographs of radius $N$ both
  fit the same nonempty bounded set $D$ to Hausdorff error $\epsilon$
  in squared distances. For every number in either set, the
  infimum of its distances to the other set is at most $\epsilon$.
  The observation $D$ need not be closed. Then
  $$
  2\epsilon(1+\max(r,s))^2<5\quad\Longrightarrow\quad |s-r|\le C/N.
  $$
  Indeed the exact crops are finite. Each squared distance in one
  record has a partner within $2\epsilon$ in the other, contradicting
  separation for a larger radius difference. See `noisy_inverse`.
* **An estimator.** Take the infimum of candidate radii $t$ fitting
  $D$ with some nonempty photograph and $2\epsilon(1+t)^2<5$.
  If $r$ is such a candidate, `estimate_bounds` gives
  $r-C/N\le\widehat r\le r$. This is an existence result. The
  definition uses an infimum over unknown charts, and the proof
  supplies no numerical value for the absolute constant $C$.
* **A limit on exact recovery.** For each $r>R$ and every fixed crop
  there is an $s>r$ with the **same points** throughout $[r,s]$.
  Only finitely many labels in the crop can pass at $r+1$. Choose
  $s$ below their first threshold above $r$ and at most $r+1$.
  See [crop_constant_right](../../TDCSG/Walls/StarMeterCrop.lean).
  This leaves open the sharp rate at which the ambiguity shrinks.

The distinction between point error and squared-distance error
matters. If every true site has a measured site within $\eta$ and
conversely, pair lengths change by at most $2\eta$ under this
matching. The [point_noise test](../../scripts/walls/StarMeter.lean) gives
squared-distance error at most $8N\eta+4\eta^2$. For fixed point
error this estimate deteriorates as the crop grows.

## Why the two planes suffice

**Arithmetic gap.** For weight-zero labels with different physical
norms, [zero_weight_gap](../../TDCSG/Walls/StarMeterGap.lean) proves
$$
5\le
\big|\|P(a)\|^2-\|P(b)\|^2\big|
\big|\|I(a)\|^2-\|I(b)\|^2\big|.
$$
Doubling the direction indices sends $(P,I)$ to $(I,\overline P)$.
Doing it twice conjugates both projections. Convolution with this
conjugate realizes both squared lengths on one integral label.
The [cyclotomic norm](../../TDCSG/Walls/GoldenPairBasic.lean) gives
a lower bound of one for arbitrary labels. Sum zero allows division
by $\zeta-1$ via the geometric sums for $\zeta^k-1$. Restoring the
two squared chord factors multiplies the bound by
$(3-\varphi)(2+\varphi)=5$. The labels $a=e_0-e_1$ and $b=0$
attain the bound since $P(a)$ is the difference of adjacent roots.

A physical displacement between chart points is $2P(a)$ for a
difference label $a$. Its norm is at most $2(1+s)$ at radii through
$s$, so the first absolute difference is at most $(1+s)^2$.
Exchanging the two projections shows that even distinct internal
squared distances, without a prior physical comparison, are
separated by $5/(1+s)^2$ or more. This is `distinct_gap` in the
[downstream checks](../../scripts/walls/StarMeter.lean).

**Uniform rounding.** For arbitrary targets $p,z$ there is a
weight-zero label with
$$
\|p-2P(a)\|\le A/N,\qquad \|z-I(a)\|\le N .
$$
First exchange the planes in [paired rounding](../../TDCSG/Walls/DepthRounding.lean)
to reach internal error $1/2$ with bounded physical error $B$.
For $N\ge2$ add a second label, using `depth_rounding` at budget
$N/2$ on the physical residual. Its internal norm is at most $N/2$
and the new physical error is at most $2D_0/N$ for the constant
$D_0$ of that lemma. For $1\le N\le2$ the first label suffices.
Thus [rounding](../../TDCSG/Walls/StarMeterCrop.lean) takes
$A=2(B+D_0)$.

**A long chord.** The [physical width theorem](walls-orbit-meter.md)
already recovers the radius from one fixed unit directional width
of a full infinite orbit, with inverse Lipschitz constant $1/2$.
Its sublevel estimate gives, for $t=(r+s)/2$,
$$
\operatorname{diam}K_t\ge\operatorname{diam}K_r+s-r .
$$
Take $C=2A$. When $s-r>C/N$, choose two points of $K_t$ at
distance greater than $\operatorname{diam}K_r+2A/N$.
Subtract the chart offset and round both against the same prescribed
internal centre. Their separation still beats $\operatorname{diam}K_r$.
Since $T$ is 1-Lipschitz, both new thresholds are strictly below $s$.
The two points therefore occur in the larger chart. The arithmetic
gap applies against every pair in the smaller chart. This proves
[separation](../../TDCSG/Walls/StarMeterSeparation.lean).

## Symbolic reconstruction and the missing triple

At $r>R$, [mem_persistent_iff](../../TDCSG/Walls/StarMeterPersistence.lean)
identifies persistent numbers exactly as $\|I(a)\|^2$ for a weight-zero
label admitting a placement $T(p),T(p+2P(a))<r$. A strict placement
allows an open set of shifts, giving bounded gaps in every chart.
Conversely take a starting site far enough from the finitely many
threshold contacts that its partner also avoids them.

Consequently, above $R$, proper inclusion of persistent sets is
equivalent to strict radius order. For **all** $R\le r<s$ one even has
$L(S_r)\subsetneq P_\infty(S_s)$. Every lower pair becomes strict
at $s$, and separation supplies a new persistent distance. Thus any
record lying between $P_\infty(S_r)$ and $L(S_r)$ determines $r$,
even if the observer discards an arbitrary selection of nonpersistent
distances. See `radius_eq_of_common_record`.

Two [Lean controls](../../scripts/walls/StarMeter.lean) show what is lost.

1. At $r=4$, chart zero of seed five has internal sites $0,-5$
   corresponding to the physical tips $5,-5$. Squared distance 25
   cannot persist. The norm gap forces every realization to have
   physical length ten, impossible with both thresholds strict.
   A repetitive chart has every distance persistent. Thus the full
   records can be **properly nested at equal radius** (`same_radius`).
2. At $r=(18+\varphi)/4$, every chart has exactly the same squared
   distances, all persistent. The [three-site construction](walls-star-triangle.md)
   at seed $-1-r$ in chart zero has a triple occurring just once,
   while another seed has five repetitive charts. In `hidden_triangle`
   even perfect distance data cannot determine repetition. The
   [exceptional radii](walls-star-exception.md) are countable and dense
   above $R$, with $r^2$ and every witnessing seed in $\mathbb Q(\zeta)$.

The [independent controls](../../scripts/reviews/StarInverseReview.lean)
sharpen both conclusions.

* Under the noise inequality above, two compatible photographs have
  **identical exact squared-distance sets**. Any matched pair of
  unequal readings would violate the arithmetic gap. This recovers
  the underlying set even though the disk radius can remain ambiguous.
* At the three-site minimum, even retaining all directed differences
  $S-S$ loses the triangle. Each of the five charts of a suitable
  repetitive seed has the same differences as the exceptional chart
  and contains no translate of its triangle.
* For every sufficiently large $N$, keep the exceptional seed and
  **all five** radius-$N$ crops about zero. They include the triangle
  in chart zero. There exists a larger radius $s=s(N)$ giving those
  exact crops at the same seed, with all five charts repetitive and a
  strictly larger set of persistent squared distances in chart zero.

![The pair from 0 to −5 in internal space corresponds to the two opposite disk tips.](../figures/physics/fivefold-pair.svg)

![The triangle has twelve further copies of side AB in the crop. Three rim contacts force the full triangle to occur only once.](../figures/physics/fivefold-triangle.svg)

The [two plates](inverse-plates.md) show complete internal crops of
radius ten at left and the corresponding physical constraints at
right. The uniqueness claims apply to the entire charts.

## Arithmetic dimension and the cost of one more observation

The gap proof uses **both** projections of an integral displacement.
Three other experiments separate the role of arithmetic constraints
from the size of the record.

* At orders $7,9,14,18$ let $F$ be the real cubic part of the
  rotation field. For cyclotomic integer generators and irrational
  $a\in F$, arbitrarily small nonzero shifts $h$ with both $h,ah$
  in their integer span exist exactly when the rational span contains
  $vF$ for some $v\ne0$. A [dense rank-four example](critical-cubic-rank.md)
  fails this test. It has no asserted disk realization. For actual
  critical shifts `firstRadius_trichotomy` leaves open whether the
  first radius is algebraic or equals the all-phase placement infimum
  for every irrational field slope in $(0,1)$. If neither holds, the
  short shifts at every infinite critical seed eventually have rank
  four without such a line.
* In the [order-49 graph experiment](physics-single-repeat.md), every
  calibrated gap through 17 entries for zero-total rational weights
  depends only on $(abc)^5(a^2+b^2+c^2)$. At the value $-192$ from
  $(1,1,-2)$, [graph_collision_iff_residual](../../TDCSG/Physics/RepeatFibre.lean)
  reduces an unordered ambiguity to two primitive integer systems.
  The [written argument](physics-repeat-fibre.md) uses Darmon and Merel
  to exclude them. Lean's exact cost of 17 for a different unordered
  triple against this reference assumes those two exponent-17 inputs.
  Whether another nonzero level needs 18 remains open.
* The [first principal tie infimum](resolution-synthesis.md) is a
  series weight. For $b\ge2$, $f\in\mathbb Q[X]$, $f(0)=0$ and algebraic
  $0<x<1$, the [value theorem](holonomy-mahler-value.md) makes
  $\sum_{j\ge0}f(x^{b^j})$ algebraic exactly when $f=q-q(X^b)$
  for a rational polynomial $q$. The dyadic crossing identity then
  makes the infimum transcendental. At that weight one real ordinary
  series reading identifies a Dirichlet character row up to global
  conjugation. [Levels 5 and 25](../../scripts/continuation/MahlerValue.lean)
  agree for principal rows, and distinct rows have no uniform
  positive gap across levels. The finite photograph instead has a
  common squared-distance tolerance under a bound on the disk radius.

## What must work simultaneously?

A word, a family of shortest words and a decoder have different
requirements. Each of the following comparisons uses its own units.

* **Composition and route counts.** A spin lift records a permutation
  and a phase at each input site. Each turn acts on one cycle with
  a constant phase giving $-1$ after a lap. Suppose at least two
  cycles cover the register in a tree, each new cycle meeting the
  earlier union once. With any additional cycles, [Tree.spanning_iff](physics-spin-section.md)
  allows one lift per attained permutation respecting composition
  exactly when the site count or some allowed cycle length is odd.
  On the square and hexagon sharing one site at radius $3/2$ this
  choice exists. Yet for $(0\,1)(2\,3)$, covering all 256 relative
  sign masks at the minimum of eleven signed powers requires
  [ten routes](physics-route-spectrum.md). A route permits edits
  by full revolutions in its blocks. Counting individual signed turns
  gives positional minimum twelve. The general $4m+1$ site family
  for even $m\ge2$ has a [reviewed written proof](referee-report-route-spectrum.md)
  of $6m-1$ blocks and $\binom{2m+1}{m}$ routes. Finite simulations
  test that construction. Lean proves the nine-site result and parts
  of the general argument.
* **One word for many points.** For [smooth twists](smoothing-sigmoid-poles.md)
  about zero and one, start with distinct points on a common positive
  left circle. Assume a continuous left profile injective on positive
  radii and irrational at the starting radius, and a squared-radius
  logistic right profile with nonzero multiplier and width and positive
  order. A common forward word can approximate any prescribed finite
  ordered target tuple, even from antipodal pairs with a persistent
  resonance under common left rotations. The proof uses analytic
  continuation in the angle. It gives no word-length estimate.
* **One decoder for two hidden routes.** In the reflected 27-row
  memory, encode ten logical dimensions and measure entanglement
  infidelity on the maximally mixed input. For route probabilities
  $p_0,p_1$ and absolute pure-marker overlap $h$, put
  $u=p_0p_1h^2$ and $q=(1-\sqrt{1-4u})/2$.
  [Optimal marker discrimination](physics-marker-optimum.md) with
  conditional correction attains the joint decoder minimum $9q/50$
  for the original encoder. Keeping eight columns fixed and varying
  two real amplitude pairs on the last two gives a
  [unique optimum in absolute amplitudes](physics-mode-control.md).
  Its loss $e$ satisfies $|e-9u/50|\le u^2/5$. The second mode improves
  the one-mode optimum by at least $q^2/1000$ when $q>0$. This uses
  all complete finite joint decoders in both comparisons. The optimum
  over arbitrary isometric encoders remains open.

The finite inverse leaves two concrete tests. Can two radii separated
by a fixed positive multiple of $1/N$ give identical crops for
arbitrarily large $N$? Can the entire squared-distance set determine
the radius when known only up to a common positive factor? The second
test would remove the scale calibration used in the norm gap.

## Verification and reproduction

The [integrated review](referee-report-inverse-synthesis.md) includes
the full replay commands and an additional test combining observations.
When the two candidates also fit a common width reading to error
$\eta$ in a fixed unit direction, their radii differ by at most
$\min(C/N,\eta)$ under the crop hypotheses above. The full orbit
used to measure the width can have a different seed from the crop.

The [library list](inverse-synthesis-roots.txt) groups 452 public
theorems by topic. The [script list](inverse-synthesis-scripts.txt)
groups 168 further theorems by module. Lean's default kernel accepted
the proof exports. The only reported axioms were `propext`,
`Classical.choice` and `Quot.sound`. That check leaves all explicit
hypotheses in place, including the two number-theoretic inputs to
the graph result. The route searches and the site counts in the
figures are executable checks.

Read the independent reviews of the [fivefold inverse](referee-report-star-inverse.md),
[orbit widths and smooth motion](referee-report-boundary-poles.md),
[graph readings and rank](referee-report-fibre-cubic.md),
[series values](referee-report-mahler.md), [spin and routes](referee-report-route-spectrum.md)
and [quantum recovery](referee-report-marker-control.md).

Run the public checks, the finite searches and the figure comparisons
from the repository root.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
for m in $(awk '!seen[$1]++ {print $1}' notes/proofs/inverse-synthesis-scripts.txt)
do
  case "$m" in
    SpinSection|RouteReview) caffeinate -i lake env lean --run scripts/*/"$m.lean" ;;
    InversePlate) caffeinate -i lake env lean --run scripts/*/"$m.lean" --check ;;
    *) caffeinate -i lake env lean scripts/*/"$m.lean" ;;
  esac
done
~~~
