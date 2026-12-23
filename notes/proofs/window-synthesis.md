# What returns with a holomorphic germ?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**With sevenfold turns at radius $1.623576155884372$ or larger, any two
strict paths from zero to the same point transport a given germ
identically. Yet a return arbitrarily close to zero can change its
linear coefficient by a fixed amount.** Even when
every Taylor coefficient stays exactly the same, one analytic function
may fail to represent the transports in any neighborhood of zero.

For fivefold turns, two internal charts can tell us which exact
returns are possible. At observation radius four the existence of an
occupied pair with a prescribed displacement even detects a motion to
the rightmost tip, provided the motion radius exceeds four.

## Three return tests

Take the disks about $-1,1$ of [Hearn et al.](https://arxiv.org/abs/2302.12950)
with common order $n$ and radius $s$. A strict motion $a$ from $x$ to
$y$ uses a finite word active at some smaller closed radius. The
[affine map](../../TDCSG/Continuation/GermMotion.lean) of this word is
$z\mapsto y+u(z-x)$, with $u^n=1$ for $n\ne0$. A holomorphic germ
$p$ remembers a function only up to agreement near $x$. To transport
it to $y$, compose with the inverse map. In the local coordinate
$z-y$ the new coefficient of degree $k$ is $c_k u^{-k}$, where
$c_k$ was the coefficient at $x$ in the coordinate $z-x$.

At $n=7$, $x=0$ and **$s\ge B=1.623576155884372$**, the tests
separate as follows. Lean proves the classification
[at the endpoint](../../scripts/continuation/StrictReturnEndpoint.lean) and
[above it](../../TDCSG/Continuation/ReturnGermLimitSeven.lean).

| Test | Which germs pass? | Example |
| --- | --- | --- |
| All strict paths to each fixed endpoint agree | Every germ | All powers of $z$ pass |
| Each transported coefficient tends to its original value as $y\to0$, uniformly over the paths to $y$ | $c_k=0$ unless $7\mid k$ | $z$ fails |
| A single function analytic near zero induces every transported germ there | Only constants | $z^7$ fails despite passing both earlier tests |

The second test includes $y=0$. It compares numbers obtained after
recentering each series. The last test compares functions on overlapping
neighborhoods. No topology on the total space of germs is required.

**Exact loops.** Path independence reduces to invariance under loops
by reversing one path. For odd $n$ a nonidentity slope at zero would
put two distinct reachable affine frames over one endpoint and force
$n/2$ to be an algebraic integer. Thus `odd_loop` works at every radius.

**Limits.** A slope qualifies for `NearSlope` if its strict endpoints
have $x$ in their closure. This includes slopes of exact loops.
For every $n\ne0$, [`coeff_iff`](../../TDCSG/Continuation/ReturnGermLimit.lean)
says that each such $u$ must satisfy $u^k=1$ at each nonzero coefficient.
Indeed a violation gives the same positive error every time that slope
occurs. There are only finitely many slopes. One neighborhood excludes
all those that do not qualify, so the test implies **simultaneous exact
equality of all coefficients** throughout that neighborhood
(`coeff_iff_eventually`).

At seven the [scaled copy](critical-rotation-centres.md) yields an
algebraic $C$ with $0<|C|<1$. For every seventh root $u$, `seven_scales`
gives strict motions of slope $u$ from zero to
$$
y_j=C^j(1-u),\qquad j=0,1,\ldots .
$$
A primitive $u$ detects precisely the forbidden degrees. Conversely
divisibility gives exact equality at **every** endpoint, however distant,
by `coeff_eq_of_dvd`.

**Why the endpoint works.** The certificate initially gives closed
tests at $B$. From any algebraic integer seed, turns about $\pm1$ by
roots of unity preserve algebraic integrality. Every tested distance
is again an algebraic integer, since its square is the product of a
difference and its conjugate. The maximum for a finite word inherits
this property (`wordCost_integral`). The exact rational $B$ lies
strictly between one and two, so it cannot equal that maximum.
Thus each word at zero works at some smaller radius with the same
slope (`strict_frame`). In particular the strict orbit at $B$ is
infinite (`strict_infinite`). The margin can depend on the word.

**One representative.** The empty motion fixes the germ at the source.
At each nearby strict endpoint the transported value is still the value
at the source. If distinct endpoints accumulate there, the
[identity principle](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Analytic/IsolatedZeros.html#AnalyticAt.frequently_eq_iff_eventually_eq)
forces local constancy. At an isolated source ordinary loop invariance
suffices. This is `representative_iff` for all $n\ne0$. Compare
[`five_extension_obstruction`](../../TDCSG/Continuation/HolonomyExtension.lean),
which takes a transcendental seed in the open fivefold union at the
outer necklace radius and rules out a global analytic invariant for
a nonconstant germ. The local test here needs only accumulation.

The [downstream controls](../../scripts/walls/WindowSynthesis.lean) quantify
both failures for $s>B$.

* For $z^7$ the transported value is zero, while the degree-seven
  Taylor polynomial at zero predicts $y^7$. At arbitrarily small
  nonzero endpoints the absolute error divided by $|y|^7$ is exactly
  one (`seventh_remainder`). This fails the value remainder test in
  [Whitney compatibility, section 2.6](https://arxiv.org/pdf/1709.00932#page=6).
* Fix any degree cutoff $d$ and put $m=7(d+1)$. The germs $z^{m+1}$,
  $z^m$ and $0$ give identical coefficients through $d$ along **every**
  strict motion from zero. They pass just the first test, the first two, and
  all three respectively (`finite_jets`).

## Recovering an exact slope from fivefold charts

Write $\varphi=(1+\sqrt5)/2$ and $R=\sqrt{3+\varphi}$ for the first
fivefold infinite-orbit radius. Let $T(x)$ be the corresponding
threshold of seed $x$, and put $K_r=\{x:T(x)\le r\}$.
For $\zeta=e^{2\pi i/5}$ and $b\in\mathbb Z^5$ of sum zero put
$$
P(b)=\sum_j b_j\zeta^j,\quad I(b)=\sum_j b_j\zeta^{2j},\qquad
p_i(x,b)=\zeta^i(x+1)-1+2P(b).
$$
At observation radius $r>R$ with $T(x)\le r$, [chart](walls-star-model.md)
$S_i(x,r)$ contains $I(b)$ exactly when $p_i(x,b)\in K_r$.
Keep the axes, units and indices. Allow a common set $E$ of erased
internal sites. Require the erased set to have arbitrarily large holes.
For instance, one may erase a half-plane.

Suppose $T(x),T(y)\le r$ and **$T(x),T(y)<s$**. The radii $r$ and $s$
may be in either order. By [`five_chart_iff`](../../TDCSG/Continuation/ReturnGermLimitFive.lean)
the following are equivalent.

1. There is a strict motion $x\to y$ of slope $\zeta^i$ at $s$.
2. Some weight-zero $b$ satisfies $p_i(x,b)=y$.
3. For some $v\in\mathbb C$,
   $$(S_0(y,r)+v)\setminus E=S_i(x,r)\setminus E.$$

Moreover the aligning shift is $v=I(b)$ (`five_alignment_iff`).
[Erasure recovery](walls-orbit-row.md) first restores equality of the
full translated sets. Since chart zero contains zero, $v$ now labels
an occupied site on the other side. Recenter there. Equality of the
two aligned rows identifies the physical offset, giving the endpoint
equation. Conversely every such label gives a global word.
[Fivefold attainment](../../TDCSG/Walls/CutDescentAttainment.lean)
realizes its affine map at an intermediate radius above both thresholds
and below $s$, possibly by changing words.

For $T(x)<s$, each of the five physical charts accumulates at $x$.
Continuity of $T$ keeps nearby endpoints below $s$, so `five_returns`
realizes every slope at points arbitrarily close to but distinct from
$x$. Thus `five` gives the multiples-of-five test and the constant-germ
test. The exact test needs just charts 0 and 1 of $x$.
If they align as in item 3, a primitive loop imposes the same
divisibility condition. If they cannot align, every germ is path
independent, since any nonidentity fifth root generates all five
(`five_path_iff`). For $R<s\le T(x)$ the strict orbit is finite and
all three tests agree (`five_isolated`).

### What the ordered pair detects

At a fixed $r>R$ only finitely many infinite physical orbits have a
chart where some finite patch fails to recur with bounded gaps.
A finite list of occupied patterns detects every such failure. One hit
fixes the chart relative to that hit and identifies the physical orbit.
The proof gives no general search radius.
[Exceptional orbits](walls-star-exceptional-orbit.md)

At $r=4$ exactly the orbit of $5$ fails, in all five charts.
For $T(x)\le4$ and $s>4$, `five_tip_iff` turns this into a motion test.
$$
\exists\, t,t-5\in S_i(x,4)
\quad\Longleftrightarrow\quad
\text{there is a strict motion } x\to5 \text{ at }s
\text{ with slope }\zeta^i.
$$
Here the label $(4,-1,-1,-1,-1)$ has internal coordinate $5$ and physical
displacement $10$. Two controls show exactly where this shortcut fails.

* At $s=4$ the tip has no strict first letter. All its germs admit
  representatives even though its charts 0 and 1 align.
  At each $s>4$ it has all five exact return slopes.
  [`tip_local`, `tip_false_positive` and `tip_loops`](../../scripts/walls/WindowSynthesis.lean)
* Observing at **any** $r>4$ gives the pair with bounded gaps in every
  eligible chart, including those of zero.
  [Independent pair tests](referee-report-exceptional-orbit.md)
  Yet no strict path from zero to $5$ exists even for $s>4$.
  It would carry a primitive loop back to zero by conjugation.
  The full two-chart comparison still separates these seeds
  (`tip_inaccessible` and `separated_charts`).

The [independent tip check](../../scripts/reviews/WindowSynthesisReview.lean)
also finds the unique translation $+5$ from chart zero of $5$ to
chart zero of $-5$ at four after any such erasure. The corresponding
slope-one motion from $-5$ to $5$ exists exactly for $s>4$.
The same displacement has overlap area zero at four.

## What an occupation reading costs

**Counting distinct charts.** For a summable complex mixture of
distinct translated charts $S_j$ with radii $r_j>R$, observe
$\sum_j c_j\mathbf1_{S_j}(t)$ at all surviving internal sites.
These values determine every coefficient. Repeated sets yield only
their total. [Boundary jumps](walls-arc-tomography.md) isolate a radius
and leave a finite sum of translates of its coefficient function.
[Character sums](walls-mask-spectrum.md) prove this operation injective
for summable functions on the discrete plane.

* With all sites observed and readings bounded by $\epsilon$, a
  coefficient at a radius with $m$ nonzero terms has magnitude at most
  $2^m\epsilon$. For a two-point convolution mask itself, error $\eta$
  and absolute mass $M$ give the sharp bound $|c(x)|^2\le M\eta$.
* With the erasure above, a mass bound and cutoff $t_0>R$ give a common
  tolerance for any requested accuracy on coefficients at $r_j\ge t_0$.
  But any bounded crop plus finitely many physical probes misses a
  difference of two zero-seed charts at arbitrarily close radii, with
  coefficients $1,-1$. Extracting boundary jumps uses dense probes.
  [Surviving observations and the finite counterexample](referee-report-arc-rows.md)

**Six known alternatives.** At $r=\sqrt{17/2}$ take the six translates
of one zero-seed chart in the [parity experiment](walls-adaptive-readout.md).
For inputs 0 through 5 the three probe strings are `011100`, `001000`
and `000001`. After a hit on the first probe use the second answer.
After a miss use the negation of the third. This reads even parity
with two queries. The ordered physical offsets span less than two.
A horizontal disk slice allows at most two adjacent changes per site.
Parity changes five times, so even two arbitrary fixed sites fail.

![The six charts, three probes and the two-query parity tree.](../figures/physics/window-adaptive.svg)

**Coherent storage.** Copy one occupation bit to the environment,
then discard that copy. In counting space on distinct charts every
encoded qubit has a site defeating exact recovery, even when the
receiver's chart labels also delete that site.
[The decoder theorem](physics-site-decoder.md) uses the preceding
summable-mixture injectivity on products of amplitudes.

With one planar area space $L^2(\mathbb C)$ per radius, the site
at physical input $z$ multiplies sector $i$ by
$\mathbf1_{K_{r_i}}(z-x)$ at offset $x$. For $N$ distinct radii
above $R$, an [area code](physics-diffuse-window.md) stores $N$
logical dimensions with every site individually private. The coherent
receiver can correct any one specified bit. The sector alone is also
private. A classical reading of the whole surviving row can identify
the encoded basis letter. [Receiver and measure checks](referee-report-site-window.md)

For the [swapped code](physics-two-sites.md) at radii $4,5$, query
internal sites $0,5$ together. On basis letter $k=0,1$ their joint hit
probability is
$$
J_k=\frac{|K_4\cap(10-K_{4+k})|}{|K_4|+|K_5|}.
$$
For letter zero the contact is the single point $5$. For letter one
the lens contains a disk of radius $1/2$. Thus $J_0=0$ and
$J_1\ge1/328$. A double hit certifies letter one. Either letter can
miss. Copying this conjunction defeats exact recovery. For every
swapped pair $R<r<s$ a conclusive second site exists arbitrarily far
in the internal plane with the first fixed at zero. There is no
uniform probability estimate here.

![The exceptional displacement gives a point contact and a positive-area lens.](../figures/physics/window-joint.svg)

The [two plates](window-plates.md) use exact tests on the plotted crops.
The second shows one representative offset. Its probabilities integrate
over the full supports.

**One encoder or many.** Any $m$-outcome measurement on $d$ dimensions
can use $md$ distinct radii above $R$. For each allowed erasure the
[finite list of sites and outcome map](physics-observation-menu.md)
can stay fixed while the input isometry varies with the measurement.
The list separates disjoint compact supports of different letters.
For a support decoder using $q$ bits on $N$ letters, one bit with common
probability strictly between zero and one forces $2N\le2^q$.

With $m_1m_2d$ sectors indexed by outcome pairs and input coordinates,
two measurements can share a single private input isometry for all
allowed erasures exactly when they admit a joint measurement with
those operator marginals. Concatenate the two lists for necessity.
For sufficiency realize the joint measurement and project its output.
[Shared input and query bounds](referee-report-window-readout.md)

## Arithmetic dimension and symbolic reconstruction

The sevenfold return distances give an algebraic argument for a
transcendental series. Fix the clockwise primitive factor $u$ at $s=2$.
The [scale test](../../scripts/reviews/WindowSynthesisReview.lean) and the
[sum of actual distances](../../scripts/continuation/WindowScaleSum.lean)
give a single algebraic contraction $C$ for which
$$
\sum_{j\ge0}\frac{|y_{5\cdot7^j}|}{|1-u|}
=\sum_{j\ge0}|C|^{5\cdot7^j}
\quad\text{transcendental}.
$$
These are selected scale indices. They need not count disk letters.

More generally take a common integer base $b\ge2$, algebraic $0<x<1$
and finitely many rational polynomials $f_i$ with $f_i(0)=0$.
For the series $\sum_{j\ge0} f_i(x^{b^j})$, form a matrix with entries
$\sum_{j\ge0}[X^{mb^j}]f_i$ for positive $m$ through a common degree
bound with $b\nmid m$. These sums are finite.
[`finrank_weighted_modAlgebraic`](holonomy-mahler-chain.md) gives
the rank as the rational dimension of the readings modulo algebraic
reals. For the return example the column has a one at $m=5$.
At base six the monomials $X^2,X^3$ give independent classes, while
$X^2,X^{12}$ agree modulo algebraic reals. The stronger assertion
about transcendence degree has a written argument. At a suitable
transcendental input even the algebraicity test fails in both directions.
[Input and scale controls](referee-report-scale-chain.md)

**Which slope is being read?** For an irrational real field element
$a\in(0,1)$ in $\mathbb Q(e^{2\pi i/7})$, `seven_anchored` gives at
$s>B$ arbitrarily small nonzero $d$ and one pair of words per chosen
placement serving all phases $t$. The selected sites are $\{t+ja\}d$,
where braces take the fractional part.
The bit $\lfloor t+(j+1)a\rfloor-\lfloor t+ja\rfloor$ selects the
translation $ad$ or $(a-1)d$. Their difference recovers $d$, then
the first recovers $a$. The real coding slope $a$ and the complex
affine slope $u$ play different roles.

At radius $1.6235761558844$, any finite batch of phases and finite
prefixes for a target $0\le a<1$ can be matched by a single larger
admissible slope. Even the golden target works this way, though no
pair realizes its full all-phase record at seven.
[Prefix checks](../../scripts/critical-radius/RotationCentres.lean)
Conversely the first bit at phase $1-b$, $0<b<1$, tests $a\ge b$,
and two executing words fix $a$ even when bases, radii and phases
vary. [Registered bits and word recovery](referee-report-rotation-centres.md)

**How far can the certificate descend?** The first sevenfold
infinite-orbit radius $R_7$ satisfies $1.621<R_7\le B$.
For a fixed nonidentity seventh root $u$, two active rotation words
about distinct centers $p,q$ have price equal to the larger of
their maximum pre-letter distances plus $11|p-q|$.
Each price exceeds $R_7$. Their infimum equals $R_7$ exactly when
one infinite critical seed admits approximate spin returns of a
prescribed square root of $u$ at every enlargement.
[Price and spin equivalence](critical-rotation-centres.md)
The certificate gives prices below every $s>B$. At $B$ itself the
closed spin action at zero has all fourteen approximate phases
and just the two exact phases $\pm1$. Squaring forgets the sign.
Different lifts can even give the same sign.

For **each** $\epsilon>0$, [`seven_phases`](../../scripts/continuation/StrictReturnEndpoint.lean)
gives one $1<t<B$ such that at every $r\ge t$ all fourteen phases
occur at distances strictly between zero and $\epsilon$. To get any
slope $u$ including one, fix a strict nonzero return with primitive
slope $v$ near enough to zero. Its word still acts at all nearby
seeds. Prepend a sufficiently close return with slope $u/v$ so the
endpoint stays in the punctured ball (`seven_punctured`). Take a
common radius for the finitely many resulting words and choose
the sign of each lift. This does not give one $t$ for every accuracy.
The all-phase coding construction also needs room at varying seeds
and still assumes $s>B$.

[Scale persistence](critical-sturmian-scale.md) goes in another
direction. A uniformly positive available displacement at every
enlargement would force algebraicity even with varying irrational
slopes. A placement gap for one eligible slope would force the
factor of every sufficiently fine loop of infinite seeds to be one
throughout a right neighborhood of $R_7$. The value and algebraicity
of $R_7$ remain open here.

## What must hold simultaneously?

A finite [spin register](physics-spin-symmetric.md) asks for one
attained lift per position permutation respecting composition.
Assume at least two sites and the full symmetric position group.
Each generator moves one cycle with constant phase giving $-1$ per
lap, and phase one at fixed sites. Such a choice exists exactly when
an even cycle leaves some site fixed and either an odd cycle exists
or the number of sites is odd. Two overlapping half-turns on three
sites give a section and precisely the even sign masks over the
identity. This model assumes the generators are available.

For [smooth twists](smoothing-sigmoid-sweep.md) about $0,1$, one
forward word approximates a whole finite ordered target tuple from
distinct seeds. The left profile must be continuous and injective on
positive radii. The right turn is a squared-radius logistic with nonzero
multiplier and width and positive integer order. Every point of the
plane must have a forward path to an irrational turn about a center
different from the reached point. A common fixed point can defeat
this assumption. Target collisions are possible in the closure
even though every word preserves distinctness. No length bound follows.
[Spin and smooth controls](referee-report-spin-sweep.md)

Three tests would sharpen the comparisons.

1. Find a nonidentity limiting slope at an infinite seed at every
   enlargement of $R_7$, allowing the seed to vary. The
   [`moving_returns` criterion](../../scripts/reviews/ScaleChainReview.lean)
   would give the first radius as the all-phase placement infimum
   for every eligible slope.
2. Bound the observation radius needed to reject a false proposed
   chart alignment when the physical offsets are separated by a
   specified amount. A fixed number of marker sites alone gives
   no search bound.
3. Decide whether every private area encoder leaks some two-site
   conjunction, or whether the swapped code's behavior needs its
   particular supports.

## Verification and reproduction

The [library inventory](window-synthesis-roots.txt) lists 427 public
theorems by subject. The [downstream inventory](window-synthesis-scripts.txt)
lists 229 theorems in 26 scripts. The integrated library export
and the script exports passed Lean's default kernel. All 4,654
engine checks and 16 animation checks passed. Both SVGs regenerated
byte for byte. The axiom checks reported only
`propext`, `Classical.choice` and `Quot.sound`.

The hypotheses in these declarations
matter. In particular, the sevenfold geometric certificate bounds the
first infinite-orbit radius from above. The smooth density theorem needs
global irrational access. The quantum statements specify the receiver
and operations. A theorem about a selected sampling rule need not hold
for the word length clock.

The independent reviews cover [orbit exceptions](referee-report-exceptional-orbit.md),
[arcs, rows and summable mixtures](referee-report-arc-rows.md),
[site recovery](referee-report-site-window.md),
[finite joint readout](referee-report-window-readout.md),
[spin and smooth turns](referee-report-spin-sweep.md),
[arithmetic scales](referee-report-scale-chain.md) and
[centres and phase data](referee-report-rotation-centres.md).
The [integrated referee report](referee-report-window-synthesis.md)
checks the return tests, the combined claims and both figures.

To run the examples from the repository root, use the pinned toolchain
and locally installed dependencies. The figure check regenerates both
SVGs in memory and compares the resulting bytes.

~~~sh
set -eu
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
caffeinate -i lake test
for m in $(awk '!seen[$1]++ {print $1}' notes/proofs/window-synthesis-scripts.txt)
do
  case "$m" in
    WindowPlate) caffeinate -i lake env lean --run scripts/*/"$m.lean" --check ;;
    *) caffeinate -i lake env lean scripts/*/"$m.lean" ;;
  esac
done
~~~
