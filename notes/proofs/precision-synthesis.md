# The length of a wall that breaks an infinite orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Abstract.** In the fivefold two-disk system, a closed set can cut a
prescribed infinite orbit into finite components. The infimum of its
length grows quadratically in the disk radius. The same estimates work
for countably many prescribed orbits at once. Yet every finite length
budget leaves arbitrarily large finite experiments possible in a single
component chosen for the experiment. We give the exact clearance,
adaptive rank budget and mechanical tap span for a joint test. We also
give a Hausdorff dimension obstruction to choosing one wall for a
larger family of seeds.

[Public theorems](../../TDCSG/Walls/PrecisionSynthesis.lean) ·
[Joint test and counterexamples](../../scripts/walls/PrecisionSynthesis.lean)

## 1. The experiment

Use the [two-disk action of Hearn et al.](https://arxiv.org/abs/2302.12950)
with centers $-1,1$, common radius $r$ and rotations by $\pm 2\pi/5$.
A rotation acts on its closed disk and fixes the exterior. Write $O_r(x)$
for the orbit of $x$. Put $\varphi=(1+\sqrt5)/2$ and
$R=\sqrt{3+\varphi}$, the [first infinite-orbit radius](../../TDCSG/CriticalRadius/Five.lean).
Given forbidden sites $D$, let $C_r^D(a)$ consist of endpoints of signed
words from $a$ whose every prefix misses $D$. Even the empty prefix
counts. Thus a forbidden anchor has empty component. The trip from
the original seed to the anchor need not avoid the wall.

An [affine register](capacity-synthesis.md) groups $4m$ distinct sites
into two links per bit. An admissible half-plane picks one endpoint of
each link. Comparing the two labels for each bit gives a binary word.
A $k$-dimensional quantum code on the $m$ bits uses only realizable
words in its support. One isometric encoder must correct any single
erasure when the receiver knows its position. We supply the grouping,
amplitudes and decoders separately. The
[recovery test](../../TDCSG/Tiling/DistanceRecovery.lean) is proved
internally. Compare [Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034).
Unlimited capacity means that arbitrarily large logical dimensions
are possible, allowing fresh choices. Logical dimension counts basis
states, so a qubit has $k=2$.

Say $D$ suppresses $S$ if no $C_r^D(a)$ has unlimited capacity for
any $x\in S$ and any $a\in O_r(x)$. Define

$$
 W_r(S)=\inf\{\mathcal H^1(D):D\subseteq\mathbb C\text{ closed and suppressing }S\}.
$$

Here $\mathcal H^1$ is one-dimensional Hausdorff measure, possibly
infinite. The cost of a single orbit is $W_r(\{x\})$. In Lean these
are `TDCSG.ThinWall.Suppresses` and `cost`.

## 2. The length theorem

**Theorem 1.** At any fixed radius the infimum is unchanged if we
instead require every component in the prescribed orbits to be finite.
We can additionally require compact nowhere dense walls. For $r>R$,

$$
 W_r(S)=0\quad\Longleftrightarrow\quad
 \text{every }x\in S\text{ has finite orbit}.
$$

If even one prescribed orbit is infinite, $W_r(S)\ge 2(r-R)/P$,
where $P>0$ counts the distinct [critical chord prefixes](../../TDCSG/Walls/LineSafeChord.lean).
Here $P=14$. The separate [projection test](../../scripts/plates/PrecisionPlate.lean)
reduces those prefixes to eight transverse readings and strengthens
the lower bound to $(r-R)/4$. This uses the fact that translating the
input parallel to the chord leaves the transverse reading unchanged
(`PrecisionPlate.eight_test_cost`).

There exist absolute $c>0$ and $R_0>R$ such that, for every $r\ge R_0$
and every **countable** $S$ including at least one infinite-orbit seed,

$$
 c r^2 \le W_r(S)\le 7200 r^2 .
$$

The seeds can vary with $r$. At every $r\ge0$ the upper bound
$1800(r+1)^2$ holds for countable $S$, including the empty set.
The exponent is sharp. Attainment of the infimum in the positive
finite case and an optimal leading coefficient remain open.

**Proof.** A component $C$ satisfies
$|C|\le5|C\setminus L|+5$ for every real line $L$, in extended
cardinalities. Indeed a last moving step into $L$ either starts off
$L$ or uses the unique possible on-line predecessor for that signed
rotation. Include the anchor and the off-line sites themselves. Thus
an infinite component has infinitely many sites off every line. The
[affine criterion](../../TDCSG/Tensor/CensoredSweep.lean) gives
unlimited capacity. Conversely, dimension $k$ requires at least $8k$
sites. This [component argument](../../TDCSG/Walls/WallCapacity.lean)
works for any censor. It gives `suppresses_iff` and `cost_eq_finite`.

Any closed set of finite length has Hausdorff dimension at most one
and therefore empty interior in the plane. Intersect it with
$\overline B(0,r+1)$. Every prefix from either disk stays in the
union, so its censor test is unchanged. Outside both disks the only
possible endpoint is the anchor. This proves `Suppresses.truncate`
and `cost_eq_compact`, since infinite-length competitors impose no
upper constraint on the infimum. If all prescribed orbits are finite,
the empty wall works.

For the reverse implication, translate the critical chord through the
central disk of shifts of radius $r-R$. An orbit point missing the
wall along every prefix segment would have a component dense along
a translated chord. Closedness and orbit density extend the resulting
cover by bad shifts to the whole disk. Project the pieces of wall
back along the corresponding segments. Their projections cover a
diameter and their total length counts the wall at most $P$ times.
Packing separated unit disks of shifts gives order $r^2$ disjoint
contributions for each fixed prefix.
[Length estimates](wall-lower.md) · `linear_le_cost` · `cost_eq_zero_iff`

The [upper construction](wall-price.md) uses the rank-two arithmetic
of the golden projection. In a rotating coordinate the displacement
is $u+v\varphi$ with integral $u,v$ and bounded jumps. Multiplication
by $\varphi-1$ exchanges the roles of the two coefficients modulo
integers. Thin open bands in the resulting circle coordinates exclude
enough successive levels in both signs to trap the integer coordinates.
For each anchor only finitely many first hits are needed. Removing
idle letters leaves countably many possible anchors, even over all
radii. Use shrinking bands along this enumeration and add the limiting
parallel lines for closure. The extra points have zero length. Each
of 100 line families has at most $9(r+1)$ chords of length at most
$2(r+1)$ in the truncating disk. This gives `cost_le_quadratic`.
Combining the two estimates for $r\ge1$ proves `cost_quadratic`.

## 3. Which families can share the wall?

**Theorem 2.** Put $S_\infty=\{x\in S:|O_r(x)|=\infty\}$.
Every suppressing $D$, even without closedness, satisfies

$$
 \dim_H S_\infty\le \dim_H D .
$$

Each such orbit must meet $D$, since otherwise every prefix is safe.
From a point of intersection return to the seed, deleting idle letters.
This covers $S_\infty$ by the countably many images of $D$ under
unrestricted word isometries. Hausdorff dimension is invariant under
each and countably stable. Hence $\dim_H S_\infty>1$ forces
$W_r(S)=\infty$. See `Suppresses.cover`, `Suppresses.dimH_le` and
`cost_eq_top_of_dimH`. For all seeds together `cost_univ` also follows
directly from the [uncut orbit theorem](../../TDCSG/Walls/ThinWallDual.lean)
when $r>R$.

Three [checks](../../scripts/walls/PrecisionSynthesis.lean) locate the boundaries.

* At $R+1$ the open unit disk already costs infinity. Moving the
  critical zero seed by distance less than one preserves infinitude
  at this larger radius. Every countable family containing zero costs
  strictly between zero and infinity (`unit_ball`, `countable_gap`).
* Within the [necklace interval](../../TDCSG/Supercritical/Necklace.lean)
  there is a common radius with positive finite cost at zero and
  zero cost on an entire open ball in the overlap (`overlap_gap`).
  The infinite members are essential in the dimension test.
* Without closedness a countable censor of zero length can protect zero
  and suppress its orbit at $R+1$ (`nonclosed_free`). With closedness
  and zero length, [one anchor](line-safe.md) retains dense access to
  the entire guaranteed central disk.

## 4. A common anchor for two finite requests

**Theorem 3.** Fix $r>R$ and a strict budget $b$ with $W_r(S)<b$.
There is a compact suppressing wall of length below $b$ with the
following property. Choose **after the wall** any $x\in S_\infty$,
integers $m,k\ge2$, crop radius $0<\rho\le r-R$ and clearance
$\epsilon>0$. One anchor $a\in O_r(x)\cap B(0,\rho)$ outside the wall
can supply both experiments below in the same finite component, with
all selected sites in that crop, **if and only if**

$$
 \epsilon < \rho\sin\frac{\pi}{4k}.
$$

| Experiment | Resource and guarantee |
|---|---|
| Labelled affine cuts | $4m$ distinct sites give the stable table of $2m$ rows obtained by flipping each bit in order twice, starting from zero. Recovering the complete labelled rank profile needs exactly $m$ deterministic adaptive queries in the worst case. |
| Mechanical reading of this same table | At slope $m/(2m+1)$, with a free phase per row and no mask, the least span of the $m$ tap times is $2m-2$. |
| Known singleton erasure | A separately chosen tuple of $8k$ distinct sites supports logical dimension $k$ at minimum width $2k$. Each occupied word has a cut at distance at least $\epsilon$ from every endpoint. |

For the [labelled tensor](../../TDCSG/Tensor/StripLabelsRank.lean)
an unknown binary word $u$ chooses one term per four-site block.
Query an admissible cut representing $v$. The corresponding matrix
rank is $4^{d_H(u,v)}$, where $d_H$ counts disagreeing bits. Each
query can depend on earlier answers. The profile is the list of
answers on all admissible cuts.

The mechanical reading reproduces the same table using an external
clock. A tap at time $n$ reads
$\lfloor y+(n+1)\alpha\rfloor-\lfloor y+n\alpha\rfloor$ with
phase $y$ and slope $\alpha$. Span means the last tap time minus
the first. There is no prescribed order on the phases. The encoder's
tuple may overlap the rank placement. Neither equality nor disjointness
is imposed. Intermediate path vertices may leave the crop. For
$m=6,k=2,\rho=1,r=R+1$ this means 24 menu sites, six queries, span
ten at slope $6/13$, and 16 encoder sites with clearance strictly
below $\sin(\pi/8)$.

**Proof.** Choose a compact nowhere dense competitor below $b$ by
Theorem 1. The [protected words](prefix-safe.md) for a switch bank
and for the [clearance construction](clearance-lower.md) each work
on a small ball of starting points about zero at activation cost
strictly less than $r$. Intersect those balls and take the larger of
the two activation bounds. Avoid the preimages of the wall under
**all** prefixes of the combined finite list. These are nowhere dense.
A surviving open part in the central disk meets every infinite orbit.
This order of choices guarantees one anchor, via `Protected.sum`.
Independent applications of an existence theorem for each request
would allow different anchors.

The bank allows any switch order and initial mask. The
[angular packing bound](clearance.md) excludes equality even at
larger width. This gives `bank_and_clearance_iff` and `cost_lt_iff`.
In [`PrecisionChecks.joint_budget`](../../scripts/walls/PrecisionSynthesis.lean)
specialize the bank to two ordinary passes. Its affine table is exact,
so [`full_menu_extracts_iff`](adaptive-profile.md) applies to the
actual cuts. Each tap and its successor supply at most two phase
boundaries. The $2m$ distinct rows require all $2m$ boundaries,
forcing span at least $2m-2$. The [even taps](tap-domino.md) achieve
this span. Conversely any such wall below $b$ witnesses $W_r(S)<b$.

There can be **no uniform size bound** for the components of even
one infinite orbit behind any closed finite-length wall when $r>R$.
Indeed `unbounded_of_length_ne_top` gives arbitrarily many sites in
any positive central crop by taking larger banks. The same wall can
make every individual component finite (`finite_unbounded`). The
anchor changes with the request. At fixed positive clearance and
fixed crop, the angular bound still limits $k$.

## 5. What transfers to other measurements?

Theorems 1–3 connect fivefold arithmetic, affine recovery, adaptive
tensor ranks and mechanical readings. Four changes of experiment
explain why the resource counts do not determine the other inverses.

**Vary one radius.** A fivefold orbit has only five possible slopes
for the unrestricted affine motions. More generally orders $u,v\ge2$
give $L=\operatorname{lcm}(u,v)$ possible slopes. For
$L\notin\{1,2,3,4,6\}$, [FiniteWindow](finite-window.md) optimizes the
left radius over all right radii for existence of an infinite orbit.
The optimum $H$ is attained with right radius $H+2$. Counting
$L+j+1$ reachable affine frames gives thresholds $A_j$ with
$A_j^2\in\mathbb Q(e^{-2\pi i/L})$ and $A_j\uparrow H$, yet
$A_j<H$ at each finite stage. A frame counts both the image and the
slope. At most $L$ frames share a site for a fixed seed. This gives
an arithmetic test for infinitude while leaving algebraicity of the
limit open. It also illustrates why a finite certificate for each
requested size need not certify one infinite object.

**Change the support or the precision.** The even taps in Theorem 3
can be used as an integer translation pattern in a separate linear
experiment. For $m$ distinct integer offsets $J$ and arbitrary complex
weights, put $P(T)=\sum_{j\in J}w_jT^j$, where $T$ translates by a
fixed nonzero complex step. On counting-measure inputs with
$\|f\|_1\le M$ and $\|P(T)f\|_\infty\le\eta$,
[SparsePower](sparse-power.md) gives
$|w_b||f(x)|^m\le K_J\eta M^{m-1}$ for each $b\in J$.
The least uniform natural exponent is $m$. For fixed nonzero $P$,
the least exponent with a weight-dependent constant is one plus
the largest unit-circle root multiplicity, taking zero for no roots.
The sparse multiplicity bound is [proved internally](../../TDCSG/Walls/SparsePowerOrder.lean),
compare [Mattarei](https://arxiv.org/abs/math/0512239).
For example, on the same even support the polynomial
$(1-X^2)^{m-1}$ requires power $m$, while $(2-X^2)^{m-1}$ permits
power one. Neither change affects a phase tap span.

In [PhaseStability](phase-stability.md) the samples are base-512
readings of polynomials of degree at most eight with zero constant
term. Retain a known set of at least ten positions among
$0\le t<36$, $3\nmid t$. Over $\mathbb Q(\zeta_3)$ the inverse is
Lipschitz exactly when at least four residues modulo nine survive.
The twelve positions in residues $5,7,8$ suffice for exact recovery,
yet every inverse is everywhere discontinuous on its attainable data.
Thus the field of coefficients and the arrangement of the samples
can decide whether precision has any predictive value.

**Hide the clock.** The tap problem allows independent phases. [RimShift](rim-shift.md) instead samples a logistic rim
trajectory, deletes one unknown observation and hides the cyclic start
of the survivors. The sampled word uses $2n$ positive turns per disk,
$n>0$, first left then right, for unit disks centered at zero and one.
At width $0<h\le10^{-4}$ and tolerance $0.73h\le\epsilon\le0.76h$
put $d=7$. At $0<h\le10^{-2}$ and $134h^2<\epsilon<h/4$ put $d=9$.
For intact length $N$, the [closed upper bound](rim-shift-upper.md)
and [RimCentered construction](rim-centered.md) give matching order
$d^N/N^2$. Closure tests the symbolic transition across the seam.
It does not imply a periodic orbit. For open words the order
$d^N/N$ follows from the Lean estimates when $N+1$ is prime.
The all-length open result is a written argument.

**Hide the lost site.** In [HiddenSpin](hidden-spin.md), encode one
qubit in three and fix a common receiver before the loss. The receiver
sees two ordered survivors without a loss label. With cyclic routing,
the optimal guaranteed overlap with the reference Bell state is
$(2+\sqrt3)/4$. Sending the survivors in increasing site order instead
gives optimum $1/2$ **for the fixed rephased encoder**. The middle
loss interchanges two rows in a four-by-four amplitude matrix.
[SpinQuartic](spin-quartic.md) proves the alternating determinant
identity, the common quadratic trace and a quartic trace identity
for arbitrary amplitudes. Together they exclude a common nonzero
quartic-to-determinant ratio under zero trace and a nonsingular middle
matrix. Compare [Luque and Thibon](https://arxiv.org/abs/quant-ph/0212069)
for the invariant conventions. Can the cyclic optimum be attained by
any increasing-order encoder? The missing Lean step is to derive the
zero trace, nonsingularity and common nonzero ratio from equality in
the decoder and leakage bounds. These three-qubit tests use a different
channel from the disclosed erasure in Theorem 3.

## 6. Decisive next tests

1. Test a segment of prescribed seeds inside $B(0,r-R)$ transverse to
   the critical chord. Each seed has infinite orbit. A finite-length
   wall should meet almost every parallel line in finitely many points.
   Apply that slicing estimate to the finite family of prefix images,
   then try to restart the infinite chord walk after the last wall
   visit. Check distinctness of the visits and the exceptional sets
   of offsets. A segment parallel to the chord needs a different
   transverse direction. The dimension-one test remains open here.
2. Can one tuple supply both the rank table and arbitrarily near-optimal
   clearance when $m=2k$? In the diameter construction try splitting
   each repeated direction by angles $\pm\eta$, keeping the two
   endpoints of each link on opposite rays. Check that the even cuts
   keep their strict slack while intermediate cuts separate the split
   pair. To prove stability one must also exclude extra words under
   perturbation. Quantitative bounds on word lengths and the size of
   the safe starting region remain open.
3. Compare the length of the closure of just the selected first
   hits with the full line construction. A proof of attainment must
   also control what happens to surviving components in a limit
   of walls.

## Reproduction

Run from the repository root with the public imports built.

~~~sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/walls/PrecisionSynthesis.lean
~~~

The script uses only `import TDCSG`. All 27 printed axiom lists
contain only `propext`, `Classical.choice` and `Quot.sound`.
