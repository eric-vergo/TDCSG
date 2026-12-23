# How fast can the logical dimension grow with disk radius?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**For orders $m,n\ge2$, a polynomial bound exists exactly in the
crystallographic cases.** With the seed free, two half turns give
linear growth. Every other crystallographic pair gives quadratic
growth. Outside this list, a single finite radius already permits
arbitrarily large logical dimension.
The same classification holds at **each fixed nonreal seed**. A real
seed changes just one case. With two half turns it cannot support even
one protected qubit.

[Fixed-seed constructions](../../TDCSG/Tensor/GrowthSynthesisSeed.lean) ·
[Classification](../../TDCSG/Tensor/GrowthSynthesis.lean) ·
[Public tests](../../scripts/tensor/GrowthSynthesis.lean)

## What the degree measures

Use the closed disks of [Hearn et al.](https://arxiv.org/abs/2302.12950),
with centers normalized to $-1,1$, common radius $r\ge0$ and integer
orders $m,n\ge2$. Write $O_r(z)$ for the orbit of $z$ and
$L=\operatorname{lcm}(m,n)$. In the [affine register](capacity-synthesis.md),
each of $w$ bits owns two links, with all $4w$ endpoints distinct.
An admissible open half-plane selects one endpoint per link. Its word
records whether the two selected labels in each pair differ. Each word gives
one binary basis state, regardless of how many cuts produce it.

One isometry of logical dimension $k\ge2$ uses only realizable words
and must correct the loss of any one qubit, given its location.
The grouping, amplitudes and decoder are supplied separately. See
[Knill and Laflamme](https://arxiv.org/abs/quant-ph/9604034) for
the recovery criterion and [Grassl, Beth and Pellizzari](https://arxiv.org/abs/quant-ph/9610042)
for the erasure channel. The project proves [the matrix-unit test](../../TDCSG/Tiling/DistanceRecovery.lean)
and [the width and site bounds](../../TDCSG/Tensor/CapacitySynthesisBasic.lean)
internally. No external theorem is assumed here.

For a nonempty seed set $S$ and natural $d$, ask whether **one**
$C>0$ gives $k\le C(1+r)^d$ whenever $z\in S$ and $O_r(z)$
carries dimension $k$. One may choose the placement afresh for
each instance. The answer is unchanged if only witnesses of minimum
width $w=2k$ on $8k$ sites count.

| Orders | Allowed seeds | Degrees that work |
|---|---|---|
| $m=n=2$ | All real | Every $d$, vacuously |
| $m=n=2$ | At least one nonreal | $d\ge1$ |
| $L=3,4,6$ | Any nonempty $S$ | $d\ge2$ |
| $L\notin\{1,2,3,4,6\}$ | Any nonempty $S$ | None |

These are Lean theorems in the namespace
`TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Growth`.
`bound_iff` quantifies over every $z\in S$, so the empty set passes
every bound. `tight_iff` identifies the minimum-width and unrestricted
tests. `fixed_iff` and `uniform_iff` specialize to a singleton and the
whole plane. The same $C=25/3$ works in every positive case, including
unbounded seed sets. The degree does not identify the orders.
For example $(3,3)$ and $(4,4)$ both give two, while $(3,4)$
admits no polynomial bound. Both lower limits on the orders matter.
At $(1,3)$ the least common multiple is three but there are
[at most three sites](../../scripts/reviews/GrowthBoundsReview.lean) at any radii.

## Proof of the classification

**A translated square.** For $L\ge3$ take the two
[local translations](../../TDCSG/Supercritical/Translations.lean)
$a,b$, each of length at most eight. They are sign choices of a
nonzero vector and its rotation through $-2\pi/L$. Their determinant
is nonzero, and we choose nonnegative real parts. Both signs of each
step work from $u$ when $|u|+20\le r$. Starting at $z$, the two
opposite squares $z\pm(ia+jb)$, $1\le i,j\le N$, therefore fit when
$r\ge |z|+16N+20$. This is a path per endpoint. Translating an
arbitrary orbit need not preserve its legality.

The [primitive-pair count and ordering](growth-grid.md) give at least
$N^2/4$ distinct directions. Pair opposite points around $z$ and order
by slope. The bank of links realizes the walk visiting each bit in order
twice. Moving each affine threshold by the projection of $z$ transports
the cuts and preserves the encoder. Thus `grid` gives all $16k\le N^2$
at width $2k$. With $N=4t$, `square` gives $k=t^2$ at
$r=|z|+64t+20$ for every integer $t\ge2$. For fixed $z$ a linear
bound would imply $t^2\le C(|z|+85)t$, impossible for large $t$.

For $L=3,4,6$, [the lattice count](growth-upper.md) leaves at most
six linear parts, each with at most $\lfloor7(1+r)/3\rfloor+1$
choices in each translation coordinate. The seed shifts the two
counting intervals without changing their lengths. Dividing the
resulting site bound by eight gives $k\le(25/3)(1+r)^2$.
The leading quadratic constant is open.

**Two horizontal tracks.** With two half turns all images of a real
seed stay real, so [the line obstruction](off-line.md) applies
(`real`). For a nonreal $z=x+iy$, the two possible orders of the
turns translate by $\pm4$ away from the boundary. At
$r\ge |z|+8k+20$, take $z+4j$ for $-2k\le j<2k$ and reflect each
about $-1$. The same step margin suffices throughout. In coordinates
$u=-i(\xi+1)$ centered at $-1$ these links join opposites. Choose
the end with real part $|y|$. The imaginary parts are distinct,
giving $4k$ distinct slopes. Transporting the cuts back proves
`half` at width $2k$. Together with the necessary $8k-2<r$
this gives the sharp leading coefficient for any fixed nonreal seed.
With the seed free, [the strict inequality alone](growth-half.md)
is necessary and sufficient. In particular $r=14$ fails for $k=2$.

**A finite radius for every dimension.** When $L$ is outside the
list, `eventually_infinite` gives a positive $R(z)$ such that
$O_r(z)$ is infinite for every $r\ge R(z)$. If both orders exceed
two, apply [the fixed-seed threshold](../../TDCSG/CriticalRadius/FixedLens.lean)
directly. For $(2,n)$ take $p=(z+1)/2$, and for $(n,2)$ take
$p=(1-z)/2$. Here $n$ divides neither four nor six. At equal
orders $(n,n)$ choose $s$ at least the threshold for $p$ and
both distances $|p\pm1|$. The [signed transfer](../../TDCSG/Tensor/CapacitySynthesisMixed.lean)
then gives the mixed infinite orbit at $z$ and common radius $2s$.
Enlarging both disks preserves every reachable point.

Every infinite orbit supports [every $k$ at width $2k$](capacity-synthesis.md).
Fixing $r=R(z)$ thus defeats any proposed finite bound. The radius
depends on $z$. At any one finite radius, a seed far outside both disks
is fixed. With a free choice of seed the exact onset is the attained
`firstRadius` from `Capacity.common_iff`.

## A sharper fixed-seed threshold, written proof

The following refinement for two half turns is **not formalized here**.
For $y\ne0$ let $D(x)$ be the distance to the nearest odd integer.
The least radius for dimension $k\ge2$ at $z=x+iy$ is
$$
\sqrt{y^2+\max\{\min(|x-1|,|x+1|),\,8k-2+D(x)\}^2}.
$$
It is attained at width $2k$.

Indeed index the track by $\xi_t=(-1)^t(z-2t)$ for $t\in\mathbb Z$.
Parity distinguishes the heights and within each parity the real
parts distinguish the indices. The edge $t$ to $t+1$ is the half
turn about $(-1)^t$. It is active exactly when
$$
y^2+(x-(2t+1))^2\le r^2.
$$
The two generators at each vertex move to its neighbors on active
edges and fix it otherwise. Active edge indices form a single integer
interval. The seed at index zero must touch this interval, giving the
first term in the maximum. Then the reachable vertex count is one
plus its length in edges. To get $8k$ vertices one needs $8k-1$
consecutive odd centers. For median $2j+1$ their extreme horizontal
distances have maximum $8k-2+|x-(2j+1)|$. Minimizing gives the second
term.

Conversely take any $8k$ consecutive reachable vertices. Pair them
consecutively, using every other edge. All midpoints are the same
disk center. Each pair has one endpoint at positive height $|y|$,
and these endpoints have distinct horizontal coordinates. The
quarter-turn argument of `half` now gives the required bank.
For $z=1+iy$ the threshold is $\sqrt{y^2+(8k-2)^2}$.
Letting $y$ tend to zero explains how attained fixed-seed minima
can have an unattained infimum over seeds.

## Arithmetic dimension, position and noise

Three comparisons show which information survives projection.

1. **The relative radii matter (9 and 11).** Take $(2,n)$ with
   $n\ge5$. Freeze the half-turn radius at or below
   $2\sin(2\pi/n)$ and let the other radius grow without bound.
   The [unequal-radius window](half-window.md) gives at most
   $n(1+32n^2)$ sites. Hence $8k\le n(1+32n^2)$, even at five.
   Finiteness persists on some strictly larger window, with a
   potentially different bound. The mixed-order lift shows exactly
   where the common-radius proof used the freedom to enlarge both
   disks. No explicit width for the extension follows.
2. **Integer addresses can survive on a line (1 and 7).** In an
   infinite fivefold orbit at $r>\sqrt{3+\varphi}$, with
   $\varphi=(1+\sqrt5)/2$, any positive central crop survives any
   nowhere dense exclusion with unlimited capacity. The
   [planar criterion](censored-sweep.md) is that every real affine
   line misses infinitely many retained points. Yet a *single*
   surviving line contains an anchor $a$ and the three points
   $a+d,a+\varphi d,a+2d$ at arbitrarily small nonzero scales.
   Its capacity for $k\ge2$ is zero. For displacements $p,q$ the
   [three-shift estimate](triangle-dependent.md)
   $S|f(x)|^2\le K M\varepsilon$ holds uniformly over complex
   weights exactly when $(i,j)\mapsto ip+jq$ is injective on
   $\mathbb Z^2$. Here $M$ bounds absolute signal mass, $S$ is
   total absolute weight and $\varepsilon$ bounds the weighted
   residual everywhere. Irrationality passes the pair $d,\varphi d$.
   The pair $d,2d$ identifies $(2,0)$ and $(0,1)$ and fails even for varying
   strict triangles of weights. The [cubic bound](triangle-uniform.md)
   holds for both. These tests concern signals on the plane.
   The signed word bound starts at $a$. Only the endpoints must survive.
3. **Arithmetic injectivity can lose stability (10).** For
   [base-512 sampling](phase-distance.md) take zero-constant
   polynomials through degree eight over $\mathbb Q(\zeta_3)$.
   Among 24 indexed readings, any ten meeting both nonzero residue
   classes modulo three suffice. Twelve confined to one class fail.
   At $\{1,2,4,10,11,13,19,20,28,29\}$ only three stride-nine rows
   occur. Over $\mathbb C$ the columns at $1,2,4,8$ allow a cubic
   vanishing on those three phases. Normalize one nonzero coefficient
   to one and approximate the rest over the dense coefficient field.
   The finite readings tend to zero with that coefficient fixed.
   This is a discontinuous inverse on a known mask. In the shift
   problem the loss instead comes from varying the weights while
   asking for one constant.

## One menu, three different costs

Take the full twice-through walk at width $w=2k$. It is available
on the banks in both growth constructions. In the translated and
rotated placements every cut pulls back by the inverse isometry,
so the complete menu survives. The following comparison combines
the [rank theorem](rank-qutrit.md), [mechanical control](pattern-synthesis.md)
and [rational tap test](arc-grid.md) (2, 3 and 11).

* The register needs $4w$ distinct sites. The encoder uses sums of
  pairs of complementary words at even positions.
* A hidden tensor term can be any of the $2^w$ words. A labelled
  rank query with row $v$ returns $4^{d_H(v,u)}$ for unknown $u$.
  Exactly $w$ queries chosen in advance suffice and are necessary
  on this placement. This follows from `Encodes.read_iff`.
* For the same rows read mechanically at slope $w/(2w+1)$,
  independent phases and zero mask, the least tap span is
  $2w-2$. This is a **written corollary** below. A span measures
  the last tap minus the first, in integer time units.

To prove the span claim, index the $q=2w+1$ phase cells modulo $q$.
Tap $n$ has its $w$ true cells starting at $-(n+1)w$.
With taps $2j$, $0\le j<w$, this start is $j-w$.
Cell $w+i$ therefore reads bit $j$ exactly when
$j<i\le j+w$, as required for row $i$, $0\le i<2w$.
Conversely the $2w$ distinct rows use at least $2w$ cells. Each
column has exactly $w$ true entries among these rows, so the one
remaining cell is all zero. The two zero cells must be consecutive.
Indeed each column changes twice around the circle, giving at most
$2w$ transitions. If the two zeros were separated, all $2w+1$
adjacencies would change. The remaining $2w-1$ consecutive cells
allow only $w$ possible starts for a block of $w$ true cells.
All columns differ, so all starts occur. Since $(-w)^{-1}=2$
modulo $q$, the tap residues have gaps $2,\ldots,2,3$.
Cutting after the largest gap gives the minimum span $q-3$.
The phase freedom permits rotating the residues. The argument gives
no simultaneous disk word for moving all the sites.

The [strip example](strip-plate.md) shows how the rank problem can
change without moving the sites. At width four, exchanging the positive
endpoints in consecutive pairs leaves a shared exact qubit encoder.
It reduces the number of distinct rank profiles from sixteen to nine.
`1000` and `0100` now collide. More generally, exchanging
$d$ bit pairs in the [minimum off-axis strip](strip-labels.md) leaves
every optimal encoder intact while giving $3^d4^{k-d}$ profiles
at a cost of $2k-d$ fixed reads. Each exchanged pair contributes
only its weight. Fewer reads buy less information. Raising one site
instead completes the menu and admits additional encoders.

## What did the receiver lose?

Spatial exclusion before registration allows a fresh choice of sites.
Erasing a qubit after encoding fixes the grouping and the state.
Deleting a time stamp from a sampled trajectory changes which
positions the receiver can compare. Two tests isolate the distinction.

* **A missing site label (4).** One qubit in three cannot achieve exact
  one-erasure recovery. With the site disclosed the sharp worst-case
  entanglement fidelity is $(2+\sqrt3)/4$, over arbitrary finite
  references and counting failures. In the [six-word example](spin-reference.md)
  the two survivors are instead presented in cyclic order after the
  lost site. For that fixed encoder a common decoder has best guaranteed
  Bell probability $(4+\sqrt3)/12$. Rephasing the physical one at
  site $j$ by $e^{-2\pi i j/3}$ makes cyclic order changes multiply
  both columns by the same global phase. The survivor channel then
  agrees at all three losses and the disclosed optimum is attainable.
  The cyclic calculations are written arguments. The disclosed
  optimum is formalized. Increasing survivor order would transpose
  the outputs at a middle loss.
* **A missing time label (8).** In the [logistic rim experiment](rim-deletion.md)
  for $0<h\le10^{-4}$, observe two consecutive word times and keep
  one, without its index. The largest separated code has eight messages
  at tolerance $3h/4$ and fourteen at $h/8$. A prescribed surviving
  time gives eight and eighteen. In longer windows survivors stay
  ordered, and competing messages may lose different times.
  A [Tenengolts checksum](https://doi.org/10.1109/TIT.1984.1056962)
  fixes the symbol sum and a weighted sum of adjacent comparisons.
  The [project proof](../../TDCSG/Smoothing/RimDeletionChecksum.lean)
  recovers the missing symbol and comparison string within that
  residue class. A histogram discards the comparison order. No
  guarantee for a second omission or arbitrary additive noise follows.

## Next tests and verification

1. Formalize the [written clearance theorem](referee-report-growth-synthesis.md#sharp-clearance-in-a-ball-written-proof).
   For $k\ge2$ on a dense subset of a closed ball of radius $R>0$,
   the achievable positive lower bounds on the distances of all
   endpoints from the chosen cuts are exactly $\epsilon<R\sin(\pi/(4k))$.
   Compare
   the dilated lattice construction with a dense central crop,
   and charge for the trip to a common anchor separately from each
   endpoint word. What changes if the sites must also be separated?
2. Keep the exchanged strip fixed and allow later queries to depend
   on earlier ranks. Full-profile collisions persist under adaptation
   by induction on the replies. Test how many queries still suffice
   to recover the profile. In the mechanical version fix the phase
   seam before optimizing the tap span.
3. Compare cyclic and increasing survivor order on the same six-word
   amplitudes. For the classical rim, impose a hidden cyclic shift
   in addition to one loss and test whether the two checksums still
   separate the agreed messages.

The [public script](../../scripts/tensor/GrowthSynthesis.lean) tests the real
and nonreal seeds, radii 14 and 15, an off-origin square, the mixed
orders three and four and a common radius for both orientations of
orders two and five at a prescribed seed. Its ten library theorem
checks and six downstream proofs use only `propext`, `Classical.choice`
and `Quot.sound`. The exact fixed-seed threshold and the tap-span
corollary above are written proofs.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/tensor/GrowthSynthesis.lean
```
