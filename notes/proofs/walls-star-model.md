# The complete fivefold orbit in internal coordinates

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Every infinite closed orbit above the first radius gives five
aperiodic Meyer sets.** In each one, either every exact patch recurs
with bounded gaps or a finite set of occupied sites occurs only once.
At radius four both behaviours occur.

## The two planes

Take the closed disks about $-1$ and $1$, with signed turns through
$2\pi/5$ and clockwise forward turns. Write $O_r(x)$ for the complete
orbit, $T(x)$ for its first infinite radius and $R=\sqrt{3+\varphi}$.
Use $r>R$ and $T(x)\le r$. For $\zeta=e^{2\pi i/5}$ and integer
labels $a$ with $\sum_j a_j=0$, put
$$
P(a)=\sum_j a_j\zeta^j,\qquad
I(a)=\sum_j a_j\zeta^{2j},\qquad
p_i(a)=\zeta^i(x+1)-1+2P(a).
$$
[Exact membership](../../TDCSG/Walls/StarModel.lean) gives
$$
O_r(x)=\bigcup_{i=0}^4\{p_i(a):T(p_i(a))\le r\}.
$$
The index records the rotational part of a global word. Keep all five
charts even if physical cosets coincide. The internal sample in chart
$i$ plots $I(a)$ for every accepted label. There is no word cutoff,
extra crop or adjacency rule.

In Lean, `globalWord_endpoint` preserves weight zero at every turn.
The converse uses divisibility by the critical chord and
[affine attainment](../../TDCSG/Walls/CutDescentAttainment.lean).
Within the closed orbit of $x$, the points with $T<r$ form one
infinite strict component with finite complement (`strict_component`).
Consequently each chart has only finitely many contact labels
satisfying $T(p_i(a))=r$.

[Paired rounding](../../TDCSG/Walls/DepthRounding.lean) gives bounded
internal gaps for any nonempty open physical region. The strict
sublevel contains a neighbourhood of zero. In the other direction,
bounded physical and internal coordinates leave only finitely many
weight-zero labels. Applying this to differences twice gives uniform
separation of both the sample and its differences. A period would
translate the nonempty bounded physical chart into itself, forcing
zero physical shift and hence zero internal shift. These are the
Delone, Meyer and aperiodicity claims of `modelSet`.

The accumulation set in **each physical chart** is
$\overline{\{T<r\}}$ by `derivedSet_physical`. Thus its diameter
[recovers the radius](walls-orbit-meter.md). The strict inequality
$r>R$ matters. At $R$ the strict sublevel is empty, yet at least one
chart of zero has an accumulation point.

## Which patches return?

An exact patch tests every location in a closed internal disk,
including absent points. By
[`repetitive_iff_joint`](../../TDCSG/Walls/StarModelRepetition.lean),
every such patch recurs with bounded gaps precisely when arbitrarily
small common physical displacements $v$ satisfy
$$
T(p_i(a)+v)<r\quad\text{for every contact label }a.
$$
In a bounded observation disk only finitely many labels can enter
after shifts of norm at most one. Preserve every strict decision and
move all contacts together. Continuity gives an open set of shifts,
so paired rounding supplies bounded gaps.

If the test fails, choose a tolerance below both the failure radius
and the separation of distinct contact positions. A finite collection
of occupied physical sites forces any translation back into the
physical chart to lie within this tolerance. Indeed, some site rules
out each nonzero shift even into the closure, since a bounded closed
set cannot contain a nonzero translate of itself. One fixed site
bounds the shifts and compactness gives the finite test. Include all
contact sites too. Any internal occurrence induces a physical shift
sending some contact to a contact, hence the shift is zero.
This proves `unique_positive_pattern` without testing absences.

[Transfer between charts](../../TDCSG/Walls/StarModelTransfer.lean)
uses the difference of the chart origins to offset the open set of
shifts. Every exact patch from a repetitive chart occurs with bounded
gaps in **every** chart at the same radius from any infinite seed.
The unique finite pattern above occurs in no repetitive chart,
since it would otherwise transfer back with bounded gaps. Thus
`repetitive_iff_copies` tests the source by inclusion of its finite
occupied subsets in a single repetitive chart, up to translation.

For terminology compare [Kellendonk and Sadun, §3](https://arxiv.org/pdf/1406.3851#page=5).
Their model sets are repetitive by convention. Here the closed
window is fixed by the orbit, and the Lean criteria include singular
charts and possible isolated physical sites.

## Controls

[At each fixed radius above $R$](../../TDCSG/Walls/StarModelControls.lean)
the seeds avoiding all threshold equalities in all five charts are
dense. An open set of equalities would give infinitely many local
minima at that level. The [finite minima theorem](../../TDCSG/Walls/CutDescentLimits.lean)
rules this out, and the Baire category theorem handles all labels at
once. Taking a seed in $\{T<r\}$ gives five repetitive charts.

At $r=4$, $x=5$, $i=0$, the internal sites $0,-5$ map to the
opposite physical tips $5,-5$. The physical norm bound of five and
the parallelogram identity force these positions for any occurrence
of this ordered pair. Within this chart the pair occurs just once.
The radius-five disk about zero has only the zero return. No repetitive
chart at four contains this pair up to translation.

Run `lake build TDCSG.Walls.StarModelControls` and
`lake env lean scripts/walls/StarModel.lean` for the
[public checks](../../scripts/walls/StarModel.lean), including a finite
seed at six. The test concerns a specified internal observation.
It leaves Hearn's original seed, sampling and tile selection open.
In the [three-site example](walls-star-triangle.md), every occupied
pair repeats with bounded gaps and one triangle occurs only once.
The least witness size there is three. A uniform bound on witness
size over all exceptional charts remains open.
