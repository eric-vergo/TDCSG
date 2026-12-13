# Continuation radii and fullness

Authors Eric Vergo and OpenAI GPT-6.3 Astra

## Statements

Let $A,B$ turn clockwise through $2π/n$ around $-1,1$. Write $Ω_r$ for
the union of their open radius-$r$ disks and $K_r$ for the union of the
closed disks. A word is *active* at $x$ if each successive turn starts in
its closed disk. A strict word is active at some smaller radius. Write
$D_g(r)$ for the seeds admitting a strict word with global map $g$.

For $n=5$ or $n≥7$, put $T=\operatorname{superRadius}(n,n)$, the least
positive radius where every seed in $K_r$ has an infinite orbit.
[FullClassification](../../TDCSG/Continuation/FullClassification.lean)
proves that for $r>0$ the following are equivalent.

1. Each $D_g(r)$ fills every connected component of
   $Ω_r\cap g^{-1}Ω_r$ that it meets, for every global map $g$.
2. Strict realization extends uniformly on source and target neighborhoods
   as specified by [Complete](../../TDCSG/Continuation/GermFullness.lean).
3. $r≤\sec(π/n)$ or $T<r$.

At order five the ranges are $r≤\sqrt5-1$ and $r>2\sqrt{4-\sqrt5}$.
At the upper endpoint closed realizations already exist between every
pair of eligible endpoints, even though fullness fails there.

Replay the main proofs with
`lake build TDCSG.Continuation.FullClassification TDCSG.Continuation.CostExample`.
The theorem names are `full_iff`, `complete_iff`, `full_five_iff` and
`complete_five_iff` in the namespace `TDCSG.Continuation`.

## The cost of a specified map

Read letters left to right. For $w=(l_1,\ldots,l_m)$, write $x_0=x$ and
$x_i=l_i(x_{i-1})$ using the unrestricted turns. With $c_i$ the center of
$l_i$, set

$$
 C_w(x)=\max(\{0\}\cup\{|x_{i-1}-c_i|:1≤i≤m\}),\qquad
 ρ_g(x)=\inf_{w:\,G_w=g} C_w(x).
$$

The constraint $G_w=g$ is equality of functions on the whole plane.
The empty word costs zero and the empty infimum is $+∞$.
[Cost](../../TDCSG/Continuation/Cost.lean) and
[Radius](../../TDCSG/Continuation/Radius.lean) prove these formulas
with `wordCost`, `radius_eq_iInf` and `radius_lt_top_iff`.
The word domain is convex since each prefix pulls a disk back by an
affine isometry. Its cost is 1-Lipschitz since each individual distance
is. Taking the infimum over the same words at both seeds gives the
1-Lipschitz bound for represented maps. Reversal preserves the list of
costs in reverse order. Concatenation evaluates the second word at the
endpoint of the first. Consequently

$$
 ρ_{g^{-1}}(gx)=ρ_g(x),\qquad
 ρ_{f\circ g}(x)≤\max(ρ_g(x),ρ_f(gx)).
$$

For $r>0$, strict realization is exactly $ρ_g(x)<r$. For $r≥0$ the weak
inequality $ρ_g(x)≤r$ means realization at every larger radius. At equality,
a closed witness exists precisely when a word achieves the infimum.
[Attainment](../../TDCSG/Continuation/Attainment.lean) gives a sufficient
condition. A finite closed orbit has a uniform positive gap to every
inactive center distance. Starting on this orbit, a word admitted under
a smaller increase cannot take even a first newly admitted step.
Thus the weak inequality suffices below the seed threshold. Strict moves
below that threshold preserve it.

The algebraicity results on finite frame thresholds concern how many
frames occur at some seed. The stable shift criteria for coset walks
concern spaces spanned by shifts at larger radii. Neither supplies the
specific word at equality for a prescribed seed and affine map. The
attainment proofs here use the finite gap or the explicit constructions
below. No general attainment conclusion follows here for infinite
orbits in the intermediate range.

## Endpoint costs and a missed infimum

[RadiusEndpoint](../../TDCSG/Continuation/RadiusEndpoint.lean) minimizes
over all words taking $x$ to $y$. For reversible isometries with continuous
nonnegative costs preserved by reversal, this yields a symmetric extended
distance satisfying the strong triangle inequality. A positive lower
bound on the cost of leaving each point gives separation. This holds
for a finite alphabet if every zero-cost letter fixes the point.
For the disk turns the open balls at positive radii are the strict orbits.

[CostExample](../../TDCSG/Continuation/CostExample.lean) uses four unit
translations on the plane. Horizontal steps cost one and vertical steps
at abscissa $x$ cost $1+1/(1+|x|)$. Going east $k$ steps, north once
and west $k$ steps realizes the same global vertical translation for every
$k$. At the origin its cost tends to one. A word of cost at most one
preserves the second coordinate, so both the map and endpoint infima
are missed. This example concerns the general system of isometries.
The [disk tangency examples](continuation-tangency.md) give missed
infima with an infinite-order rotation or with reflections. The case
of two finite-order disk rotations remains open.

## The two ranges of fullness

### Small radii

For a nonidentity $n$th root $u$, one has $|1+u|≤2\cos(π/n)$.
Suppose both $x$ and its turn by $u$ about $c$ lie in the open lens.
Set $t=|x-c|<r$ and $a=\cos(π/n)$. Expanding the two distances to
the opposite center and adding gives $t^2+4-r^2<4ta$.
This contradicts

$$
 t^2+4-r^2-4ta=(r-t)(4a-r-t)+4(1-ra)≥0
$$

since $a≥3/4$ and $r≤1/a$. Thus a nontrivial turn cannot return to
the open lens. A third alternating block would require such a return.
After merging successive turns with the same center and eliminating
identity turns, a word has at most two blocks.

For one turn about $c$, the source disk is disjoint from the open piece
where both endpoints are in the other disk. For two nonidentity turns
about distinct centers $c,d$, the domain is the intersection of the
source disk about $c$ and the inverse image by the first turn of the
disk about $d$. Its points cannot start in the other disk or end in
the first one. These disjoint open covers give fullness without any
uniqueness assumption on the normal form. See
[RadiusLens](../../TDCSG/Continuation/RadiusLens.lean),
[RadiusShort](../../TDCSG/Continuation/RadiusShort.lean) and
[RadiusLow](../../TDCSG/Continuation/RadiusLow.lean).

### Above the supercritical threshold

[AttainmentWalk](../../TDCSG/Continuation/AttainmentWalk.lean) gives the
geometric estimate. For $n$ vectors of length at most $D$, an integral
combination connecting points of norm at most $R$ can be walked with
signed unit steps inside norm $R+2nD$. Interpolate the coefficients
linearly, with at least as many subdivisions as the largest absolute
coefficient. Round down at each subdivision. This costs at most $nD$
in distance from the segment. Consecutive rounded values differ by at
most one per coordinate, so changing them one at a time costs at most
another $nD$.

For $r>T$, the [common translations](continuation-shifts.md) give
arbitrarily small nonzero $v$ with all $q^jv$, $q=e^{-2πi/n}$,
strictly available on $K_{1+1/20}$. Their integral combinations are
closed under both turns of the linear part. Every point of the plane
can be moved to within $2|v|$ of zero by such a combination. Otherwise,
near the infimum of squared norm a nearest rotated step would decrease
it by at least $|v|^2$, a contradiction.

Take $δ=1/100$ and $(2n+1)|v|≤δ$. After each letter, correct the
endpoint back into norm $δ$. Both the uncorrected endpoint and the
new one are within $1+δ$ of that letter's center. The walk estimate
keeps all corrections, including the starting points of reversed steps,
inside the region of common translations. If the prescribed endpoint
also lies in the small ball, undo the accumulated correction by one
last bounded walk. Independent descents of the two endpoints and
conjugation give the required global map. See
[AttainmentRecenter](../../TDCSG/Continuation/AttainmentRecenter.lean)
and [AttainmentExact](../../TDCSG/Continuation/AttainmentExact.lean).

Thus for represented $g≠\mathrm{id}$ the strict domain is exactly
$Ω_r\cap g^{-1}Ω_r$ and the closed domain exactly $K_r\cap g^{-1}K_r$.
At the [fivefold threshold](continuation-five.md) the closed conclusion
still holds. The strict construction there applies when both endpoints
avoid the exceptional eight points. When both lie in that set,
[inserting a primitive loop](continuation-exact.md) gives the prescribed
slope. Exactly one endpoint in the set rules out strict realization.
An independent large-radius argument
in [AttainmentUpper](../../TDCSG/Continuation/AttainmentUpper.lean)
uses integral combinations of the basic translation vectors and proves
the closed conclusion for $n≥4$, $r≥8n+21$, without admissibility.

### Why there is no further range

Above the secant bound, [AnalyticDensity](../../TDCSG/Continuation/AnalyticDensity.lean)
shows that fullness forces $r>2$, dense strict orbits for all open seeds,
and small rotated translations throughout the half-unit ball.
Compactness and the finite set of directions give a single smaller
radius admitting these translations. The bounded walk from zero then
reaches every integral combination of norm at most $|v|$. Choose a
signed power $u$ of $q$ with $0<|1-u|<1$. All $(1-u)^m v$ belong to
this group and have distinct norms. Thus the origin already has an
infinite orbit at some $t<r$. This is
[AttainmentContraction](../../TDCSG/Continuation/AttainmentContraction.lean).

The continuous seed threshold has a maximum on $K_2$. A maximizing
seed reaches a point $y$ of norm less than $r-t$ by a path at some
$s<r$. Its threshold is at most $\max(s,t+|y|)<r$. Consequently the
whole core has infinite orbits at a common radius below $r$ and at
least two. Descent extends this to every seed in the corresponding
closed union, proving $T<r$.

## One word versus many

For a represented nonidentity map, a single word works at radius $r$ on
the open ball $B(x,d)$, $d>0$, exactly when its cost at $x$ is at most
$r-d$. Each prefix sends the ball onto a ball of the same radius.
Containment in the next closed disk gives the margin, including equality.
The supremum of possible sizes after adjoining zero is
$\max(0,r-ρ_g(x))$. A positive supremum is achieved precisely when
the word infimum is attained. See
[RadiusPatch](../../TDCSG/Continuation/RadiusPatch.lean).

For the left fifth-turn at zero and $r≥4$, the first disk test bounds
every single word by $d≤r-1$, and the left letter achieves equality.
On the closed ball of this radius, the only possible equality for the
left test is at $r-1$ on the real axis. That point and its image lie
strictly in the right disk since $\cos(2π/5)>1/4$. Fullness therefore
puts the entire closed ball in the strict domain. Compactness enlarges
it to a strictly bigger open ball on which words may vary with the
seed. See [RadiusSwitch](../../TDCSG/Continuation/RadiusSwitch.lean)
and `fifth_switching_gain_of_four_le`.
