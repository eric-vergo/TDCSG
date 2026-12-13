# Localizing critical rays at split contacts

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $n>0$ and suppose $R=\operatorname{criticalRadius}(n)$ is transcendental.
Fix an injective switch ray $(a_i,c_i)$ at phase $p$. Its offsets are $z_i=p-a_i$.
A split contact is a boundary limit $z$ on every tail with a common limiting
label $d$ such that the full orbit of $d+z$ contains two disjoint infinite
strict orbits. Strict moves must be possible at a smaller radius.

## Detours and finite open covers

Given any open cover of the split contacts, some finite subfamily and some
$s<R$ admit another critical ray at phase $p$. Whenever $|p-a'_i|>s$,
the centre $a'_i$ occurs on the original ray and its offset belongs to the
selected union. The initial centre also occurs on the original ray.
This holds without a restriction on heights.
[Lean proof of `exists_detour_ray_of_open_cover`](../TDCSG/CriticalRadius/SplitDetours.lean)

The graph for an open union $U$ keeps all switch states in the disk of
radius $s$ and all original centres with offsets in $U$. It allows either
physical label at a retained centre. A reachable translation frame between
two evaluations in the smaller disk lifts to a path in the graph.
The lift keeps the exponent of the rotation along the path. The final
linear coefficient is one, so a last switch matches the target label.
[Detour graph and frame lift](../TDCSG/CriticalRadius/MandatoryDetours.lean)

Pass to a strict tail and exhaust a countable subcover by finite unions.
Choose radii tending to $R$ that contain progressively longer prefixes.
If every initial component were finite, the indices it contains would
give finite cuts closed under the translation frames. Every exit would
lie outside both the corresponding union and the smaller disk. The
[finite cut theorem](../TDCSG/CriticalRadius/RaySplit.lean) would then
produce a split contact outside the entire cover.

## Escaping finite families of cosets

For every direction $v$ there is a split contact $w$ with
$|w+tv|\ge R$ for every $t\ge0$. Arbitrarily late visits approach this
same $w$ outside **any** prescribed finite family of cosets $b_j+H_j$,
where each $H_j$ has a proper integer height. This means a homomorphism
$h_j:H_j\to\mathbb Z$ for which bounding both $|h_j(x)|$ and $|x|$
leaves only finitely many $x$.
[Lean proof of `exists_raySplitContact_escaping_finite_family_cosets`](../TDCSG/CriticalRadius/SplitCosets.lean)

Indeed, a contact moving strictly inside under some positive shift has a
neighbourhood whose offsets in the original disk move into the disk of
radius $R-t^2$ for all sufficiently small $t>0$, by convexity. If every
outward contact admitted a local coset cover, use these two kinds of
neighbourhoods in the finite selection above. A single small shift of
the phase to $p+tv$ then puts every uncovered centre inside that smaller
disk, including the centres at distance at most $s$ from $p$.

Every consecutive block there evaluates into a single subcritical orbit.
The finite group bounds its length uniformly because an evaluation and
a physical label recover the switch state. Displacements of boundedly
many steps form a finite set. Translating the selected cosets by these
displacements covers the whole ray, forcing algebraicity by the
[finite family theorem](../TDCSG/CriticalRadius/FamilyCosetCover.lean).
Singleton cosets exclude any unwanted finite prefix.

## Finitely many parallel slices

The same bounded displacement argument preserves finiteness of the
heights. For a unit direction $V$, use heights $\operatorname{Im}((a_i-p)/V)$.
Each line meets the boundary in at most two offsets. Choose $U$ containing
the split contacts with closure missing every other candidate on the
original lines. Every boundary accumulation offset of the detour ray lies
in that closure and on an original line. Hence it is a split contact of
the original ray. The [balanced split endpoint theorem](../TDCSG/CriticalRadius/SplitEndpointBalance.lean)
uses this separation on the mandatory heights.

**Further deduction on paper.** First use
[pruning](../TDCSG/CriticalRadius/PrunedSlices.lean) to obtain a ray whose
boundary heights are exactly the normalized support $S$. Among such rays
in the same height class at the same phase and direction, minimize the
number of boundary accumulation offsets. The detour just described keeps
the height class since its initial centre is original. Its boundary heights
are contained in $S$ and [mandatory heights](../TDCSG/CriticalRadius/MandatoryHeights.lean)
give the converse. Minimality now forces every boundary accumulation offset
of the minimizing ray to be one of its split contacts.

Every neighbourhood of each of these offsets is visited with bounded
gaps on the minimizing ray. Otherwise choose blocks avoiding that open
neighbourhood whose lengths and starting indices both tend to infinity.
Pass to a convergent subsequence of their initial centres in the closed
disk. On each fixed prefix stabilize the labels and step displacements
by a diagonal subsequence. There are finitely many possibilities since
$n>0$. The resulting one-sided limit is a ray at phase $p$. Closed disk
membership and the switch equations pass to the limit. If a pair of
states coincided, the fixed displacements between their indices would
sum to zero with matching labels in the approximating blocks too,
contradicting injectivity.

Every limit height belongs to the finite original set. Every limit
offset lies in the closure of each original tail, since the starting
indices tend to infinity. Thus all boundary accumulation offsets of
the limit were present before, and the avoided open neighbourhood
excludes at least one of them. Mandatory heights again force the boundary
heights to be exactly $S$, contradicting minimality.

Consequently every boundary accumulation offset of this one minimizing
ray escapes every finite family of cosets with proper integer heights.
A cover of the visits to any one neighbourhood would extend to the whole
ray by the finitely many displacements across the bounded gaps. Singleton
cosets again allow deletion of any finite prefix.

**Open question.** Can the recurrent interior heights outside $S$ also
be eliminated? Narrowing each unsupported slice keeps it away from the
circle, but an interior visit may still be needed to connect two others.
One could try retaining strict bounds at every absent endpoint during
further narrowing and tracking which connections survive.

**Another direction.** Consider a minimal closed shift-invariant set of
limits of translated tails of the ray, recording offsets and labels.
Each neighbourhood of a contact on a minimal ray recurs with bounded gaps.
If the corresponding visits on the original ray had a finite coset cover,
long original blocks approximating the minimal ray would inherit bounded
gaps to that cover. A prefix compactness argument might then show that
every split contact of one minimal ray escapes such covers simultaneously.
