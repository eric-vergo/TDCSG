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
[Lean proof of `exists_detour_ray_of_open_cover`](../../TDCSG/CriticalRadius/SplitDetours.lean)

The graph for an open union $U$ keeps all switch states in the disk of
radius $s$ and all original centres with offsets in $U$. It allows either
physical label at a retained centre. A reachable translation frame between
two evaluations in the smaller disk lifts to a path in the graph.
The lift keeps the exponent of the rotation along the path. The final
linear coefficient is one, so a last switch matches the target label.
[Detour graph and frame lift](../../TDCSG/CriticalRadius/MandatoryDetours.lean)

Pass to a strict tail and exhaust a countable subcover by finite unions.
Choose radii tending to $R$ that contain progressively longer prefixes.
If every initial component were finite, the indices it contains would
give finite cuts closed under the translation frames. Every exit would
lie outside both the corresponding union and the smaller disk. The
[finite cut theorem](../../TDCSG/CriticalRadius/RaySplit.lean) would then
produce a split contact outside the entire cover.

## Escaping finite families of cosets

For every direction $v$ there is a split contact $w$ with
$|w+tv|\ge R$ for every $t\ge0$. Arbitrarily late visits approach this
same $w$ outside **any** prescribed finite family of cosets $b_j+H_j$,
where each $H_j$ has a proper integer height. This means a homomorphism
$h_j:H_j\to\mathbb Z$ for which bounding both $|h_j(x)|$ and $|x|$
leaves only finitely many $x$.
[Lean proof of `exists_raySplitContact_escaping_finite_family_cosets`](../../TDCSG/CriticalRadius/SplitCosets.lean)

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
[finite family theorem](../../TDCSG/CriticalRadius/FamilyCosetCover.lean).
Singleton cosets exclude any unwanted finite prefix.

## Finitely many parallel slices

The same bounded displacement argument preserves finiteness of the
heights. For a unit direction $V$, use heights $\operatorname{Im}((a_i-p)/V)$.
Each line meets the boundary in at most two offsets. Choose $U$ containing
the split contacts with closure missing every other candidate on the
original lines. Every boundary accumulation offset of the detour ray lies
in that closure and on an original line. Hence it is a split contact of
the original ray. The [balanced split endpoint theorem](../../TDCSG/CriticalRadius/SplitEndpointBalance.lean)
uses this separation on the mandatory heights.

## Recurrent rays with exact boundary heights

First use [pruning](../../TDCSG/CriticalRadius/PrunedSlices.lean) to obtain a ray
whose boundary heights are exactly the normalized support $S$. Among such
rays in the same height class, phase and direction, minimize the number of
boundary accumulation offsets.

The detour can approach the boundary only at accumulation offsets of the
original ray. Its near-boundary centres are original, and it visits the
finitely many centres of any fixed original prefix only finitely often.
We can therefore separate the original split contacts from the other
boundary accumulation offsets by an open neighbourhood. The detour
keeps the height class because its initial centre is original. Its
boundary heights are contained in $S$, and the
[mandatory height theorem](../../TDCSG/CriticalRadius/MandatoryHeights.lean)
gives the reverse inclusion. Minimality forces all the original boundary
accumulation offsets to be split contacts.

A limit of arbitrarily late shifts of a ray remains an injective ray at
the same phase. In each fixed block there are only finitely many choices
of relative displacements and labels. This preserves the switch equations
and prevents two distinct states from merging in the limit. Compactness
gives a minimal closed set of shifted sequences. On a ray from this set,
every open neighbourhood of a sequence in its shift closure is visited
with bounded gaps. This also gives bounded gaps for neighbourhoods of
individual offsets and labelled states.
[Lean proof of uniform recurrence](../../TDCSG/CriticalRadius/RecurrentRay.lean)

Each height of a shift limit is a height of the minimizing ray, and each
of its boundary offsets belongs to the closure of every original tail.
Mandatory heights and minimality therefore persist in the shift limit,
so we can take the minimizing ray to be uniformly recurrent. Every
further limit of late shifts has exactly the same boundary and split
offsets.
[Lean proof of `exists_recurrent_split_boundary_ray_of_parallel_slices`](../../TDCSG/CriticalRadius/MinimalBoundary.lean)

Every labelled state in the closure of a recurrent ray escapes finite
families of cosets with proper integer heights in each neighbourhood.
For a fixed family size and neighbourhood, there are arbitrarily late
blocks of a fixed length with a visit outside the family, even when the
family is chosen after the block. This applies to every splitting state
of the recurrent minimizing ray. The proof combines a uniform finite
block bound with the finite displacements across the gaps between visits.
[Lean proof of local coset escape](../../TDCSG/CriticalRadius/LocalEscape.lean)

## Physical orbits with a common evaluation closure

Every labelled state in the closure of a recurrent ray starts a limit of
arbitrarily late shifts. Each tail of that limit has the full original
state closure because every neighbourhood on the original ray recurs
with bounded gaps. Evaluating a state adds its offset to its disk centre.
The limit ray stays in the physical orbit of its initial evaluation, so
the part of that orbit in the common compact set is dense there.

Each evaluation has an infinite orbit. The compact evaluation set has
no isolated points because evaluation has finite fibres and arbitrarily
late states approach every neighbourhood. The set is uncountable, and
each orbit is countable, so uncountably many distinct orbits meet it.
With at least three heights in the normalized support, one can also
choose a splitting state at every split offset whose physical orbit
is disjoint from the orbits chosen at the other offsets.
[Lean proofs of common orbit closure and split orbit separation](../../TDCSG/CriticalRadius/RayOrbitClosure.lean)

## Interior heights

Can a recurrent ray with exact boundary heights $S$ also eliminate every
interior height outside $S$? Narrowing each unsupported slice keeps it
away from the circle, but an interior visit may still be needed to connect
two others. One could try retaining strict bounds at every absent
endpoint during further narrowing and tracking which connections survive.
