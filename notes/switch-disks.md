# Switch walks dense in a disk

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $R=r_c(n)$. A normalized switch walk at radius $s$ from a seed
$p$ starts with the same pulled-back and physical centre. Its centres
$a_i$ and labels $d_i\in\{-1,1\}$ satisfy $|p-a_i|\le s$ and
$q^{k_i}(a_{i+1}-a_i)=d_{i+1}-d_i$ for some $k_i$, where
$q=\exp(-2\pi i/n)$.

## From short shifts to one walk

Suppose the physical disk about $c$ contains $p$ at radius $R$ and
$p$ admits independent arbitrarily short frame shifts at every $s>R$.
For each $s>R$, a single normalized walk from $(c,c)$ stays strictly
inside the radius-$s$ constraint. In every tail, the closure of the
pulled-back centres with label $c$ contains the closed disk about $c$
of radius $s-R$. The seed and starting label are fixed as $s$ varies.

Translation endpoints at an intermediate radius approximate points of
the open disk about $p$ of radius $s-R$. An approximating word can
start and finish with physical label $c$, since the radius increment
leaves enough space at both endpoints. Unfolding it gives a finite
path from $(c,c)$ to a vertex with label $c$ whose pulled-back centre
approximates the target in the disk about $c$. Taking excursions to
a countable dense family of targets, then following each path in
reverse, gives one walk at radius $s$. The excursions can be repeated
to give the conclusion in every tail. The walk allows repeated
vertices and stationary steps.
[Lean construction](../TDCSG/CriticalRadius/SwitchDisk.lean)

## Exact-radius equivalence

For any nonzero order and radius $t$, take a normalized switch walk
from $p$ that visits infinitely many parallel lines in every direction.
Its physical evaluations $p+d_i-a_i$ lie in the orbit of $p$. For each
physical label, the evaluation determines the pulled-back centre, so
the orbit is infinite. If the seed lacked independent arbitrarily short
shifts at $t$, all sufficiently short shifts would lie along some unit
direction $V$. Two close centres with the same physical label give a
short shift by their difference, so their projected heights
$\operatorname{Im}((a_i-p)/V)$ coincide. Finitely many small balls
and the two labels would give finitely many heights, a contradiction.

Conversely, independent arbitrarily short shifts at a seed already
give such a walk at the same closed radius $t$. Choose any physical
centre active at the seed. The full switch component from that centre
is countable and one walk visits every vertex of it in every tail.
Every reachable frame has some active last label, so unfolding at $t$
gives a vertex in this component. Each displacement of two frames
with the same multiplier has transverse height given by a difference
of two vertex heights and corrections from the finitely many labels
and multipliers. Finitely many heights on this component would therefore
give finitely many shift heights. Independent arbitrarily short shifts
exclude this, since in any direction their sufficiently short
projections cannot all be zero.
[Lean closed-radius walk](../TDCSG/CriticalRadius/SwitchComponent.lean)

A walk whose centre closure contains a disk of positive radius visits
infinitely many parallel lines in every direction. Any finite cover
by parallel lines also contains the closure, since the lines are closed.
Each line meets the disk's boundary circle in finitely many points.
[Lean local converse and circle argument](../TDCSG/CriticalRadius/SwitchDiskReduction.lean)

## The alternatives at a transcendental critical radius

Either some infinite critical seed admits independent arbitrarily short
frame shifts at $R$, or one finite segment atlas works above $R$. In the
first case, fix that seed $p$ and a physical centre $c$ active at $R$.
Monotonicity gives the disk-dense walks from $(c,c)$ at every $s>R$.

In the second case, take $t>R$ strictly below the atlas radius. There
are finite sets $D$ of algebraic unit directions and $H$ of algebraic
real numbers common to all walks with infinitely many centres at radii
at most $t$. For each walk, some $V\in D$ works for all pairs of
centres: $\operatorname{Im}((a_i-a_j)/V)\in H$. The direction depends
on the walk. Fixing $j$ gives absolute heights in a translate of $H$.
The common algebraic set controls height differences. In particular
the offsets measured from the seed $p$ can depend on $p$.

The alternatives are exclusive. With $s=t$, a disk-dense walk at the
fixed seed would have finitely many heights in its direction $V\in D$,
contradicting the circle argument. Thus existence of one fixed infinite
critical seed and centre with a disk-dense walk at every larger radius
is equivalent to existence of an infinite critical seed with independent
arbitrarily short shifts at $R$. Equivalently, there is a normalized
walk at the critical radius itself with infinitely many heights in
every direction. This exact-radius walk recurs at every visited vertex
and can visit every vertex in its switch component in every tail.
[Lean atlas](../TDCSG/CriticalRadius/DirectionAtlas.lean) ·
[Common heights](../TDCSG/CriticalRadius/AtlasSlices.lean) ·
[Lean reduction](../TDCSG/CriticalRadius/SwitchDiskReduction.lean)

## At a fixed critical seed

Under transcendence, fix an infinite critical seed $p$ and any physical
centre $c$ active at $R$. The following are equivalent.

1. At most five steps from $p$ reach a seed with independent arbitrarily
   short shifts at $R$. A step from $x$ may go to any point of the closure
   of the critical orbit of $x$.
2. The seed $p$ has independent arbitrarily short shifts at every $s>R$.
3. At every $s>R$ a normalized switch walk from $(c,c)$ has its pulled-back
   centres with label $c$ dense in the disk of radius $s-R$ about $c$ in
   every tail.
4. At every $s>R$ a normalized switch walk from $p$ visits infinitely many
   parallel lines in every direction.

A finite chain transfers the last seed's shifts back to $p$ by allocating
a positive part of the radius increment to each step. The bounded chain
theorem gives the converse under transcendence. Before the final
step, the intermediate seeds lie in a single direction class. A
minimal strict set in that class approaches one of four common
contact points from the interior of its associated disk. Two sets
approaching the same contact from inside the same disk coincide.
A shortest chain can therefore have at most four intermediate steps
through distinct minimal strict sets.
[Four minimal strict sets](../TDCSG/CriticalRadius/DirectionComponents.lean) ·
[Bounded chains](../TDCSG/CriticalRadius/DirectionLength.lean) ·
[Lean switch-walk equivalences](../TDCSG/CriticalRadius/SwitchDiskChains.lean)

## Certified examples

At order five take the negative endpoint $-E$ of the critical chord.
Two distinct linear parts give dense frame endpoints along the
chord and provide independent arbitrarily short frame shifts at the
exact critical radius. The left disk is active at $-E$. The closed
switch component from the left centre gives a recurrent walk with
infinitely many heights in every direction at the critical radius.
At each larger radius $s$, a walk from the same seed and left centre
has the disk of radius $s-r_c(5)$ about that centre in the closure
of the left-labeled pulled-back centres in every tail.
[Fivefold short shifts](../TDCSG/Family/FiveFrameReturn.lean) ·
[Lean switch-walk examples](../TDCSG/CriticalRadius/SwitchDiskExamples.lean)

A dense proper-height coset cover of an infinite switch walk gives
one injective normalized ray with the same subgroup. Extract an
injective ray from the original walk's states and translate its phase,
pulled-back centres and coset representatives by the same amount to
normalize the first vertex. The dense coset interior theorem gives a
closed disk of positive radius inside the interior of the centre
closure. Removing a finite prefix cannot remove any point of that
interior from the tail closure. Otherwise a neighborhood of that point
inside the centre closure would consist of finitely many prefix
centres. Thus the same disk is contained in every tail closure, and
this ray has infinitely many heights in every direction. At each
larger radius the resulting independent short shifts give a recurrent
disk-dense walk from the same seed and first physical centre. These
larger-radius walks have their own witnesses, with no coset-cover
condition.

The disk-dense coset condition is equivalent to the original dense
coset cover at the same radius. It holds at order seven and radius
$1.623576492$. The eligible orders are $7$, $9$, $11$ and every order
at least $13$. Each of them admits the strengthened walk at radius
$13$.
[Dense coset interior](../TDCSG/CriticalRadius/DenseCosetInterior.lean) ·
[Order-seven certificate](../TDCSG/CriticalRadius/SevenChordCopy.lean) ·
[Eligible orders](../TDCSG/CriticalRadius/DenseCosetOrders.lean) ·
[Lean switch-walk examples](../TDCSG/CriticalRadius/SwitchDiskExamples.lean)
