# Small pairs of shifts at sextic orders

Eric Vergo and OpenAI GPT-6.2 Sol

For orders 7, 9, 14 and 18, write $K$ for the degree-six
rotation field and $F=K\cap\mathbb R$ for its real cubic field.
Let $S\subset K$ consist of cyclotomic integers and put
$V=\operatorname{span}_{\mathbb Q}S$. For any irrational $a\in F$,
there are arbitrarily small nonzero $h$ with $h,ah$ in the
integer span of $S$ exactly when $V$ contains $vF$ for some
$v\ne0$. The criterion holds at once for every irrational slope in
$F$. If the criterion fails, each fixed irrational slope has a
positive lower bound on the norm of its nonzero paired shifts.
A nonzero pair also forces its slope to belong to $K$ by division.

The primitive rotation $q$ satisfies a monic quadratic over $F$
with coefficients from its real trace and its norm. The tower
formula and the bound on the rational rank of a real line give
$[F:\mathbb Q]=3$. Since three is prime, any irrational
$a\in F$ generates $F$. Thus $x,ax,a^2x\in V$ for $x\ne0$ is equivalent
to a line $xF\subset V$. Clearing denominators and using the density
of $\mathbb Z+a\mathbb Z$ gives the short integral pairs.

For the other direction, let $W$ be the rational span of the integral
vectors $h$ with $ah$ in the same integer span. Both $W$ and $aW$ lie
in $V$. If $\dim V\ge5$, the two dimension estimates in the existing
rank test give a triple. If $\dim V\le4$ and $\dim W\ge3$, then
$W\cap aW$ has a nonzero vector, yielding a triple. Cyclotomic
separation excludes rank one for arbitrarily small nonzero pairs and
forces rank two to be collinear. In that case $W+aW$ lies on one real
line and has rational rank at most three, so again $W\cap aW$ contains
a nonzero vector.
[Real cubic field](../../TDCSG/CriticalRadius/CubicRankField.lean) ·
[Pair criterion](../../TDCSG/CriticalRadius/CubicRank.lean)

## Critical disk orbits

For each infinite critical seed and each positive cutoff, use the
actual differences of offsets of reachable frames with the same
linear part. At a nonalgebraic critical radius, a rational generating
set of at most two shifts would have a proper integer height.
Denominator clearing would then make every short frame shift torsion
modulo that subgroup, contradicting the small-frame theorem.
With three generators the same argument rules out a proper height.
The remaining collinear case has rank three and contains a full real
cubic line. Every short shift span therefore contains such a line or
has rank at least four. Either case gives a nonzero rational pair for
every irrational slope in $F$. The rank-four proof intersects the
shift space with its slope multiple inside the six-dimensional field.
[Critical shift results](../../TDCSG/CriticalRadius/CubicRankCritical.lean)

At each equal sextic order the first radius is algebraic, is the
all-phase placement infimum for every irrational $a\in F\cap(0,1)$,
or has the following obstruction at every infinite critical seed.
For all sufficiently small positive cutoffs the rational short shift
span has rank exactly four and contains no real cubic line. For
each fixed irrational slope a single positive gap works throughout
those cutoffs by inclusion. A rank of at least five or a line at every
scale of one seed would instead provide triples at that seed. The
existing placement construction rounds combinations of the short
generators and controls the execution prefixes. The resulting pair
of words works at every phase for any positive radius enlargement.
[All-phase word construction](../../TDCSG/CriticalRadius/QuarticTracks.lean)

The earlier sextic chord theorem supplies a split chord above a
nonalgebraic first radius, with the ratio allowed to vary with the
radius. The placement alternative here fixes the slope in advance.
Which case holds at the actual sextic disk radii remains open. In the
obstruction case nested rank-four spans stabilize at each infinite
critical seed. Testing whether reachable disk motions preserve or
enlarge that four-dimensional space could constrain the obstruction.
[Sextic chords](../../TDCSG/CriticalRadius/SexticChord.lean)

## A dense rank-four example

Take $a=q+q^{-1}$ and $S=\{1,a,q,aq\}$. Each generator is a
cyclotomic integer. The integer span is dense in the plane because it
contains dense subgroups on the independent directions $1$ and $q$.
In those two real coordinates the rational span has
$\operatorname{span}_{\mathbb Q}\{1,a\}$ in each coordinate, so its
rank is four. A full cubic line would project nontrivially to at least
one coordinate and force that two-dimensional space to contain a
three-dimensional one. This example concerns integral displacements.
Its generators are supplied algebraically and no disk realization is
assumed.
[Counterexample](../../TDCSG/CriticalRadius/CubicRankExample.lean)

The public declarations include `pairs_iff_line`, `Pairs.of_irrational`,
`exists_pair_at_critical`, `firstRadius_trichotomy` and
`exists_dense_rank_four` in
`TDCSG.CriticalRadius.Sturmian.CubicRank`. The downstream checks apply the
criterion and the disk theorem at all four orders and verify that the
rank-four dense example has a gap at every fixed irrational slope.
[Lean checks](../../scripts/critical-radius/CubicRank.lean)
