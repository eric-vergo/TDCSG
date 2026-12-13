# The threshold for bounded coset prefixes

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Write $r_c(n)$ for the critical radius and assume the matching two-disk group is
infinite at some radius. A subgroup $H\le(\mathbb C,+)$ has a proper integer height
if it admits a homomorphism $h:H\to\mathbb Z$ such that only finitely many elements
have both bounded norm and bounded absolute height. A switch walk records the
pulled-back centre $a_i$ of the active disk and its physical centre $c_i$. The
states of an injective walk are the pairs $(a_i,c_i)$.

The set `boundedCosetRadii n` consists of the real radii $r$ for which some fixed
$M$ works at every length $m$. The requirement is an injective switch prefix
through vertex $m$ with all centres in a disk of radius $r+1/(m+1)$ and in at most
$M$ cosets of a subgroup with a proper integer height. The subgroup, height,
representatives, and disk centre can all vary with $m$. The inclusions are
$$
(r_c(n),\infty)\subseteq \texttt{boundedCosetRadii n}\subseteq [r_c(n),\infty).
$$
The infimum is therefore $r_c(n)$. If the infimum belongs to the set, $r_c(n)$
is algebraic over $\mathbb Q$.
[Lean threshold theorems](../TDCSG/CriticalRadius/CosetThreshold.lean)

Membership is equivalent to the existence of an injective switch walk at
the exact radius $r$ in finitely many cosets of one planar proper-height
subgroup. Transverse compression gives the same characterization for
small difference prefixes, so `boundedCosetRadii n = smallDifferenceRadii n`
at every order. A critical radius that belongs to this set at order $n>2$
has rational degree at most twice the degree of the rotation field.
[Compression proof](transverse-compression.md) ·
[Lean characterization and degree bound](../TDCSG/CriticalRadius/PrefixThresholdEquivalence.lean)

Keeping the number $M$ of cosets fixed gives a stronger statement.
The [least radius for that budget](coset-budget.md), whenever a walk
exists, is attained and has rational degree at most $2\varphi(n)$.
This holds even with an arbitrary restriction on the subgroup. If
the subgroup must be dense, the squared minimum belongs to the
rotation field and the degree bound improves to $\varphi(n)$.
For unrestricted subgroups with a proper height, the minima converge
down to $r_c(n)$ as $M$ increases. Membership in `boundedCosetRadii n`
at $r_c(n)$ is equivalent to reaching the limit at a finite budget.

A radius belongs to `boundedCosetRadii n` exactly when it admits an
infinite-range switch walk with a uniform bound on the number of centre
displacements at each lag. At nonzero order it suffices to require such
a bound on a set of lags of positive upper density. The criterion also
holds for the physical evaluation points.
[Lag displacement criterion and proof](lag-walks.md)

## Why the cover survives passage to an infinite walk

Write $q=\exp(-2\pi i/n)$. A vertex letter records the exponent modulo $n$ used
for its outgoing switch, the physical disk centre, and its coset label in
$\{1,\ldots,M\}$. Compactness of words over a finite alphabet gives an infinite
word each of whose prefixes occurs at the start of some witness of at least
that length. A pair of consecutive letters determines the centre displacement
$d=q^{-k}(c_{i+1}-c_i)$. Starting at zero and summing displacements gives a walk
whose finite prefixes are translates of those witnesses. The state pairs stay
injective, and there are only two physical centres, so the pulled-back centres
have infinite range. The phase constraints for the first $m+1$ vertices are
closed disks of radius $r+1/(m+1)$. Their intersections form a nested sequence of
nonempty compact sets. A common phase satisfies the constraints at radius $r$.

There are finitely many pairs of consecutive letters in the infinite word.
Take a prefix containing the first occurrence of every such pair and choose
one matching witness. Fix that witness's subgroup $H$, height, and coset
representatives $b_\ell$. A transition from label $\ell$ to label $\ell'$ with
displacement $d$ supplies the relation $d-(b_{\ell'}-b_\ell)\in H$. All
transitions of the infinite walk obey these relations because the one witness
contains them all. Translate its representatives by the negative of its first
centre. The translated representatives cover the first vertex at zero, and
each relation carries the cover across one more step. This uses the proper
height of the one witness even when the witnesses for other lengths use
arbitrary subgroups.

The infinite walk makes the group infinite at $r$, giving the closed-side
inclusion. At the critical radius the cover also gives algebraicity through
strip persistence and its line counterpart.
[Lean prefix compactness](../TDCSG/CriticalRadius/BoundedCosets.lean) ·
[Strip and line persistence](strip-persistence.md)

## Why every larger radius has a uniform bound

At the attained critical radius, an infinite orbit gives small frame shifts
$v,w,d$. A frame shift comes from two reachable affine maps with the same
linear part. The displacement $d$ lies in the parallelogram spanned by $v,w$
and has infinite order modulo their integer span. The tile can be degenerate.
The shifts can be taken inside a subgroup with a proper integer height.

For $r>r_c(n)$, choose a tile small enough for the margin $r-r_c(n)$. Each
shift is implemented by a finite path between states at translated copies of
the initial centre. Offsets used in the tile stay within the radius margin,
so translating one of these paths keeps all its vertices active at $r$.
The centres of the three paths give a finite set of coset representatives
since the offsets belong to the shift subgroup. Iterating $d$ and reducing by
the sides gives infinitely many reachable states. The switch graph has finite
degree, so these states give an infinite injective walk in the coset cover.
Restricting this one walk to its first $m+1$ vertices gives all the required
prefixes with the same bound.
[Lean tile construction](../TDCSG/CriticalRadius/FrameTileConverse.lean) ·
[Lean covered walks above the threshold](../TDCSG/CriticalRadius/SupercriticalCosets.lean)

The [stable shift space](stable-shifts.md) lets one fix the seed and the
proper-height subgroup throughout the radii strictly above the threshold.
The number of cosets and their representatives can depend on the radius.
A bound uniform as the radius decreases would give membership at the
threshold by the prefix argument above.

## Dense subgroups and quartic orders

For a dense $H$ with proper integer height, a nonzero kernel vector and a
nonzero-height vector are noncollinear over $\mathbb R$. If an additive
subgroup $D$ meets $H$ in infinitely many points in a bounded disk, $H\cap D$
contains a nonzero-height vector and two noncollinear kernel vectors. In
particular, such an infinite bounded intersection cannot lie on a real line.
If $H$ contained two nonzero vectors with irrational real ratio, their
integer combinations would give an infinite bounded intersection with that
line. [Lean dense subgroup theorems](../TDCSG/CriticalRadius/DenseHeight.lean)

Suppose a finite family of cosets of a single dense $H$ covers an infinite-range
walk. Some coset contains infinitely many distinct centres. Translating those
centres by one of their own points puts them in $H\cap\mathbb Q(q)$, as the switch
displacements lie in $2\mathbb Z[q]$. The three vectors from the dense subgroup
theorem span a group isomorphic to $\mathbb Z^3$. Multiplying that group by an
irrational real in $\mathbb Q(q)$ gives three more rationally independent
directions. An integer relation involving both groups would yield an
irrational real ratio between nonzero elements of $H$. The rotation field would
therefore have degree at least six. At orders $5,8,10,12$ it has degree four and
contains the irrational real $q+q^{-1}$. Thus at these orders an infinite-range
walk at any radius visits infinitely many cosets of each dense proper-height
subgroup. In particular, the finite cover constructed above the threshold at
these orders uses a nondense subgroup.
[Lean quartic obstruction](../TDCSG/CriticalRadius/QuarticCosets.lean)

The other orders admitting infinite groups are $7,9,11$ and $n\ge13$. They
all have dense coset walks at radius $13$, with one distinct coset for each
disk centre. At any radius, a dense coset walk gives a physical orbit
closure with nonempty interior.
[Classification and interior theorem](dense-coset-walks.md)

## Attainment at quartic orders

For $n=5,8,10,12$, a finite list of words gives infinitely many returns to
a chord at $r_c(n)$. For $5$ and $10$, three words act on consecutive
intervals as a translation modulo the chord's parameter length. Their
orbits are infinite because the translation and length are incommensurate.
For $8$ and $12$, the checked word families realize returns with parameters
$\varepsilon^k c/2$ for a nonzero doubled shift $c$ and $0<\varepsilon<1$.

The word prefixes put all intermediate points in finitely many affine
lines. Pulling back the disk centres also preserves a finite family of lines,
since the rotation factors and physical centres range over finite sets.
The offsets on each line belong to the integer span of the switch
displacements, a finitely generated subgroup of the quartic rotation field.
Its intersection with the direction of that line has rank at most two,
because its rational span and its nonreal rotation intersect only at zero.
Such an intersection admits a proper integer height. The finite-family
cover theorem produces an infinite-range walk at $r_c(n)$ covered by
finitely many cosets of one of these line subgroups.

Thus $r_c(n)$ belongs to `boundedCosetRadii n` and to
`smallDifferenceRadii n`. Both sets equal $[r_c(n),\infty)$, the set of radii
with an infinite group at these four orders.
[Lean quartic chord returns](../TDCSG/CriticalRadius/QuarticReturns.lean) ·
[Lean finite-line construction](../TDCSG/CriticalRadius/QuarticLines.lean) ·
[Small difference threshold](small-differences.md#the-threshold-and-its-endpoint)

## Order seven

Let $c$ be the original order-seven candidate radius. The close-pair proof gives
$r_c(7)\le 1.623576492<c$ and a dense coset walk at $1.623576492$, which
also works at $c$. An injective ray in the switch graph of that walk retains
its finite cover by cosets of a dense subgroup with a proper integer height.
Its prefixes already fit at $c$, so $c\in\texttt{boundedCosetRadii 7}$ with
one finite coset bound for every prefix length.
[Close-pair proof](seven-close-pair.md) ·
[Lean dense witness at the candidate](../TDCSG/CriticalRadius/SevenChordCopy.lean) ·
[Lean prefix consequences](../TDCSG/CriticalRadius/SevenConsequences.lean)

The equivalence between $r_c(7)=c$ and failure of every fixed coset bound
has both sides false. The contact obstruction gives the conditional
implication from equality. Whether $r_c(7)$ itself belongs to
$\texttt{boundedCosetRadii 7}$ remains open.
[Lean contact obstruction](../TDCSG/CriticalRadius/SevenContacts.lean) ·
[Lean equivalence](../TDCSG/CriticalRadius/CosetThreshold.lean)
