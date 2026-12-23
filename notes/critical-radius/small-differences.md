# Small difference prefixes and the critical radius

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Fix a nonzero order $n$. A switch walk records a pulled-back centre $a_i$ and
one of two physical disk labels $c_i$ at each vertex. A prefix through vertex
$k$ is injective in the pairs $(a_i,c_i)$ and fits at radius $r$ if all its
centres are within distance $r$ of a common phase. For integer labels $b_i$ set
$$
T=\{(b_i-b_0,a_i-a_0):0\le i\le k\}, \qquad \pi(b,a)=b.
$$
A small difference prefix has $|b_{i+1}-b_i|\le L$ and
$|T-T|\le C|\pi(T)|$. The set `smallDifferenceRadii n` consists of the $r$
for which a single $L,C$ works for prefixes through some $k\ge m$ at
$r+1/(m+1)$ for every $m$. Equivalently, a single pair of bounds works for
prefixes of every length at the exact radius $r$.

Both prefix conditions are also equivalent to the existence of an infinite-range
switch walk at $r$ with a finite set $A$ of coset representatives in $\mathbb C$,
a subgroup $H\le(\mathbb C,+)$, and homomorphisms $h:H\to\mathbb Z$ and
$w:H\to\mathbb R^d$ such that each $a_i=t_i+z_i$ has a representative
$t_i\in A$, an offset $z_i\in H$, and $\|w(z_i)\|\le B$ for a uniform $B$.
The required finiteness condition is that bounding $|h(z)|$, $\|z\|$, and
$\|w(z)\|$ bounds $z$ to a finite subset of $H$. The prefix construction
in fact yields a single coset and a height and projection that jointly
give finiteness on their own.
[Lean prefix characterization](../../TDCSG/CriticalRadius/SmallDifferenceThreshold.lean) ·
[Single coset from prefixes](../../TDCSG/CriticalRadius/SmallDifferencePrefix.lean)

## From prefixes to a bounded transverse projection

Compactness of words over a finite alphabet gives an infinite walk whose
finite initial segments occur in the witnesses after normalization. Each
letter records the outgoing exponent modulo $n$, the physical disk label,
and the integer height increment in $[-L,L]$. Consecutive letters determine
the centre displacement. Summing both kinds of increments starts the centre
and height at zero. Matching arbitrary finite prefixes preserves injectivity
of the state pairs, which gives infinitely many centres since there are two
physical labels. The nested compact phase constraints give a common phase
at radius $r$, since witness indices can be taken arbitrarily large. Each
finite set of labelled vertices of the limit is contained in the normalized
set of one full witness, which therefore supplies a finite extension with
the same bound $C$.
[Labelled prefix compactness](../../TDCSG/CriticalRadius/SwitchPrefix.lean) ·
[Finite extensions](../../TDCSG/CriticalRadius/SmallDifferencePrefix.lean)

For a nonempty finite witness $T$, Plünnecke–Ruzsa bounds
$|3T-2T|$ by $(|T-T|/|T|)^5|T|$. The bound on $|T-T|$ and
$|\pi(T)|\le |T|$ give
$$
|3T-2T|\le C^4 |T-T|\le C^5 |\pi(T)|.
$$
Fix a height fiber of $2T-2T$. Translating it by one representative of each
height in $\pi(T)$ gives disjoint subsets of $3T-2T$, so the fiber has at most
$C^5$ points. The finite extension property transfers the same bound to
each fiber of the four-term differences of the limiting walk. Any finite
collection of such differences uses finitely many vertices and fits in a
common extension.
[Lean difference-fiber bound](../../TDCSG/ForMathlib/DifferenceFibers.lean)

In particular, there are finitely many physical differences of two pair
sums whose height sums differ by at most $3L$. They generate a finitely
generated torsion-free subgroup containing all the centre offsets. In integer
coordinates on this subgroup the bounded differences of nearby height sums
give a uniform error bound for a linear approximation of the walk in its
height. Its linear direction is nonzero since the centres have infinite range.
Project away that direction and take an integer coordinate nonzero on the
direction as the new height. Bounding both coordinates bounds the full
integer coordinate vector, giving finiteness.
[Lean height projection](../../TDCSG/CriticalRadius/SmallDifferenceWalk.lean) ·
[Construction in integer coordinates](../../TDCSG/ForMathlib/HeightProjection.lean)

## From a bounded transverse cover to prefixes

At any radius, pass to an injective switch walk on the same visited states
and retain the given cover. Set $b_i=h(z_i)$. Since the switch displacements
$a_{i+1}-a_i$ and the representative differences $t_{i+1}-t_i$ each range
over a finite set, the subgroup increments $z_{i+1}-z_i$ range over a finite
set too. This gives a uniform bound $L$ on the height jumps.

Two elements of $T-T$ at the same height have physical difference in a fixed
finite set $F$. Their representative parts differ by an element of
$(A-A)-(A-A)$. Their subgroup parts differ by an element of height zero with
bounded physical and auxiliary norms, since each offset is bounded in both
norms. Finiteness follows from the cover hypothesis. Translating a nonempty
height fiber by one member embeds it in $F$, so every fiber has at most
$M=|F|$ elements. Since $0\in T$, this bound holds for the fibers of $T$
as well.

For a prefix through vertex $m$, injectivity with two disk labels gives
$m+1\le 2|T|\le 2M|\pi(T)|$. The heights of $T-T$ lie in
$[-2Lm,2Lm]$, so $|T-T|\le (4Lm+1)M$. These inequalities give a uniform
constant $C=(4L+1)M(2M)$ at the exact radius.
[Lean counting converse](../../TDCSG/CriticalRadius/SmallDifferenceThreshold.lean)

## The threshold and its endpoint

Transverse compression gives an injective walk at $r$ in finitely many
cosets of one subgroup with a proper integer height in the plane. The
counting converse with zero auxiliary dimension proves the reverse
implication. Thus `smallDifferenceRadii n = boundedCosetRadii n` at every
order. At order zero both sets are empty because $a_i-c_i$ is constant
and three states repeat one of the two labels.
[Compression proof](transverse-compression.md) ·
[Lean threshold equivalence](../../TDCSG/CriticalRadius/PrefixThresholdEquivalence.lean)

For orders with an infinite group at some radius, the finite coset cover
theorem gives a walk with a proper integer height above $r_c(n)$.
Membership gives an infinite walk at the limiting radius. Thus
$$
(r_c(n),\infty)\subseteq \texttt{smallDifferenceRadii n}
  \subseteq [r_c(n),\infty).
$$
The infimum is $r_c(n)$. If $r_c(n)$ belongs to the set, bounded transverse
persistence gives algebraicity. For $n>2$, the degree over $\mathbb Q$ is at
most twice the degree of the rotation field.
[Lean threshold and endpoint](../../TDCSG/CriticalRadius/SmallDifferenceThreshold.lean) ·
[Bounded transverse persistence](strip-persistence.md#bounded-transverse-offsets)

For $n=5,8,10,12$, the chord returns at $r_c(n)$ give an infinite-range walk
covered by finitely many cosets of a nondense subgroup with a proper integer
height. The counting converse with zero auxiliary dimension supplies the
uniform bounds at the endpoint. Thus `smallDifferenceRadii n` equals the set of
radii with an infinite group, $[r_c(n),\infty)$, for these four orders.
[Quartic chord and cover construction](coset-threshold.md#attainment-at-quartic-orders) ·
[Lean endpoint and equality](../../TDCSG/CriticalRadius/QuarticReturns.lean)

The missing step at unresolved orders is a uniform bound on the height jumps
and the ratio $|T-T|/|\pi(T)|$ at $r_c(n)$, or at the shrinking enlarged radii.
The bounds supplied at individual supercritical radii may grow as the radius
decreases. Endpoint membership and universal algebraicity remain open.
