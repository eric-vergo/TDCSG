# Three sites with equal stabilizers have finite orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let the two disks have common radius $r$ and common rotation order
$n\ge 2$. The stabilizer of a point consists of all disk permutations
fixing that point. If three distinct sites have identical stabilizers,
then their ordered triple visits only finitely many configurations.
No lower or upper bound on $r$ is needed.

[TripleShift](../../TDCSG/Walls/TripleShift.lean) proves this as
`TDCSG.Triple.Sync.finite_range`. The hypothesis says that each group
element fixes one of the three sites if and only if it fixes all of them.
Conjugating by any word gives the same property for every reachable
configuration. In particular a single turn on such a configuration
moves either all three sites or none.

## The disk obstruction

Write the three sites as $X_i$. A **cut** at displacement $\delta$ is
a disk with centre $c$ for which

$$
 |X_i-c|\le r < |X_i+\delta-c|\qquad\text{for all }i.
$$

[TripleCuts](../../TDCSG/Walls/TripleCuts.lean) proves that a fixed
triple admits no pair of opposite cuts for sufficiently small
$|\delta|$. Indeed, suppose $c$ cuts at $\delta$ and $d$ at
$-\delta$. Every $X_i$ is strictly closer to $c$ than to $d+\delta$.
Every $X_j+\delta$ is strictly closer to $d+\delta$ than to $c$.
The perpendicular bisector separates the original and translated
triples. With unit normal $w$ pointing from $c$ towards $d+\delta$,

$$
 \operatorname{Re}(X_i\bar w) <
 \operatorname{Re}((X_j+\delta)\bar w)\qquad\text{for all }i,j.
$$

Suppose such shifts tend to zero. The centres $c$ lie in the closed
radius-$r$ disk about $X_0$, and the normals $w$ lie on the unit circle.
Pass to a joint convergent subsequence with limit $(a,b)$. The cut
inequalities give $|X_i-a|=r$. The bisector inequalities, in both
index orders, give equal real parts for all $(X_i-a)\bar b$.
A fixed real part and norm leave at most two imaginary parts. This
contradicts distinctness, including when the three sites are collinear.

## Why a small return would give both cuts

Fix an orientation $X$ and suppose two configurations $X+a$ and
$X+a+\delta$ are reachable, with $\delta\ne0$. Require $|\delta|$
to be smaller than every positive number of the form $|X_j-X_i|-r$.
Only finitely many pairs enter this condition.

Assume there is no cut at $\delta$. Follow a word from the first
configuration to the second. Replay its moving turns on the second
configuration, skipping turns that fix the first. At each stage the
first triple has the form $uX+b$, with $|u|=1$, $u^n=1$. The replayed
triple has the form $u(X+\delta)+b$. A turn moving the first triple
has a disk containing every $X_i$ after pulling it back through
$z\mapsto uz+b$. Call the pulled-back centre $c$.

Since there is no cut, at least one shifted site lies in this disk.
Could the replayed triple stay fixed? The only fixed site inside a
nontrivial rotation disk is its centre. If $X_i+\delta=c$, every
other shifted site $X_j+\delta$ must then lie outside. This gives

$$
 r < |X_j-X_i| \le |X_j-c|+|\delta| \le r+|\delta|,
$$

contradicting the choice of shift. Thus the turn moves at least one
replayed site, hence all of them by the common stabilizer property.
This proves the replay invariant in
[TripleReplay](../../TDCSG/Walls/TripleReplay.lean).

At the end, two distinct sites suffice to force $u=1$, since the
original word translated the first configuration onto the second.
Replay therefore attains $X+a+2\delta$. Iteration would attain
$X+a+m\delta$ for every natural $m$. Disk orbits are bounded, so
there must be a cut at $\delta$. Reversing the roles gives a cut at
$-\delta$ as well.

The disk obstruction gives a positive separation between distinct
attainable offsets for each fixed orientation. These offsets are
bounded, so there are finitely many of them. The only orientations
are multiples of the starting configuration by an $n$th root of unity.
This proves the ordered orbit theorem.

## One-register point codes at order five

[Triple](../../TDCSG/Walls/Triple.lean) specializes the result as
`Label.finite_orbit_of_three` and `Label.finite_triple_orbit` in
`TDCSG.Five`. It also proves that distinct sites $p,q$ with the same
stabilizer have disjoint orbits if $p$ has infinite orbit. Otherwise
some word $g$ takes $p$ to $q$. Conjugation shows $gq$ has the same
stabilizer, and injectivity gives $gq\ne q$. The triple theorem forces
$gq=p$. On this pair the moving turns act by a common affine map whose
linear part is a fifth root of unity. A swap requires linear part $-1$,
which is impossible.

A point code represents each logical symbol $i$ by a single orthogonal
basis state at site $P_i$. For arbitrary unknown disk words, the
[Knill–Laflamme equations](../../TDCSG/Walls/FoldKnillLaflamme.lean)
require the matrix with entries $[gP_i=hP_j]$ to be scalar for every
pair $g,h$. Equivalently the orbits are pairwise disjoint and the
stabilizers agree. If at least one orbit is infinite, there can be
**at most two symbols**. Conversely, distinct sites with a common
stabilizer and at least one infinite orbit meet all these equations.
For two sites the only remaining test is equality of stabilizers.

These claims concern point labels in one register. They leave open
the corresponding bounds for superposition encodings. The common
radius is used when comparing opposite cuts. For unequal finite orders
at a common radius, a possible extension is to track rotations by roots
of unity of order equal to the least common multiple. The argument
excluding swaps would still need odd order.
