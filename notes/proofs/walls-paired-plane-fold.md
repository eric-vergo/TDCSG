# Folding the plane into a synchronized pair of disk sites

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For every one-sided Penrose vertex set, a Borel embedding of the plane in
two distinct disk sites with bounded common words on its Penrose edges
exists exactly at and above the fivefold critical radius. The two site
orbits together recover the selected residual, as does orbit membership
under one common disk permutation. Independent disk permutations cannot
exchange the two roles of any encoded pair.

## At the critical radius

Write a plane point as $p+u$ using the Borel nearest Penrose address $p$ and
residual $u$. Encode $u$ in the two phases of the opposite chord tracks and
encode $p$ by its two natural track indices. For a fixed $u$, the track
injections recover the indices, and the Penrose index injection recovers
$p$. For arbitrary $u$, the paired transversal makes the independent site
orbits separate different residuals and rules out exchanging the roles.
The phase, address, index, and track evaluation maps are Borel. Injectivity
then gives a Borel inverse on the image.

Each Penrose edge changes the two indices by a combined distance of at
most 12. At any fixed choice of phases a grid step takes at most 24 common
letters, so the edge budget is 288. The same grid motion between any two
index pairs gives a common word whenever the residuals agree. Both sites
lie in the disk union, and swap exclusion implies they are distinct.
[Critical construction](../../TDCSG/Walls/PairedPlaneFold.lean)

## Above and below the critical radius

Above the critical radius, use the two deflated Penrose charts at residual
parameters $u+2$ and $u-2$. The nearest-address bound $|u|\le\varphi-1<1$
puts those two parameter families in disjoint sets, so they occupy disjoint
families of site orbits. At equal residual the chart supplies one common
word for both addresses, with a uniform budget on edges.
[Strict construction and orbit laws](../../TDCSG/Walls/PairedPlaneFoldBasic.lean)

Below the critical radius every site orbit is finite. An infinite sampled
grid in the Penrose vertices would have to fit into the product of the two
initial site orbits because all its edges have common-word realizations.
Injectivity excludes this. [Two-site grid threshold](../../TDCSG/Walls/PairedChord.lean)
