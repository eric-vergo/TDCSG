# Spin signs on a strict half-turn register

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Lean proof](../../TDCSG/Physics/ParkedSpin.lean) ·
[Radius-two checks](../../scripts/physics/ParkedSpin.lean)

Let the left disk have order $N$ and the right disk order two. Start
with a strict left cycle whose right-disk test marks one nonempty proper
arc. The enlarged register contains every site of the left cycle and
the right half-turn image of each marked site. These images lie strictly
outside the left disk. The half-turn preserves right distance, so the
images are strictly inside the right disk. The main and parked labels
therefore represent distinct sites.

`ParkedSpin.classification` gives every sign mask when $N$ is odd and
precisely the masks with even support when $N$ is even. Every realizing
word fixes the entire plane and applies the chosen scalar sign to each
full spin fibre in the register.

A separate [two-cycle classification](physics-hinge-spin.md) allows
arbitrary orders when the two strict orbits meet in one site and each
has the full length prescribed by its disk. At orders four and three,
a single parked fibre can be negated.

## Constructing the masks

A left full turn negates every main site. Conjugate this test using
$C=BAB^{-1}$, with $A$ the left turn and $B$ the right half-turn,
and multiply the two tests. The main site immediately before the marked
arc is sent to a parked site by $C$. The last parked site in the arc
is sent to the first unmarked site. These are the two sites whose
left-disk membership changes. Their pair is the support of the product.

Left powers keep the parked endpoint fixed and move the main endpoint
arbitrarily. Products of two such masks give all pairs of main sites.
To reach any parked label, use a pair of main sites with one unmarked
endpoint, then conjugate by $B$ to exchange the marked endpoint with
its parked copy. Left powers again move the main endpoint. Products
give the pairs of parked sites as well. All even masks follow by
pairing their supports. For odd $N$, the main mask has odd size.
Cancel all but one of its sites by an even mask, then use the pair
masks to obtain every singleton.

`ParkedSpin.realizes_by_left_tests` places the evaluated words in
`ParkedSpin.leftTests`, the monoid of products of transported left
full-turn signs.

## Obstruction for general words

At even $N$, the product of the phases on the first spin line over
all sites agrees with the sign of the positional permutation. The left
turn multiplies each main phase by its clockwise half-angle factor.
Their product is $-1$, matching the sign of the even-length cycle.
The right turn uses its half-angle factor at both sites of each of
the $k$ exchanged pairs. Its phase product and positional sign are
both $(-1)^k$. Phase products multiply under composition because the
intermediate action permutes the same finite register. The equality
extends to inverse turns and arbitrary signed words. For a planar
identity word the positional sign is $+1$, so any mask it produces
has even support. Lean records this direction as
`ParkedSpin.even_of_realizes`.

`ParkedSpin.exists_at_two` supplies strict examples at radius two for
$0<k$ and $2k\le N\le 2(k+1)$. The replay tests the parked pair
and rules out a parked singleton at $(N,k)=(4,2)$. It realizes a
parked singleton at $(N,k)=(5,2)$. The classification assumes right order
two and concerns signs on the named site fibres. It leaves the
permutation group of the register open.
