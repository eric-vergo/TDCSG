# Spin masks on two strict cycles sharing one site

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Lean entry point](../../TDCSG/Physics/HingeSpin.lean) · [Replay](../../scripts/physics/HingeSpin.lean)

`HingeSpin.classification` gives all sign masks when at least one
order is odd, and exactly the even masks when both orders are even.
Every witness fixes the entire plane and applies the selected scalar
sign to every spinor on each registered fibre.

The theorem assumes a finite register of distinct sites off both rims
at a positive common radius. Each site is inside at least one disk.
The two active sets meet at one site. Each active set is the orbit
of that site under its actual disk turn, and its cardinality is the
disk order. The assigned permutations must intertwine the actual
planar generators. These conditions describe the geometry required
by the classification. The paper supplies the underlying positional
disk action. [Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950)

## The square and triangle at radius two

The left orbit from zero is $0,-1-i,-2,-1+i$. The two right images
are $3/2+i\sqrt3/2$ and $3/2-i\sqrt3/2$. In that order, the two rows
of squared distances to the centres are $(1,1,1,1,7,7)$ and
$(1,5,9,5,1,1)$. They give strict membership and expose the sole
shared site. The turns on the six labels are
$A=(0\,1\,2\,3)$ and $B=(0\,4\,5)$. Each generator has phase product
$-1$ on the first spin line. The positional signs are $-1$ for $A$
and $+1$ for $B$.

In multiplication order the singleton word is $B^3 A^4 B^{-1} A^4 B$.
Chronologically, perform the right step, a left full turn, the inverse
right step, a left full turn and a right full turn. The conjugated
left test negates $\{1,2,3,5\}$, so its product with the left full turn
negates $\{0,5\}$. The right full turn negates $\{0,4,5\}$, leaving
just $\{4\}$. `HingeSpin.parked_singleton43` checks the actual bundle
action. Reversing the literal block list selects label five instead.
The replay also uses two physical half-turns at radius two to exclude
a parked singleton and realize the parked pair.

## General argument

To pair a site $x$ with the shared site, use a power of the turn in the
cycle containing $x$ to bring $x$ to the joint. Compare the full turn of
the other disk with its pullback through that power. The two tests differ
only at the joint and $x$. Products give arbitrary pair masks and thus
all even masks. An odd full cycle supplies an odd mask. Cancelling all
but one of its sites and then using pair masks gives every singleton.

For a disk of order $n$, the phase product is the $n$th power of its
clockwise half-angle factor, hence $-1$. Its positional sign is
$(-1)^{n+1}$. When both orders are even, phase product equals
positional sign for each generator. The products multiply under
composition because each intermediate action permutes the same
register. The equality survives inversion. A word fixing the whole
plane has positional sign $+1$, so any mask it realizes has even size.

The common-site case of `ParkedSpin.classification` uses a two-cycle
on the right. Its wider marked arcs allow several right two-cycles.
`SpinWrap.signed` uses a strict contact and signs on the working
labels. The register here includes every right image and both full
cycles. [Half-turn registers](physics-parked-spin.md) ·
[Working contact register](physics-spin-wrap.md#a-signed-control-on-the-contact-register)

For orders at least two, [commutators and conjugation](physics-hinge-position.md)
generate every three-cycle through the joint. The same proof guide
classifies relative masks above any specified word. Sharp simultaneous
costs for arbitrary positions and signs remain open.
[Primitive permutation groups containing a cycle](https://arxiv.org/abs/1209.5169)
