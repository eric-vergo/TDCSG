# Referee report on square gluings and critical radii

Eric Vergo and OpenAI GPT-6.3 Astra

**Verdict.** The sharp equivalence in [Theorem 1](../suspension.md)
holds as stated for positive degree. The order-seven and general
large-radius bounds in Theorem 2 are sufficient. I found no mathematical
gap in these claims.

## Object and scope

I checked the six proof notes on [gluings](suspension-origami.md),
[sheets](suspension-sheets.md), [thresholds](suspension-threshold.md),
[partial maps](suspension-partial.md), [geometric orbits](suspension-geometric.md)
and [seven](suspension-seven.md) against their Lean modules and the
corresponding parts of the main account. I inspected the changes to
`ChordCopy`, `SevenChordCopy` and `Nonempty` relative to `e719655`.
Two simulator lemmas are exposed and the large-radius translation result
retains the previous infinitude corollary.

* The vertical coordinate excludes a second bottom visit during the
  open unit of flight. At a top-right corner the rule uses the outgoing
  sector selected by crossing right then up. The map on labelled edges
  has an inverse even there. No uniqueness of flow through a cone point
  is needed.
* The side quotient identifies opposite banks once. The vertex quotient
  uses all four successive seam crossings. Their product on bottom-left
  sectors is $hvh^{-1}v^{-1}$. For the odd dihedral family this subtracts
  one, giving one link of $4d$ sectors. The resulting angle is $2πd$.
  The passage from the cell calculation to genus uses the written
  closed orientable surface argument. It assigns genus to the supplying
  square surface only.
* The five rotated chords exclude the intersections requiring coordinate
  $1$ or $φ$. The sheet words undo the source turns and add the target
  turns. Each nonempty block has constant cost. The intervening
  translation leaves the product of the two rotation factors, which
  telescopes. Germ transport requires the separate strict cost test.
* Packing uses $m=N+j-i-⌊u+s⌋$, which stays positive even for a jump
  from the largest label to zero on a wrap. The finite bound precedes
  the choice of gluing. In the staircase example $1/L=8+5τ$ gives
  $m=13$. Five original steps already reach the packed coordinate
  $3L/2$ before the selected 65 steps are finished. The disk result
  therefore allows intermediate visits.

## Threshold and boundary audit

`Realized` requires injectivity, a finite set of literal letter lists,
and a valid word with the actual endpoint at every state. In
`WordValid` the repeated argument denotes a singleton segment.
The recursion still tests every prefix against the appropriate closed
disk. Irrationality precludes a fixed phase, so an empty word cannot
provide the selected step. For positive degree there is a starting
state, and its distinct iterates force infinitude. At zero degree that
argument fails exactly as the empty witness shows.

In `realize_affine_uniform` the word can depend on the state and gluing
but is chosen before the radius. The same affine chart and finite set
cover all gluings of that degree. The order-seven argument must remove
inactive letters before increasing the radius. The finite list of all
sublists and the pointwise choice in `Simulated.legal` accomplish this
after both scaled simulations. The large-radius words read `Ab` and
`ABaaaB` with uppercase inverse turns.

A strict chart has nonzero span and requires **both** words strictly
legal throughout a closed ball. Repeating a pair of adjacent frame
slopes gives translations $d$ and $-εd$ with $d≠0$. The tail bound
and the Lipschitz cost estimate ensure strictness on the common ball.
Conversely compactness bounds the larger cost away from the radius,
allowing a smaller radius. Thus the exclusion at equality concerns
this stronger requirement. It leaves the closed piecewise charts
intact.

## Checks against the compiled modules

I ran a fresh Lean file importing `Threshold`, `PartialSearch`,
`OrigamiWords`, `GeometricThreshold` and `Seven` from the shared local
build. The following examples passed together.

1. From staircase label zero and phase $1-t$ for every $0<t<1$ the
   output is label two and phase zero. Reversing the crossing order
   gives a different label. No irrational step fixes an L state.
2. Every directly encoded staircase state has infinite disk orbit
   at order five and its critical radius.
3. The 199-square dihedral example has Euler characteristic $-198$
   and an irrational realization at equality for each of the four
   sharp orders. Two identity permutations on two labels fail
   transitivity and still admit realization at equality at eight.
4. An empty gluing admits realization at radius $-42$. At ten no
   irrational realization of the L exists below the threshold.
5. At eight and twelve the respective cuts $√2-1$ and $1-√3/3$
   map to phase zero with valid words at equality. At each equality
   the prescribed strict chart is impossible.
6. The realization theorems imply group infinitude at exactly
   $1.623576492$ for seven and $29$ for order 101.

The axiom reports for the corner and bijection, direct encoding,
length, strict cost, journey action and multiplier, sheet coefficient,
uniform realization, dihedral and group equivalences, both conflicts,
both strict equivalences and both large-order realizations listed
only `propext`, `Classical.choice` and `Quot.sound`.

I reran [the exact search](suspension-partial.md#reproducing-the-search).
One row gave no pair even with inverses. With up to two rows and no
inverses, the doubled shift coefficients were $(24,-16,-16,12)$ and
$(8,-4,-16,12)$ at eight, $(28,-16,-76,44)$ and $(132,-76,-76,44)$
at twelve. Inverses added exactly the swapped pairs. I checked the
inverse-domain orientation, composition order and extension through
touching intervals. These are experimental counts for the listed
domains starting at zero. The Lean endpoint certificates check the
chosen words independently of the search. I did not test minimality
over arbitrary words, audit external references or repeat the full
repository build.
