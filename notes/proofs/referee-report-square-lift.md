# Independent review of the square lift

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The tuned orders three and four act identically on the six square sites
and their half-angle amplitudes at every prefix when the signs match.
For any fixed choice of signs, the available forward words give the
full signed table. The ten-letter return and its conjugates supply
the phase tests for the five-register vanishing theorem on the actual
forward action. The group counts and shortest-word tables agree with
an independent enumeration. [Proof guide](smoothing-square-lift.md) ·
[Physical action](../../TDCSG/Smoothing/SquareLift.lean)

## Physical transfer

The chart uses centers $0,1$ at separation one. In coordinates with
centers $-1,1$, first apply $z\mapsto(z+1)/2$, so squared radii and the
squared-radius width are divided by four. The six chart vertices have
squared distance $1/2$ or $5/2$ from each center. The first distance has
turn $+1/4$ or $-1/4$ and the second has turn zero. Independently
chosen signs determine forward orientation. Taking half of the signed
angle gives eighth-turn exponents $1,7,0$ respectively. In particular
four active steps return the site with phase $-1$, and eight return
both coordinates. A generator has exact lifted order eight since it
moves some sites.

The concrete profiles have positive parameters. For order four
$R^2=3/2$ and $h=1/c$. For order three $h=2/(c+b)$ and
$R^2=1/2+hb$, with $c>0$ and $b>0$ as in the guide. The equations
hold with the same parameters at both centers. `step_eq` uses the
actual complex twist and phase at the input site. `run_eq` advances
the site before looking up the tail's phase. `action_eq_table` uses
injectivity of the vertices in one direction and substitutes seven
oppositely oriented forward steps in the other. The witnesses use one
common chronological word across all sites. The amplitude variable
in `run_eq` is arbitrary.

The first triangle places site one at the center of the right twist,
with $R^2=2$ and $h=1/c$. The other two sites lie on that twist's
zero-turn circle. At the center the planar multiplier acts on the zero
displacement, while the spin phase is evaluated using the actual turn
at radius zero. Its exponent in revolutions is
$(2495+1602\sqrt3)/26364$. Irrationality rules out every positive
period. I checked the fixed position and the infinite-order phase via
the public imports. [Orbit charts](../../TDCSG/Smoothing/FourierOrbit.lean)

## Diagonal words and the kernel

The positive cycles are $A=(1\,2\,3\,4)$ and $B=(2\,1\,5\,6)$.
I independently obtained the square moves by doubling the site
coordinates and rotating the integer displacement $(x,y)$ to
$(-y,x)$ when $x^2+y^2=2$. For the negative sign the displacement
becomes $(y,-x)$. The traces of sites one and five and the six final
exponents agree with the plate and `loopWord_spec`. Under ordinary
right-to-left composition, $T=AB$ fixes site two and cycles the other
five. The conjugate $H=A^2BA^{-2}$ fixes sites one and two and cycles
the remaining four. The normalizing words therefore carry an ordered
triple to $(2,1,3)$. If the first two sites are sent to $(2,1)$, a
further $B$ sends them to $(1,5)$. An approach to this pair followed
by the loop and the exact reverse approach cancels the approach
phase on each input. This gives the ordered $+i,-i$ phase choices.
[Word proofs](../../TDCSG/Smoothing/SquareLiftWords.lean)

For the planar upper bound, the labels $1,2,4,3,0,\infty$ on
$\mathbf P^1(\mathbf F_5)$ turn $A,B$ into $2x$ and $2-2/x$.
There are 120 invertible matrices up to nonzero scalar. The triple
construction gives 120 distinct images of any ordered triple, so
the bound is attained. The two square cycles respect the same
bipartition in the sense that every moving edge crosses it. Thus a
closed path has even signed exponent. Each signed letter contributes
four modulo eight to the sum over all sites and has odd permutation.
For a diagonal return this sum is zero. The pair loops generate every
even vector of sum zero by compensating at one chosen site. This
gives $4^5$ elements and permits scalar phases $1,-1$.

On the four sites every diagonal exponent vector has sum zero modulo
three in sixth-turn units. The generator cubes yield flips on each
three-element set by conjugation. Their differences give all double
flips and a single three-element pattern extends these to all signs.
I replayed the chronological word $(A,B)^3$ and found
$(4,0,4,4)$. Its conjugate differences generate all modulo-three
zero-sum vectors. On five sites the colors $(0,1,2,2,1)$ increase
by one modulo three on every positive moving edge, leaving only
signs on a return. All signs again follow from the three-element
patterns. The written upper bounds and constructions agree with
the finite counts.

| Sites | Planar permutations | Diagonal elements | Lifted elements |
| --- | ---: | ---: | ---: |
| 4 | 12 | 432 | 5,184 |
| 5 | 60 | 32 | 1,920 |
| 6 | 120 | 1,024 | 122,880 |

## Minimal lengths and plate

My separate search stored a permutation $p$ and an exponent tuple
$e$. Appending $(q,f)$ gives $(q\circ p,e+f\circ p)$ with exact
modular arithmetic. An entire layer was processed before advancing
the depth. Two prefixes with equal states have equal states under
every common suffix. Earlier visits therefore cover all shorter
words, including words whose prefixes had already appeared. I
checked all 30 targets individually, giving each target identity
permutation, exponent two at its first site, six at its second and
zero elsewhere. The counts include the specified phases on all six
sites.

| Available letters | First depth and number of ordered pairs |
| --- | --- |
| Both signs at each step | 10 for 26, 12 for 4 |
| Forward only, equal signs at the centers | 20 for 30 |
| Forward only, opposite signs at the centers | 14 for 14, 16 for 12, 18 for 4 |

The positive-only search gives `AABABBBBBBABAABBAABA` for the same
phases as the signed ten-letter word. A fresh Lean client checks that
literal 20-letter word on both exact profiles. The independent searches
agree for the four fixed orientation choices individually.

The Lean plate generator passed `--check` byte for byte. I rasterized
the stored SVG at its native $1400\times804$ size with `rsvg-convert`
and inspected it. The two arrows along the common edge are distinct,
the center hit is ringed, and the word, paths and final phases remain
legible. The field coordinates are rendered approximately. The phase
table and searches use exact arithmetic. [Plate 15](../figures/physics/15-square-lift.svg) ·
[Regeneration instructions](../figures/physics/README.md#reproduce-and-inspect)

## Error tests and parameter scope

The pair phases compare two triple occupancies by the difference of
their differences at the marked sites, modulo four. Agreement on all
pairs makes the occupancy differences constant modulo four. Total
occupancy agrees, so that constant is even. The residue two needs at
least twelve units of absolute difference, while two triples use at
most six. The residue zero then forces every difference to vanish.
Prepending the diagonal word multiplies the phase at the input before
moving its name. This is the closure property actually needed by
`Rich.separate`. The empty word supplies `Rich.identity`, unit phases
supply `Rich.nonzero`, and the triple transporter supplies
`Rich.permute`. These yield `five_zero` from the stated scalar overlap
equations. The six-register scalar tests are also formalized. The
decoder, the connection between the scalar equations and channel
recovery, and the reduction from two flagged erasures to a single
independently moved slot are written arguments. The local word span
contains all matrix units because diagonal filters isolate a site and
transitivity moves its output. This justifies the span comparison for
the two unflagged fault positions in the written reduction.
[Matching-code proof](walls-matching-code.md)

I checked the fixed-site radius derivative in the guide. The two rows
of the derivative have positive factors and determinant sign $c+b_n>0$,
with $b_3=b$, $b_4=c$. Substitution at $x=3/16$ gives
$Q=3173/4096>3/4$, while $(19/13)^2<e^c$. Hence $b<c/2$, and at
fixed width the order-three derivative at $D=5/2$ is smaller than
the order-four derivative. This diagnostic is a written result about
fixed input sites. The phase response on a drifting word is a separate
test. A next step is to differentiate the ten successive position
updates along with their phases and see whether the relative phase of
the two marked inputs already distinguishes the orders to first order.

## Public imports and kernel replay

The public import `TDCSG.Smoothing` now exposes the lift, and `TDCSG`
inherits it. Fresh clients through both imports checked positive
parameters, equality for arbitrary fixed signs, the explicit positive
return on arbitrary amplitudes, a transported pair, the five-slot
obstruction at both orders, and the center witness. Both new source
modules passed individual Lean checks. The aggregate and 23 topic
example modules built in 10,648 jobs. The aggregate replayed existing
unused-tactic warnings in `CriticalRadius/Eight.lean` and
`CriticalRadius/Twelve.lean`. The Fourier orbit and matching-code
scripts passed alongside `scripts/smoothing/SquareLift.lean --check`.
`lake test` passed all 4,654 orbit tests and checked 16 animations
with zero engine errors or label gaps below three pixels.

The aggregate and topic imports exposed the same 68 public roots.
Every root passed `#check` and `#print axioms`. The dependency closure
of their 89,226,941-byte export was accepted by the default Lean kernel
from an empty environment. Its only axioms were `propext`,
`Classical.choice` and `Quot.sound`. The exported names and declaration
kinds agreed with the public inventory.

| Module | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Smoothing.SquareLift | 26 | 6 | 1 | 1 | 1 |
| Smoothing.SquareLiftWords | 16 | 17 | 0 | 0 | 0 |

For reproduction use the
[export recipe](referee-report-physics-kernel.md#reproducing-the-replay)
and [declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
with the following defining-module selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Smoothing.SquareLift, `TDCSG.Smoothing.SquareLiftWords].contains m
```
