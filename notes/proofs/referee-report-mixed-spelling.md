# Referee report on signed mixed-order spelling

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For any two orders $m,n\ge3$, `signed_closed` realizes an unrestricted
word between closed-union endpoints at $r\ge25$. At $r>25$,
`signed_strict` finds one smaller test radius for open-union endpoints
and evaluates the actual lift at $r$. Both results retain the entire
unrestricted affine map and the two integer exponent sums. They give
the actual lifted action on every spinor at the prescribed input site.
The hypotheses include equal and crystallographic orders. The bound
25 is sufficient. Its optimal value is open. [Proof](walls-mixed-spelling.md) ·
[Lean](../../TDCSG/Walls/MixedSpelling.lean)

## Geometry and word order

A powered block preserves its distance to the active centre throughout
all constituent turns. Starting or ending near the origin therefore
bounds its tests even when its exponent is large. For a word of $K$
blocks from $x$ to $y$, counting forward and backward at the same
block bounds the test by $(\|x\|+\|y\|)/2+K$. The bound uses backward
distance from the output of the block in question. This makes both
the four-block exchange and its six-block conjugate safe whenever
both endpoints have norm at most 19. Equality is allowed.
[Word bounds](../../TDCSG/Walls/MixedSpellingWord.lean)

In multiplication order take $R(i,j)=A^iB^j$. The difference of
$A^kB^j$ and $B^jA^k$ is $C(k,j)=-2(1-\lambda^k)(1-\mu^j)$.
Appending $A^k$ on the right of $R(i,j)$ contributes
$-\lambda^iC(k,j)$ and changes the left total to $i+k$. Appending
$B^k$ only updates the right total. Previous offsets retain their
directions because the new block acts earlier. The offset moves
have exactly zero totals. In particular the argument never turns
an inverse into positive completion modulo a disk order.
[Exchange and decomposition](../../TDCSG/Walls/MixedSpellingMoves.lean)

The power $\lceil m/6\rceil$ works also at $m=3$, when the angle
attains the upper endpoint $2\pi/3$. The resulting directions are
real-linearly independent, have norm at most six, and meet at an
angle with absolute cosine at most $1/2$. Reducing a largest
coefficient of magnitude at least one gives a nonnegative drop
in relative squared norm. At a tie the norm can stay constant.
The sum of coefficient magnitudes still decreases by one. The
initial two-block representative ends within norm eight. Each
subsequent step grows a rounded norm of at most eleven to at most
nineteen before rounding again. The final discrepancy is an integer
combination of the two directions, of norm at most fifteen. Rounding
about the target of norm at most four removes it exactly within the
same clearance bound. This uses a discrete auxiliary lattice even
when the full translation subgroup is dense.
[Grid](../../TDCSG/Walls/MixedSpellingGrid.lean) ·
[Rounding](../../TDCSG/Walls/MixedSpellingRound.lean)

For a large endpoint at distance $d>3$ from an available centre,
the nearest power puts it within angle $\pi/3$ of the other centre.
Its squared distance to that centre is at most $d^2-2d+4<d^2-1$.
Every step remains inside an available disk and the starting test
can be exactly on its rim. The two descents enter the norm-four
ball, and the target descent is reversed after matching there.
Their signed totals cancel those in the conjugated unrestricted
word. For strict endpoints the maximum of 25 and the chosen
endpoint distances is strictly below $r$.
[Endpoint matching](../../TDCSG/Walls/MixedSpellingCore.lean)

## Lift and uniform replay

At an active site, the one-step lift factors in moving frames
through $D(p)=\operatorname{diag}(p,\bar p)$. The inverse step has
the reciprocal phase because the rotation preserves the test at
its output. The character of the signed totals is therefore the
phase of the whole word, and its square is the unrestricted slope.
Applying the shear $F(-x)$ at the input gives the stated transport
on arbitrary fixed-coordinate spinors. In particular a full order
of turns negates the fibre even at a fixed centre or on the closed
rim. An inverse and its positive completion can agree on the plane
and differ on the fibre.

For `replay` the prescribed image of zero must belong to the
closed union at 25 and the represented phase must be one.
An unrestricted prefix carries two starting points a distance
$\|x\|$ apart to the same distance apart. A spelling at zero at
25 thus gives tests bounded by $25+\|x\|$ at $x$. This bound is
strictly below $r$ for every $\|x\|<r-25$. The word is chosen
before the point, and its moving-frame coordinates are unchanged
while the plane point translates. This supplies a local ingredient
for multi-site corrections. Such a correction must account for
the rotation of its displacement by the common suffix slope.
Simultaneous matching and matching along a prescribed continuation
path require further arguments. [Lift and replay](../../TDCSG/Walls/MixedSpelling.lean)

## Reproduction and checks

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(rg --files TDCSG -g '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/walls/MixedSpelling.lean
~~~

The library and all 23 example modules built in 11,808 jobs. The
20 unused-tactic warnings came from the existing eightfold and
twelvefold critical-radius files. All 4,654 self-tests passed.
The engine checked 16 animations with zero errors and no labels
closer than three pixels. The [integer replay](../../scripts/walls/MixedSpelling.lean)
checked 1,816 bounded matches and six sign controls. I also used
a separate exact integer implementation to check 3,705 spellings
in the triangular and square lattices at $(3,3)$, $(3,6)$, $(6,3)$,
$(6,6)$ and $(4,4)$. Of these, 1,739 began on an outermost rim and
1,505 had input words with a test outside radius 25. Each active
spelling passed the exact disk tests and matched the two totals,
endpoint and unrestricted action at three further points.

Fresh clients used `import TDCSG` and `import TDCSG.Walls.MixedSpelling`
separately. They exercised signed matching at the outer left rim
at radius 25 for orders three and seven, the actual full-turn sign
there on an arbitrary spinor, strict matching at equal order three
and radius $51/2$, the sign of positive completion at order seven,
and uniform replay of a commutator translation at orders three and six.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [public root kinds](referee-report-walls-star.md#reproducing-the-replay)
and this defining-module selector.

~~~lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Walls.MixedSpelling"
~~~

All 124 public roots across six modules passed `#check` and
`#print axioms`. Each exported name and declaration kind matched
the public root list. Lean 4.36.0 accepted the 89,366,790-byte
export from an empty environment using the default kernel.

| Records | Theorems | Definitions | Inductive types | Constructors | Recursors | Opaque constants |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Public roots | 83 | 30 | 3 | 5 | 3 | 0 |
| Dependency closure | 13,005 | 4,905 | 605 | 680 | 607 | 2 |

The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The reviewed modules and script have no proof placeholders, native
decision shortcuts or new axioms. The eleven research roles parse
and match their file names. I checked 708 local links, including 42
anchors. The portable goal matches byte for byte.
