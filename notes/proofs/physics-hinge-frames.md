# Full spin lifts over a strict hinge permutation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Lean entry point](../../TDCSG/Physics/HingeFrames.lean) · [Replay](../../scripts/physics/HingeFrames.lean)

On a strict hinge with `n` registered sites, two actual signed disk words
with the same site permutation differ by a unique input sign mask on
the full spin fibres. At two even orders the mask has even support.
Over each attainable permutation there are exactly $2^{n-1}$ distinct
spin restrictions at two even orders and $2^n$ if either order is odd.
These counts are for restrictions to the register. The same two words
can act differently away from the register.
[Relative comparison and counts](../../TDCSG/Physics/HingeFrames.lean) ·
[Example of distinct plane actions](referee-report-lifts.md#all-actual-word-lifts-on-the-registered-fibres)

## The squared phase field

For a disk cycle with centre $c$ and joint $j$, give site $z$ the value
$(z-c)/(j-c)$. Both fields have value one at the joint. Each clockwise
step multiplies the value by the square of its lifted phase. An
inactive step preserves it. If the joint is itself the disk centre,
the active cycle has order one and its squared phase is one, so the
field on that cycle is one.
[Squared frame](../../TDCSG/Physics/HingeFramesBasic.lean)

In affine-frame coordinates the two spin components are scaled by the
phase and its conjugate. For a word returning a site to itself, the
field equation forces the phase square to be one. The phase and its
conjugate then give the same sign on both components. Apply this to
one word followed by the inverse of the other, and test on a nonzero
spin vector to recover the mask uniquely. The realization theorem
supplies every permitted mask. At two even orders, toggling membership
of the joint interchanges even and odd masks, so precisely half occur.
[Affine-frame identity](../../TDCSG/Family/SpinMatrix.lean) ·
[Mask realization](../../TDCSG/Physics/HingePosition.lean)

The nonzero field is a vertex potential for the squared phases,
in the sense of gain-graph switching. For cycles attached one at a
time at a single previously registered site, rescale the new cycle's
field to agree at that site. This gives a written extension of the
field construction. The parity and realizability of masks on such a
register need their own classification.
[Zaslavsky, *Biased Graphs I*, §5](https://people.math.binghamton.edu/zaslav/Tpapers/bg1.jctb1989.pdf)

## Two common sites

For paths from $p$ to $q$ along cycles of distinct centres $c,d$, the
squared phase ratios $(q-c)/(p-c)$ and $(q-d)/(p-d)$ differ when both
denominators are nonzero and $p\ne q$. The paths witness an obstruction
to the squared field at those labels. To compare whole permutations,
take the order-four disks at radius two and the sites
$i,-i,-2-i,-2+i,2+i,2-i$. The first two are the common sites, every
site is strictly off both rims, and each disk acts as one four-cycle.
Write $A$ for the left turn and $B$ for the right turn, with the
rightmost block acting first. The word $AB$ fixes $-i$ and cycles the
other five labels. Thus $(AB)^5$ fixes all six positions. It makes ten
active quarter-turns from $-i$ and six from each other site. The
squared phase is $-1$ at every site. Lean verifies on the first frame
vector at each site that the spin action of this word disagrees with
both signs of the empty word.
[Path and whole-register certificates](../../TDCSG/Physics/HingeFramesObstruction.lean)

The map $z\mapsto (1+\overline{z})/2$ takes these six sites to the
adjacent squares of the smooth model with the same zero-based labels.
It takes the two clockwise quarter turns to the positive turns there.
Conjugating the half-angle phase matches the two sign conventions.
The [full-fibre comparison](../../scripts/reviews/FramesCostReview.lean)
proves that the two models realize the same set of actions in these
coordinates. In affine frames each smooth phase $s$ corresponds to the
diagonal matrix with entries $\overline s,s$. The classification into
120 positional permutations and 1,024 diagonal returns has a
[Lean proof and finite replay](smoothing-square-extension.md).
The two-site phase construction
and the resulting obstruction on five registers on the moving spin line
are Lean theorems.
[Smooth square chart and kernel](smoothing-square-lift.md#3-what-is-forgotten-with-the-phases)

**Can lifts respect multiplication?** The [obstruction](../../TDCSG/Smoothing/SquareExtension.lean)
already appears in one permutation.
Use positive turns in smooth time order. The word $BABAA$ acts on
the sites as $(0\,5)(1\,2)(3\,4)$. Every word giving this permutation
has odd length because each generator is a four-cycle. In eighths
of a turn, either orientation adds four to the sum of the six spin
exponents modulo eight. Thus every lift has total four. If a lift
squared to the identity, the exponents on each exchanged pair
would sum to zero modulo eight. Summing over the three pairs gives
a contradiction. Consequently no choice of one lift per permutation
can respect products. Exactly 256 lifts have order four, and the
other 768 have order eight. The [comparison](../../scripts/reviews/FramesCostReview.lean)
carries this obstruction to the sharp two-joint action since the
change of frames cancels at every intermediate site.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Physics.HingeFrames TDCSG.Physics.LiftCost TDCSG.Smoothing.SquareLift
lake env lean --run scripts/physics/HingeFrames.lean
lake env lean --run scripts/reviews/FramesCostReview.lean
```

The replay checks a signed-word comparison and 64 lifts of a
nontrivial permutation on the strict $(4,3)$ register, the four-lift
formula on any strict three-site $(2,2)$ register, the order-one cycle
at a centre, and the full six-site obstruction. The declarations
audited in the replay use only `propext`, `Classical.choice`, and
`Quot.sound`.
