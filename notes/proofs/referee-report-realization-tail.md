# Independent review of mechanical disk words and spectral tails

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Both Lean results pass independent review. I inspected definitions and proofs,
rebuilt the four modules in an isolated Lean directory, and checked new
examples through `import TDCSG` for memory and
`import TDCSG.CriticalRadius.SturmianRealizationCost` for realization.
The memory, realization and realization transfer scripts passed. The axiom checks reported only
`propext`, `Classical.choice` and `Quot.sound`.

## Mechanical disk words

The signed word `[bInv, a]` translates by $2(u-1)$, where $u$ is the
clockwise factor. Conjugation, concatenation and inversion spell its
multiples by integer polynomials in $u$. Clearing one common denominator
gives a nonzero complex segment displacement $h$ and words translating
by $\alpha h$ and $(\alpha-1)h$. For irrational $0<\alpha<1$, the sites
$h\{x+i\alpha\}$ are injective for every real phase $x$. Conversely,
an infinite track of the two fixed words at a finite common radius
forces both words to translate and the slope to lie in the cyclotomic
field. The fivefold record at phase $0\le x<1$ is therefore realizable
exactly at equal orders $n>1$ divisible by five.
[`spell_pair`, `realization_iff`, `tracks_iff` and `tracks_record_iff`](../../TDCSG/CriticalRadius/SturmianRealization.lean)

For any fixed track, the words determine $h$, and the initial site
determines the base $c$. The exact selected-word cost takes the maximum
of the first word's costs at $c$ and $c+(1-\alpha)h$ and the second
word's costs at $c+(1-\alpha)h$ and $c+h$. Each cost is the maximum
pre-letter distance to the active center along the actual prefix.
Convexity gives sufficiency. For necessity, one forward irrational
phase is dense on each branch and each prefix distance is continuous.
Both words must clear the seam, which selects the second word when
visited. Equality is legal in the closed-disk convention, and a change
of phase preserves the budget with a change of initial site.
[`selectedCost_le_iff`, `tracks_iff_selectedCost` and `Tracks.rephase`](../../TDCSG/CriticalRadius/SturmianRealizationCost.lean)

In fresh Lean checks, the order-two word `[a, b]` from zero costs three
because the first letter sends zero to $-2$. The word fails at radius
two. With words `[a]` and `[]`, base $-1$ and displacement $1$, the
golden phase-zero record never hits the seam, yet the selected-word
legality test holds at radius $1-\alpha$ and fails at every smaller
nonnegative radius. This test concerns legality of the chosen words
along the candidate segment. A separate infinite-track check used a
translation pair at order 15 and its exact selected radius for every
real phase. Order 14 fails even at phase $-2$. The repository replay also
tests the slope $\alpha/2$ at order ten.
[Mechanical replay](../../scripts/critical-radius/SturmianRealization.lean)

The minimum radius over all spellings remains open here. For fixed
spellings, pull the four families of prefix tests back to disks in
the base $c$ and test the smallest enclosing circle. This would settle
translation of the segment before comparing different spellings.
[Prefix cost](../../TDCSG/Continuation/Cost.lean) · [Enclosing disk](../../TDCSG/CriticalRadius/EnclosingDisk.lean)

## Spectral tails

For Hermitian $D$ of rank at most $s$ and positive semidefinite $T$,
let $\tau$ be the sum of the target eigenvalues after the largest $s$
and let $\Delta=\operatorname{tr}D-\operatorname{tr}T$.
The trace norm here is the sum of absolute eigenvalues of $D-T$.
The proof bounds the target mass captured by the support of $D$ using
weights in $[0,1]$ whose sum is at most $s$. The complementary mass
forces at least $\tau$ into the negative part of $D-T$. The resulting
bound is $\max(|\Delta|,2\tau+\Delta)$, which is at least $\tau$ and
equals $2\tau$ when the traces agree. With a positive rank budget
and a nonempty index set, a positive semidefinite comparison of any
prescribed nonnegative trace attains the bound.
[`rank_bound`, `spectralTail_le_traceNorm`, `two_mul_spectralTail_le_traceNorm` and `exists_rank_bound_eq`](../../TDCSG/Physics/MemoryTail.lean)

For the erased-reference marginal, the isometry gives the full state
unit trace. The principal block keeps every reference entry and carries
its own mass. Its rank cap counts one pooled set of compatible survivor
labels for the whole selected block. The bound applies to arbitrary
positive semidefinite targets, including coherent product targets.
Prescribed-trace sharpness ranges over comparison matrices. The
example below gives physical attainment for a particular encoder.
[`erasedBlock_rank_bound`, `erasedBlock_two_mul_spectralTail` and `erasedRef_two_mul_spectralTail`](../../TDCSG/Physics/MemoryTailErasure.lean)

Through the public import I computed the spectrum $(3/4,1/4)$ for the
qubit target with diagonal entries $1/2$ and off-diagonal entries $1/4$.
At rank one, the sharp errors at comparison masses $3/4$ and $3/2$
are $1/4$ and $1$. I also used the isometry $|i\rangle\mapsto
|i\rangle_E\otimes|*\rangle_S$ with a one-dimensional survivor. Its
erased-reference entry between $(0,0)$ and $(1,1)$ is $1/2$. The uniform
four-dimensional target gives the positive rank-one lower bound $3/2$.
The separate repository script checks a physical qubit isometry with
a coherent, nonuniform product target. It attains $1/2$ at trace one,
and an abstract rank-two comparison of mass $3/4$ attains $1/4$.
[Memory replay](../../scripts/physics/MemoryTail.lean)

The [memory note](physics-memory-tail.md) agrees with these checks.
I also checked the mechanical realization statements and the nine-row
cell calculation in the [transport synthesis](transport-synthesis.md).

## Nine-row cell calculation in writing

This argument is separate from the Lean rank bound. The logical code
$V:\mathbb C^K\to\mathbb C^9$ is an isometry applied before the fixed
route isometry $\sqrt p\,|0\rangle\otimes I+
\sqrt{1-p}\,|1\rangle\otimes J$, where $J$ reverses the nine rows.
Put $q=\sqrt{p(1-p)}$ and $C=(V^*JV)^{\mathsf T}$.
For a product comparison $\sigma\otimes I_K/K$, the difference has
off-diagonal block $(qC-\sigma_{01}I_K)/K$.
Conjugation by $Z=\operatorname{diag}(I_K,-I_K)$ is isometric for
trace norm. The map $X\mapsto (X-ZXZ)/2$ keeps the off-diagonal blocks
and is contractive by the triangle inequality. The full error is
therefore at least $(2q/K)\sum_\lambda|\lambda-\sigma_{01}/q|$, summing
the eigenvalues of $C$ with multiplicity.

For $K>5$, the code intersects the positive and negative eigenspaces
of $J$ in dimensions at least $K-4$ and $K-5$, respectively. Pair
$K-5$ copies of eigenvalues $+1$ and $-1$ in the sum. Each pair
contributes at least two by the triangle inequality.
For equality choose the code inside the positive eigenspace when
$K\le5$, and otherwise take all five positive directions plus
$K-5$ negative ones. The pure route state with amplitudes
$\sqrt p,\sqrt{1-p}$ matches the diagonal blocks and has
$\sigma_{01}=q$. This gives the claimed minimum
$4q(K-5)_+/K$. A Lean proof can use the dimension-of-intersection
bound, the block trace norm identity and the displayed trace-norm
contraction.

## Replay

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.MemoryTailErasure TDCSG.CriticalRadius.SturmianRealizationCost \
  TDCSG.Smoothing.DeletedResonance TDCSG.Walls.DeletedPulseSharp TDCSG
lake env lean scripts/physics/MemoryTail.lean
lake env lean scripts/critical-radius/SturmianRealization.lean
lake env lean scripts/critical-radius/SturmianRealizationTransfer.lean
```
