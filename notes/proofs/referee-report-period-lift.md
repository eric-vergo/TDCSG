# Referee report on the period lift

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The period-lift proof passes independent review. Repeating a readout
is equivalent to isometric embeddings on the control and residue
registers. At periods three and six those embeddings preserve full
rank on nonzero inputs of full rank. The qubit at six uses
directions absent from the repeated input space. At equal weights
the sharp worst-input squared distance from that space is $1/2$.
[Proof and experiment](physics-period-lift.md) ·
[Plate 11](../figures/physics/11-period-lift.svg)

## Mathematical checks

- Each loop uses five inverse letters about the same centre in
  chronological order. At zero their pre-letter distances are all
  one. The closed tests therefore allow radius one, and positive
  powers satisfy strict tests exactly above one. The unrestricted
  affine word is the identity. The chosen loop labels add to seven
  modulo six and distinguish winding counts modulo six even though
  the affine map and endpoint agree. The marker's mean is $1/3$,
  and its two rows have disjoint support at both periods, which
  rules out rank-one character factorization. A path starting in
  the absolute half-plane must avoid one, including at intermediate
  times. [Words](../../TDCSG/Continuation/LoopGrowthBasic.lean) ·
  [Path test](../../TDCSG/Continuation/PeriodicSeriesPath.lean) ·
  [Rank and factorization](../../TDCSG/Physics/PhaseSectorSeries.lean)
- Unit reduction is surjective by the Chinese remainder theorem,
  including the one-element unit group at modulus one. Its constant
  fibre size gives the control normalization. The residue fibre has
  size $Q/q$. For the branch convention $a(un)$, a marker at $y$
  goes to $u^{-1}y$. The resulting local intertwining holds on the
  whole input space. Taking a partial trace produces the original
  channel embedded in the retained register, so a decoder in either
  direction also recovers matrix entries with an untouched reference.
  For proper multiples equal unit counts occur precisely at
  $Q=2q$ with $q$ odd. The lift from three to nine keeps rank two
  with six control units, so it fails the larger full-rank test.
  The active primitive polynomials for literal repetition agree by
  uniqueness and invariance of the conductor on changing level.
  [Primitive blocks](physics-phase-sector.md)
- The decoder acts by a complete isometry on all six residues,
  including unused $0,3$. The branches on the code use $(1,2)$ and
  $(5,4)$, with the same syndrome within each pair. Both populations
  survive exchanging residues $2,4$ in the decoder, but each
  off-diagonal entry then vanishes. With the exchanged decoder
  the alternative encoding $(1,4)$ recovers exactly. Its symmetric
  and antisymmetric inputs have old-space masses one and zero,
  respectively. At period three the odd projection cannot be
  injective on a two-dimensional subspace, ruling out a full-rank
  qubit even before asking for recovery.
  [Decoder, weights and cross terms](../../TDCSG/Physics/PhaseCode.lean)
- For general fixed attainable weights, the cost is the largest
  eigenvalue of $J^*(I-LL^*)J$. A missing sector contributes
  $p_psi I$. An old line forces an eigenvalue $p_psi$ in that
  sector's contribution. Positivity gives the largest individual
  weight bound $b$ and the trace gives the $B/2$ bound.
  These bounds hold together because the missing-sector
  contribution is scalar. For equality in each old line, choose
  its retained logical direction freely and put its orthogonal mate
  in a new direction. The rank-one leakage contributions can be
  oriented with sum of maximum eigenvalue $(B+R)/2$, where $R$
  is the length of a weighted planar resultant. The least $R$ is
  $\max(0,2b-B)$, including the empty and single-line cases.
  Sectors with two old dimensions incur zero leakage. At
  $5\to10$ the three nontrivial characters have conductor five
  and old dimension one. Three equal segments close, giving
  $3/8$ worst-input leakage at uniform weights. At $3\to6$,
  the uniform code on $(1,2)$ gives leakage operator $I/2$.
  Using two old even directions and putting the second odd
  direction outside the old odd line gives eigenvalues $0,1/2$.
  It therefore achieves the separate mean minimum $1/4$.
  [Scalar compression](../../TDCSG/Physics/PhaseCodeChannel.lean) ·
  [Attainability](../../TDCSG/Physics/PhaseCodeCapacity.lean)

## Mean leakage and approximate correction

The separate draft section “Continuous tradeoff for a lifted qubit”
also passes written review. It fixes the sector weights for the maximally mixed input
and imposes a total mean leakage budget $A+e$. Write $w$ for the old
line mass, $m$ for the largest old line mass, $n=w-m$ and $W=1-w$.
Take $m=0$ for no old lines. The line sectors must have weighted
total Bloch-vector length at least $s=\max(0,w-2e)$. A sector
absent from the old space spends its entire weight in the
leakage accounting, so together they consume $A$. Those sectors
can still contribute Bloch vectors to cancel the line resultant. Scaling all vectors down together
until the line length reaches $s$ preserves closure and improves
the polar decoder's fidelity.

In the balanced case $m\le w/2$, setting every line's normalized
length to $s/w$ attains the concavity bound by closing a polygon.
This includes zero weights and no old lines by taking all vectors
zero when $w=0$. It gives
$F_*=1-w/2+\sqrt{e(w-e)}$ for $0\le e\le w/2$ and one thereafter.

For $m>w/2$ let $x$ be the weighted length of the largest line's
Bloch vector. If $x<s/2$, then $s-x>s/2$ forces $n>s/2$ and
$m\ge s/2$. Moving to $x=s/2$ respects the capacities and raises
the bound on the sum of the first two square-root terms, whose
unconstrained maximum is at $x=ms/w$. It also permits zero
resultant, which saturates the complementary contribution $W$.
For $x\ge s/2$ the least length the complementary sectors must
absorb is $2x-s$. Taking the other line vectors antiparallel to
the largest and sharing either group length proportionally to
its weights attains both concavity bounds. The feasible interval
is empty exactly when $\max(0,s-2n)>W$. For $e\ge0$ this means
$e<\max(0,m-1/2)$. If $W=0$ the resultant must vanish. A zero-mass
group has length zero and contributes zero. At $3\to6$ with equal
mean weights the resulting fidelity is
$1/2+2\sqrt{e(1/2-e)}$ for $0\le e\le1/4$ and one above that.
The polar decoder attains both the optimal entanglement fidelity
and the half-diamond loss $1-F_*$. Its square-root Kraus operators
have their total Pauli cross term vanish by completeness, and the
maximally entangled input attains the stated lower bound on loss.

The distinction between a worst-case and a mean constraint also
matters for a detector that is tested only on basis inputs. The
exchanged table is a concrete negative control for any reconstruction
using just those populations. A next test beyond qubits is to replace
the old lines by planes and ask which weighted families of projections
can equalize the leakage on a three-dimensional logical space.
[Detector comparison](physics-simplex-detector.md)

## Verification

- Lean 4.36.0 checked eight focused source files and sixteen downstream
  examples through the loop, period, phase sector and phase code imports.
  The examples exercised identity powers, strictness at the rim,
  a seventh phase increment, period-six mean, a nonzero rank minor,
  full-code dimensions at $3,6,9,10$ and off-diagonal recovery with a
  reference. The twelve inspected theorem roots used only
  `propext`, `Classical.choice` and `Quot.sound`.
- The stand-alone script passed all 84 divisor pairs through period
  24, inverse orientation at five, both matched decoder tables
  and the exact dephasing control. Scratch mutations rejected
  the wrong turn direction, a unit used in place of its inverse,
  a crossed coherent decoder and a malformed decoder row. An
  unsupported argument produced the usage error. The byte check
  also rejected one added newline in a scratch SVG.
- A separate regeneration matched the real SVG byte for byte.
  Its labelled XML rendered headlessly with librsvg at 1400 × 740,
  and visual inspection checked the arrows, repeated rows, sector
  tiles and coherent decoder labels. The SVG and its proof are
  linked from the [plate index](../figures/physics/README.md) and
  the [physics article](../physics.md#77-does-a-longer-period-buy-a-qubit).

From the repository root, run:

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/physics/PeriodLift.lean --check
```

The general lift, leakage and approximate tradeoff are written
proofs. The numeric replay checks finite instances. Verification
used focused source checks and imports with the checkout's existing
dependencies. A full project rebuild and suite were outside this
review.
