# What an ordered sample reveals about two disk rotations

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**The order-three and order-six flags can have the same least period
and the same number of hits in a full period.** At one calibrated
speed both periods are 225. Yet 36 ordered surviving bits suffice
to distinguish the orders after one unlocated loss and up to three
substitutions. At the other speed the periods are 175 and 33 survivors
suffice. Keeping the sequence even after losing its original tick
labels reveals a distinction that a full histogram misses.

[Integrated review and kernel replay](referee-report-observation-synthesis.md) ·
[Independent orbit and capacity checks](referee-report-annuli-paired.md) ·
[Figure checks](referee-report-observation-plates.md)

![A common period of 175 and the first separating tick after one loss](../figures/physics/registered-period.svg)

On the left both orbits start at the same angle. Each makes 64 hits
in 175 ticks. On the right the two phases can differ. The example
shows why 32 surviving readings can still be ambiguous. The
[Lean checks](../../scripts/plates/ObservationPlate.lean) locate each
changed bit and exhibit the common received string.

## Two orders with the same period

Use the [calibrated logistic turns](../../TDCSG/Smoothing/SlowResonanceLogistic.lean)
in [unit-separation coordinates](../../TDCSG/Smoothing/DriftIndicesBasic.lean).
Rotate about $0$ and test membership in the closed unit disk about
$1$. The orbit circle has radius $2\cos(9\pi/25)$. In coordinates
$z\mapsto 2z-1$ the centres become $-1,1$ and both radii double.
With $|\delta|\le1$ the speed factor on this
circle is $3(1+\delta/8)/4$. In tick units let the order-three phase
be $x$ and the order-six phase $y$. By `SlowResonance.logistic` their
binary records are
$$
 S_x(i)=\left[\left\{\frac{x+i(1+\delta/8)}4\right\}\le\frac9{25}\right],
 \qquad
 T_y(i)=\left[\left\{\frac{y+i(1+\delta/8)}8\right\}\le\frac9{25}\right].
$$
Braces mean fractional part. The denominator in this formula specifies
the clock at resonance. It need not be the period after detuning.

**Theorem (Lean).** Suppose the long rate $(1+\delta/8)/8=a/n$ is
reduced, with $n\ge3$ odd. For arbitrary real $x,y$ the periods of
either record are precisely the multiples of $n$. For $y=2x$ the two
initial angles agree. In this case $S_x(i)=T_{2x}(2i)$, and the
first $n$ bits agree as multisets. See [`periods`, `matched` and
`matched_perm`](../../TDCSG/Smoothing/RegisteredPeriod.lean).

To see why the flag retains the whole period, take any closed gate
$[0,w]$ with $1\le nw<n-1$ and any initial angle $s$ in turns.
Write $n\{s\}=b+f$ with $b$ integral and $0\le f<1$. At tick $i$
the residue $j=(b+ia)\bmod n$ is active just when $j+f\le nw$.
Every residue occurs. Zero is active and $n-1$ inactive. If $k$ is
a period, translating by $r=ka\bmod n$ preserves the active set.
For $r>0$, the image $r$ of zero is active, so $r-1$ is active too.
But $r-1$ is the image of $n-1$. Hence $r=0$ and $n\mid k$.
The converse follows by reduction modulo $n$. This is
`bit_period_iff`. For the short clock replace $a$ by $2a$, still
coprime to $n$. Doubling permutes the time labels over a full cycle.

The [downstream checks](../../scripts/smoothing/RegisteredPeriod.lean)
show where the conclusion breaks.

- **Different angles.** At $\delta=-8/225$, $x=0$ gives 82 hits in
  225 ticks. Taking $y=1/450$ moves the long clock off the endpoint
  and gives 81 (`unmatched`).
- **Even period.** At $\delta=0$, $x=y=0$ gives four hits against
  three in the first eight ticks (`even`).
- **Physical registration.** In the [marked clock](../../TDCSG/Physics/SharedClockBasic.lean)
  of left order $n$ and right order two, the same doubling rule on
  labels already fails for $(0,1)\mapsto(0,2)$ at shifts 0 and 1.
  Shift $s$ subtracts $s$ from both the input and output labels.
  The two prescriptions would send the same site 0 to both 0 and 1.
  By `SharedClock.necessary`, no common signed disk word does this at
  any radius or reference angle (`doubling`). This tests a proposed
  physical implementation of the relabelling on a separate register.

## What survives one lost tick

Each candidate loses one reading among $L>0$ nominal ticks. Every
turn still occurs. With loss at $d$, surviving index $j$ reads
original tick $j+[j\ge d]$. Both initial phases and both losses
may differ. A collision is one length-$(L-1)$ record within $t$
substitutions of either candidate's surviving sequence. Equivalently
the two sequences differ in at most $2t$ positions. The table gives
the first separating lengths at $t=3$.

| Drift | Short and long rates | Least periods | Nominal ticks | Survivors |
| --- | --- | --- | ---: | ---: |
| $-8/225$ | $56/225,28/225$ | $225,225$ | 37 | 36 |
| $0$ | $1/4,1/8$ | $4,8$ | 37 | 36 |
| $8/175$ | $44/175,22/175$ | $175,175$ | 34 | 33 |

[`negative` and `positive`](../../TDCSG/Smoothing/RegisteredPeriod.lean)
combine the histogram ties with the separation tests. The sharp
lengths use [`DetunedLoss.negative_iff` and `positive_iff`](../../TDCSG/Smoothing/DetunedLoss.lean)
with the [real-phase grid](../../TDCSG/Smoothing/DetunedLossGrid.lean).
They identify the order. The phase, loss index and substituted bits
may remain ambiguous.

At zero drift the [smooth pair](../../TDCSG/Smoothing/DeletedResonance.lean)
needs $8t+13$ nominal ticks. The [hard bank](../../TDCSG/Walls/DeletedThreshold.lean)
covers orders three through eight at radius two and pulse widths
$\lfloor n/3\rfloor$ through $\lceil n/2\rceil$ for order $n$.
It needs $21,28,35,38$ for $t=0,1,2,3$ and $8t+13$ thereafter.
Thus the two tests agree **at every positive length exactly for
$t\ge4$** (`threshold_iff`). This compares the worst cases over the
two respective candidate sets.

There is a stronger local coincidence even away from resonance.
Use the [negative-drift collision](smoothing-detuned-loss.md) with
phases $904/450,2705/450$ and losses $7,2$. Compare it to the
[hard four/eight pair](walls-deleted-threshold.md) of widths $1,2$,
phases $0,1$ and losses $4,7$. At nominal length 36 both pairs
disagree at surviving indices $11,14,19,22,27,30$. Both gain index
35 on the next reading. Only the smooth pair gains index 36.
[`same_changes`](../../scripts/smoothing/RegisteredPeriod.lean) proves equality
of the two disagreement sets exactly through 36 survivors.
This compares the positions of pairwise disagreements. It does not
identify the two physical records or give a common decoder for both
models.

[Frid and Jamet, equation (1)](https://arxiv.org/pdf/1302.3722#page=1)
count rotation words with a half-open arc. Here simultaneous rise
and fall can contribute both endpoints. [Gabrys, Guruswami, Ribeiro
and Wu](https://arxiv.org/abs/2112.09971) study code design including
list decoding after a deletion and a substitution. Here the disk
dynamics prescribe both families of words and only the family label
must be recovered.

## Three uses of arithmetic dimension

For the two clocks, a reduced denominator controls how many time
labels survive as distinct cyclic shifts. Three other tests show
why this count cannot predict the result of a different observation.

**Mechanical slope (§9).** For equal orders $m>1$ and irrational
$0<\alpha<1$, select two fixed words by the successive floor
increments of $x+i\alpha$. Require all selected letters active
and infinitely many distinct endpoints at word boundaries. With
radius free, [`tracks_iff`](../../TDCSG/CriticalRadius/SturmianRealization.lean)
tests membership of $\alpha$ in the rotation field
$\mathbb Q(e^{-2\pi i/m})$. Orders five and twelve have degree four
and the same quadratic [endpoint count bound](../../TDCSG/Physics/FiniteFreedomPacking.lean).
Only five supports the golden slope $1/\varphi$ among those two
([`same_degree`](../../scripts/critical-radius/SturmianRealizationTransfer.lean)).

At a fixed nonzero order a [feasible finite menu](../../TDCSG/CriticalRadius/SturmianPlacementMenu.lean)
has a minimum radius with square in that field (`minimum_menu`).
On a closed track at most two selected words can touch a rim,
and they must then be consecutive. Starting at $x=\alpha$ avoids
both possible contact phases $0,1-\alpha$. The same spellings give
an infinite strict orbit, yet at a minimum every tail still has
supremum cost equal to the full radius. See [`Tracks.contacts`,
`rephase_strict` and `tail_isLUB`](../../TDCSG/CriticalRadius/SturmianStrict.lean)
and [the mixed-order strictness result](../../TDCSG/CriticalRadius/SturmianStrictMixed.lean).
This leaves open the infimum over arbitrary spellings.

**Character readings (§10).** For Dirichlet characters at positive
levels $N,M$, take the difference $r$ of their real readings
$\Re\sum_{j\ge1}\chi(j)2^{-j}$. If $r\ne0$, then
$$
 |r|\ge\operatorname{lcm}(2^N-1,2^M-1)^{-d},
 \qquad d=[\mathbb Q(r):\mathbb Q].
$$
[`ReadingNorm.reading_gap_minpoly`](../../TDCSG/Continuation/ReadingNorm.lean)
uses the degree **after** taking the difference. For the order-five
pair at level eleven the gap is $102\sqrt5/2047$ of degree two.
Principal levels one and eleven give the sharp degree-one example
$1/2047$ ([checks](../../scripts/continuation/ReadingNorm.lean)). The
estimate says nothing about ties.

**Shared indices (§3).** On $C_{49}$ and $C_7^2$ count matrix
factors in a graph moment, summing over all microscopic assignments,
including coincidences, with any common positive replica count.
A [seven-torsion obstruction](../../TDCSG/Physics/DoublingMinorSupport.lean)
uses at least nine vertices after removing zeros and unused labels
(`seven_cost` with the largest partition last).
[`TorsionGraph.sixteen` and `sharp`](../../TDCSG/Physics/TorsionGraphCost.lean)
prove the minimum of sixteen factors with separate colour choices,
giving counts 7 and 49 on the doubling graph. With one rational
mixture $(a,b,c)$ of row, column and difference projections on every
edge, a [contributing colouring](../../TDCSG/Physics/TorsionSignedColour.lean)
at degree sixteen uses $6,5,5$ factors
of the three colours in some order. The [gap](../../TDCSG/Physics/TorsionSignedMoment.lean)
is its all-ones value times $(abc)^5(a+b+c)/3$. Thus even an
adequate support can lose the signal. For $abc\ne0$ the minimum is
sixteen when the sum is nonzero and seventeen when it vanishes.
One fixed repeated edge suffices in the latter case. A missing
colour gives a tie for every graph. See [`wiring_iff`, `seventeen`,
`sharp_seventeen` and `missing_gap`](../../TDCSG/Physics/TorsionSigned.lean).
These costs count degree in a summed statistic. They give no count
of individual queries or physical acquisitions.

## One word, one encoder and two registers

A common constraint can raise costs even when each separate task is
solvable. The resource depends on what must stay fixed.

**Physical motion (§§6, 7).** For $k$ labelled frames, one word per
assignment from $k$ disjoint pools of $D$ targets must realize $D^k$
different joint outcomes. At orders $(8,8)$ and positive radius, for
$k,D\ge1$ in a common correction class within the open ball of radius
$1/10$ about zero, require unchanged spin coordinates. Then
$3D^k+4\le7^{B+1}$ and $25D\le(8B+7)^2$ for a budget of $B$ signed
powers ([`pooled_bounds`](../../scripts/smoothing/RegisteredSynthesis.lean)).
One counts assignments and the other varies one target.

For the radius-two square at orders $(4,2)$, swapping ticks 2 and
3 at either $-\pi/4$ or $3\pi/4$ costs seven signed powers. One
word at **both** registrations costs ten ([`single_costs`,
`shared_cost`](../../TDCSG/Physics/SharedClock.lean)). The endpoints
are planar. The right turn exchanges two pairs of sites. With
the [one-site intersection](../../TDCSG/Physics/HingeSpinParity.lean)
of two full strict cycles, words fixing the entire plane
realize every sign mask when either order is odd and exactly the
even masks otherwise. At $(4,3)$, radius two, perform $B,A^4,B^{-1},A^4,B^3$
in chronological order for left and right generators $A,B$.
Only parked label 4 changes sign. The reversed list selects 5
([`parked_singleton43`](../../TDCSG/Physics/HingeSpinExample.lean),
[reverse check](../../scripts/physics/HingeSpin.lean)). The two-pair square
requires its own [sign analysis](physics-parked-spin.md).

**Erasure (§§4, 5).** Use an isometry of logical dimension $K$
and a maximally entangled reference. Compare each erased marginal,
including the reference, with a density matrix times $I_K/K$.
Use the unhalved trace norm. Two experiments employ different cuts.

- For one encoding into $A\times B\times C$, erase either $A$ or
  $B$. Writing $c=\dim C$, the sum of the two errors satisfies
  $E\ge3-\sqrt{1+8c/K}$ even with freely chosen target states
  ([`JointTail.clip_bound`](../../TDCSG/Physics/JointTailClip.lean)).
  The same array supplies both marginals. A projection on $t$
  labels of $B$ contributes a substate of rank at most $tc$ on the
  other cut ([`measurement`](../../TDCSG/Physics/JointTailBasic.lean)).
  At $K=3$ in three qubits, prescribed basis targets give zero
  separately and $E\ge2/3$ jointly ([`separate`, `basis_bound`](../../TDCSG/Physics/JointTail.lean)).
- On a single nine-row cell take the two routes with amplitudes
  $\sqrt p,\sqrt{1-p}$, one preserving the rows and one reversing
  them. Keep their coherent route label in the environment. The
  minimum error for $1\le K\le9$, $0\le p\le1$ is exactly
  $4\sqrt{p(1-p)}\max(0,K-5)/K$ ([`ReflectionCost.minimum`](../../TDCSG/Physics/ReflectionCost.lean)).
  The five comes from the symmetric subspace of reversal.

The first result is a lower bound on two decoupling errors. The
second is sharp under the single-cell restriction. Neither implies
an approximate recovery guarantee on a full crop.

## Fivefold records and receiver labels

**Exact experiments (§§1, 5).** The [nine-band replay](walls-marker-annuli.md)
uses one order-five orbit from zero at squared radius
$3+\varphi+1/100$, with 191 training centres fixed at depth 67.
The marker keys keep occupied relative ports with their colours.
Matching a training source requires inclusion and a charge within
budget. [`MarkerAnnuli.retains_iff`](../../TDCSG/Walls/MarkerAnnuli.lean)
proves that when training keys persist, the least retention budget
is their largest same-centre charge.

Of 7,130 first arrivals across depths 151 to 241, none was a
prescribed vertex. Of 312 targets, 114 remained absent at depth
361. At budget 25 the two extra ports removed all 157 false positives.
The total number of correct negatives fell by 650. These bands give
no test of sensitivity to positive examples. In the first band,
328 rows gave 306 full bare words, 308 bare words with either
short marker key appended and 314 full painted words. Thus the
full markers split some collisions while others survive. This
tests a fixed chart and window placement.

On the **earlier** depth-93 crop of 1,069 distinct bare words, the
[packing comparison](walls-marker-annuli.md#earlier-crop-with-original-and-reversed-packing)
uses two hidden loss routes with nonzero amplitudes of squared
magnitudes summing to one. Reversing one surviving string preserves
equality within that route. It changes which rows on opposite routes
write the **same** receiver label. The exact recovery dimension
drops from ten to nine. For a putative ten-dimensional code,
iteratively removing fibres of size below ten leaves cells of sizes
$9,8,8,2$. On this support reflection exchanges the rows
of the two-row cell. Restrict both route maps to the nonzero erased
label and divide out their amplitudes. Their sum and difference
each have rank at most nine.

[`PairedLoss.card_le_of_core_reflection`](../../TDCSG/Physics/PairedLoss.lean)
is the abstract Lean converse. It requires injective splits into
lost and kept labels, a reflection exchanging the loss coordinates
and aligning the kept outputs, the paired cell and the two size
bounds. The decoder must be trace-preserving, so its branch matrices
satisfy $\sum_d D_d^*D_d=I$. For the lower bound use eight reflected
pairs from the off-diagonal cells and one uniform column on four
diagonal rows.
Each column assigns half its mass to each of the two lost labels.
[PairedLoss.exact_of_balanced_rows](../../TDCSG/Physics/PairedLossRecovery.lean)
builds an isometric encoder and a complete decoder, including the
embedding into the full register. The
[concrete support and reflection checks](../../scripts/physics/PairedLoss.lean)
and [packing certificates](../../scripts/walls/MarkerAnnuli.lean) use
executable data. The orbit enumeration is outside the kernel proof.

![The fivefold orbit and the effect of exchanging the two rows of cell 11](../figures/physics/paired-loss.svg)

The [figure](../figures/physics/README.md#paired-loss-and-registered-period)
keeps the same twenty physical sites in both encoders. The first
uses ten pairs, the second eight pairs and one group of four.
After reversal, the first fails 16 scalar Gram-entry checks. The
[lexicographic pairing](walls-marker-annuli.md#earlier-crop-with-original-and-reversed-packing)
fails 36. Either count rules out the particular code. The rank
argument rules out **every** ten-dimensional code.

A [27-row model](../../TDCSG/Physics/PairedLossExamples.lean) isolates
the effect of the receiver labels entirely in Lean. With reflected
outputs, `exact_nine` and `card_le_nine` give a sharp maximum of nine
for two nonzero, normalized route amplitudes. In the control both
diagonal cells stay fixed and the off-diagonal cells still exchange.
The erased labels are unchanged. Now `exact_ten_without_swap` gives
a ten-dimensional code. This control keeps the same 27 inputs.
See [the full register construction](physics-paired-loss.md) for
the application to 1,069 inputs.

Why prune first? The [rank calculation](referee-report-observation-plates.md)
gives the following values for the two maps associated to the
specified nonzero loss label. The [independent check on the core](referee-report-annuli-paired.md)
uses the same 27 columns in both packings.

| Input rows | Ordinary ranks of $F+G,F-G$ | Reversed ranks of $F+G,F-G$ |
| --- | ---: | ---: |
| All 1,069 | 34, 34 | 17, 17 |
| After pruning to 27 | 18, 18 | 9, 9 |

Only in the last entry do both ranks fall below ten. The table
is a finite computation. The support theorem explains why it is
legitimate to discard the other 1,042 rows for this bound.

## Tests suggested by ordered observations

For the current status of each test, see the [research guide](../planning/research-agents.md),
the [disk-record theorems](opening-synthesis.md) and the
[separation results](separation-synthesis.md).

1. **Quasicrystals.** Check disk membership and backwards components
   of the 114 absent targets. Find a connecting word or a finite orbit.
2. **Boundary.** At cutoffs nine and ten, test the adjacent-order
   obstruction against the four/eight pair with the four suffix costs.
3. **Tensors.** Evaluate the sixteen possible repetitions on the
   doubling graph and identify a nonzero coefficient at $(1,1,-2)$.
4. **Quantum.** The [combined error](physics-qutrit-gap.md) exceeds
   $2/3$ for a qutrit in three qubits with arbitrary targets.
   Find the sharp bound with both errors positive and compare with
   [one perfect cut](physics-qutrit-perfect.md).
5. **Holography.** Replace the reflection by a different permutation
   on the 27 surviving rows and check the two ranks before extending
   a cell error bound.
6. **Spin.** Test whether commutators of the two cycles produce the
   required three-cycles while tracking both parked signs.
7. **Spectra.** Compare the six signs reachable over the common
   square swap at ten blocks and at unrestricted cost.
8. **Smoothing.** Locate changes of cyclic order of rise and fall
   points at each threshold and one tick earlier. Test the coincident
   endpoints separately to find the full drift intervals.
9. **Algebraicity.** Force contacts on two consecutive selected words
   by inserting a common out-and-back translation at their junction.
   Check domination of every other endpoint cost.
10. **Continuation.** For characters of odd prime order at least
    five, test equality at half weight up to global conjugation by
    projecting differences of real trace coordinates.

## Replay

The [library manifest](observation-roots.txt) lists 262 public
theorems and lemmas from 48 defining modules. The
[spin import](../../TDCSG/Physics/HingeSpin.lean) collects two
of these modules. Use the second column of the manifest for the
fully qualified Lean names in kernel replay.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Smoothing TDCSG.Physics.SharedClock
lake env lean scripts/smoothing/RegisteredPeriod.lean
```

The [script](../../scripts/smoothing/RegisteredPeriod.lean) imports the public
smoothing library, tests the loss and registration controls, and
prints the axioms of nine library and four downstream theorems.
They use only `propext`, `Classical.choice` and `Quot.sound`.
