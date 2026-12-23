# Cyclic sensors for bounded-order characters

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At level $N=31\cdot43\cdot71$ and phase budget $M=105$, the family of complex
characters of order dividing $M$ needs three physical acquisitions. The
readings can be packed into two cyclic slots of 105 phases each. Both bounds
hold for a fixed menu of exact detector readings. The phase calibrations act
by complex characters on the measured decks.

## Marked transfer and the circle

A detector chooses a cyclic subgroup $H$ of a finite abelian step group $G$,
with $|H|\mid M$, and a marked lift in each coset. On a stride $g$, compare
the transported mark from each coset with the mark in the image coset. The
product of these relative shifts is $g^{[G:H]}$. The marked product,
its independence of the marks and its homomorphism law are in
`Detector.difference`, `Detector.coe_output` and `Detector.reading`.
[Lean declarations](../../TDCSG/Continuation/CyclicSensorBasic.lean) ·
[Classical transfer, Aschbacher](https://www.cambridge.org/core/books/abs/finite-group-theory/transfer-and-fusion/008CF1133895CEC4749F34D85A637112)

The squared anchor chord on the normalized exact circle identifies precisely
$u$ and $-u$. This gives the quotient register
$U_d/\langle-1\rangle$ at each positive divisor $d$.
`stride_full_period_iff` shows that rejecting early repeats on the original
circle is exactly the unit gate at level $N$. For example, stride five has
full period at three and period three on the level-fifteen circle. The
level-fifteen coefficient must vanish even if the only selected deck is at
three. The `row` construction supplies this zero extension.
[Circle geometry](../../TDCSG/Continuation/CyclicSensorGeometry.lean)

Write $v=\gcd(M,\exp G)$. Every cyclic deck output is a power of
$g^{|G|/v}$, and a cyclic deck of order $v$ realizes this maximal reading.
If $m\mid |G|/\exp G$, then every deck kills the $m$-torsion, even with an
unlimited phase budget. For cyclic $G$ the maximal reading admits every
complex character of order dividing $M$ as a calibration. Every phase of
the chosen deck is attained. These are `Detector.coe_output_eq_pow_max`,
`Detector.output_eq_one_of_dvd_card_div_exponent`,
`maximal_generate_cyclic` and `Detector.reading_surjective_of_cyclic`.
The order and prime-valuation formulas in `Detector.orderOf_output` and
`Detector.maximal_primary_order` quantify the smaller exponents surviving
a collision.

## The optimum at 31, 43 and 71

The phase primes 3, 5 and 7 see the pairs $\{31,43\}$, $\{31,71\}$ and
$\{43,71\}$, respectively. Each of the six incidences has a concrete nonidentity
CRT stride supported at its vertex, with order equal to its phase prime.
Every pair of divisors misses a common incidence, by omission of its support
or by the phase prime appearing squared in the retained step-group order.
Passing to the reversal quotient can remove only a factor of two from that
order. `Triangle.two_acquisitions_miss` uses the resulting finite certificate
for arbitrary marks, deck choices and mode choices. Complex characters on
the admitted strides separate the witness even after restriction to order
dividing 105, giving `Triangle.two_acquisitions_fail_characters`.
[Triangle certificate](../../TDCSG/Continuation/CyclicSensorTriangle.lean)

The directed acquisitions at 31, 43 and 71 have 15, 21 and 35 phases. Each
reads the square of the corresponding CRT coordinate. Their joint kernel
has exponent at most two, so each allowed character is a product of three
deck calibrations by `Triangle.physical_generate`. Pack the 15-phase reading
with the seventh-root component of the middle reading. Pack the cubic
component of that same reading with the 35-phase reading. These components are
the third and seventh powers, respectively, of the already measured
21-phase value. The packed readings have the same joint kernel and cyclic
targets of 105 phases. A single cyclic target cannot separate the two
independent cubic coordinates. The corresponding declarations are
`Triangle.packed_sizes`, `Triangle.packed_from_physical`,
`Triangle.packed_generate` and `Triangle.one_packed_fails_characters`.
[Packing and complex calibrations](../../TDCSG/Continuation/CyclicSensorPacking.lean)

## The price of moving the marks

Use two closed unit disks with centres $-1,1$. Each acquisition has its
own prime left order $p$ and a right half-turn. The left disk carries
$p$ evenly spaced ticks on its rim, with tick zero at the common contact.
With two cosets, the two input marks are distinct nonzero ticks. The
stride is prescribed to the device. The decoder uses the endpoints and
fixed marks.

**Five signed blocks are necessary and sufficient for every nonidentity
stride.** Rotate the first mark to contact. The right half-turn parks it
at 2 while a left turn adjusts the second mark. Release the parked mark
and rotate the pair into place. Any word of fewer than five blocks that
carries nonzero ticks back to nonzero ticks gives both the same additive
advance. Multiplication by a nonidentity unit cannot do that on two
distinct marks in a prime field.
[Construction and lower bound](../../TDCSG/Physics/SensorBlocks.lean)

At $31,43,71$ this uses six comparisons and three words totalling 15
blocks. Global reversal needs all 15 to realize its prescribed endpoints,
although its measured products agree with those of identity. The identity
can use empty words. Counting output phases alone loses this distinction.
[Triangle and reversal](../../TDCSG/Physics/SensorBlocksTriangle.lean)

An angular registration error off the tick grid disables every right
turn and prevents a nonidentity stride even when the targets share the
offset. This happens for every sufficiently small nonzero offset.
Multiplying the value at one comparison by a deck element multiplies
the final product by that element while leaving every endpoint fixed.

## Reversal and replay

At eight the directed transfer at full level is constant. Stride five
also agrees with stride one at every smaller divisor. Chord readings kill
global reversal, while the directed reading modulo four and the chord
reading at eight together are injective with two phases per acquisition.
See `directed_eight_constant`, `directed_eight_divisors_miss`,
`chordMap_neg_one` and `mixed_eight_injective`.
[Two-power controls](../../TDCSG/Continuation/CyclicSensorTwoPower.lean)

The replay also checks the directed cubic output at seven and a small-budget
failure of the involution test. At five with budget two the involution is
invisible to every deck, while the stride two has a nontrivial reading on
the maximal deck. The larger group’s involutions therefore cannot certify
small-budget generation.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Continuation.CyclicSensor
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/CyclicSensor.lean
```

The [downstream replay](../../scripts/continuation/CyclicSensor.lean) uses the public
`TDCSG.Continuation.CyclicSensor` import. The inspected declarations use
`propext`, `Classical.choice` and `Quot.sound`.

The next formal step for arbitrary odd budgets is to connect the local
valuation theorem to isolation of every prime incidence under reduction of
prime powers. The squarefree pair-edge proposal then uses a symmetric chain
decomposition of the Boolean lattice. Test whether enlarging both disks
while keeping the unit register fixed restores the acquisition uniformly
over an interval of offsets. The coefficients are exact and can be used in the existing
periodic series construction. Weighting and analytic continuation are
separate operations. [Symmetric chain decomposition, Srinivasan](https://arxiv.org/abs/1001.0280)
