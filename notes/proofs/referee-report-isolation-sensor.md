# Independent review of spin isolation and disk sensor acquisitions

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

## Spin isolation

`Clearance` follows the actual planar action, including misses. A signed
power preserves distance to its test centre, so `Clearance.reverse`
preserves the margin under literal reversal. `strictClear_finite` takes
the minimum of the positive margins on the register. `isolate_eight`
composes a compensated correction with the inverse correction at a
second placement. The half-turn suffix reverses the middle translation.
The four 31-block sweeps and four conditional tests contribute 128
blocks, with the remaining cost equal to $2(|u|+|u'|)+4|p|$.
[Kernel proofs](../../TDCSG/Physics/SpinIsolation.lean)

A downstream Lean witness at $(8,8)$ and radius 128 moved the origin by
a nonzero displacement, fixed the entire fibre over a second site and
gave both sites one positive margin. At the same origin and miss
placement, the compensated word fixed the fibre and the uncompensated
control moved the origin. The witness used `even_patch`,
strict open placements on either side of the rim, density of phase-one
translations and `translationSpelling_exists`. When the displacement
jump exceeds twice the spacing, `correction_margin_bound` bounds the
margin above by half the spacing. Bounding placement lengths and
controlling margins over growing registers remain open.
[Finite freedom](physics-finite-freedom.md#a-shared-correction-and-its-rim-clearance)

## Disk sensor acquisitions

For a prime left order and a right half-turn at radius one, `pair_spec`
uses the common contact to park one mark while moving the other.
The lower-bound invariant charges five blocks to send a nonzero tick
to a nonzero tick with an advance different from the negative sum of
the left exponents. At index two, two distinct marks prevent any nonidentity
unit from realizing one common additive advance. `sharp` therefore
counts arbitrary signed powers as single blocks and gives the exact
minimum for prescribed nonidentity endpoints. [Acquisition proof](../../TDCSG/Physics/SensorBlocks.lean)

Through the direct and Physics imports I checked that the identity
uses three empty words and that global reversal uses exactly five
blocks at each of 31, 43 and 71 while giving the identity's three
products. The reading is decoded from endpoints and fixed marks.
Multiplying one comparison by a deck element multiplies the decoded
product by that element. `small_offsets` and `registration_failure`
give failure for every word at sufficiently small nonzero offsets,
even when the targets share the offset. [Triangle proof](../../TDCSG/Physics/SensorBlocksTriangle.lean) · [Sensor notes](holonomy-cyclic-sensor.md#the-price-of-moving-the-marks)

## Verification and limits

`lake build TDCSG.Physics` passed. Run the two-site witness with
`lake env lean scripts/physics/SpinIsolation.lean`. Fresh clients checked the
sensor controls with `lake env lean`. `#print axioms` on 16 public
results, including `isolate_eight`, `correction_margin_bound`,
`sharp`, `registration_failure`, `phase_error`, `triangle` and
`reversal_cost`, reported only `propext`, `Classical.choice` and
`Quot.sound`. [Two-site replay](../../scripts/physics/SpinIsolation.lean)

Both experiments depend on relative rim decisions across a register.
The sensor makes contact deliberately, and the spin construction needs
positive clearance. A test with the unit sensor register held fixed
while enlarging both disks would distinguish a strict acquisition
with uniform clearance over angular offsets from the fragile tangent
acquisition. For spin isolation the corresponding test is a common
word for an entire floor-jump grid with an explicit block budget.
