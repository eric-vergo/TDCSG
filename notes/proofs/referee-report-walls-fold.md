# Referee report on folding and recovery

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [folding results](../walls.md#11-folding-the-plane-into-the-two-disks)
use middle-level vertices at edge length two and the **interior** fivefold
disk group. The address domains cover the plane from radius two. Joint
coverage and orbit agreement on all overlaps start at
$S=2\sqrt{4-\sqrt5}$. For positive radii, the nonconstant stable
invariant and the point code against all disk words both have the
opposite strict range $r<S$.

## Mathematical checks

1. **Addresses.** Translating a chart back requires only its address.
   The set of addresses is countable. For any total selector, the displacement
   on a doubled middle-level vertex lies in a bounded part of twice
   the Penrose difference set. This gives finitely many folded values
   on an infinite set. Adding a finite tag cannot make all fibres finite.
   This argument permits selectors without any regularity.
   [Folding and loss](walls-folding.md)
2. **Orbit test.** The unrestricted translation from $x-5$ to $f_a(x)$
   is in $2\zeta(1-\zeta)\mathbb Z[\zeta]$. Hence an unrestricted
   transition can be conjugated by the two chart translations, and
   the valid-word theorem applies at folded endpoints in the closed
   union. For necessity, the target images exhaust that union, giving
   the full orbit test for a fixed source. The same-input obstruction
   needs a separate argument. Two left charts already suffice on
   $[2,S)$. No sharp claim about overlap agreement **alone** below
   two is required. [Overlap proof](walls-fold-overlap.md)
3. **One known erasure.** Each surviving pair is in bijection with
   the logical symbol and uniform sample. At fixed symbol the erased
   value is a permutation of the sample. These are three permutations
   of one physical amplitude table. Relabelling the surviving pair by
   the logical symbol and the erased value decodes the entire matrix.
   In the angular layout, tracing out the direction as well gives
   $I/5$ on normalized inputs. Orbit-invariant classical events are
   tested on the diagonal and have input-independent probabilities.
   [Erasure model](walls-fold-code.md)
4. **Exact radial labels.** The necessary affine relation for actual
   orbits suffices for exclusion. Its integral displacement can even be
   enlarged to $2\mathbb Z[\zeta]$. Reduction modulo 100 separates all
   25 representatives. The retained orbit-label matrix is a bijective
   change of basis labels, so it still decodes coherently. Only the
   populations remain in a classical measurement. Above and including
   $S$, the 25 distinct orbits have the same closure, ruling out any
   uniform positive margin for identifying arbitrary orbit members.
   [Radial construction](walls-fold-radial.md)
5. **Stable readout.** For $0<r<2$ the larger reference radius can
   still be below two. At $2\le r<S$ use a larger radius below $S$
   for the finite necklace. Capping the distance by the radius gap
   guarantees that every reference point close enough to improve the
   cap rotates along with the input. Finite order turns the resulting
   inequality into equality. The isolated reference point gives a
   segment of exact readings, so spacing by three times the tolerance
   works even for closed error balls. At $S$ density forces constancy
   for any continuous invariant on the disk union.
   [Readout proof](walls-fold-stable.md)
6. **Stabilizers.** Equal stabilizers remain equal under a common
   motion. A turn moving one point moves both. A turn fixing one
   fixes both. To transfer validity at a centre, the proof first
   bounds the pair distance by $r$ using dense access to a punctured
   neighborhood of that centre. Now all valid words transfer.
   Dense unrestricted translations with valid representatives imply
   $D_r+(q-p)\subseteq D_r$. Maximizing the linear functional in
   direction $q-p$ on this compact set forces $q=p$.
   [Separation](walls-fold-stabilizer.md)
7. **Unknown disk word.** Below $S$ one finite orbit avoids the
   boundaries. A single neighborhood radius works for all group
   elements because turns preserve distances there. Distinct small
   positive offsets along a ray have disjoint orbits, and the equality
   test for two words is identical at every such offset. These are
   precisely the off-diagonal and diagonal Knill–Laflamme conditions
   for a point code. The physical support factors into a logical index
   and a reference orbit. The decoder sums over that entire orbit,
   independently of the error. For finite coherent sums of errors only
   finitely many terms can contribute. The recovered matrix is
   multiplied by the syndrome overlap, equal to one for a single
   permutation acting on both inputs. At $r\ge S$ there cannot be
   two distinct points in the union with equal stabilizers.
   [Segment](walls-fold-syndrome.md) · [Decoder and cutoff](walls-fold-knill-laflamme.md)

These last equations allow superpositions of the logical symbols and
finite coherent sums of permutation errors. The exclusion theorem
assumes each logical **basis** state occupies one point. General superposed
basis states and the combination of address erasure with unknown disk
motion require separate arguments.
[Research questions](walls-next.md#8-can-a-stabilizer-move-every-other-point-infinitely-often)

## Independent arithmetic

I computed with five rational coefficients of $1,\zeta,\ldots,\zeta^4$,
subtracting the last coefficient from all five after cyclic convolution.
The upper corner was $p=\zeta-\zeta^2+\zeta^3-\zeta^4$, satisfying
$(1+\zeta)p=\zeta-1$. The second chart gave $-\sqrt5\,p$.
Squared distances to the left centre were $6-2\sqrt5$ and
$26-10\sqrt5$. Rational bounds $2.23<\sqrt5<2.24$ placed the second
strictly between the first and four. Rotating the corner about the
two centres produced eight distinct necklace vertices. For the left
pentagon the opposite squared distances attained the inner value
twice, $S^2=16-4\sqrt5$ twice, and a larger value once. The turns
first admitted at $S$ lead outside the eight vertices.

I enumerated both 125-point clouds and their 25 distinct folded
coordinates. Of the $25^2\cdot5=3125$ radial comparisons with phase,
exactly 25 admitted a displacement in $2\mathbb Z[\zeta]$, all with
equal indices and phase zero. For each of the three erasures I
constructed the reduced matrices for all 25 logical matrix units.
Scaling by five made these integer counts. The lost-register matrices
were $\delta_{jk}I/5$ before scaling, and all decoded matrices were
the original units. I also checked the second trace and the classical
probabilities for the retained pairs.

At $r=2$ I started with the five points $p+(j+1)/1000$, $0\le j<5$,
and closed the ordered tuple under the two generators. The 40 reached
tuples passed all $40^2\cdot25=40000$ pairwise collision equations.
For two coherent sums with repeated and cancelling contributions I
checked every entry of the traced outer product against the logical
matrix times the syndrome overlap $-3+3\mathrm i$. This calculation
tests a specific configuration. The formal proof treats arbitrary
finite sums and all positive radii in the stated range.

## Plates

I ran the [Lean generator](../../scripts/plates/WallPlates.lean) in a fresh
output directory with the pinned toolchain. All ten SVGs matched the
committed files byte for byte. I inspected the rendered
[covering](../figures/walls/08-covering.svg),
[code](../figures/walls/09-fold-code.svg) and
[overlap](../figures/walls/10-fold-overlap.svg) plates. The first
shows the three equal nearest distances of the thick-rhomb witness,
the second marks the five terms for logical symbol two in both layouts,
and the third distinguishes the two chart images at radius two.
The distance checks and point counts use exact arithmetic. Drawing
coordinates are approximate.

## Formal verification

The [public umbrella](../../TDCSG/Walls.lean) exports the 14 modules
below. With Lean 4.36.0, `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`
passed 9,262 jobs. The only warnings were 20 existing unused tactics
in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.

| Defining modules | Public theorem records |
| --- | ---: |
| `Folding`, `FoldingLoss`, `FoldingOrbit`, `FoldOverlap` | 21 |
| `FoldCode`, `FoldCodeGeometry`, `FoldCodeOrbit` | 53 |
| `FoldRadial`, `FoldRadialRecovery` | 30 |
| `FoldStable`, `FoldStabilizer`, `FoldSyndrome` | 13 |
| `FoldKnillLaflamme`, `FoldCodeThreshold` | 16 |
| Total | 133 |

I used the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
with the selector `m.toString.startsWith "TDCSG.Walls.Fold"` at this
revision. The count includes generated public theorem records.
All 133 names matched the `#print axioms` output and occurred in the
`leanexport` data among 29,210 distinct theorem names. Both checks
found only `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted the export from an empty default
kernel environment.
[Export decoder](referee-report-physics-kernel.md#reproducing-the-replay)

Seventeen fresh examples with only `import TDCSG` checked coverage at
two, infinite collisions with 512 tags, the overlap witness, agreement
at the necklace endpoint, failure of full classification at two, the
three erasure positions, geometric decoding, angular loss, distinct
radial orbits with common closure at the threshold, radial decoding,
stable readout, stabilizer separation, 25 common-syndrome points, a
25-symbol code at two, exclusion of a two-symbol code at equality
and recovery of an off-diagonal entry under an unknown permutation.
