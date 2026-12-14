# Independent review of complementary reconstruction and spin doublet recovery

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The five modules pass independent source elaboration, public import checks
and empty-kernel replay. The paired records characterize strong local
reconstruction for orthogonal labels. The tenfold doublet characterizes
the active sites that admit nonzero qubit amplitude under all lifted
words. Both results are available through `import TDCSG`.
[Record proof](physics-rectangle.md) · [Doublet proof](walls-spin-doublet.md)

## Paired records

Joint injectivity identifies the logical alphabet with the occupied pairs.
The intertwiner for an ambient matrix gives the compressed entry
$\delta_{bd}U_{ac}$, and requires any entry leaving the code to vanish.
The adjoint intertwiner imposes the opposite neighbourhood inclusion.
Together they allow mixing only between first labels with identical sets
of neighbours. The same matrix acts at every common neighbour. The
Lean theorem states the second-bank version in the exchanged product
ordering. Unused labels may be given zero extension. The empty support
also satisfies the criterion, with a zero-dimensional logical space.
[Encoding and two intertwiners](../../TDCSG/Physics/Rectangle.lean)

The commutant preserves each first label because the left algebra contains
the first-label projectors. Commutation with its matrix units forces the
same neighbour action in all rows with identical neighbour sets. On the
three-input disk record, an operator can mix the two entries in the row
with first label one and commute with the left algebra. The columns have
different neighbour sets, so the right algebra excludes that operator.
This is the obstruction behind the three-corner condition. When the
condition holds, each support component is a complete bipartite graph,
with full matrix algebras on its two factors. The theorem about the
intersection of centers concerns the observables common to the two banks.
The connected three-input support gives a scalar common algebra. The two
endpoints give two independent diagonal entries.
[Commutant and common center](physics-rectangle.md#the-algebras-and-their-commutants)

In the disk example, compression of the left matrix unit
$|0\rangle\langle1|$ takes the middle record $(1,1)$ to $(0,1)$. Its ambient
action on $(1,0)$ reaches the unoccupied pair $(0,0)$. Thus the compressed
operator agrees on all expectations in the code and fails the strong
intertwiner criterion. The bit labels start out orthogonal. Obtaining them
from scalar signs in a physical readout requires coherent control with a
phase reference. The disk table itself uses direct closed tests and
holds for $r>1$.
[Compression and detector controls](physics-rectangle.md#detectors-cuts-and-compression) ·
[Sign readout](physics-holography.md#which-sign-is-read)

The shared and Taylor applications give the rectangle condition on every
cut, with each Taylor mark in the earlier core. The written entropy
proof uses orthogonality of both complementary block supports to remove
cross terms after either partial trace. In a uniform record, a complete
$m\times n$ block contributes a single squared Schmidt weight
proportional to $mn$. For a general incidence matrix the flatness equation
$MM^*M=cM$ forces the fourth corner because all its summands are
nonnegative. Equal block areas are the additional flatness condition.
These are ordinary arguments about the spectrum, alongside the checked
support and reconstruction theorems.
[Checked cut applications](../../TDCSG/Physics/RectangleApplications.lean) ·
[Written entropy calculation](physics-rectangle.md#entropy-of-the-record-cut)

## Closed spin transport

At nonzero equal order and positive radius, the unitary moving-frame
transport has diagonal entries $s$ and $\bar s$. The square $s^2$ is the
affine slope. Two lifts with the same square differ by an overall sign.
In particular $s=\pm1$ gives scalar transport. A site gauge on a closed
invariant set exists exactly when all return slopes are one. An
invertible frame change conjugates a loop at its single site, so it too
can scalarize the loop only when the slope is one. From the known source
and exact observed endpoint, the gauge ratio is the slope and cancels the
relative phase in the lower component. The fibre identity is formalized.
The extension to a position wavefunction and a qubit follows by factoring
the corrected amplitude into a weighted position permutation and the
input qubit.
[Gauge, obstruction and decoder](../../TDCSG/Walls/SpinDoublet.lean)

The localization argument uses actual full-turn signs conjugated by disk
transport. Each sign fixes the planar source and multiplies both spin
coordinates by the same value in $\{1,-1\}$. The full lift group includes
the products of every relative error with these source probes. Averaging
their scalar equations restricts the summands to matching finite banks.
Dominated convergence localizes to a unique full signature, using absolute
summability from the `HasSum` hypotheses. The identity gives a scalar
Gram matrix on the evaluated columns. A nonzero diagonal entry forces all
columns there to be independent, even for an initially infinite logical
alphabet. At dimension two they span the fibre. Every loop is then scalar
because its full compressed matrix in that basis is scalar. Conversely,
the two single-site kets satisfy the equations at a collision-free site.
[Spin compression](../../TDCSG/Walls/SpinDoubletKL.lean) ·
[Transported signs](walls-spin-sites.md)

At order ten each site in the closed active core has a unique signature
among all plane sites from $U_{10}$ onward. Thus `exists_qubit_iff` covers
the endpoint $r=U_{10}$ and permits arbitrary square-summable support
outside the tested site. In the core a qubit can occupy exactly the
regular sites, with the six excluded orbit orders $10,2,2,2,5,5$. From
$r=2$ the closed core is the entire closed union, including the rims and
centres. The strict earlier core at two consists of the open union with
the two centres removed. At $U_{10}$ the earlier core is empty by its
strict radius inequality. The Taylor order label agrees with regularity
on the closed core. Its interpretation as a strict return order uses the
earlier-core hypothesis.
[Tenfold theorems](../../TDCSG/Walls/SpinDoubletTen.lean) ·
[Strict radius two](../../TDCSG/Walls/GoldenIsotropyTwo.lean)

## Regularity and finite readout

The checked result gives density of the endpoints of each slope class
throughout the closed core. A half-turn slope gives a gauge value at
distance two from the value at the source, however small the chosen
neighbourhood. This proves relative discontinuity at every point where
the gauge is defined in the core, including on a single orbit.
[Density and discontinuity](../../TDCSG/Walls/SpinDoubletTen.lean)

The measurability and pixel conclusions are written proofs. Each orbit
is countable, so its phase function is Borel in the relative topology.
For a measurable positive-area restriction of a global gauge, a
half-open quarter-circle would have a positive-area preimage. That
preimage has a square of more than three-quarters occupancy. Reflection
about half of a sufficiently close element of the dense coset $2+L$
forces the preimage in that square to intersect its reflection in
positive area. The reflected pair has slope $-1$ by the frame criterion,
whereas the quarter-circle cannot contain an antipodal pair. This uses
the closed-core frame criterion in addition to the topological result.
[Measurability proof](walls-spin-doublet.md#written-consequences-and-next-test)

For a known regular source, any pixel containing a nonempty relatively
open patch of the core receives endpoints of both slopes $1$ and $-1$.
The two orthogonal qubit inputs with coordinates proportional to $(1,1)$
and $(1,-1)$ can therefore lead to the same output ray and pixel label.
With only those data a trace-preserving decoder has the same output
density matrix for both inputs. The two fidelities sum to one and a
decoder returning the maximally mixed state attains $1/2$ for every pure
input. This conclusion uses unbounded words, a classical pixel label and
discard of the finer position record. The checked slope theorem supplies
the endpoints. The fidelity calculation uses the written readout model.
[Pixel argument](walls-spin-doublet.md#written-consequences-and-next-test)

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,798 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve critical-radius modules. All five sources
also elaborated individually under the same environment.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 orbit-engine checks. PILean checked 16 animations with zero
engine errors and zero label gaps below three pixels.
All ten role files parsed as TOML with matching names. The edited notes,
proof guides and role references passed 65 local link checks.

Eighteen fresh `import TDCSG` examples test the three-detector commutant and its
explicit extra matrix, the scalar common center, the compressed matrix
unit, both kinds of two-input rectangle, the empty support, and shared
and Taylor cuts. The spin controls exercise all six excluded
representatives at $U_{10}$ and at two, qubit existence at $U_{10}$,
the decoder at two, the three-column obstruction, opposite slopes in any
ball about an active seed at $U_{10}$, and the strict-core distinctions
at both thresholds. They also apply the discontinuity theorem to a
gauge on one orbit at $U_{10}$.

```lean
import TDCSG

open TDCSG.Physics.Holography TDCSG.Physics.Holography.Rectangle
open TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Supercritical.GoldenIsotropy TDCSG.SpinDoublet

example :
    act (pairSupport (pair 10 2 ∘ probes 2)) (Matrix.single false true 1) ∉
      Left (pairSupport (pair 10 2 ∘ probes 2)) :=
  detectors_compressed_single_not_left 10 (r := 2) (by norm_num)

example (i : Fin 6) :
    ¬ ∃ C : Fin 2 → Column, KL 10 (overlapSuperRadius 10 10) C ∧
      C 0 (seed i) ≠ 0 := by
  have hpos : 0 < overlapSuperRadius 10 10 := by
    rw [overlapSuperRadius_ten]
    exact (by norm_num : (0 : ℝ) < 1.64).trans TenCover.radius_bounds.1
  rw [exists_qubit_iff le_rfl hpos (seed_mem_activeCore le_rfl i)]
  exact fun h ↦ h.2 i (TDCSG.mem_orbit_self ..)
```

All 98 public roots appeared in `#print axioms` and in the export under
their declared kinds, including generated public declarations. The only
axioms were `propext`, `Classical.choice` and `Quot.sound`. The five
sources contain no proof placeholders, `native_decide` or axiom
declarations. The lean4export 3.1.0 stream was 241,541,145 bytes, with
27,559 theorems, 8,269 definitions, 820 inductive types, 912 constructors
and 822 recursors. Lean 4.36.0 accepted the stream with
`leanchecker --from-export` from the empty default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Physics.Rectangle` | 25 | 18 | 1 | 1 | 1 |
| `TDCSG.Physics.RectangleApplications` | 12 | 2 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinDoublet` | 8 | 4 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinDoubletTen` | 9 | 1 | 0 | 0 | 0 |
| `TDCSG.Walls.SpinDoubletKL` | 10 | 6 | 0 | 0 | 0 |

## Reproducing the replay

Use the [annulus replay procedure](referee-report-supercritical-annulus.md#reproducing-the-replay)
with its declaration-kind inventory and the five-module selector below.
Check axioms across wrapped lines. Save the examples above in a fresh
scratch file and run `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
with that file's path.

```lean
  let selected (m : Name) := [
    `TDCSG.Physics.Rectangle, `TDCSG.Physics.RectangleApplications,
    `TDCSG.Walls.SpinDoublet, `TDCSG.Walls.SpinDoubletTen,
    `TDCSG.Walls.SpinDoubletKL].contains m
```

The sign probes bring regional readout into the spin code: a finite bank
supplies the source filter, and the full signature leaves one fibre. The
rectangle examples give a separate check on what an exact local readout
can preserve. For finite resolution, test the shortest pair of words
whose endpoints lie inside one pixel from a fixed regular site and whose
slopes are $1$ and $-1$. A witness with positive clearance at each disk
test and the pixel boundary can be compared with the existing
approximation-cost bounds.
[Fivefold word costs](walls-golden-cost.md)
