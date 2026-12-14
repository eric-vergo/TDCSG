# Independent review of the Penrose defect and orbit area

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The four reviewed modules are available through `import TDCSG`. The
Penrose results concern exterior observations at observer $9$ on the unit
rhomb scale. The area results concern the closed interior disk action and
use planar Lebesgue measure. The disk centres are normalized to $-1,1$.
[Penrose defect guide](walls-penrose-defect.md) ·
[Orbit area guide](walls-transversal-area.md)

## Where the parity limits differ

A physical projection has at most one label among the four layers of
weights $1,2,-2,-1$. Equal projections give a constant difference of
labels, so their weight difference is divisible by five. The four
weights are distinct modulo five. Within a layer, dividing by its signed
nonzero pentagon scale gives one common oriented set of half-plane
tests. On the positive displacement parameter each test is affine. Its
eventual acceptance is determined by its margin at zero, then by its
slope when that margin is zero. Both parity choices therefore agree at
a label with all margins nonzero. At $1$ the weight-one basis label
lies at a pentagon vertex. Its two tight tests admit the negative
shift and reject the positive shift.
[Label uniqueness, tie tests and witness](../../TDCSG/Walls/PenroseDefect.lean) ·
[Four-observation limit](../../TDCSG/Walls/ObserverPenrose.lean)

In conjugate directions the doubled internal and physical real
components have the form $m+n\psi$ and $m+n\varphi$ for the same
integers $m,n$, with $\psi=1-\varphi$. Irrationality identifies the
coefficients of a tight supporting equation and sends it to a physical
line. Doubling is invertible on the five direction indices. The four
layers and five directions thus give twenty lines containing the
symmetric difference. On each line normal coordinates reduce the
distance to the tangential distance. The closed radius-$R$ disk fits
in at most $\lfloor 2R/\delta\rfloor+1$ half-open tangential bins of width
$\delta$. Using the smaller of the two Delone separations gives at
most one point of each parity in a bin. This proves the factor $40$
and covers $R=0$ and any disk centre.
[Conjugate directions and lines](../../TDCSG/Walls/PenroseDefect.lean) ·
[Counting proof](../../TDCSG/Walls/PenroseDefectCount.lean)

The real ray has a nonzero normal component in every line direction.
For each $R\ge0$ the proof chooses $t=2(R+5)/(\varphi-1)$. The
closed disk about $t$ of radius $R+4$ misses every line since their
normal offsets have magnitude at most $1/2$. A point of any tile
meeting the radius-$R$ disk and each of its corners are within $2$
of the tile's base vertex. The triangle inequality therefore puts
every corner in the enlarged disk. The four-corner rule transfers all
meeting tiles, including boundary contacts. At the origin the site $1$
instead distinguishes the two parities. Its eventual observer theorem
chooses the stage cutoff on the closed unit disk before quantifying
over all positive physical radii.
[Patch transfer and readout](../../TDCSG/Walls/PenroseDefectPatches.lean)

The written diffraction implication uses both combs truncated to the
same ball and divides the pair sums by its area $\pi R^2$. For test
functions of bounded support, each changed vertex contributes only
a bounded number of pairs by uniform discreteness in each comb. The
centre-uniform vertex estimate gives a difference tending to zero
as $R$ grows. This yields a common autocorrelation if either limit
exists, and hence common diffraction in that case. The Lean results
establish the defect bound and the unmarked patch conclusions.
Existence of the autocorrelation, marked tiles and visibility under
a specific erasure distribution are separate questions.
[Counting and diffraction argument](walls-penrose-defect.md#counting-and-local-readout)

## Why the measurable orbit count is exact

A countable group admits a surjective enumeration by the natural numbers,
which can repeat elements and translates. A translate is measurable
because it is an inverse image under the measurable inverse action.
The successive first-translate pieces partition the saturation, and
measure preservation identifies their individual masses with those of
their pullbacks. The pullbacks lie in the transversal. For each point
of the transversal, their indicator sum counts each distinct orbit
point once. For surjectivity, take the first piece containing an orbit
point. Its pulled-back representative lies in the same orbit as the
original representative, and the transversal hypothesis makes the
two equal. Thus the count is measurable on the transversal and the
nonnegative integral equals the saturation mass, including infinite
mass. The argument allows stabilizers to vary and needs neither
ergodicity nor an invariant probability normalization.
[Formal mass identity](../../TDCSG/Walls/TransversalAreaOrbit.lean)

The packing bound counts distinct images and applies whenever the
represented orbits lie in the specified containing set. An infinite
orbit size gives infinite mass if the transversal has positive mass.
For disk words, a signed list on the two rotation generators gives
countability for mixed orders and radii. Every element preserves both
area and the closed union, which has finite measure. A Borel embedding
sends each measurable address fibre to a measurable set. Orbit-related
images of two inputs with the same address have equal displacement and
hence equal input. Each image fibre is thus a partial transversal, and
countability of the addresses permits taking their union. This uses
only the implication from a common orbit to equal displacement. It
works for every measurable tie choice with a countable address range.
[Disk measure preservation](../../TDCSG/Walls/MeasureTransport.lean) ·
[Nearest-address rule](../../TDCSG/Walls/PlaneFoldAddress.lean) ·
[Formal packing and disk applications](../../TDCSG/Walls/TransversalAreaOrbit.lean)

At the fivefold endpoint the closed union supplies orbit infinitude,
even on the rim. The strict action at the same radius has an eight-point
necklace orbit inside the open union. The closed infinitude check at
the upper necklace corner and the strict cardinality check at that same
seed give a control on the rim convention. At smaller radii a general
encoding may use finite orbits. The earlier explicit fold has a separate
nullity argument throughout its construction range.
[Closed threshold](../../TDCSG/Supercritical/FiveExact.lean) ·
[Strict endpoint](../../TDCSG/Continuation/Five.lean) ·
[Explicit fold](walls-plane-fold.md)

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,756 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve critical-radius modules.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and zero label gaps below three pixels.
All ten agent TOMLs parsed, their repository paths resolved, and all
345 local Markdown destinations in the reviewed guides, articles and
agent index resolved.

Fourteen fresh examples through `import TDCSG` checked the parity at
$1$, its presence on a defect line, the exact radius-zero count at
that site, the uniform bound at radius zero, a common radius-$120$
vertex and tile patch, and eventual readout at physical radius two.
They applied the mixed-order area result at orders five and eight and
radii three and four, and the fivefold result at the exact endpoint,
including to an existing explicit embedding. The strict and closed
checks used the same necklace seed. With counting measure and the
permutation group on three points, a singleton transversal has integral
three and attains the packing bound even though two permutations fix
its representative. A closed disk of positive area for the identity
action shows the need for infinitude in the nullity conclusion.

```lean
import TDCSG

open Set Metric MeasureTheory
open TDCSG TDCSG.Five.Label TDCSG.Supercritical TDCSG.Supercritical.Necklace

example : ∃ t : ℝ, 0 < t ∧
    penroseSide 0 ∩ closedBall (t : ℂ) 120 = penroseSide 1 ∩ closedBall (t : ℂ) 120 ∧
    {T ∈ rhombTiles (penroseSide 0) | (T ∩ closedBall (t : ℂ) 120).Nonempty} =
      {T ∈ rhombTiles (penroseSide 1) | (T ∩ closedBall (t : ℂ) 120).Nonempty} :=
  exists_penroseSide_common_closedBall 0 1 (by norm_num)

example : ∃ F : ℂ → ℂ, MeasurableEmbedding F ∧ range F ⊆ closedUnion (necklaceRadius 5) ∧
    volume (range F) = 0 := by
  obtain ⟨F, hF, hsub, -, hsep, -⟩ := (planeFold_iff 1 (necklaceRadius 5)).mpr
    criticalRadius_five_lt_necklaceRadius
  exact ⟨F, hF, hsub, volume_range_eq_zero_of_orbit_planeResidual le_rfl hF hsub
    (fun x y h ↦ (hsep x y).mp h)⟩
```

All 19 public roots appeared in `#print axioms` and in the export under
their recorded declaration kinds, including the public equation for
`conjugateScale`. The only axioms were `propext`, `Classical.choice`
and `Quot.sound`. The reviewed sources contain no proof placeholders,
`native_decide` or axiom declarations. The leanexport 3.1.0 stream
contains 287,014,550 bytes, 33,163 theorems, 9,315 definitions,
930 inductive types, 1,033 constructors and 932 recursors. Lean 4.36.0
accepted the stream with `leanchecker --from-export` from the empty
default kernel.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `TDCSG.Walls.PenroseDefect` | 4 | 2 |
| `TDCSG.Walls.PenroseDefectCount` | 1 | 0 |
| `TDCSG.Walls.PenroseDefectPatches` | 4 | 0 |
| `TDCSG.Walls.TransversalAreaOrbit` | 8 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay).
Verify the printed axiom lists across wrapped lines. Run the commands
under `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2`.
Save the example block in a scratch file such as
`.lake/DefectAreaExamples.lean` and check it with `lake env lean`.
Select these four defining modules.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.PenroseDefect, `TDCSG.Walls.PenroseDefectCount,
    `TDCSG.Walls.PenroseDefectPatches, `TDCSG.Walls.TransversalAreaOrbit].contains m
```

The first-translate partition extends the earlier common-syndrome packing
argument to varying stabilizers. Its finite-orbit version suggests
comparing the sizes of input displacement fibres with the available
finite orbit sizes below the fivefold threshold. For Penrose readout,
the discrepancy bound separates an anchored vertex test from any fixed
size of unanchored patch. The next marking test is whether a rhomb shared
by both limits has the same arrows when its corner tests miss the defect
lines.
