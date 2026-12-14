# Independent review of the tenfold Penrose fold and strip recovery

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The tenfold fold and calibrated strip results pass independent review.
Both are available through `import TDCSG`. The two constructions use
different mobility hypotheses. The fold reads exact sites of closed
orbits from $U_{10}$ onward. The strip detector reads ranks on finite
samples in the earlier cores and recovers selected data about strict orbits.
[Fold and gauge](walls-ten-fold.md) · [Strip recovery](tensor-strip-recovery.md)

## Closed disk fold and spin gauge

The circle transversal quantifies over a countable family of direct
isometries, including translations. A nonidentity isometry preserving
a circle would fix its centre. The chosen centre avoids every possible
fixed point. A distinct equal-radius image circle meets the original
one in at most two points. Removing all these intersections leaves an
uncountable Borel set. An isomorphism of standard Borel spaces then
gives a measurable embedding of all of $\mathbb C$ on that circle.
[Circle transversal](../../TDCSG/Walls/TenFoldCircle.lean)

For the seed readout, the family consists of all affine isometries with algebraic
coefficients and unit-norm slope. It contains every reachable
frame, and composing one member with the inverse of another stays
in the family. The transversal gives injectivity of the joint
evaluation in the frame and the residual, including for two frames
applied to the same seed. The exact tenfold frame criterion cuts its
Borel range down to the closed disk saturation. The saturation is
null, being covered by countably many images of the circle. One seed
orbit already has closure equal to the closed active core. Collision
exclusion gives regularity throughout the saturation. The outgoing slope
multiplies along actual paths, and its endpoint ratio equals the square
of the lift phase. The two-component decoder then recovers the spinor
up to its common phase. The gauge uses the exact output site and applies
on the designated null saturation.
[Seed readout](../../TDCSG/Walls/TenFoldOrbit.lean) ·
[Frame criterion](supercritical-golden-frame.md) · [Doublet decoder](walls-spin-doublet.md)

The code is a sufficiently contracted internal coordinate, which has the
same kernel as the physical projection on integer labels. This supplies
well-definedness and injectivity on vertices. Its values and the ten
possible directed edge displacements lie in the subgroup
$2\mathbb Z[\eta]$. At $r=U_{10}$ the chart-to-seed translations already
follow from the closed frame criterion. Separating the residual and then
the vertex code gives injectivity of the selected plane embedding. Its
orbit relation is precisely equality of the chosen nearest-vertex
residual. The actual saturation of the image is Borel because the range
of the residual selector is a countable union of its Borel vertex tests.

For $r>U_{10}$ a word for the displacement from zero at $U_{10}$ works
at the larger radius on the small ball containing the chart. The
prefix isometries give the unit Lipschitz bound on maximal pre-letter
cost. This gives one word per coded displacement for every occurrence
with the same residual. For the selected plane embedding the hypothesis
requires both a directed edge between the two selected vertices and
equality of their residuals. Thus an arbitrary shift of a plane point
does not supply a transport claim.
[Code and word cost](../../TDCSG/Walls/TenFoldEdges.lean) ·
[Chart and menu](../../TDCSG/Walls/TenFold.lean)

## Written endpoint and smaller-radius arguments

At contraction depth $n\ge1$, scaling by $\varphi$ takes a coded edge
to a displacement $2\tau^{n-1}\eta^j$ with $\tau=\varphi^{-1}$.
Successive applications of the six-route bridge enlarge the graph
ball while replacing one step of length $2\tau^m$ by at most six
steps of length $2\tau^{m-1}$. At each enlargement with $m\ge1$,
all vertices are active. There are at most $6^{n-1}$ short steps in
the original ball. A short step between active vertices costs at
most six long steps. An inactive intermediate vertex has ten short
neighbours on a single cycle of long edges, so the two short steps
through it cost at most nine long steps. The endpoints are active
and lie in the region that admits the five-step parity correction.
Each switch costs at most ten forward turns, since the two powers are
opposites modulo ten. This verifies the closed bound
$10(9\cdot6^{n-1}+5)$. The bounded-length menu at $r=U_{10}$ may
assign different words to different sources of one displacement.
[Six routes](supercritical-golden-bridge.md) ·
[Inactive vertices](supercritical-golden-deflation.md) ·
[Written menu](walls-ten-fold.md#a-finite-closed-menu-at-the-endpoint)

The same menu covers a full neighbourhood of zero for each sufficiently
short fixed-depth displacement. Its finite prefix circle intersections
bound the set of sources lacking a strict word. At such a source, a
single common tight circle would let a small outward perturbation
invalidate every currently valid word. Each invalid word already
fails a closed condition on a neighbourhood. The resulting
contradiction uses coverage of an open neighbourhood. The half-open
parallelogram uses the actual wrapped translations on its seams.
Its full orbit graph is a square lattice because $\tau$ is irrational
and $1,\tau,\eta,\tau\eta$ form an integral basis of
$\mathbb Z[\eta]$. Deleting finitely many edges leaves one component
containing the entire exterior of a box in each affected lattice.
Avoiding the finitely many excluded vertices gives a ball where
every module difference is realized strictly with slope one.

A new, smaller parallelogram whose closure lies in that ball is
essential for obtaining a common smaller radius. Each of its four
step lenses is compact and has a finite strict subcover. The maximum
of the minimum word cost on the lenses lies strictly below $U_{10}$.
Wrapping in this new parallelogram therefore realizes all module
differences at one radius $r_*<U_{10}$. For a fixed chart edge the
number of wrapped steps can be fixed by its displacement, yielding a
finite menu even though the component words can vary with the source.
The algebraic circle transversal and countably many Borel word domains
still give an exact readout on its actual saturation. This is a written
local statement. Density of that saturation in the whole active core
below $U_{10}$ requires a separate argument.
[Written strict patch](walls-ten-fold.md#a-strict-patch-at-a-common-smaller-radius)

## Calibrated strip readout

The observations are exact matrix ranks for all real intervals,
including singletons and both choices at each endpoint.
Depth ten supplies a positive exponent for every split component.
With separating projections the singleton support contains exactly
the projected marks in nonsingleton sampled classes. The other marks
can leave all ranks unchanged. The two changes tested by `Next`
force both endpoints to occur and identify consecutive members
of a class. The chain recovers all connectivity on the detected
support, including interior marks. Each singleton exponent is
$10/h$ for return order $h\in\{1,2,5,10\}$, so integer division
recovers $h$ exactly. A measured class may be joined by strict
arrows that travel outside the sample.
[Scan and reconstruction](../../TDCSG/Tensor/StripRecoveryBasic.lean)

Two different candidates rule out at most one slope, so a countable
universe admits a common separating slope. The universe of unrestricted
affine words from a fixed seed contains every closed equal-order orbit
from that seed at any common radius when the order is nonzero.
Intersecting with detected fibres recovers the visible positions.
For fully visible samples in a known height window, the spacing of a
separating first scan allows a second, small tilt. The gap inequality
keeps candidate windows disjoint, and two unequal slopes separate
points on one first-scan fibre. This proves the exact two-scan
reconstruction. Separation of the first projection is a hypothesis.
The error estimates treat numerical errors in detected coordinates.
The transverse error bound assumes correct pairing. Rank errors
and missing coordinates lie outside these estimates.
[Candidates, tilt and error estimates](../../TDCSG/Tensor/StripRecoveryLocation.lean)

## Preset angles and physical controls

The switching induction starts with two distinct offsets modulo the
countable translation subgroup. For each real angle it chooses a
sufficiently short shift on the projection kernel, avoiding countably
many forbidden translations. Exchanging the two copies gives the new
matching. Each old matching persists on the old copies and its inverse
works on the shifted copies. This handles repeated angles, the vertical
normal and every other real angle, including angles tied to cyclotomic
directions. A common generic shift preserves the matchings and rules
out any nonidentity rotation congruence of the offsets. Each offset
then gives two distinct physical sites through a half-turn about $+1$.
At $r>2$ all the sites are in the earlier cores. Each pair is joined by
a strict motion, its return order is one, and the different pairs
belong to disjoint strict orbits. Thus each sample has exactly
$2^{m+1}$ distinct marks. In any prescribed direction, matched whole
pairs contribute the same power $11^D$ exactly when the queried
interval splits them. The equality is of all scans at all depths for
the same two samples.
[Switching](../../TDCSG/Tensor/StripRecoveryCloud.lean) ·
[Physical samples](../../TDCSG/Tensor/StripRecovery.lean)

There is a separate check for loss of the entire signal. A component contributes a factor of one on
every interval exactly when it has no free Taylor coefficient or all its
marks project to one coordinate. For the two disk centres at radius
three, a horizontal separating scan is invisible at depth nine and
reads order ten at depth ten. A vertical scan of the same pair is
invisible at depth twenty. The two centres share a strict component and
the horizontal scan links them. The earlier core at $U_{10}$ itself
is empty, since it requires a smaller radius still at least $U_{10}$.

Boundary work could use the finite local translation menu to try a
switching cube in a single orbit. The present ambiguity uses different
strict orbits for every pair. Testing kernel vectors in the translation
module is a way to search for a single-orbit analogue with comparable
rank data.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,980 jobs, with 20 existing unused-tactic warnings in the
eightfold and twelvefold critical-radius modules. All eight assigned
files passed `lake env lean` individually. The `lake test` run passed
4,654 engine checks. PILean checked 16 animations with zero errors
and no labels closer than three pixels.

All 91 new public roots, including generated declarations, passed
`#check` and `#print axioms` using `import TDCSG`. Both the printed
axioms and the export used only `propext`, `Classical.choice` and
`Quot.sound`. The checked sources contain no proof placeholders,
`native_decide` or added axioms. All roots appeared with their expected
declaration kind in the 315,019,739-byte export. It contains 34,313
theorems, 9,555 definitions, 933 inductive types, 1,037 constructors
and 935 recursors. Lean 4.36.0 accepted the export in the empty
default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Walls.TenFold` | 25 | 12 | 1 | 1 | 1 |
| `TDCSG.Walls.TenFoldCircle` | 1 | 0 | 0 | 0 | 0 |
| `TDCSG.Walls.TenFoldEdges` | 5 | 1 | 0 | 0 | 0 |
| `TDCSG.Walls.TenFoldOrbit` | 2 | 1 | 0 | 0 | 0 |
| `TDCSG.Tensor.StripRecovery` | 7 | 2 | 0 | 0 | 0 |
| `TDCSG.Tensor.StripRecoveryBasic` | 7 | 7 | 0 | 0 | 0 |
| `TDCSG.Tensor.StripRecoveryCloud` | 1 | 0 | 0 | 0 | 0 |
| `TDCSG.Tensor.StripRecoveryLocation` | 12 | 5 | 0 | 0 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and its [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay).
Add `#check` for each root alongside `#print axioms` to test the public
interface. Use this selector.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.TenFold, `TDCSG.Walls.TenFoldCircle, `TDCSG.Walls.TenFoldEdges,
    `TDCSG.Walls.TenFoldOrbit, `TDCSG.Tensor.StripRecovery, `TDCSG.Tensor.StripRecoveryBasic,
    `TDCSG.Tensor.StripRecoveryCloud, `TDCSG.Tensor.StripRecoveryLocation].contains m
```

Save the following checks in a fresh file and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
with its path. The tests include an actual nontrivial directed Penrose
edge and a three-angle list with a repeated vertical normal.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open TDCSG TDCSG.TenFold TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Supercritical.GoldenIsotropy TDCSG.Tensor TDCSG.Tensor.StripRecovery
open TDCSG.Tensor.Taylor TDCSG.Five.Label Metric Set MeasureTheory

private theorem tenThreshold : overlapSuperRadius 10 10 < 2 := by
  rw [overlapSuperRadius_ten]
  exact TenCover.radius_bounds.2.trans (by norm_num)

example :
    ∃ F : PenroseFold 0 (overlapSuperRadius 10 10),
      MeasurableEmbedding F.encode ∧ volume (range F.encode) = 0 ∧
      ∀ x y, F.encode y ∈ orbit 10 10 (overlapSuperRadius 10 10) (overlapSuperRadius 10 10)
        (F.encode x) ↔ planeResidual 0 x = planeResidual 0 y := by
  obtain ⟨F, _⟩ := exists_penroseFold le_rfl 0
  exact ⟨F, F.measurableEmbedding_encode, F.volume_range_encode, F.encode_mem_orbit_iff⟩

example : ∃ F : PenroseFold 1 3, ∃ W, F.EdgeMenu W ∧
    MeasurableSet (⋃ x, orbit 10 10 3 3 (F.encode x)) ∧
    SpinDoublet.Gauge 10 3 (saturation 3 F.seed) (fun y ↦ (F.read y).2) := by
  have h := tenThreshold.trans (by norm_num : (2 : ℝ) < 3)
  obtain ⟨F, hF⟩ := exists_penroseFold h.le 1
  obtain ⟨W, hW⟩ := hF h
  exact ⟨F, W, hW, F.measurableSet_encode_saturation, F.gauge (by norm_num)⟩

example : ∃ w : List Letter, (∀ z, globalWord 10 w z = z + 2) ∧
    ∀ x ∈ ball (0 : ℂ) (5 / 2), wordCost 10 w x < 7 := by
  have h : (2 : ℂ) ∈ translations := by
    apply AddSubgroup.subset_closure
    exact ⟨0, by simp⟩
  exact exists_translation_word (tenThreshold.le.trans (by norm_num : (2 : ℝ) ≤ 4))
    (by norm_num) (by norm_num) (by norm_num) h (by norm_num)

example : earlierCore (overlapSuperRadius 10 10) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨s, h, hs, _⟩
  exact h.not_gt hs

example : ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (z : Bool → F → ℂ),
    Fintype.card F = 16 ∧ (∀ b, Function.Injective (z b)) ∧
    (∀ b i, z b i ∈ earlierCore 3 ∧ ‖z b i - 1‖ < 1 / 100 ∧ Visible 3 (z b) i ∧
      order 3 (z b i) = 1) ∧
    (∀ i j, ¬ Nonempty (Motion 10 3 (z false i) (z true j))) ∧
    ∀ D t, t ∈ ([0, Real.pi / 2, Real.pi / 2] : List ℝ) →
      scan 3 (z false) D (TDCSG.Tensor.proj t ∘ z false) = scan 3 (z true) D (TDCSG.Tensor.proj t ∘ z true) := by
  simpa using preset_ambiguity [0, Real.pi / 2, Real.pi / 2] (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (0 : ℝ) < 1 / 100)

private theorem data : Function.Injective centres ∧
    ∀ i, centres i ∈ earlierCore 3 ∧ Visible 3 centres i ∧ order 3 (centres i) = 10 :=
  centres_data (by norm_num : (2 : ℝ) < 3)
private theorem separated : Function.Injective (coord 0 ∘ centres) := by
  intro i j h
  cases i <;> cases j <;> norm_num [coord, centres] at h
  all_goals rfl

example : scan 3 centres 9 (coord 0 ∘ centres) = fun _ ↦ 1 :=
  (centres_scan (by norm_num) _ _).2 (.inr (by decide))

example : scan 3 centres 20 (TDCSG.Tensor.proj (Real.pi / 2) ∘ centres) = fun _ ↦ 1 :=
  (centres_scan (by norm_num) _ _).2 (.inl (by simp [TDCSG.Tensor.proj, centres]))

example : readOrder (scan 3 centres 10 (coord 0 ∘ centres)) 1 = 10 := by
  simpa [coord, centres] using (readOrder_eq (fun i ↦ (data.2 i).1) separated
    ((data.2 false).2.1)).trans (data.2 false).2.2

example : Linked (scan 3 centres 10 (coord 0 ∘ centres)) (-1) 1 := by
  have h : Nonempty (Motion 10 3 (centres true) (centres false)) := by
    obtain ⟨j, hj, hm⟩ := (data.2 true).2.1
    cases j
    · exact hm
    · exact (hj rfl).elim
  simpa [coord, centres] using (linked_iff (fun i ↦ (data.2 i).1) separated true false).2 h

example : locateTwo 0 (1 / 2) 1 (scan 3 centres 10 (coord 0 ∘ centres))
    (scan 3 centres 10 (coord (0 + 1 / 2) ∘ centres)) = range centres := by
  refine locateTwo_eq (δ := 2) (fun i ↦ (data.2 i).1) separated (fun i ↦ (data.2 i).2.1)
    (fun i ↦ ?_) (by norm_num) (by norm_num) ?_
  · cases i <;> norm_num [centres]
  intro a ha b hb hab
  obtain ⟨i, rfl, -⟩ := (mem_sites (fun i ↦ (data.2 i).1) separated _).1 ha
  obtain ⟨j, rfl, -⟩ := (mem_sites (fun i ↦ (data.2 i).1) separated _).1 hb
  cases i <;> cases j <;> norm_num [coord, centres] at hab
  norm_num [coord, centres]

example :
    ∃ (F : PenroseFold 1 3) (p q : ℂ) (w : List Letter),
      PenroseEdge 1 p q ∧ F.chart p 0 ≠ F.chart q 0 ∧
      wordCost 10 w (F.chart p 0) < 3 ∧ applyWord 10 3 w (F.chart p 0) = F.chart q 0 := by
  let i : Fin 5 := 0
  have hnorm : ‖internal (basis i)‖ = 1 := by
    rw [internal_basis, norm_pow, Five.norm_dir, one_pow]
  have hne : {x | ∃ a : Five.Label, x = internal a ∧ Five.Label.proj a ∈ penroseSide 1 ∧
      Five.Label.proj (a + basis i) ∈ penroseSide 1}.Nonempty := by
    have h := starLens_subset_closure 1 i
      (show (0 : ℂ) ∈ {x | ‖x‖ < 5 / 4 ∧ ‖x + internal (basis i)‖ < 5 / 4} by
        change ‖(0 : ℂ)‖ < 5 / 4 ∧ ‖0 + internal (basis i)‖ < 5 / 4
        norm_num [hnorm])
    exact Set.Nonempty.of_closure ⟨0, h⟩
  obtain ⟨_, a, _, ha, hb⟩ := hne
  have e : PenroseEdge 1 (Five.Label.proj a) (Five.Label.proj (a + basis i)) :=
    ⟨ha, hb, i, .inl (by rw [map_add, proj_basis])⟩
  have hsites : Five.Label.proj a ≠ Five.Label.proj (a + basis i) := by
    rw [map_add, proj_basis]
    intro h
    have hz : Five.dir i = 0 := by linear_combination -h
    have hd := Five.norm_dir i
    rw [hz, norm_zero] at hd
    norm_num at hd
  have h := tenThreshold.trans (by norm_num : (2 : ℝ) < 3)
  obtain ⟨F, hF⟩ := exists_penroseFold h.le 1
  obtain ⟨W, hW⟩ := hF h
  obtain ⟨w, _, _, hw⟩ := hW _ ⟨_, _, e, rfl⟩
  refine ⟨F, _, _, w, e, ?_, hw _ _ e rfl 0⟩
  intro h
  exact hsites (F.codeInjective ha hb (add_left_cancel h))
```

</details>
