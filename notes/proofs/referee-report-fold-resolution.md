# Independent review of fold continuity and spin resolution

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The four modules pass independent review through the public `import TDCSG`.
The one-site fold obstruction is local to an open patch. The tenfold spin
results include both full cycles in positive-area sets and a sharp pixel
fidelity bound for the specified classical record.
[Fold guide](walls-fold-continuity.md) · [Spin guide](walls-spin-resolution.md)

## The disk image and the rim

Continuity and injectivity are each restricted to the positive-radius
closed disk. The rim is compact and its image omits the centre image.
The nearest rim image exists at a strictly positive distance $d$.
Every output at distance less than $d$ has a preimage in the open disk.
For any larger proposed radius the closest rim image lies within the
proposed ball, and injectivity excludes its appearance in the image of
the open disk. The distinction between the open target ball and the
closed domain is needed even for the identity map.
[Local theorem](../../TDCSG/Walls/FoldContinuity.lean)

For the coverage direction, the positive rescaling to the unit disk keeps
both samples of the auxiliary function inside the original continuity
domain. If $y$ is missed by the open disk, the strict rim comparison
excludes it on the rim as well. The inner auxiliary map is $F(2x)-y$.
Its middle part uses a correction of magnitude at most $|y-F(0)|$
against a strictly larger rim separation. In the outer part the
correction vanishes. There the two distinct samples have distinct
images. On the circle of radius two the auxiliary function is odd.
A continuous square root on the simply connected plane would give a
constant ratio in $\{i,-i\}$ between antipodes, yet the ratios at
opposite points multiply to one. This proves the required coverage
without using continuity of $F$ beyond the closed disk.
[Local proof](../../TDCSG/Walls/FoldContinuity.lean)

The zero-area argument uses outer measure of an arbitrary image. It
requires no separate measurability assumption on that image. Each
nonempty open patch contains a positive-radius closed disk and its
image would contain an open ball of positive area. The explicit
Penrose fold and its seed map invoke their own null-range theorems.
The general disk theorem instead uses measurability of the embedding
and countably valued address, orbit recovery of displacement in one
direction and infinitude of every represented orbit. The fivefold
closed necklace endpoint supplies the last condition. This yields no
classification below that endpoint when finite represented orbits
are allowed. It leaves individual continuity points of a Borel fold
and higher-dimensional paired encodings to separate arguments.
[Disk applications](../../TDCSG/Walls/FoldContinuityDisk.lean) ·
[Area theorem](walls-transversal-area.md)

## The active core, cycles and outer measure

At $r\ge U_{10}$ the exact affine frame criterion is for the closed
action. A completed-measurable patch of positive area has a measurable
subset of the same area. The density theorem permits shrinking balls
with moving centres in the dense coset $1+L$. On a ball more than
nine-tenths filled by that subset, the ten inverse images of its
complement under rotations about the centre have union of area less
than the ball. Removing the centre still leaves a point. Each rotation
then has its endpoint in the patch. The intercept satisfies the
arithmetic frame condition since $c-1\in L$ and $L$ is invariant under
the tenth roots. Hence all ten rotations are actual lifts, with
distinct vertices since the chosen point differs from the centre.
This controls endpoints and squared spin phases. Intermediate sites
may leave the patch. The proof uses no strict-radius slack.
[Frame classification](../../TDCSG/Supercritical/GoldenFrame.lean) ·
[Full cycles](../../TDCSG/Walls/SpinResolution.lean)

For a gauge on a positive-area patch, almost-everywhere measurability
would make the preimage of an antipodal half-plane selector
completed-measurable on that patch. One part of the resulting
partition has positive area. Its full cycle includes a half-turn,
which gives opposite nonzero gauge values in that part. This uses
the gauge equations at source points, so the theorem does not need
an extra invariance hypothesis on the patch. On a single countable
orbit a gauge is still Borel in the relative topology. Normalizing
the gauge at one site per regular orbit produces ten root values.
If a color had outer measure smaller than the patch area, deleting
its measurable hull would leave a positive-area patch. Its full
cycle meets that color, giving the contradiction. The full-measure
claims are about outer measure of each color.
[Area and root colors](../../TDCSG/Walls/SpinResolution.lean)

## The decoder and the choice of pixel

For a known active seed, a single pixel containing a nonempty
relatively open piece of the closed core suffices. The seed can be
elsewhere in the core. Density in each slope class gives outputs in
that one pixel with squared phases $1$ and $-1$. In the moving frame,
a unit phase $s$ acts by $\operatorname{diag}(s,\overline{s})$.
Using the plus and minus equatorial inputs for the respective lifts
gives the same output projector since $s^2$ cancels the relative
input sign. The inputs are orthogonal. Any output state in the model
is positive semidefinite and has trace one, so the two pure-state
fidelities sum to one. The constant mixed state attains one half
on every unit input. The quantifiers permit the decoder to depend
on the fixed seed and quantify over every element of the lifted
group. The theorem models an exact spin projector and a classical
position label with no finer position or coherent position record.
It does not impose laboratory access to a projector from a single
copy or any implementability condition on the decoding function.
[Minimax theorem](../../TDCSG/Walls/SpinResolutionPixel.lean)

For a countable measurable label map with measurable singletons,
a fibre's seeds missing one slope partner in their own fibre form a
measurable bad set. Measurability here uses the countable set of
candidate rotation centres. A positive-area bad set supplies its
own partner by the full cycle, a contradiction. A countable union
over the labels and slopes is still null. This gives all slopes in
the seed's own pixel almost everywhere, with no relative-interior
requirement. As a control, one dense exceptional orbit is countable
and null. Its complement has full area in the core and no relatively
open patch. The measurable-pixel theorem gives the sharp bound
for almost every seed in that complement even though the
relatively open pixel theorem has no such premise there.
[Countable labels](../../TDCSG/Walls/SpinResolution.lean) ·
[Almost-everywhere fidelity](../../TDCSG/Walls/SpinResolutionPixel.lean)

## Public checks

The public library built with 9,850 jobs. All 20 warnings were
existing unused-tactic warnings in the order-eight and order-twelve
critical-radius modules. The four source files also passed individual
`lake env lean` checks with empty diagnostic logs. The test driver
passed 4,654 orbit-engine checks and checked 16 PILean animations
with zero errors and zero labels closer than three pixels.
The downstream block below passed from a fresh file. It uses a
map that fails global injectivity, rejects a radius that would
include the closest rim image, and tests the necessity of local
injectivity with a continuous constant map. It supplies concrete
nonempty fold and spin witnesses at the thresholds. The radius-two
rim seed lies outside the open union and still supplies opposite
lifts. The pixel checks attain one half, reject three quarters and
cover the full-area fibre with empty relative interior.

All 27 public declarations passed `#check` and `#print axioms` via
`import TDCSG`, including the generated equations. The only axioms
were `propext`, `Classical.choice` and `Quot.sound`. The source
contains no proof placeholders, `native_decide` or added axioms.
Each root was present with the correct declaration kind in the
373,545,447-byte export. It contains 39,270 theorems, 10,535
definitions, 1,012 inductive types, 1,116 constructors and 1,014
recursors. Lean 4.36.0 accepted the export in the empty default kernel.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `TDCSG.Walls.FoldContinuity` | 4 | 0 |
| `TDCSG.Walls.FoldContinuityDisk` | 4 | 0 |
| `TDCSG.Walls.SpinResolution` | 5 | 0 |
| `TDCSG.Walls.SpinResolutionPixel` | 8 | 6 |

## Reproducing the checks

Use `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2`
for `lake build TDCSG`, `lake test`, `lake env lean`,
`lake env leanexport` and `lake env leanchecker`. Use the
[atlas replay procedure](referee-report-atlas-oblique.md#reproducing-the-replay)
including the declaration-kind inventory and the selector below.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.FoldContinuity, `TDCSG.Walls.FoldContinuityDisk,
    `TDCSG.Walls.SpinResolution, `TDCSG.Walls.SpinResolutionPixel].contains m
```

Save the downstream examples in a fresh project scratch file and check it
with `lake env lean` in the same environment.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open Function MeasureTheory Metric Set TDCSG TDCSG.CriticalRadius
open TDCSG.Family TDCSG.Five.Label TDCSG.Supercritical TDCSG.Supercritical.Necklace
open TDCSG.Supercritical.GoldenBridge TDCSG.SpinDoublet
open scoped Classical ENNReal

noncomputable section

private def foldedOutside (z : ℂ) : ℂ :=
  if z ∈ closedBall (0 : ℂ) 1 then z else 0

private theorem foldedOutside_on_disk : EqOn foldedOutside id (closedBall (0 : ℂ) 1) :=
  fun z hz ↦ by simp [foldedOutside, hz]

example : ¬Injective foldedOutside := by
  intro h
  have h₂ : (2 : ℂ) ∉ closedBall (0 : ℂ) 1 := by norm_num [mem_closedBall]
  have h₃ : (3 : ℂ) ∉ closedBall (0 : ℂ) 1 := by norm_num [mem_closedBall]
  have he : (2 : ℂ) = 3 := h (by simp [foldedOutside, h₂, h₃])
  norm_num at he

example (R : ℝ) : ball (foldedOutside 0) R ⊆ foldedOutside '' ball 0 1 ↔ R ≤ 1 := by
  have hc := continuous_id.continuousOn.congr foldedOutside_on_disk
  have hi := injective_id.injOn.congr foldedOutside_on_disk.symm
  have himg : foldedOutside '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    rw [image_congr (foldedOutside_on_disk.mono sphere_subset_closedBall), image_id]
  have hd : infDist (0 : ℂ) (sphere 0 1) = 1 := by
    apply le_antisymm
    · simpa using (infDist_le_dist_of_mem (x := (0 : ℂ)) (show (1 : ℂ) ∈ sphere 0 1 by simp) :
        infDist (0 : ℂ) (sphere 0 1) ≤ dist (0 : ℂ) 1)
    · exact (le_infDist (show (sphere (0 : ℂ) 1).Nonempty from ⟨1, by simp⟩)).mpr (fun z hz ↦ by
        rw [dist_comm, mem_sphere.mp hz])
  rw [ball_subset_image_ball_iff_le_infDist_image_sphere zero_lt_one hc hi, himg,
    foldedOutside_on_disk (mem_closedBall_self zero_le_one), id_eq, hd]

example : (1 : ℂ) ∈ foldedOutside '' closedBall 0 1 ∧
    (1 : ℂ) ∉ foldedOutside '' ball 0 1 := by
  have h₁ : (1 : ℂ) ∈ closedBall 0 1 := by simp
  refine ⟨⟨1, h₁, foldedOutside_on_disk h₁⟩, ?_⟩
  rintro ⟨z, hz, he⟩
  rw [foldedOutside_on_disk (ball_subset_closedBall hz), id_eq] at he
  simp [he] at hz

example : ContinuousOn (fun _ : ℂ ↦ (0 : ℂ)) (ball 0 1) ∧
    volume ((fun _ : ℂ ↦ (0 : ℂ)) '' ball 0 1) = 0 := by
  refine ⟨continuousOn_const, measure_mono_null ?_ (measure_singleton 0)⟩
  rintro _ ⟨z, _, rfl⟩
  simp

example {s ρ : ℝ} {n k : ℕ} {f : ℂ → ℂ} (h : PlaneChartData s ρ n f)
    {q : ℂ} (hq : q ∈ penroseSide k) :
    ∃ ε > 0, (∀ x ∈ ball q ε, planeAddress k x = q) ∧
      ¬ ContinuousOn (planeFold k n f) (ball q ε) ∧
      ¬ ContinuousOn f (ball q ε) := by
  obtain ⟨δ, hδ, hsel⟩ := exists_planeAddress_radius k
  have hne : (ball q δ).Nonempty := ⟨q, mem_ball_self hδ⟩
  refine ⟨δ, hδ, ?_, h.fold_not_continuousOn k isOpen_ball hne,
    h.seed_not_continuousOn isOpen_ball hne⟩
  intro x hx
  have hdist : ‖x - q‖ < δ := by simpa [mem_ball, dist_eq_norm] using hx
  simpa only [add_sub_cancel] using (hsel q hq (x - q) hdist).1

example {F : ℂ → ℂ} (hF : MeasurableEmbedding F)
    (hsub : range F ⊆ closedUnion (necklaceRadius 5))
    (hsep : ∀ x y, F y ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) (F x) →
      planeResidual 0 x = planeResidual 0 y) :
    ¬ ContinuousOn F (ball (0 : ℂ) 1) :=
  not_continuousOn_of_orbit_planeResidual isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
    le_rfl hF hsub hsep

example : ∃ F : ℂ → ℂ, MeasurableEmbedding F ∧
    range F ⊆ closedUnion (necklaceRadius 5) ∧ ¬ContinuousOn F (ball 0 1) := by
  obtain ⟨F, hF, hsub, _, hsep, _⟩ :=
    (planeFold_iff 0 (necklaceRadius 5)).mpr criticalRadius_five_lt_necklaceRadius
  exact ⟨F, hF, hsub, not_continuousOn_of_orbit_planeResidual
    isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ le_rfl hF hsub (fun x y ↦ (hsep x y).mp)⟩

local notation "U" => overlapSuperRadius 10 10
local notation "K" => activeCore 10 10 U
local notation "B" => ball (0 : ℂ) (1 / 2)

private theorem halfBall_in_core : B ⊆ K := by
  have hr : (3 / 2 : ℝ) < U := by
    rw [overlapSuperRadius_ten, ← TenCover.radius]
    exact (by norm_num : (3 / 2 : ℝ) < 1.64).trans TenCover.radius_bounds.1
  intro z hz
  have hz' : ‖z‖ < 1 / 2 := by simpa [mem_ball] using hz
  apply overlap_subset_activeCore
  constructor
  · rw [leftDisk, mem_closedBall, dist_eq_norm]
    calc
      ‖z - leftCenter‖ ≤ ‖z‖ + ‖leftCenter‖ := norm_sub_le _ _
      _ ≤ U := by simp [leftCenter]; linarith
  · rw [rightDisk, mem_closedBall, dist_eq_norm]
    calc
      ‖z - rightCenter‖ ≤ ‖z‖ + ‖rightCenter‖ := norm_sub_le _ _
      _ ≤ U := by simp [rightCenter]; linarith

private def exceptional : Set ℂ := ⋃ i, orbit 10 10 U U (GoldenIsotropy.seed i)
private def regularPatch : Set ℂ := B \ exceptional

private theorem exceptional_countable : exceptional.Countable :=
  countable_iUnion fun _ ↦ orbit_countable ..

private theorem regularPatch_measurable : MeasurableSet regularPatch :=
  isOpen_ball.measurableSet.diff exceptional_countable.measurableSet

private theorem regularPatch_in_regular : regularPatch ⊆ regular U := by
  intro p hp
  exact ⟨halfBall_in_core hp.1, fun i hi ↦ hp.2 (mem_iUnion.mpr ⟨i, hi⟩)⟩

private theorem regularPatch_pos : 0 < volume regularPatch := by
  have hb : 0 < volume B := measure_ball_pos volume 0 (by norm_num)
  have hz : volume exceptional = 0 := exceptional_countable.measure_zero volume
  exact hb.trans_le (by simpa only [regularPatch, hz, tsub_zero] using
    (le_measure_sdiff : volume B - volume exceptional ≤ volume (B \ exceptional)))

example :
    ∃ p ∈ regularPatch, ∃ c : ℂ, p ≠ c ∧
      Injective (fun i : Fin 10 ↦ c + η ^ (i : ℕ) * (p - c)) ∧
      ∀ i : Fin 10, ∃ G ∈ spinLiftGroup 10 U,
        G.1 p = c + η ^ (i : ℕ) * (p - c) ∧ G.1 p ∈ regularPatch ∧
        spinLiftPhase G p ^ 2 = η ^ (i : ℕ) := by
  obtain ⟨p, hp, c, hpc, hcycle⟩ := exists_full_cycle le_rfl
    (regularPatch_in_regular.trans fun _ h ↦ h.1) regularPatch_measurable.nullMeasurableSet
    regularPatch_pos
  refine ⟨p, hp, c, hpc, ?_, hcycle⟩
  intro i j he
  have hroot : IsPrimitiveRoot η 10 := Complex.isPrimitiveRoot_exp 10 (by decide)
  exact Fin.ext (hroot.pow_inj i.isLt j.isLt
    (mul_right_cancel₀ (sub_ne_zero.mpr hpc) (add_left_cancel he)))

example : ∃ u, Gauge 10 U (regular U) u ∧
    (¬AEMeasurable u (volume.restrict regularPatch)) ∧
    ∀ i : Fin 10, volume {p ∈ regularPatch | u p = η ^ (i : ℕ)} = volume regularPatch := by
  obtain ⟨u, hu, hcolors⟩ := exists_root_gauge (r := U) le_rfl
  have hK : regularPatch ⊆ K := regularPatch_in_regular.trans fun _ h ↦ h.1
  refine ⟨u, hu, not_aemeasurable_restrict le_rfl hu regularPatch_in_regular hK
    regularPatch_measurable.nullMeasurableSet regularPatch_pos, fun i ↦ ?_⟩
  exact volume_color le_rfl hu regularPatch_in_regular hK
    regularPatch_measurable.nullMeasurableSet (fun p hp ↦ hcolors p (regularPatch_in_regular hp)) i

private def openPixel (p : ℂ) : Bool := decide (p ∈ B)

private theorem openPixel_has_patch : HasCorePatch U openPixel true := by
  have h₀ : (0 : ℂ) ∈ B := by simp
  refine ⟨B, isOpen_ball, ⟨0, h₀, halfBall_in_core h₀⟩, ?_⟩
  intro p hp
  change decide (p ∈ B) = true
  exact decide_eq_true hp.1

private theorem openPixel_opposite :
    ∃ G H : spinLiftGroup 10 U,
      openPixel (G.val.1 0) = true ∧ openPixel (H.val.1 0) = true ∧
      spinLiftPhase G.val 0 ^ 2 = 1 ∧ spinLiftPhase H.val 0 ^ 2 = -1 :=
  exists_opposite_lifts le_rfl (halfBall_in_core (by simp)) openPixel openPixel_has_patch

example : ¬∃ decode : Bool → Matrix (Fin 2) (Fin 2) ℂ → DensityMatrix,
    ∀ (G : spinLiftGroup 10 U) (v : SpinFiber), IsPure v →
      (3 / 4 : ℝ) ≤ pureFidelity v (decode (openPixel (G.val.1 0))
        (spinProjector (transport (spinLiftPhase G.val 0) v))) := by
  intro h
  have hc := (pixel_fidelity_iff le_rfl (halfBall_in_core (by simp)) openPixel
    openPixel_has_patch (3 / 4)).mp h
  norm_num at hc

example : ∃ decode : Bool → Matrix (Fin 2) (Fin 2) ℂ → DensityMatrix,
    ∀ (G : spinLiftGroup 10 U) (v : SpinFiber), IsPure v →
      (1 / 2 : ℝ) ≤ pureFidelity v (decode (openPixel (G.val.1 0))
        (spinProjector (transport (spinLiftPhase G.val 0) v))) :=
  (pixel_fidelity_iff le_rfl (halfBall_in_core (by simp)) openPixel
    openPixel_has_patch (1 / 2)).mpr le_rfl

example : (-3 : ℂ) ∉ openUnion 2 ∧
    ∃ G H : spinLiftGroup 10 2,
      spinLiftPhase G.val (-3) ^ 2 = 1 ∧ spinLiftPhase H.val (-3) ^ 2 = -1 := by
  have hr : U ≤ 2 := by
    rw [overlapSuperRadius_ten, ← TenCover.radius]
    exact TenCover.radius_bounds.2.le.trans (by norm_num)
  have hp : (-3 : ℂ) ∈ activeCore 10 10 2 := by
    rw [activeCore_eq_closedUnion (by decide) (by decide) le_rfl]
    left
    norm_num [leftDisk, leftCenter, mem_closedBall, dist_eq_norm, show (-3 : ℂ) + 1 = -2 by ring]
  have hpatch : HasCorePatch 2 (fun _ ↦ ()) () :=
    ⟨univ, isOpen_univ, ⟨-3, mem_univ _, hp⟩, by simp⟩
  obtain ⟨G, H, -, -, hG, hH⟩ := exists_opposite_lifts hr hp _ hpatch
  refine ⟨?_, G, H, hG, hH⟩
  norm_num [openUnion, leftCenter, rightCenter, mem_ball, dist_eq_norm,
    show (-3 : ℂ) + 1 = -2 by ring, show (-3 : ℂ) - 1 = -4 by ring]

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

private def thinOrbit : Set ℂ := orbit 10 10 U U (GoldenIsotropy.seed 0)
private def thinPixel (p : ℂ) : Bool := decide (p ∈ thinOrbit)

private theorem thinOrbit_countable : thinOrbit.Countable := orbit_countable ..

private theorem thinPixel_measurable : Measurable thinPixel := by
  intro t _
  have he : thinPixel ⁻¹' t =
      (if true ∈ t then thinOrbit else ∅) ∪ (if false ∈ t then thinOrbitᶜ else ∅) := by
    ext p
    by_cases h : p ∈ thinOrbit <;> by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
      simp [thinPixel, h, ht, hf]
  rw [he]
  have ht := thinOrbit_countable.measurableSet
  exact (by split <;> simp_all : MeasurableSet (if true ∈ t then thinOrbit else ∅)).union
    (by split <;> simp_all)

private theorem thinPixel_no_patch : ¬HasCorePatch U thinPixel false := by
  rintro ⟨W, hW, ⟨p, hpW, hpK⟩, hsub⟩
  have hp : p ∈ closure thinOrbit := by
    rwa [show closure thinOrbit = K from
      closure_orbit_eq_activeCore_ten le_rfl (GoldenIsotropy.seed_mem_activeCore le_rfl 0)]
  obtain ⟨q, hqW, hq⟩ := (mem_closure_iff_nhds.mp hp) W (hW.mem_nhds hpW)
  have hqK := orbit_subset_activeCore (GoldenIsotropy.seed_mem_activeCore le_rfl 0) hq
  have hfalse := hsub ⟨hqW, hqK⟩
  simp [thinPixel, hq] at hfalse

example : ∀ᵐ p ∂volume.restrict K,
    thinPixel p = false ∧
    (∀ i : Fin 10, ∃ G : spinLiftGroup 10 U,
      thinPixel (G.val.1 p) = false ∧ spinLiftPhase G.val p ^ 2 = η ^ (i : ℕ)) ∧
    ¬HasCorePatch U thinPixel false ∧
    ¬(∃ decode : Bool → Matrix (Fin 2) (Fin 2) ℂ → DensityMatrix,
      ∀ (G : spinLiftGroup 10 U) (v : SpinFiber), IsPure v →
        (3 / 4 : ℝ) ≤ pureFidelity v (decode (thinPixel (G.val.1 p))
          (spinProjector (transport (spinLiftPhase G.val p) v)))) := by
  have hnull : volume.restrict K thinOrbit = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le K thinOrbit).trans_eq
      (thinOrbit_countable.measure_zero volume))
  have hthin : ∀ᵐ p ∂volume.restrict K, p ∉ thinOrbit := compl_mem_ae_iff.mpr hnull
  filter_upwards [hthin, ae_exists_same_pixel_slopes le_rfl thinPixel thinPixel_measurable,
    ae_pixel_fidelity_iff le_rfl thinPixel thinPixel_measurable] with p hp hs hf
  have hlabel : thinPixel p = false := by simp [thinPixel, hp]
  refine ⟨hlabel, ?_, thinPixel_no_patch, fun hb ↦ ?_⟩
  · simpa only [hlabel] using hs
  · have he := (hf (3 / 4)).mp hb
    norm_num at he

end
```

</details>

## Follow-up tests

For a continuous perturbation of the disk map, the same topological
argument suggests a rim-only error bound. If the perturbation is
within $E$ of the certified map on the rim, a target within $d-E$
of the original centre image stays outside the image of the linear
interpolation of the two rim maps. A collar using that interpolation
would connect the perturbed inner disk to the certified antipodal
construction. The next test is to formalize this coverage bound
without assuming the perturbed map injective.

For spin recovery the frame classification gives both slopes but
imposes no uniform bound on the word lengths giving a collision.
The next test is the first length at which one pixel admits both
slopes with positive clearance along both paths. For holographic
readout, adding a detector that distinguishes the two coincident
pixel-projector records would remove this particular obstruction.
