/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import TDCSG.Walls.MeasureTransport
public import TDCSG.Walls.PlaneFoldAddress
import TDCSG.DiskUnion
import TDCSG.Monotonicity
import TDCSG.Supercritical.FiveExact

/-!
# The area of a set of orbit representatives

For a countable measure-preserving action, integrate the number of distinct orbit points
over a measurable set meeting each orbit at most once. The result is the measure of the
union of its translates. Apply this to each address of a plane encoding separately.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TDCSG

section Transversal

variable {G α : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableSpace α]
  {μ : Measure α} {T D : Set α}

/-- On a partial transversal, integrating orbit size counts the saturation exactly once.
No freeness assumption is needed. -/
theorem measure_iUnion_smul_eq_lintegral_encard_orbit
    (h : ∀ g : G, MeasurePreserving (fun x : α ↦ g • x) μ μ)
    (hT : MeasurableSet T) (hsep : ∀ x ∈ T, ∀ y ∈ T, y ∈ MulAction.orbit G x → x = y) :
    μ (⋃ g : G, (fun x ↦ g • x) '' T) = ∫⁻ x in T, (MulAction.orbit G x).encard ∂μ := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  -- Assign each point of the saturation to its first translate, then pull the pieces back.
  let A (i : ℕ) := (fun x ↦ g i • x) '' T
  let B (i : ℕ) := (fun x ↦ g i • x) ⁻¹' disjointed A i
  have hA (i : ℕ) : MeasurableSet (disjointed A i) := by
    refine MeasurableSet.disjointed (fun j ↦ ?_) i
    have he : A j = (fun x ↦ (g j)⁻¹ • x) ⁻¹' T :=
      (MulAction.toPerm (g j)).image_eq_preimage_symm T
    rw [he]
    exact hT.preimage (h (g j)⁻¹).measurable
  have hB (i : ℕ) : MeasurableSet (B i) := (hA i).preimage (h (g i)).measurable
  have hsub (i : ℕ) : B i ⊆ T := by
    intro x hx
    obtain ⟨y, hy, he⟩ := disjointed_subset A i hx
    exact (MulAction.injective (g i) he) ▸ hy
  -- For a fixed representative, the pieces containing it index precisely its distinct images.
  have hcount (x : α) (hx : x ∈ T) :
      (∑' i, (B i).indicator (1 : α → ℝ≥0∞) x) = (MulAction.orbit G x).encard := by
    let I := {i | x ∈ B i}
    have hb : BijOn (fun i ↦ g i • x) I (MulAction.orbit G x) := by
      refine ⟨fun i _ ↦ MulAction.mem_orbit x (g i), ?_, ?_⟩
      · intro i hi j hj he
        by_contra hne
        change g i • x = g j • x at he
        change g i • x ∈ disjointed A i at hi
        rw [he] at hi
        exact disjoint_left.mp (disjoint_disjointed A hne) hi hj
      · rintro _ ⟨u, rfl⟩
        obtain ⟨i, rfl⟩ := hg u
        have hm : g i • x ∈ ⋃ j, disjointed A j := by
          rw [iUnion_disjointed]
          exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hm
        obtain ⟨y, hy, he⟩ := disjointed_subset A j hj
        change g j • y = g i • x at he
        have hxy : x = y := hsep x hx y hy
          ⟨(g j)⁻¹ * g i, (mul_smul _ _ _).trans (inv_smul_eq_iff.mpr he.symm)⟩
        subst y
        exact ⟨j, show g j • x ∈ disjointed A j from he.symm ▸ hj, he⟩
    rw [← hb.image_eq, hb.injOn.encard_image, ← ENNReal.tsum_set_one]
    change _ = ∑' i : I, (1 : ℕ → ℝ≥0∞) i
    rw [tsum_subtype]
    exact tsum_congr fun i ↦ by simp [indicator_apply, I]
  rw [← hg.iUnion_comp (fun u ↦ (fun x ↦ u • x) '' T), ← iUnion_disjointed,
    measure_iUnion (disjoint_disjointed A) hA]
  refine Eq.trans ?_ (setLIntegral_congr_fun hT (fun x hx ↦ hcount x hx))
  rw [lintegral_tsum (fun i ↦ (measurable_one.indicator (hB i)).aemeasurable)]
  refine tsum_congr fun i ↦ ?_
  rw [lintegral_indicator_one (hB i), Measure.restrict_apply (hB i),
    inter_eq_self_of_subset_left (hsub i)]
  exact ((h (g i)).measure_preimage (hA i).nullMeasurableSet).symm

/-- A lower bound on the number of distinct images gives a packing bound in any
set containing the orbits of the representatives. -/
theorem mul_measure_le_of_orbit_transversal
    (h : ∀ g : G, MeasurePreserving (fun x : α ↦ g • x) μ μ)
    (hT : MeasurableSet T) (hsep : ∀ x ∈ T, ∀ y ∈ T, y ∈ MulAction.orbit G x → x = y)
    (hD : ∀ x ∈ T, MulAction.orbit G x ⊆ D) {N : ℕ∞}
    (hN : ∀ x ∈ T, N ≤ (MulAction.orbit G x).encard) : N * μ T ≤ μ D := by
  rw [← setLIntegral_const]
  refine (setLIntegral_mono' hT fun x hx ↦ ENat.toENNReal_mono (hN x hx)).trans ?_
  rw [← measure_iUnion_smul_eq_lintegral_encard_orbit h hT hsep]
  apply measure_mono
  refine iUnion_subset fun g ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hD x hx (MulAction.mem_orbit x g)

/-- Infinite orbits in finite measure admit only null measurable partial transversals. -/
theorem measure_eq_zero_of_orbit_transversal
    (h : ∀ g : G, MeasurePreserving (fun x : α ↦ g • x) μ μ)
    (hT : MeasurableSet T) (hsep : ∀ x ∈ T, ∀ y ∈ T, y ∈ MulAction.orbit G x → x = y)
    (hD : ∀ x ∈ T, MulAction.orbit G x ⊆ D) (hfin : μ D ≠ ∞)
    (hi : ∀ x ∈ T, (MulAction.orbit G x).Infinite) : μ T = 0 := by
  by_contra hne
  have hle := mul_measure_le_of_orbit_transversal h hT hsep hD (N := ⊤)
    (fun x hx ↦ (hi x hx).encard_eq.ge)
  rw [ENat.toENNReal_top, ENNReal.top_mul hne] at hle
  exact hfin (top_unique hle)

end Transversal

open Supercritical

/-- Countability for unequal orders and radii, using signed words in the two generators. -/
theorem countable_GG_mixed (m n : ℕ) (s t : ℝ) : Countable (GG m n s t) := by
  let S : Set (Equiv.Perm ℂ) := {permA m s, permB n t}
  have hS : S.Finite := (finite_singleton _).insert _
  let := hS.countable.to_subtype
  let letter : S × Bool → Equiv.Perm ℂ := fun a ↦ if a.2 then a.1.val else a.1.val⁻¹
  apply Set.Countable.to_subtype
  refine (countable_range (fun l : List (S × Bool) ↦ (l.map letter).prod)).mono ?_
  intro g hg
  change g ∈ GG m n s t at hg
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨(⟨x, hx⟩, true) :: l, congrArg (x * ·) hl⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨(⟨x, hx⟩, false) :: l, congrArg (x⁻¹ * ·) hl⟩

variable {m n : ℕ} {s t r : ℝ} {F a : ℂ → ℂ}

/-- A Borel set in the two disks meeting each orbit at most once has zero area
if all its points have infinite orbit. -/
theorem volume_eq_zero_of_orbit_transversal {T : Set ℂ}
    (hT : MeasurableSet T) (hsub : T ⊆ diskUnion s t)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, y ∈ orbit m n s t x → x = y)
    (hi : ∀ x ∈ T, (orbit m n s t x).Infinite) : volume T = 0 := by
  let := countable_GG_mixed m n s t
  have hfin : volume (diskUnion s t) ≠ ∞ :=
    ((isCompact_closedBall leftCenter s).union
      (isCompact_closedBall rightCenter t)).measure_lt_top.ne
  refine measure_eq_zero_of_orbit_transversal (G := GG m n s t)
    (fun g ↦ measurePreserving_GG g.property) hT ?_ ?_ hfin ?_
  · simpa only [mulAction_orbit_eq] using hsep
  · intro x hx
    rintro _ ⟨g, rfl⟩
    exact apply_mem_diskUnion g.property (hsub hx)
  · simpa only [mulAction_orbit_eq] using hi

/-- Any Borel embedding separating displacements from a countably valued measurable
address has null image if it uses only infinite orbits in the two disks. -/
theorem volume_range_eq_zero_of_orbit_displacement
    (hF : MeasurableEmbedding F) (hsub : range F ⊆ diskUnion s t)
    (hi : ∀ x, (orbit m n s t (F x)).Infinite) (ha : Measurable a) (hc : (range a).Countable)
    (hsep : ∀ x y, F y ∈ orbit m n s t (F x) → x - a x = y - a y) :
    volume (range F) = 0 := by
  let T (p : ℂ) := F '' (a ⁻¹' {p})
  have hcover : range F ⊆ ⋃ p ∈ range a, T p := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion₂.mpr ⟨a x, mem_range_self _, x, rfl, rfl⟩
  apply measure_mono_null hcover
  refine (measure_biUnion_null_iff hc).mpr fun p _ ↦ ?_
  refine volume_eq_zero_of_orbit_transversal (m := m) (n := n) (s := s) (t := t)
    (hF.measurableSet_image' (ha (measurableSet_singleton p)))
    ((image_subset_range _ _).trans hsub) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have he := hsep x y hxy
    rw [show a x = p from hx, show a y = p from hy] at he
    exact congrArg F (sub_left_inj.mp he)
  · rintro _ ⟨x, _, rfl⟩
    exact hi x

namespace Five

/-- At and above the necklace radius the closed union itself guarantees infinite orbits. -/
theorem volume_range_eq_zero_of_orbit_displacement
    (hr : necklaceRadius 5 ≤ r) (hF : MeasurableEmbedding F) (hsub : range F ⊆ closedUnion r)
    (ha : Measurable a) (hc : (range a).Countable)
    (hsep : ∀ x y, F y ∈ orbit 5 5 r r (F x) → x - a x = y - a y) :
    volume (range F) = 0 := by
  have hall := (allInfinite_closedUnion_iff five_admissible).mpr
    (superRadius_five_eq_necklaceRadius.trans_le hr)
  exact TDCSG.volume_range_eq_zero_of_orbit_displacement hF hsub
    (fun x ↦ hall.2 _ (hsub (mem_range_self x))) ha hc hsep

/-- A one-site encoding separating nearest-vertex residuals has zero area throughout
the fivefold ergodic range, independently of its behaviour on vertex edges. -/
theorem Label.volume_range_eq_zero_of_orbit_planeResidual {k : ℕ}
    (hr : necklaceRadius 5 ≤ r) (hF : MeasurableEmbedding F) (hsub : range F ⊆ closedUnion r)
    (hsep : ∀ x y, F y ∈ orbit 5 5 r r (F x) → Label.planeResidual k x = Label.planeResidual k y) :
    volume (range F) = 0 := by
  refine volume_range_eq_zero_of_orbit_displacement hr hF hsub
    (Label.measurable_planeAddress k) ((Label.countable_penroseSide k).mono ?_) hsep
  rintro _ ⟨x, rfl⟩
  exact Label.planeAddress_mem k x

end Five

end TDCSG
