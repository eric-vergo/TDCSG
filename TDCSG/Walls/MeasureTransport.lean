/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldStabilizer
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TDCSG.Physics.CloudGlobal
import TDCSG.Walls.FiniteErrors
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.DiskUnion

/-!
# Area and translation transport for the two-disk action

* Every element of `GG m n s t` preserves planar volume and its restriction
  to `diskUnion s t`.
* The vectors `wordTranslations` realized by unrestricted fivefold words are dense.
* For `necklaceRadius 5 ≤ r`, a `DiskInvariant r μ` measure satisfies
  `μ ((fun z ↦ z + t) '' A) = μ A` whenever `t ∈ wordTranslations`, `A` is Borel
  and both sets lie in `closedUnion r`.
-/

@[expose] public section

open Set Metric Equiv MeasureTheory TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG

private theorem measurePreserving_isometry (e : ℂ ≃ᵢ ℂ) :
    MeasurePreserving e volume volume := by
  have h := (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving
  simpa only [Function.comp_def, IsometryEquiv.toRealLinearIsometryEquiv_apply,
    sub_add_cancel] using h

/-- The disk rotation preserves area, including when the circle belongs to the rotating part. -/
theorem measurePreserving_diskPerm (n : ℕ) (c : ℂ) (r : ℝ) :
    MeasurePreserving (diskPerm n c r) volume volume := by
  classical
  have hrot : MeasurePreserving (rotation n c) volume volume :=
    measurePreserving_isometry (rotationIsometry n c)
  have hD : MeasurableSet (closedBall c r) := isClosed_closedBall.measurableSet
  have hm : Measurable (diskPerm n c r) :=
    Measurable.ite (p := fun z ↦ z ∈ closedBall c r) hD hrot.measurable measurable_id
  refine ⟨hm, ?_⟩
  ext A hA
  have hin : diskPerm n c r ⁻¹' A ∩ closedBall c r =
      rotation n c ⁻¹' (A ∩ closedBall c r) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_closedBall, dist_rotation, diskPerm_apply]
    exact and_congr_left (fun hz ↦ by rw [diskRotation_of_mem (mem_closedBall.mpr hz)])
  have hout : diskPerm n c r ⁻¹' A \ closedBall c r = A \ closedBall c r := by
    ext z
    simp only [mem_sdiff, mem_preimage, diskPerm_apply]
    exact and_congr_left (fun hz ↦ by rw [diskRotation_of_notMem hz])
  rw [Measure.map_apply hm hA, ← measure_inter_add_sdiff _ hD, hin, hout,
    hrot.measure_preimage (hA.inter hD).nullMeasurableSet, measure_inter_add_sdiff _ hD]

/-- The entire two-disk group acts by Borel area-preserving permutations. -/
theorem measurePreserving_GG {m n : ℕ} {s t : ℝ} {g : Perm ℂ} (hg : g ∈ GG m n s t) :
    MeasurePreserving g volume volume := by
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact measurePreserving_diskPerm m leftCenter s
    · exact measurePreserving_diskPerm n rightCenter t
  | one => exact MeasurePreserving.id _
  | mul g h _ _ ig ih => exact ig.comp ih
  | inv g _ ih =>
    have hi : Measurable g.symm := by
      intro A hA
      rw [← g.image_eq_preimage_symm]
      exact (ih.measurable.measurableEmbedding g.injective).measurableSet_image' hA
    exact MeasurePreserving.symm ⟨g, ih.measurable, hi⟩ ih

/-- Restricting area to the invariant closed disks preserves invariance. -/
theorem measurePreserving_GG_restrict {m n : ℕ} {s t : ℝ} {g : Perm ℂ} (hg : g ∈ GG m n s t) :
    MeasurePreserving g (volume.restrict (diskUnion s t)) (volume.restrict (diskUnion s t)) := by
  have hD : MeasurableSet (diskUnion s t) :=
    (isClosed_closedBall.union isClosed_closedBall).measurableSet
  have he : g ⁻¹' diskUnion s t = diskUnion s t := by
    refine Subset.antisymm (fun z hz ↦ ?_) (fun _ hz ↦ apply_mem_diskUnion hg hz)
    simpa using apply_mem_diskUnion (Subgroup.inv_mem _ hg) (z := g z) hz
  simpa only [he] using (measurePreserving_GG hg).restrict_preimage hD

/-- A measurable injection which moves each point of a measurable set within its orbit
preserves the measure of that set under a countable group of measure-preserving permutations. -/
theorem measure_image_of_mem_orbit {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {G : Subgroup (Perm α)} [Countable G] {μ : Measure α}
    (h : ∀ g : G, MeasurePreserving g.val μ μ) {f : α → α} (hf : Measurable f)
    (hi : Function.Injective f) {A : Set α} (hA : MeasurableSet A)
    (ho : ∀ x ∈ A, ∃ g : G, f x = g.val x) : μ (f '' A) = μ A := by
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  let B (n : ℕ) := A ∩ {x | f x = (g n).val x}
  have hB (n : ℕ) : MeasurableSet (disjointed B n) :=
    MeasurableSet.disjointed (fun i ↦ hA.inter (measurableSet_eq_fun hf (h (g i)).measurable)) n
  have hcover : (⋃ n, disjointed B n) = A := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) ?_
    intro x hx
    obtain ⟨u, hu⟩ := ho x hx
    obtain ⟨n, rfl⟩ := hg u
    exact mem_iUnion.mpr ⟨n, hx, hu⟩
  have he (n : ℕ) : f '' disjointed B n = ((g n)⁻¹).val ⁻¹' disjointed B n := by
    have heq : EqOn f (g n).val (disjointed B n) :=
      fun _ hx ↦ (disjointed_subset B n hx).2
    exact heq.image_eq.trans ((g n).val.image_eq_preimage_symm _)
  have hm (n : ℕ) : MeasurableSet (f '' disjointed B n) := by
    rw [he]
    exact (hB n).preimage (h (g n)⁻¹).measurable
  have hd : Pairwise (Function.onFun Disjoint (fun n ↦ f '' disjointed B n)) :=
    fun _ _ hne ↦ disjoint_image_of_injective hi (disjoint_disjointed B hne)
  rw [← hcover, image_iUnion, measure_iUnion hd hm, measure_iUnion (disjoint_disjointed B) hB]
  refine tsum_congr fun n ↦ ?_
  rw [he]
  exact (h (g n)⁻¹).measure_preimage (hB n).nullMeasurableSet

/-- The two-disk group with common order and radius is a quotient of a countable word set. -/
theorem countable_GG (n : ℕ) (r : ℝ) : Countable (GG n n r r) := by
  let : Finite Letter := Finite.of_surjective (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i)
    (fun l ↦ by cases l; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  exact Function.Surjective.countable (f := FiniteErrors.wordPerm n r)
    FiniteErrors.exists_wordPerm_eq

namespace Five

/-- Invariance under the entire fivefold two-disk group, acting on the plane. -/
def DiskInvariant (r : ℝ) (μ : Measure ℂ) : Prop :=
  ∀ g : GG 5 5 r r, MeasurePreserving g.val μ μ

/-- Vectors of translations realized by unrestricted fivefold words. -/
def wordTranslations : Set ℂ :=
  {t | ∃ w, ∀ z, globalWord 5 w z = z + t}

/-- Planar area is invariant at every radius. -/
theorem diskInvariant_volume (r : ℝ) : DiskInvariant r volume :=
  fun g ↦ measurePreserving_GG g.property

/-- Area restricted to the closed union is invariant at every radius. -/
theorem diskInvariant_restrict_volume (r : ℝ) :
    DiskInvariant r (volume.restrict (closedUnion r)) :=
  fun g ↦ measurePreserving_GG_restrict g.property

/-- The translations realized by unrestricted words are dense in the plane. -/
theorem dense_wordTranslations : Dense wordTranslations := by
  simpa only [sub_zero, wordTranslations] using dense_translations 0

/-- At and above the necklace radius, a translation realized by a global word preserves
the measure of any Borel set whose source and target lie in the closed union. -/
theorem DiskInvariant.measure_translate {r : ℝ} {μ : Measure ℂ} (h : DiskInvariant r μ)
    (hr : necklaceRadius 5 ≤ r) {t : ℂ} (ht : t ∈ wordTranslations) {A : Set ℂ}
    (hA : MeasurableSet A) (hs : A ⊆ closedUnion r)
    (hts : (fun z ↦ z + t) '' A ⊆ closedUnion r) :
    μ ((fun z ↦ z + t) '' A) = μ A := by
  let := countable_GG 5 r
  refine measure_image_of_mem_orbit h (by fun_prop) (fun _ _ ↦ add_right_cancel) hA ?_
  intro z hz
  obtain ⟨w, hw⟩ := ht
  have htarget : globalWord 5 w z ∈ closedUnion r := by
    rw [hw]
    exact hts ⟨z, hz, rfl⟩
  obtain ⟨v, hv, he⟩ := valid_word_of_mem_closedUnion hr (hs hz) w htarget
  refine ⟨FiniteErrors.wordPerm 5 r v, ?_⟩
  rw [FiniteErrors.wordPerm_apply, IntervalWalk.applyWord_eq_globalWord_of_valid hv, he, hw]

end Five

end TDCSG

end
