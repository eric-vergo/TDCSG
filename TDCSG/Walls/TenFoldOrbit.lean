/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.TenFoldCircle
public import TDCSG.Walls.SpinDoubletTen
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel readout on a null family of tenfold orbits

The countable affine family includes every activation history. The exact frame criterion
cuts its Borel image down to the actual disk saturation on the closed core.
-/

@[expose] public section

open Complex Set Metric MeasureTheory TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG.TenFold

open GoldenBridge

/-- The union of the actual closed disk orbits of a family of seeds. -/
def saturation (r : ℝ) (e : ℂ → ℂ) : Set ℂ := ⋃ u, orbit 10 10 r r (e u)

private def algebraicMotions : Set (ℂ × ℂ) :=
  {f | ‖f.1‖ = 1 ∧ IsAlgebraic ℚ f.1 ∧ IsAlgebraic ℚ f.2}

private theorem countable_algebraicMotions : algebraicMotions.Countable :=
  ((Algebraic.countable ℚ ℂ).prod (Algebraic.countable ℚ ℂ)).mono fun _ h ↦ h.2

private theorem reachable_mem_algebraicMotions {n : ℕ} {r : ℝ} {p : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) (hn : n ≠ 0) : f ∈ algebraicMotions :=
  ⟨norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn,
    isAlgebraic_of_pow_eq_one hn (hf.pow_fst_eq_one hn), hf.isAlgebraic_snd hn⟩

private theorem eval_injective {e : ℂ → ℂ}
    (hsep : ∀ (f : algebraicMotions) u v, f.val.1 * e u + f.val.2 = e v →
      u = v ∧ f.val.1 = 1 ∧ f.val.2 = 0) :
    Function.Injective (fun t : algebraicMotions × ℂ ↦ t.1.val.1 * e t.2 + t.1.val.2) := by
  rintro ⟨f, u⟩ ⟨g, v⟩ he
  change f.val.1 * e u + f.val.2 = g.val.1 * e v + g.val.2 at he
  have hf := f.property
  have hg := g.property
  have hne : g.val.1 ≠ 0 := norm_ne_zero_iff.mp (hg.1.trans_ne one_ne_zero)
  let h : algebraicMotions := ⟨(f.val.1 / g.val.1, (f.val.2 - g.val.2) / g.val.1),
    ⟨by rw [norm_div, hf.1, hg.1, div_one],
      by rw [div_eq_mul_inv]; exact hf.2.1.mul hg.2.1.inv,
      by rw [div_eq_mul_inv]; exact (hf.2.2.sub hg.2.2).mul hg.2.1.inv⟩⟩
  have hh : h.val.1 * e u + h.val.2 = e v := by
    dsimp [h]
    field_simp
    linear_combination he
  obtain ⟨rfl, ha, hb⟩ := hsep h u v hh
  exact Prod.ext (Subtype.ext (Prod.ext ((div_eq_one_iff_eq hne).mp ha)
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hb).resolve_right hne)))) rfl

/-- A ball about the midpoint belongs to the active core. -/
theorem ball_subset_core {r ρ : ℝ} (hfit : ρ ≤ r - 1) :
    ball (0 : ℂ) ρ ⊆ activeCore 10 10 r := by
  intro x hx
  have hn : ‖x‖ < ρ := by simpa using hx
  apply overlap_subset_activeCore
  constructor
  · have h := norm_add_le x (1 : ℂ)
    change x ∈ closedBall leftCenter r
    rw [mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add]
    linarith [norm_one (α := ℂ)]
  · have h := norm_sub_le x (1 : ℂ)
    change x ∈ closedBall rightCenter r
    rw [mem_closedBall, dist_eq_norm, rightCenter]
    linarith [norm_one (α := ℂ)]

/-- Every neighbourhood of zero in the overlap contains a Borel embedded family of
regular seeds in distinct orbits. Its actual saturation is Borel, null and dense in the
closed active core. The readout gives the seed parameter and the slope from that seed. -/
theorem exists_seed_readout {r ρ : ℝ} (hr : overlapSuperRadius 10 10 ≤ r)
    (hρ : 0 < ρ) (hfit : ρ ≤ r - 1) :
    ∃ (e : ℂ → ℂ) (read : ℂ → ℂ × ℂ),
      MeasurableEmbedding e ∧ range e ⊆ ball 0 ρ ∧ Measurable read ∧
      MeasurableSet (saturation r e) ∧ volume (saturation r e) = 0 ∧
      closure (saturation r e) = activeCore 10 10 r ∧ saturation r e ⊆ SpinDoublet.regular r ∧
      ∀ u f, ReachableFrame 10 r (e u) f → read (f.1 * e u + f.2) = (u, f.1) := by
  let := countable_algebraicMotions.to_subtype
  let := countable_algebraicMotions.measurableSet.standardBorel
  obtain ⟨e, c, s, he, -, hcircle, hball, hsep⟩ :=
    exists_circle_transversal (fun f : algebraicMotions ↦ f.val.1)
      (fun f ↦ f.val.2) (fun f ↦ f.property.1) 0 hρ
  have hbound := hcircle.trans hball
  have hcore (u : ℂ) : e u ∈ activeCore 10 10 r :=
    ball_subset_core hfit (hbound (mem_range_self u))
  let ev (t : algebraicMotions × ℂ) : ℂ := t.1.val.1 * e t.2 + t.1.val.2
  have hm : MeasurableEmbedding ev := Measurable.measurableEmbedding
    ((((measurable_of_countable fun f : algebraicMotions ↦ f.val.1).comp measurable_fst).mul
      (he.measurable.comp measurable_snd)).add
      ((measurable_of_countable fun f : algebraicMotions ↦ f.val.2).comp measurable_fst))
    (eval_injective hsep)
  let admissible : Set algebraicMotions :=
    {f | (∃ i : ℕ, f.val.1 = η ^ i) ∧
      f.val.2 + f.val.1 - 1 ∈ AddSubgroup.closure (range fun j : ℕ ↦ 2 * η ^ j)}
  let D := (Prod.fst ⁻¹' admissible) ∩ ev ⁻¹' (activeCore 10 10 r)
  have hD : MeasurableSet D :=
    ((to_countable admissible).measurableSet.preimage measurable_fst).inter
      ((isCompact_activeCore 10 10 r).isClosed.measurableSet.preimage hm.measurable)
  have hsat : saturation r e = ev '' D := by
    ext y
    constructor
    · intro hy
      obtain ⟨u, hu⟩ := mem_iUnion.mp hy
      rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)] at hu
      obtain ⟨f, hf, rfl⟩ := hu
      have h := (reachableFrame_ten_iff hr (hcore u)).mp hf
      exact ⟨(⟨f, reachable_mem_algebraicMotions hf (by decide)⟩, u), ⟨h.2, h.1⟩, rfl⟩
    · rintro ⟨⟨f, u⟩, ⟨hadm, hEnd⟩, rfl⟩
      exact mem_iUnion.mpr ⟨u, ((reachableFrame_ten_iff hr (hcore u)).mpr
        ⟨hEnd, hadm⟩).eval_mem_orbit⟩
  have hsub : saturation r e ⊆ activeCore 10 10 r := by
    rw [hsat]
    exact image_subset_iff.mpr fun _ h ↦ h.2
  have hreg (u : ℂ) : e u ∈ SpinDoublet.regular r := by
    apply (SpinDoublet.not_collision_iff_regular hr (hcore u)).mp
    intro h
    apply h
    intro f hf g hg hfg
    have heq := hm.injective (show ev (⟨f, reachable_mem_algebraicMotions hf (by decide)⟩, u) =
      ev (⟨g, reachable_mem_algebraicMotions hg (by decide)⟩, u) from hfg)
    exact congrArg (fun t : algebraicMotions × ℂ ↦ t.1.val) heq
  obtain ⟨read, hread, hre⟩ := hm.exists_measurable_extend
    (measurable_snd.prodMk ((measurable_of_countable fun f : algebraicMotions ↦ f.val.1).comp
      measurable_fst)) (fun _ ↦ ⟨(0, 1)⟩)
  refine ⟨e, read, he, hbound, hread, hsat ▸ ?_, ?_, ?_, ?_, ?_⟩
  · exact hm.measurableSet_image.mpr hD
  · have hc : saturation r e ⊆ ⋃ f : algebraicMotions, sphere (f.val.1 * c + f.val.2) s := by
      rw [hsat]
      rintro _ ⟨⟨f, u⟩, -, rfl⟩
      refine mem_iUnion.mpr ⟨f, ?_⟩
      have hu := hcircle (mem_range_self u)
      rw [mem_sphere, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul,
        f.property.1, one_mul]
      simpa [dist_eq_norm] using hu
    exact measure_mono_null hc (measure_iUnion_null fun _ ↦ Measure.addHaar_sphere volume _ _)
  · refine (closure_minimal hsub (isCompact_activeCore 10 10 r).isClosed).antisymm ?_
    rw [← closure_orbit_eq_activeCore_ten hr (hcore 0)]
    exact closure_mono (subset_iUnion (fun u ↦ orbit 10 10 r r (e u)) 0)
  · intro y hy
    obtain ⟨u, hu⟩ := mem_iUnion.mp hy
    exact SpinDoublet.invariant_regular r _ (hreg u) hu
  · intro u f hf
    exact congrFun hre (⟨⟨f, reachable_mem_algebraicMotions hf (by decide)⟩, u⟩ :
      algebraicMotions × ℂ)

end TDCSG.TenFold

end
