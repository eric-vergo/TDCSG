/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WallPriceLength
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Quadratic length suffices to fragment countably many fivefold orbits -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology

namespace TDCSG.ThinWall.WallPrice

private lemma closed_wall {c : AddCircle (1 : ℝ)} {P : ℕ → Set ℂ}
    (hf : ∀ n, (P n).Finite)
    (hp : ∀ n, ∀ z ∈ P n, ∃ i, dist (phase i z) c < 1 / ((n : ℝ) + 1)) :
    IsClosed (lines c ∪ ⋃ n, P n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : c ∉ range (fun i ↦ phase i x) := fun ⟨i, hi⟩ ↦ hx (.inl ⟨i, hi⟩)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    ((finite_range _).isClosed.isOpen_compl.mem_nhds h)
  have hpos : 0 < δ / 2 := half_pos hδ
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, δ / 2 < dist (phase i y) c := by
    refine eventually_all.mpr fun i ↦ ?_
    have hh : δ ≤ dist (phase i x) c :=
      le_of_not_gt fun hi ↦ hd (mem_ball.mpr hi) ⟨i, rfl⟩
    exact ((continuous_phase i).dist continuous_const).continuousAt.eventually
      (lt_mem_nhds ((half_lt_self hδ).trans_le hh))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos))
  have he : x ∉ ⋃ n ∈ Iio N, P n := by
    intro he
    obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp he
    exact hx (.inr (mem_iUnion.mpr ⟨n, hn⟩))
  have hfin := (finite_Iio N).biUnion (fun n _ ↦ hf n)
  filter_upwards [hall, hfin.isClosed.isOpen_compl.mem_nhds he] with y hy hy'
  rintro (⟨i, hi⟩ | hu)
  · have hh := hy i
    rw [hi, dist_self] at hh
    exact hpos.not_ge hh.le
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    rcases lt_or_ge n N with hlt | hge
    · exact hy' (mem_iUnion₂.mpr ⟨n, hlt, hn⟩)
    · obtain ⟨i, hi⟩ := hp n y hn
      exact (hy i).not_ge (hi.trans (hN n hge)).le

private lemma thin_wall {c : AddCircle (1 : ℝ)} {P : Set ℂ} (hp : P.Countable)
    (hc : IsClosed (lines c ∪ P)) : IsNowhereDense (lines c ∪ P) := by
  have hm : IsMeagre P := by
    have h : IsMeagre (⋃ x ∈ P, {x}) := isMeagre_biUnion hp fun x _ ↦
      (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x)).isMeagre
    simpa using h
  rw [hc.isNowhereDense_iff]
  exact eq_empty_iff_forall_notMem.mpr fun x hx ↦
    not_isMeagre_of_isOpen isOpen_interior ⟨x, hx⟩
      (((lines_nowhereDense c).isMeagre.union hm).mono interior_subset)

/-- One wall fragments every prescribed anchor simultaneously over all radii.
It consists of parallel line families together with only countably many extra sites. -/
theorem exists_wall_at_anchors {A F : Set ℂ} (hA : A.Countable) (hF : F.Finite) :
    ∃ (c : AddCircle (1 : ℝ)) (P : Set ℂ), P.Countable ∧ IsClosed (lines c ∪ P) ∧
      Disjoint (lines c ∪ P) F ∧ ∀ a ∈ A, (⋃ r : ℝ, component 5 r (lines c ∪ P) a).Finite := by
  have hE := (finite_univ : (univ : Set Index).Finite).image2 phase hF
  obtain ⟨c, hc⟩ := hE.exists_notMem
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (hE.isClosed.isOpen_compl.mem_nhds hc)
  obtain ⟨a, ha⟩ := (hA.insert 0).exists_eq_range (insert_nonempty ..)
  choose P hp hf hw using fun n : ℕ ↦ near_lines c
    (lt_min hδ (show 0 < 1 / (n + 1 : ℝ) by positivity)) (a n)
  refine ⟨c, ⋃ n, P n, countable_iUnion fun n ↦ (hf n).countable, closed_wall hf ?_,
    disjoint_left.mpr ?_, ?_⟩
  · intro n z hz
    obtain ⟨i, hi⟩ := hp n z hz
    exact ⟨i, (lt_min_iff.mp hi).2⟩
  · intro z hz hzF
    obtain ⟨i, hi⟩ : ∃ i, dist (phase i z) c < δ := by
      rcases hz with ⟨i, hi⟩ | hu
      · exact ⟨i, by rwa [hi, dist_self]⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
        obtain ⟨i, hi⟩ := hp n z hn
        exact ⟨i, (lt_min_iff.mp hi).1⟩
    exact hd (mem_ball.mpr hi) ⟨i, mem_univ _, z, hzF, rfl⟩
  · intro z hz
    obtain ⟨n, rfl⟩ : z ∈ range a := ha ▸ mem_insert_of_mem 0 hz
    exact hw n _ ((subset_iUnion P n).trans subset_union_right)

/-- The length bound is independent of the family of seeds and the protected set.
The anchor radius and the radius of a safe path are independent as well. -/
theorem exists_common_wall {S F : Set ℂ} (hS : S.Countable) (hF : F.Finite) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ Disjoint D F ∧
      (∀ x ∈ S, ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s x, (⋃ r : ℝ, component 5 r D a).Finite) ∧
      ∀ r : ℝ, 0 ≤ r →
        μH[1] (D ∩ closedBall 0 (r + 1)) ≤ ENNReal.ofReal (1800 * (r + 1) ^ 2) := by
  obtain ⟨c, P, hp, hc, hd, hw⟩ := exists_wall_at_anchors (countable_saturation hS) hF
  exact ⟨_, hc, thin_wall hp hc, hd, fun x hx s a ha ↦
    hw a (mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨s, ha⟩⟩),
    fun _ hr ↦ length_le c hp (by linarith)⟩

end TDCSG.ThinWall.WallPrice
