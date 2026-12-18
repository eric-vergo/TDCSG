/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five.Cyclotomic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Closed sparse barriers for both integral coefficients in the golden ring -/

@[expose] public noncomputable section

open Set Filter
open scoped goldenRatio Topology

namespace TDCSG.ThinWall

private abbrev Circle := AddCircle (1 : ℝ)

private lemma residues {E : Set Circle} (hE : E.Finite) {T : Set ℝ} (hT : T.Countable) :
    ∃ K : Set Circle, IsClosed K ∧ K.Countable ∧ Disjoint K E ∧
      ∀ t ∈ T, ∀ M : ℤ, ∃ N : ℤ, M < N ∧ ((t + N * φ : ℝ) : Circle) ∈ K := by
  obtain ⟨c, hc⟩ := hE.exists_notMem
  obtain ⟨V, hcV, hV, hVE⟩ :=
    exists_mem_nhds_isClosed_subset (hE.isClosed.isOpen_compl.mem_nhds hc)
  have hd : DenseRange (fun k : ℕ ↦ k • (φ : Circle)) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using Real.goldenRatio_irrational
  obtain ⟨f, hf⟩ := ((hT.insert 0).prod (countable_univ : (univ : Set ℤ).Countable)).exists_eq_range
    ⟨(0, 0), mem_insert _ _, mem_univ _⟩
  let g (i : ℕ) (m : ℤ) : Circle := ↑((f i).1 + m * φ)
  have ht (i : ℕ) : ∃ m : ℤ, (f i).2 < m ∧ g i m ∈ V ∧ dist (g i m) c < 1 / (i + 1 : ℝ) := by
    let b := (f i).2 + 1
    let U := interior V ∩ Metric.ball c (1 / (i + 1 : ℝ))
    have hcU : c ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hcV,
      Metric.mem_ball_self (by positivity)⟩
    obtain ⟨k, hk⟩ := hd.exists_mem_open
      ((show IsOpen U from isOpen_interior.inter Metric.isOpen_ball).preimage
        (show Continuous (fun y : Circle ↦ g i b + y) by fun_prop))
      ⟨c - g i b, by simpa [U] using hcU⟩
    have he : g i (b + k) = g i b + k • (φ : Circle) := by
      unfold g
      rw [Int.cast_add, Int.cast_natCast, add_mul, ← add_assoc, AddCircle.coe_add,
        ← nsmul_eq_mul, AddCircle.coe_nsmul]
    refine ⟨b + k, by unfold b; omega, ?_⟩
    rw [he]
    exact ⟨interior_subset hk.1, hk.2⟩
  choose n hn hv hdist using ht
  have hlim : Tendsto (fun i ↦ g i (n i)) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with i hi
    exact (hdist i).trans hi
  refine ⟨_, hlim.isCompact_insert_range.isClosed, (countable_range _).insert _,
    disjoint_left.mpr ?_, fun t ht M ↦ ?_⟩
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact hc
    · exact hVE (hv _)
  · obtain ⟨i, hi⟩ : (t, M) ∈ range f := hf ▸ ⟨mem_insert_of_mem _ ht, mem_univ _⟩
    refine ⟨n i, by simpa [hi] using hn i, Or.inr ⟨i, ?_⟩⟩
    simp only [g, hi]

private lemma countable_lift {K : Set Circle} (hK : K.Countable) :
    ((fun x : ℝ ↦ (x : Circle)) ⁻¹' K).Countable := by
  have h (y : Circle) : ∃ x : ℝ, (x : Circle) = y := QuotientAddGroup.mk_surjective y
  choose u hu using h
  apply (hK.image2 (countable_univ : (univ : Set ℤ).Countable) (fun y i ↦ u y + i)).mono
  intro x hx
  have he : ((x - u x : ℝ) : Circle) = 0 := by rw [AddCircle.coe_sub, hu, sub_self]
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hi
  exact ⟨x, hx, i, mem_univ _, by dsimp; rw [hi, add_sub_cancel]⟩

/-- One closed countable barrier misses the protected heights and blocks arbitrarily
high positive levels of the second coefficient in each of countably many translates. -/
theorem exists_barrier {F T : Set ℝ} (hF : F.Finite) (hT : T.Countable) :
    ∃ B : Set ℝ, IsClosed B ∧ B.Countable ∧ Disjoint B F ∧
      ∀ t ∈ T, ∀ M : ℤ, ∃ N : ℤ, M < N ∧ ∀ a b : ℤ,
        N ≤ b → b ≤ N + 4 → t + (a + b * φ) ∈ B := by
  let P := Finset.Icc (0 : ℤ) 4
  let g (d : ℤ) (x : ℝ) := x - d * φ
  let q (t : ℝ) := (t : Circle)
  obtain ⟨K, hc, hk, hd, hn⟩ := residues
    (P.finite_toSet.image2 (fun d x ↦ q (g d x)) hF) hT
  refine ⟨⋃ d ∈ P, g d ⁻¹' (q ⁻¹' K), isClosed_biUnion_finset fun _ _ ↦
    (hc.preimage (AddCircle.continuous_mk' (1 : ℝ))).preimage (by unfold g; fun_prop),
    P.countable_toSet.biUnion fun _ _ ↦ (countable_lift hk).preimage
      (fun _ _ h ↦ sub_left_inj.mp h), disjoint_left.mpr ?_, fun t ht M ↦ ?_⟩
  · intro x hx h
    obtain ⟨p, hp, he⟩ := mem_iUnion₂.mp hx
    exact disjoint_left.mp hd he ⟨p, hp, x, h, rfl⟩
  · obtain ⟨N, hN, hK⟩ := hn t ht M
    refine ⟨N, hN, fun a b hl hu ↦ mem_iUnion₂.mpr
      ⟨b - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    change ((t + (a + b * φ) - ↑(b - N) * φ : ℝ) : Circle) ∈ K
    rw [Int.cast_sub, show t + ((a : ℝ) + b * φ) - (b - N) * φ = a + (t + N * φ) by ring,
      AddCircle.coe_add, show ((a : ℝ) : Circle) = 0 from
        (AddCircle.coe_eq_zero_iff _).mpr ⟨a, by simp⟩, zero_add]
    exact hK

end TDCSG.ThinWall
