/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ActiveTripleLimit

/-!
# Physical separation of two occurrences of the same active word
-/

@[expose] public section

open Complex Metric Set Filter Topology TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ActiveTriple

open ProjectionHeight

variable {m n s t k : ℕ} {p q : ℂ} {R : ℝ}

/-- The physical position immediately before the indexed active turn. -/
noncomputable def site (a : ActiveFrameRay m n p R) (i : ℕ) :=
  (a.frame i).1 * p + (a.frame i).2

/-- Each symbol specifies a disk, hence also its order, including in the equal-order case. -/
theorem site_bound (h : Admissible m n) (a : ActiveFrameRay m n p R)
    (b : ActiveFrameRay m n q R)
    (hm : ∀ i ≤ k, a.center (s + i) = b.center (t + i)) :
    dist (site a s) (site b t) ≤ 2 * √(R ^ 2 - threshold m n k ^ 2) := by
  have hn : m.lcm n ≠ 0 := by have := three_le_lcm h; omega
  have hu (i) : ‖(a.frame i).1‖ = 1 := norm_eq_one_of_pow_eq_one (a.pow_eq_one i) hn
  have hv (i) : ‖(b.frame i).1‖ = 1 := norm_eq_one_of_pow_eq_one (b.pow_eq_one i) hn
  have hne : (a.frame s).1 ≠ 0 := by intro he; simpa [he] using hu s
  let z := (site b t - (a.frame s).2) / (a.frame s).1
  have ho (j) (hj : j ≤ k) : a.order (s + j) = b.order (t + j) := by
    have he := hm j hj
    rcases a.turn (s + j) with ⟨ha, hca⟩ | ⟨ha, hca⟩ <;>
      rcases b.turn (t + j) with ⟨hb, hcb⟩ | ⟨hb, hcb⟩ <;>
      first | exact ha.trans hb.symm | norm_num [hca, hcb, leftCenter, rightCenter] at he
  have he (i) (hi : i ≤ k) : (a.frame (s + i)).1 * z + (a.frame (s + i)).2 =
      site b (t + i) := by
    induction i with
    | zero =>
      simp only [Nat.add_zero, z, mul_div_cancel₀ _ hne, sub_add_cancel]
    | succ i ih =>
      have hi' : i ≤ k := by omega
      have hh := ih hi'
      unfold site at hh ⊢
      rw [← Nat.add_assoc, ← Nat.add_assoc, a.step, b.step, hm i hi', ho i hi']
      dsimp only
      linear_combination Letter.factor (b.order (t + i)) .a * hh
  rw [site, dist_affine_eq_dist_pullback (hu s)]
  apply registered_bound (q := z) h a s k (IsometryEquiv.refl ℂ) le_rfl
  intro j hj
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj.1
  have hl : l ≤ k := by have := hj.2; omega
  change dist ((a.center (s + l) - (a.frame (s + l)).2) / (a.frame (s + l)).1) z ≤ R
  rw [dist_comm, ← dist_affine_eq_dist_pullback (hu _), he l hl, hm l hl, site,
    dist_affine_eq_dist_pullback (hv _), dist_comm]
  exact b.active _

/-- A fixed finite number of symbols distinguishes any two separated critical sites. -/
theorem distinguish (h : Admissible m n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ {p q : ℂ} (a : ActiveFrameRay m n p (firstRadius m n))
      (b : ActiveFrameRay m n q (firstRadius m n)) (s t : ℕ),
      δ ≤ dist (site a s) (site b t) →
        ∃ j ≤ k, a.center (s + j) ≠ b.center (t + j) := by
  have hz : Tendsto (fun k ↦ 2 * √(firstRadius m n ^ 2 - threshold m n k ^ 2))
      atTop (𝓝 0) := by simpa using (sqrt_gap (threshold_tendsto h)).const_mul 2
  obtain ⟨k, hk⟩ := (hz.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k, ?_⟩
  intro p q a b s t hd
  by_contra! he
  exact hk.not_ge (hd.trans (site_bound h a b he))

end TDCSG.CriticalRadius.ActiveTriple

end
