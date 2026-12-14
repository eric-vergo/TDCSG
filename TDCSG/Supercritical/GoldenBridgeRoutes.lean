/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenBridgeGeometry

/-!
# Six routes across a horizontal decagonal edge
-/

@[expose] public section

open Complex Metric
open scoped Real goldenRatio

namespace TDCSG.Supercritical.GoldenBridge

/-- An invariant of the long edges in a fixed ball. -/
def Invariant (z : ℂ) (R : ℝ) (P : ℂ → Prop) : Prop :=
  ∀ (u : ℂ) (j : ℕ), u ∈ closedBall z R → u + step j ∈ closedBall z R →
    (P u ↔ P (u + step j))

variable {x y R : ℝ} {P : ℂ → Prop}

private theorem mem_iff (hR : 0 ≤ R) (a b : ℝ) :
    point a b ∈ closedBall (point x y) R ↔ d x y a b ≤ R ^ 2 := by
  rw [mem_closedBall, dist_comm, ← sq_le_sq₀ dist_nonneg hR, dist_eq_norm,
    ← normSq_eq_norm_sq, normSq_apply]
  simp only [point, sub_re, sub_im, d]
  rw [← height_sq]
  ring_nf

private theorem right_neighbour (hy : 0 ≤ y) (hR : 0 ≤ R)
    (hq : Active (point x y) R 1) :
    d x y (-φ) 1 ≤ R ^ 2 ∨ d x y 0 φ ≤ R ^ 2 ∨ d x y (1 - 2 * φ) 0 ≤ R ^ 2 ∨
    d x y 2 φ ≤ R ^ 2 ∨ d x y (φ + 2) 1 ≤ R ^ 2 ∨ d x y (1 + 2 * φ) 0 ≤ R ^ 2 := by
  obtain ⟨j, hj⟩ := hq.2
  rw [← η_pow_mod j] at hj
  change 1 + step (j % 10) ∈ closedBall (point x y) R at hj
  have direct {i : ℕ} (hi : 1 + step i ∈ closedBall (point x y) R)
      (a b : ℝ) (he : 1 + step i = point a b) : d x y a b ≤ R ^ 2 :=
    (mem_iff hR a b).mp (he ▸ hi)
  have reflect {i : ℕ} (hi : 1 + step i ∈ closedBall (point x y) R)
      (a b : ℝ) (hb : 0 ≤ b) (he : 1 + step i = point a (-b)) : d x y a b ≤ R ^ 2 := by
    refine le_trans ?_ (direct hi a (-b) he)
    unfold d
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by linarith [Real.goldenRatio_pos])
    nlinarith only [mul_nonneg hy hb]
  have hj' : j % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize j % 10 = k at hj hj'
  interval_cases k
  · refine .inr (.inr (.inr (.inr (.inr (direct hj _ _ ?_)))))
    rw [step_zero]
    apply Complex.ext <;> simp [point]
  · refine .inr (.inr (.inr (.inr (.inl (direct hj _ _ ?_)))))
    rw [step_one]
    apply Complex.ext <;> simp [point]
    ring
  · refine .inr (.inr (.inr (.inl (direct hj _ _ ?_))))
    rw [step_two]
    apply Complex.ext <;> norm_num [point]
  · refine .inr (.inl (direct hj _ _ ?_))
    rw [step_three]
    apply Complex.ext <;> simp [point]
  · refine .inl (direct hj _ _ ?_)
    rw [step_four]
    apply Complex.ext <;> simp [point]
  · refine .inr (.inr (.inl (direct hj _ _ ?_)))
    rw [step_add_five 0, step_zero]
    apply Complex.ext <;> simp [point]
    ring
  · refine .inl (reflect hj _ _ zero_le_one ?_)
    rw [step_add_five 1, step_one]
    apply Complex.ext <;> simp [point]
  · refine .inr (.inl (reflect hj _ _ Real.goldenRatio_pos.le ?_))
    rw [step_add_five 2, step_two]
    apply Complex.ext <;> simp [point]
  · refine .inr (.inr (.inr (.inl (reflect hj _ _ Real.goldenRatio_pos.le ?_))))
    rw [step_add_five 3, step_three]
    apply Complex.ext <;> norm_num [point]
  · refine .inr (.inr (.inr (.inr (.inl (reflect hj _ _ zero_le_one ?_)))))
    rw [step_add_five 4, step_four]
    apply Complex.ext <;> simp [point]
    ring

/-- In the first quadrant only the right endpoint needs a known neighbour. -/
theorem quadrant (hR : 2 * √(4 - √5) ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : (-1 : ℂ) ∈ closedBall (point x y) R) (hq : Active (point x y) R 1)
    (h : Invariant (point x y) R P) : P (-1) ↔ P 1 := by
  have hR' : 0 ≤ R := le_trans (by positivity) hR
  have hr : 20 - 8 * φ ≤ R ^ 2 := by
    have ht := pow_le_pow_left₀ (by positivity) hR 2
    rw [mul_pow, Real.sq_sqrt (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] :
      0 ≤ 4 - √5)] at ht
    rw [Real.goldenRatio]
    linarith only [ht]
  have pq : point (-1) 0 = -1 := by apply Complex.ext <;> simp [point]
  have qq : point 1 0 = 1 := by apply Complex.ext <;> simp [point]
  have hq' := (mem_iff (x := x) (y := y) hR' 1 0).mp (qq.symm ▸ hq.1)
  rw [← pq, mem_iff hR'] at hp
  rw [← pq, ← qq]
  have edge {a b c e : ℝ} (hu : d x y a b ≤ R ^ 2) (hv : d x y c e ≤ R ^ 2)
      (j : ℕ) (he : point c e = point a b + step j) : P (point a b) ↔ P (point c e) := by
    rw [he]
    exact h _ j ((mem_iff hR' _ _).mpr hu) (he ▸ (mem_iff hR' _ _).mpr hv)
  have toA (ha : d x y φ 1 ≤ R ^ 2) : P (point (-1) 0) ↔ P (point φ 1) := by
    refine edge hp ha 1 ?_
    rw [step_one]
    apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
  by_cases hb : d x y (-φ) 1 ≤ R ^ 2
  · have ha : d x y φ 1 ≤ R ^ 2 := by
      unfold d at hb ⊢
      linarith only [hb, mul_nonneg Real.goldenRatio_pos.le hx]
    refine (toA ha).trans (((edge hb ha 0 ?_).symm).trans (edge hq' hb 4 ?_).symm)
    · rw [step_zero]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
    · rw [step_four]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
  by_cases hc : d x y 0 φ ≤ R ^ 2
  · refine (edge hp hc 2 ?_).trans (edge hq' hc 3 ?_).symm
    · rw [step_two]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
    · rw [step_three]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
  have hn := ((right_neighbour hy hR' hq).resolve_left hb).resolve_left hc
  replace hc := lt_of_not_ge hc
  rcases hn with hg | he
  · obtain ⟨ha, hd, he, hf⟩ := west hx hy hr hg (lt_of_not_ge hb)
    refine (toA ha).trans ((edge hd ha 3 ?_).symm.trans
      ((edge he hd 0 ?_).symm.trans ((edge he hf 2 ?_).trans
      ((edge hg hf 1 ?_).symm.trans (edge hg hq' 0 ?_)))))
    all_goals
      first | rw [step_three] | rw [step_zero] | rw [step_two] | rw [step_one]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
  have hx' := east hy hc he
  obtain ⟨ha, hi, hj⟩ := approaches hy hx' hp
  by_cases hl : d x y (φ + 2) 1 ≤ R ^ 2
  · have hd := via_l hp hc hl
    refine (toA ha).trans ((edge hd ha 3 ?_).symm.trans
      ((edge hd hl 2 ?_).trans (edge hq' hl 1 ?_).symm))
    all_goals
      first | rw [step_three] | rw [step_two] | rw [step_one]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
  rcases he with hk | hl' | hm
  · have hh := via_k hy hx' hr hp hc (lt_of_not_ge hl)
    refine (edge hh hp 4 ?_).symm.trans ((edge hh hi 2 ?_).trans
      ((edge hj hi 0 ?_).symm.trans ((edge hj hk 1 ?_).trans (edge hq' hk 2 ?_).symm)))
    all_goals
      first | rw [step_four] | rw [step_two] | rw [step_zero] | rw [step_one]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring
  · exact (hl hl').elim
  · refine (toA ha).trans ((edge hm ha 4 ?_).symm.trans (edge hq' hm 0 ?_).symm)
    all_goals
      first | rw [step_four] | rw [step_zero]
      apply Complex.ext <;> simp only [point, add_re, add_im] <;> ring

end TDCSG.Supercritical.GoldenBridge
