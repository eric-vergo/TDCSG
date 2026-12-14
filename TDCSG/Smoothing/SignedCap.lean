/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.TwistCrossover

/-!
# Forward support for opposite exponential twists

The centers are zero and one. The slow potential at radius `R` equals the target level.
The fast squared radius at that level is `(R - 1) ^ 2 + d`. Use the unsigned fast to slow
ratio `h` on the signed level, and write `κ = α / β` for the rate ratio.
-/

@[expose] public noncomputable section

open Real Set

namespace TDCSG.Smoothing.SignedCap

/-- The full level in Cartesian coordinates, normalized by the target potential. -/
def level (R d α β x y : ℝ) : Prop :=
  exp (α * (R ^ 2 - (x ^ 2 + y ^ 2))) -
    exp (β * ((R - 1) ^ 2 + d - ((x - 1) ^ 2 + y ^ 2))) = 1

/-- Squared distance to the slow center. -/
def radSq (R α h : ℝ) : ℝ := R ^ 2 + log (1 - h) / α

/-- Abscissa in the direction of the fast center. -/
def coord (R d α κ h : ℝ) : ℝ :=
  R - d / 2 + ((1 - κ) * log (1 - h) + κ * log h) / (2 * α)

variable {R d α β h k κ x y : ℝ}

private theorem exp_sub_iff (a b : ℝ) :
    exp a - exp b = 1 ↔ ∃ h ∈ Ioo (0 : ℝ) 1, log (1 - h) = -a ∧ log h = b - a := by
  constructor
  · intro he
    have ha := exp_pos a
    refine ⟨exp b / exp a,
      ⟨by positivity, (div_lt_one ha).mpr (by linarith)⟩, ?_, ?_⟩
    · have heq : 1 - exp b / exp a = (exp a)⁻¹ := by field_simp; linarith
      rw [heq, log_inv, log_exp]
    · rw [log_div (exp_pos b).ne' ha.ne', log_exp, log_exp]
  · rintro ⟨h, ⟨hp, hu⟩, ha, hb⟩
    have ea := exp_log (sub_pos.mpr hu)
    have eb := exp_log hp
    rw [ha, exp_neg] at ea
    rw [hb, exp_sub] at eb
    have e : 1 / exp a + exp b / exp a = 1 := by rw [one_div, ea, eb]; ring
    rw [← add_div, div_eq_iff (exp_pos a).ne'] at e
    linarith

/-- Exact inversion in both directions. Both reflected points are included when the
squared ordinate is strictly positive. -/
theorem level_iff (hα : 0 < α) (hβ : 0 < β) :
    level R d α β x y ↔ ∃ h ∈ Ioo (0 : ℝ) 1,
      x = coord R d α (α / β) h ∧ x ^ 2 + y ^ 2 = radSq R α h := by
  rw [level, exp_sub_iff]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ ?_
  unfold coord radSq
  constructor
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    constructor <;> field_simp <;> ring
  · rintro ⟨hx, ht⟩
    field_simp at hx ht
    constructor
    · linear_combination -ht
    · apply mul_left_cancel₀ hα.ne'
      linear_combination -hx + (β - α) * ht

/-- Strict tangent inequality for the two logarithms. -/
theorem coord_tangent (hα : 0 < α) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hne : h ≠ k) :
    coord R d α κ h - coord R d α κ k <
      (κ - k) * (h - k) / (2 * α * k * (1 - k)) := by
  have hp := sub_pos.mpr hh.2
  have kp := sub_pos.mpr hk.2
  have ha := log_lt_sub_one_of_pos (div_pos hh.1 hk.1)
    (mt (div_eq_one_iff_eq hk.1.ne').mp hne)
  have hb := log_le_sub_one_of_pos (div_pos hp kp)
  rw [log_div hh.1.ne' hk.1.ne'] at ha
  rw [log_div hp.ne' kp.ne'] at hb
  have hk' := hk.1
  unfold coord
  calc
    _ < ((1 - κ) * ((1 - h) / (1 - k) - 1) + κ * (h / k - 1)) / (2 * α) := by
      rw [show ∀ u v : ℝ, R - d / 2 + u / (2 * α) - (R - d / 2 + v / (2 * α)) =
        (u - v) / (2 * α) from fun u v ↦ by ring]
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith only [mul_lt_mul_of_pos_left ha hκ.1,
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hκ.2.le)]
    _ = _ := by field_simp; ring

/-- A competing point at another ratio loses strictly. To the right of an axis
candidate, the entire circle about the slow center is already too small. -/
theorem coord_lt (hα : 0 < α) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hne : h ≠ k)
    (hle : k ≤ κ) (hx : 0 ≤ coord R d α κ k)
    (hc : k = κ ∨ coord R d α κ k ^ 2 = radSq R α k)
    (hf : coord R d α κ h ^ 2 ≤ radSq R α h) :
    coord R d α κ h < coord R d α κ k := by
  by_cases ht : h ≤ k ∨ k = κ
  · have he : (κ - k) * (h - k) ≤ 0 := by
      rcases ht with he | he
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr he)
      · rw [he, sub_self, zero_mul]
    apply sub_neg.mp
    exact (coord_tangent hα hκ hh hk hne).trans_le
      (div_nonpos_of_nonpos_of_nonneg he
        (mul_nonneg (mul_nonneg (by positivity) hk.1.le) (sub_nonneg.mpr hk.2.le)))
  push Not at ht
  have he := hc.resolve_left ht.2
  have hr : radSq R α h < radSq R α k := by
    exact add_lt_add_right (div_lt_div_of_pos_right
      (log_lt_log (sub_pos.mpr hh.2) (by linarith [ht.1])) hα) _
  by_contra! hbad
  have hs : coord R d α κ k ^ 2 ≤ coord R d α κ h ^ 2 := by gcongr
  linarith

/-- Certificate for the exact support. Use the rate ratio itself if feasible.
Otherwise use a forward axis root below the rate ratio. -/
theorem forward_support (hα : 0 < α) (hβ : α < β) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hle : k ≤ α / β) (hx : 0 ≤ coord R d α (α / β) k)
    (hf : coord R d α (α / β) k ^ 2 ≤ radSq R α k)
    (hc : k = α / β ∨ coord R d α (α / β) k ^ 2 = radSq R α k) :
    IsGreatest {x | ∃ y, level R d α β x y} (coord R d α (α / β) k) ∧
      ∀ y, level R d α β (coord R d α (α / β) k) y ↔
        y ^ 2 = radSq R α k - coord R d α (α / β) k ^ 2 := by
  have hp := hα.trans hβ
  have hκ : α / β ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hp).mpr hβ⟩
  have hs (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1)
      (he : coord R d α (α / β) h ^ 2 ≤ radSq R α h) (hne : h ≠ k) :=
    coord_lt hα hκ hh hk hne hle hx hc he
  have hm (y : ℝ) : level R d α β (coord R d α (α / β) k) y ↔
      y ^ 2 = radSq R α k - coord R d α (α / β) k ^ 2 := by
    rw [level_iff hα hp]
    constructor
    · rintro ⟨h, hh, he, hr⟩
      have hk' : h = k := by
        by_contra hn
        rw [he] at hr
        exact (hs h hh (by nlinarith) hn).ne he.symm
      subst h
      linarith
    · intro he
      exact ⟨k, hk, rfl, by linarith⟩
  refine ⟨⟨⟨_, (hm _).mpr (sq_sqrt (sub_nonneg.mpr hf))⟩, ?_⟩, hm⟩
  rintro x ⟨y, hy⟩
  obtain ⟨h, hh, rfl, he⟩ := (level_iff hα hp).mp hy
  by_cases hn : h = k
  · exact hn ▸ le_rfl
  exact (hs h hh (by nlinarith) hn).le

end TDCSG.Smoothing.SignedCap
