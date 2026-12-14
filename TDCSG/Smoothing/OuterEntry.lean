/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SignedCapThreshold

/-!
# Outer entry for competing exponential tails

A circle on which the signed potential exceeds the target separates the exterior
entry from a small positive reading close to cancellation. A uniform fast-to-slow
ratio bound outside the guard compares the entry to physical radial passage.
-/

@[expose] public noncomputable section

open Real Set

namespace TDCSG.Smoothing.OuterEntry

variable {R d α β g x y r q : ℝ}

/-- The signed potential divided by its positive target. -/
def value (R d α β x y : ℝ) : ℝ :=
  exp (α * (R ^ 2 - (x ^ 2 + y ^ 2))) -
    exp (β * ((R - 1) ^ 2 + d - ((x - 1) ^ 2 + y ^ 2)))

/-- The positive readings at or below the target. -/
def hit (R d α β x y : ℝ) : Prop := 0 < value R d α β x y ∧ value R d α β x y ≤ 1

/-- A hit on the exterior side of the guard. -/
def outer (R d α β g x y : ℝ) : Prop := g ^ 2 ≤ x ^ 2 + y ^ 2 ∧ hit R d α β x y

/-- The unsigned fast potential divided by the slow potential. -/
def ratio (R d α β x y : ℝ) : ℝ :=
  exp (β * ((R - 1) ^ 2 + d - ((x - 1) ^ 2 + y ^ 2)) -
    α * (R ^ 2 - (x ^ 2 + y ^ 2)))

/-- On each circle the forward axis gives the smallest signed reading. -/
theorem axis_le (hβ : 0 ≤ β) (hr : 0 ≤ r) (ht : x ^ 2 + y ^ 2 = r ^ 2) :
    value R d α β r 0 ≤ value R d α β x y := by
  have hx : x ≤ r := by
    by_contra! hn
    nlinarith only [sq_nonneg y, ht, mul_pos (sub_pos.mpr hn) (show 0 < x + r by linarith)]
  have hs : (r - 1) ^ 2 ≤ (x - 1) ^ 2 + y ^ 2 := by nlinarith only [ht, hx]
  unfold value
  rw [ht, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero]
  exact sub_le_sub_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hβ)) _

/-- A connected set of small positive readings cannot occupy both sides of a strict guard. -/
theorem guard_separates {A : Set (ℝ × ℝ)} (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hguard : 1 < value R d α β g 0) (hA : IsPreconnected A)
    (hsmall : ∀ p ∈ A, hit R d α β p.1 p.2) {u v : ℝ × ℝ}
    (hu : u ∈ A) (hv : v ∈ A) (hin : u.1 ^ 2 + u.2 ^ 2 ≤ g ^ 2)
    (hout : g ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2) : False := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
  have hf : Continuous f := by fun_prop
  have hmem : g ^ 2 ∈ f '' A :=
    (hA.image f hf.continuousOn).ordConnected.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨hin, hout⟩
  obtain ⟨p, hp, ht⟩ := hmem
  exact (hguard.trans_le (axis_le hβ hg ht)).not_ge (hsmall p hp).2

/-- A strict circular guard gives a level point on every ray between the guard
and the slow radius. The ray is specified by its unit direction. -/
theorem ray_level (hg : 0 ≤ g) (hgR : g ≤ R) (hβ : 0 ≤ β)
    (hguard : 1 < value R d α β g 0) (hu : x ^ 2 + y ^ 2 = 1) :
    ∃ r ∈ Icc g R, SignedCap.level R d α β (r * x) (r * y) := by
  let f : ℝ → ℝ := fun r ↦ value R d α β (r * x) (r * y)
  have hr (r : ℝ) : (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (x ^ 2 + y ^ 2) := by ring
      _ = _ := by rw [hu, mul_one]
  have hf : Continuous f := by unfold f value; fun_prop
  have hfg : 1 ≤ f g := (hguard.trans_le (axis_le hβ hg (hr g))).le
  have hfR : f R ≤ 1 := by
    unfold f value
    rw [hr, sub_self, mul_zero, exp_zero]
    linarith only [exp_pos (β * ((R - 1) ^ 2 + d - ((R * x - 1) ^ 2 + (R * y) ^ 2)))]
  exact intermediate_value_Icc' hgR hf.continuousOn ⟨hfR, hfg⟩

/-- Beyond a guard with β ≤ (β - α)g, the fast fraction is bounded by
its value on the forward guard ray. -/
theorem ratio_le (hα : α ≤ β) (hβ : 0 ≤ β) (hg : 0 ≤ g)
    (hr : g ≤ r) (hb : β ≤ (β - α) * g) (ht : x ^ 2 + y ^ 2 = r ^ 2) :
    ratio R d α β x y ≤ ratio R d α β g 0 := by
  have hx : x ≤ r := by
    by_contra! hn
    nlinarith only [sq_nonneg y, ht,
      mul_pos (sub_pos.mpr hn) (show 0 < x + r by linarith)]
  have h₁ := mul_nonneg (sub_nonneg.mpr hr)
    (show 0 ≤ (β - α) * (r + g) - 2 * β by
      have h := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hα)
      linarith)
  have h₂ := mul_nonneg hβ (sub_nonneg.mpr hx)
  unfold ratio
  apply exp_le_exp.mpr
  calc
    _ = β * ((R - 1) ^ 2 + d - 1) - α * R ^ 2 + 2 * β * x -
        (β - α) * (x ^ 2 + y ^ 2) := by ring
    _ ≤ β * ((R - 1) ^ 2 + d - 1) - α * R ^ 2 + 2 * β * g -
        (β - α) * g ^ 2 := by rw [ht]; nlinarith only [h₁, h₂]
    _ = _ := by ring

/-- Factoring the exact signed value into the slow potential and the uncancelled fraction. -/
theorem value_eq :
    value R d α β x y = exp (α * (R ^ 2 - (x ^ 2 + y ^ 2))) *
      (1 - ratio R d α β x y) := by
  unfold value ratio
  rw [show ∀ a b : ℝ, a * (1 - b) = a - a * b by intro a b; ring]
  rw [← exp_add]
  congr 2
  ring

/-- A bounded fast fraction gives both a necessary and a sufficient radial test,
with gap -log (1 - q) / α in squared radius. -/
theorem radial_bracket (hα : 0 < α) (hq : q < 1) (hf : ratio R d α β x y ≤ q) :
    (hit R d α β x y → R ^ 2 + log (1 - q) / α ≤ x ^ 2 + y ^ 2) ∧
    (R ^ 2 ≤ x ^ 2 + y ^ 2 → hit R d α β x y) := by
  have hp := sub_pos.mpr hq
  have hv := exp_pos (α * (R ^ 2 - (x ^ 2 + y ^ 2)))
  have hn := sub_pos.mpr (hf.trans_lt hq)
  refine ⟨?_, ?_⟩
  · intro hh
    have h := (mul_le_mul_of_nonneg_left (show 1 - q ≤ 1 - ratio R d α β x y by linarith)
      hv.le).trans (value_eq ▸ hh.2)
    have h' : exp (α * (R ^ 2 - (x ^ 2 + y ^ 2)) + log (1 - q)) ≤ exp 0 := by
      simpa only [exp_add, exp_log hp, exp_zero] using h
    have he := exp_le_exp.mp h'
    apply sub_nonpos.mp
    rw [show R ^ 2 + log (1 - q) / α - (x ^ 2 + y ^ 2) =
      (α * (R ^ 2 - (x ^ 2 + y ^ 2)) + log (1 - q)) / α by
      field_simp; ring]
    exact div_nonpos_of_nonpos_of_nonneg he hα.le
  · intro hr
    rw [hit, value_eq]
    refine ⟨mul_pos hv hn, ?_⟩
    have ha : exp (α * (R ^ 2 - (x ^ 2 + y ^ 2))) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hα.le (sub_nonpos.mpr hr))
    have hb : 0 < ratio R d α β x y := exp_pos _
    exact (mul_le_mul_of_nonneg_right ha hn.le).trans (by simp; linarith)

/-- First eligible hit tests for an arbitrary sampled path. The event inclusions
are pathwise, so the start and the letter law may depend on the row. -/
theorem passage_bracket (hα : 0 < α) (hαβ : α ≤ β) (hg : 0 ≤ g)
    (hb : β ≤ (β - α) * g) (hgR : g ≤ R) (hq : q < 1) (hf : ratio R d α β g 0 ≤ q)
    (X : ℕ → ℝ × ℝ) (N : ℕ) :
    ((∃ j ≤ N, R ^ 2 ≤ (X j).1 ^ 2 + (X j).2 ^ 2) →
      ∃ j ≤ N, outer R d α β g (X j).1 (X j).2) ∧
    ((∃ j ≤ N, outer R d α β g (X j).1 (X j).2) →
      ∃ j ≤ N, R ^ 2 + log (1 - q) / α ≤ (X j).1 ^ 2 + (X j).2 ^ 2) := by
  have guard (j : ℕ) (hj : g ^ 2 ≤ (X j).1 ^ 2 + (X j).2 ^ 2) :
      ratio R d α β (X j).1 (X j).2 ≤ q := by
    let r := √((X j).1 ^ 2 + (X j).2 ^ 2)
    have ht : (X j).1 ^ 2 + (X j).2 ^ 2 = r ^ 2 :=
      (sq_sqrt (by positivity)).symm
    have hgr : g ≤ r := by rw [← sqrt_sq hg]; exact sqrt_le_sqrt hj
    exact (ratio_le hαβ (hα.le.trans hαβ) hg hgr hb ht).trans hf
  constructor
  · rintro ⟨j, hj, hR⟩
    have ht := (pow_le_pow_left₀ hg hgR 2).trans hR
    exact ⟨j, hj, ht, (radial_bracket hα hq (guard j ht)).2 hR⟩
  · rintro ⟨j, hj, ht, hv⟩
    exact ⟨j, hj, (radial_bracket hα hq (guard j ht)).1 hv⟩

/-- Clipping to a feasible interval of ratios clamps the optimal ratio to that
interval. When the clamped ratio is attained, every other ratio loses strictly. -/
theorem clipped_coord {a b h k κ : ℝ} (hα : 0 < α) (hκ : κ ∈ Ioo (0 : ℝ) 1)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hne : h ≠ k)
    (hl : a ≤ h) (hu : h ≤ b) (hclip : k = max a (min κ b)) :
    SignedCap.coord R d α κ h < SignedCap.coord R d α κ k := by
  have hsign : (κ - k) * (h - k) ≤ 0 := by
    rcases le_total κ a with ha | ha
    · have hka : k = a := by rw [hclip, max_eq_left ((min_le_left _ _).trans ha)]
      rw [hka]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_nonneg.mpr hl)
    · rcases le_total b κ with hb | hb
      · have hkb : k = b := by rw [hclip, min_eq_right hb, max_eq_right (hl.trans hu)]
        rw [hkb]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr hu)
      · rw [hclip, min_eq_left hb, max_eq_right ha, sub_self, zero_mul]
  have ht := SignedCap.coord_tangent (R := R) (d := d) hα hκ hh hk hne
  have hd : 0 ≤ 2 * α * k * (1 - k) := by
    have hp := hk.1
    have hu := sub_pos.mpr hk.2
    positivity
  linarith only [ht, div_nonpos_of_nonpos_of_nonneg hsign hd]

end TDCSG.Smoothing.OuterEntry
