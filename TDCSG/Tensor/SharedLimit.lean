/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SharedSum

/-!
# Asymptotic cost of a common wire profile
-/

@[expose] public section

open Filter Topology Real

namespace TDCSG.Tensor

noncomputable section

variable {G K P R : Type*} (q : G → K) (D : K → Type*)

/-- A tensor power groups the copies at each occurrence. -/
theorem shared_power [Field R] (n : ℕ) (u : ∀ x, Fin n → D (q x)) :
    shared R q (fun i ↦ Fin n → D i) u =
      ∏ j, shared R q D (fun x ↦ u x j) := by
  classical
  by_cases h : ∀ j, ∃ d : ∀ i, D i, ∀ x, d (q x) = u x j
  · have hcopy := h
    choose d hd using hcopy
    have hh : ∃ v : ∀ i, Fin n → D i, ∀ x, v (q x) = u x :=
      ⟨fun i j ↦ d j i, fun x ↦ funext fun j ↦ hd j x⟩
    simp [shared, hh, h]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have hn : ¬∃ v : ∀ i, Fin n → D i, ∀ x, v (q x) = u x := by
      rintro ⟨v,hv⟩
      obtain ⟨x,hx⟩ := hj (fun i ↦ v i j)
      exact hx (congrFun (hv x) j)
    rw [shared, ite_eq_right hn]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right (by simpa using hj)

variable [Fintype G] [Finite K] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

theorem cutValue_shared_power [Field R] (z : G → ℂ) (n : ℕ) :
    cutValue z (shared R q (fun i ↦ Fin n → D i)) =
      n * cutValue z (shared R q D) := by
  let := Fintype.ofFinite K
  refine (cutValue_shared R z q (fun i ↦ Fin n → D i)).trans ?_
  rw [cutValue_shared, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb_pow]
  ring

/-- With a common upper profile the logarithmic overhead is negligible per copy.
Both the wire profile and the number of summands may vary with the exponent. -/
theorem common_profile_bound
    {F I J : ℕ → Type*} [∀ n, Fintype (F n)] [∀ n, Fintype (I n)]
    [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    {p : ∀ n, F n → I n} {L : ∀ n, I n → Type*}
    [∀ n i, Fintype (L n i)] [∀ n i, Nonempty (L n i)]
    {a : ∀ n, F n → P} {c : G → P} {Z : ∀ n, (∀ x, Fin n → D (q x)) → ℝ}
    {b d : ℕ → ℕ} {ε : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hε : ∀ n, 0 ≤ ε n)
    (hb : Tendsto (fun n ↦ (b n : ℝ) / d n) atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0))
    (hj : Tendsto (fun n ↦ logb 2 (Fintype.card (J n)) / n) atTop (𝓝 0))
    (ha : ∀ n, Approx q (fun i ↦ Fin n → D i) (Z n) (b n) (d n) (ε n))
    (hw : ∀ n, Covered (J n) (a n) (p n) (L n) c (Z n))
    (z : P → ℂ) (x y : ∀ n, I n → ℂ)
    (hs : ∀ n i, sites (z ∘ a n) (p n) i = {x n i, y n i})
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * (cutValue (z ∘ c) (shared ℝ q D) - η) ≤
      ∑ i, dist (x n i) (y n i) * logb 2 (Fintype.card (L n i)) := by
  let W := delta (Finset.univ.image (z ∘ c))
  let ρ (n : ℕ) := retained (b n) (d n) (ε n)
  have hρ : Tendsto ρ atTop (𝓝 1) := tendsto_retained hd hε hb he
  have ht : Tendsto (fun n ↦ W * (logb 2 (Fintype.card (J n)) / n -
      logb 2 (ρ n) / n)) atTop (𝓝 0) := by
    simpa using (hj.sub ((hρ.logb (b := 2) (by simp)).div_atTop
      tendsto_natCast_atTop_atTop)).const_mul W
  filter_upwards [hρ.eventually (lt_mem_nhds zero_lt_one),
    he.eventually (gt_mem_nhds zero_lt_one), ht.eventually (gt_mem_nhds hη),
    eventually_gt_atTop 0] with n hr he' ht' hn
  have hu := (ha n).cutValue_le (hw n) (hd n) (hε n) he' hr z
  rw [cutValue_shared_power, cutValue_shared ℂ] at hu
  simp only [hs, delta_pair] at hu
  change W * (logb 2 (Fintype.card (J n)) / n - logb 2 (ρ n) / n) < η at ht'
  rw [← sub_div, ← logb_div (by positivity) (show ρ n ≠ 0 from ne_of_gt hr),
    ← mul_div_assoc, div_lt_iff₀ (by positivity)] at ht'
  change _ ≤ _ + W * logb 2 (Fintype.card (J n) / ρ n) at hu
  linarith

end

end TDCSG.Tensor
