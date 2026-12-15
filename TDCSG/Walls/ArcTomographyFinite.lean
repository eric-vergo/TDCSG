/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ArcTomography
import Mathlib.Order.Prod.Lex.Basic

/-!
# Stability for finitely many offsets at a given radius

Choose an extreme mask centre and an extreme offset in the same order.
Their sum has only one representation. After bounding and removing that
coefficient, the error at most doubles.
-/

public section

open Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel

namespace TDCSG.Walls.ArcTomography

local notation "R" => criticalRadius 5

variable {F A : Finset ℂ} {d : ℂ → ℂ} {ε : ℝ}

private theorem exists_single_term (ha : A.Nonempty) (hf : F.Nonempty)
    (hd : Function.support d ⊆ F) :
    ∃ y ∈ F, ∃ a ∈ A, ∑ b ∈ A, d (y + a - b) = d y := by
  let key (x : ℂ) := toLex (x.re, x.im)
  obtain ⟨a, hA, hmax⟩ := A.exists_max_image key ha
  obtain ⟨y, hF, hy⟩ := F.exists_max_image key hf
  refine ⟨y, hF, a, hA, ?_⟩
  rw [Finset.sum_eq_single a, add_sub_cancel_right]
  · intro b hb hba
    by_contra hn
    have h₁ := Prod.Lex.toLex_le_toLex.mp (hmax b hb)
    have h₂ := Prod.Lex.toLex_le_toLex.mp (hy _ (hd hn))
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im] at h₁ h₂
    rcases h₁ with h₁ | ⟨hre, h₁⟩ <;> rcases h₂ with h₂ | ⟨he, h₂⟩
    · linarith
    · linarith
    · linarith
    · exact hba (Complex.ext hre (h₁.antisymm (by linarith)))
  · exact fun h ↦ (h hA).elim

/-- Any nonempty finite mask gives a coefficient estimate depending only on
the size of a finite set containing the support. -/
theorem finite_mask_bound (ha : A.Nonempty) (hd : Function.support d ⊆ F)
    (hε : 0 ≤ ε) (h : ∀ z, ‖∑ a ∈ A, d (z - a)‖ ≤ ε) :
    ∀ z, 2 * ‖d z‖ ≤ 2 ^ F.card * ε := by
  classical
  induction F using Finset.strongInductionOn generalizing d ε with
  | _ F ih =>
    intro z
    by_cases hz : d z = 0
    · rw [hz, norm_zero, mul_zero]
      positivity
    obtain ⟨y, hy, a, _, he⟩ := exists_single_term ha ⟨z, hd hz⟩ hd
    have hy' : ‖d y‖ ≤ ε := he ▸ h (y + a)
    rw [← Finset.card_erase_add_one hy, pow_succ]
    by_cases hzy : z = y
    · rw [hzy, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hy' (by norm_num : (0 : ℝ) ≤ 2)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    let e (x : ℂ) := d x - if x = y then d y else 0
    have he' : Function.support e ⊆ ↑(F.erase y) := by
      intro x hx
      have hxy : x ≠ y := fun hxy ↦ hx (by simp [e, hxy])
      exact Finset.mem_erase.mpr ⟨hxy, hd (show d x ≠ 0 by simpa [e, hxy] using hx)⟩
    have hb (w : ℂ) : ‖∑ b ∈ A, e (w - b)‖ ≤ 2 * ε := by
      have heq (b : ℂ) : w - b = y ↔ w - y = b := by
        rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add']
      simp only [e, Finset.sum_sub_distrib, heq, Finset.sum_ite_eq, two_mul]
      refine (norm_sub_le ..).trans (add_le_add (h w) ?_)
      split
      · exact hy'
      · simpa
    have hi := ih _ (Finset.erase_ssubset hy) he' (by positivity) hb z
    simpa only [e, hzy, ite_false, sub_zero, mul_assoc] using hi

variable {ι : Type*} {r : ι → ℝ} {δ c : ι → ℂ} {s : ℝ}

/-- At one selected radius there may be repeated rows. A finite set containing
the support of their total coefficients suffices for a uniform estimate. -/
theorem norm_slice_le (hr : ∀ i, R < r i) (hc : Summable c)
    {D : Set ℂ} (hd : Dense D) {g : ℂ → ℂ} (hg : Continuous g)
    (hfit : ∀ p ∈ D, ‖reading r δ c p - g p‖ ≤ ε) (hs : R < s)
    (hf : Function.support (slice r δ c s) ⊆ F) :
    ∀ z, ‖slice r δ c s z‖ ≤ 2 ^ F.card * ε := by
  obtain ⟨A, ha, h⟩ := exists_mask_bound (ι := ι) hs
  obtain ⟨p, hp⟩ := hd.nonempty
  have hε := (norm_nonneg _).trans (hfit p hp)
  intro z
  have hle := finite_mask_bound ha hf (by positivity) (h r δ c hr hc D hd g hg ε hfit) z
  rw [mul_left_comm] at hle
  exact le_of_mul_le_mul_left hle (by norm_num)

private theorem support_slice (r : ι → ℝ) (δ c : ι → ℂ) (s : ℝ) :
    Function.support (slice r δ c s) ⊆ δ '' {j | c j ≠ 0 ∧ r j = s} := by
  intro z hz
  by_contra hn
  apply hz
  have he (i : (fun i ↦ (r i, δ i)) ⁻¹' {(s, z)}) : c i = 0 := by
    have h : (r i, δ i) = (s, z) := i.property
    exact by_contra fun hi ↦ hn ⟨i, ⟨hi, (Prod.mk.inj h).1⟩, (Prod.mk.inj h).2⟩
  simp only [slice, he, tsum_zero]

/-- For distinct radius-offset pairs a uniform error `ε` against a continuous
background costs at most a factor of `2 ^ m` on a coefficient, where `m` counts
nonzero coefficients at its own radius. Other radii may have infinite support. -/
theorem norm_le_of_finite_radius (hr : ∀ i, R < r i)
    (hinj : Function.Injective (fun i ↦ (r i, δ i))) (hc : Summable c)
    {D : Set ℂ} (hd : Dense D) {g : ℂ → ℂ} (hg : Continuous g)
    (hfit : ∀ p ∈ D, ‖reading r δ c p - g p‖ ≤ ε)
    (i : ι) (hf : {j | c j ≠ 0 ∧ r j = r i}.Finite) :
    ‖c i‖ ≤ 2 ^ {j | c j ≠ 0 ∧ r j = r i}.ncard * ε := by
  obtain ⟨p, hp⟩ := hd.nonempty
  have hε := (norm_nonneg _).trans (hfit p hp)
  have hsub : Function.support (slice r δ c (r i)) ⊆ ↑(hf.image δ).toFinset := by
    simpa only [Finite.coe_toFinset] using support_slice r δ c (r i)
  have h := norm_slice_le hr hc hd hg hfit (hr i) hsub (δ i)
  rw [slice_eq hinj, ← ncard_eq_toFinset_card _ (hf.image δ)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (ncard_image_le hf)) hε)

/-- Exact identification for arbitrarily many radii with finite support at
each one. There is no uniform bound on the number of offsets. -/
theorem eq_zero_of_finite_slices (hr : ∀ i, R < r i)
    (hinj : Function.Injective (fun i ↦ (r i, δ i))) (hc : Summable c)
    (hf : ∀ s, {i | c i ≠ 0 ∧ r i = s}.Finite)
    (hz : ∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) :
    ∀ i, c i = 0 := by
  intro i
  have h := norm_le_of_finite_radius hr hinj hc dense_labels
    (g := fun _ ↦ 0) continuous_const (ε := 0) (by
      rintro _ ⟨a, ha, rfl⟩
      simp [hz a ha]) i (hf _)
  simpa using h

variable {S : ι → Set ℂ} {x u : ι → ℂ} {j : ι → Fin 5}

/-- A uniform bound on all internal single-site readings controls each
coefficient by the number of contributing charts at that radius. -/
theorem norm_le_of_finite_charts (hinj : Function.Injective S)
    (hr : ∀ i, R < r i) (hx : ∀ i, seedThreshold 5 (x i) ≤ r i)
    (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i))
    (hc : Summable c) (hb : ∀ p, ‖∑' i, (S i).indicator (fun _ ↦ c i) p‖ ≤ ε)
    (i : ι) (hf : {k | c k ≠ 0 ∧ r k = r i}.Finite) :
    ‖c i‖ ≤ 2 ^ {k | c k ≠ 0 ∧ r k = r i}.ncard * ε := by
  obtain ⟨G, hi, δ, hpair, h⟩ := exists_aligned_group hinj hr hx hS i
  have hG : {k : G | c k ≠ 0 ∧ r k = r i}.Finite :=
    hf.preimage Subtype.val_injective.injOn
  have hn : {k : G | c k ≠ 0 ∧ r k = r i}.ncard ≤ {k | c k ≠ 0 ∧ r k = r i}.ncard :=
    ncard_le_ncard_of_injOn Subtype.val (fun _ hk ↦ hk) Subtype.val_injective.injOn hf
  have hε := (norm_nonneg _).trans (hb 0)
  have hle := norm_le_of_finite_radius (fun k : G ↦ hr k) hpair (hc.subtype (· ∈ G))
    dense_labels (g := fun _ ↦ 0) continuous_const (ε := ε) (by
      rintro _ ⟨a, ha, rfl⟩
      rw [sub_zero]
      exact (congrArg norm (h c a ha)).le.trans (hb _)) ⟨i, hi⟩ hG
  exact hle.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hε)

/-- Distinct translated charts with finite support at each radius are
identified by their single-site readings. -/
theorem eq_zero_of_finite_charts (hinj : Function.Injective S)
    (hr : ∀ i, R < r i) (hx : ∀ i, seedThreshold 5 (x i) ≤ r i)
    (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i))
    (hc : Summable c) (hf : ∀ s, {i | c i ≠ 0 ∧ r i = s}.Finite)
    (hz : ∀ p, ∑' i, (S i).indicator (fun _ ↦ c i) p = 0) :
    ∀ i, c i = 0 := by
  intro i
  simpa using norm_le_of_finite_charts hinj hr hx hS hc (ε := 0)
    (fun p ↦ by rw [hz, norm_zero]) i (hf _)

end TDCSG.Walls.ArcTomography
