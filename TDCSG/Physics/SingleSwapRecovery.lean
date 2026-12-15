/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PairedLossRecovery
import Mathlib.Tactic

/-! # Row-dependent amplitudes on reflected supports -/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate
open TDCSG.Physics.LossCirculation (lossBranch)
open TDCSG.Physics.RouteOverlap (write)

namespace TDCSG.Physics.PairedLoss

variable {X Y I E : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype E]
  [DecidableEq I] [DecidableEq Y] [Nonempty I]

omit [Fintype Y] [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq Y] [Nonempty I] in
private theorem partition_mul (lost : X → Bool) (kept : X → Y) (A : Matrix X I ℂ) (b : Bool) :
    lossBranch lost kept b * A =
      write kept * Matrix.of (fun x i ↦ if lost x = b then A x i else 0) := by
  classical
  ext y i
  simp only [Matrix.mul_apply, Matrix.of_apply, RouteOverlap.write_apply, lossBranch]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : lost x = b <;> simp [hx]

omit [Fintype E] in
/-- The owner assigns each used physical row to a single logical column.
Reflection preserves both the owner and the amplitude. Each lost label carries
half the squared norm of each column. -/
theorem exact_of_weighted_reflection (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (inject : Function.Injective (kept false))
    (owner : X → Option I) (invariant : ∀ x, owner (R x) = owner x)
    (weight : X → ℂ) (hweight : ∀ x, weight (R x) = weight x)
    (balanced : ∀ b i,
      (∑ x ∈ Finset.univ.filter (fun x ↦ lost false x = b ∧ owner x = some i),
        conj (weight x) * weight x) = 1 / 2)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix X I ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  let A : Matrix X I ℂ := Matrix.of fun x i ↦ if owner x = some i then weight x else 0
  let U (b : Bool) : Matrix X I ℂ :=
    Matrix.of fun x i ↦ if lost false x = b ∧ owner x = some i then weight x else 0
  have hGram (b c : Bool) :
      (U b)ᴴ * U c = if b = c then (1 / 2 : ℂ) • 1 else 0 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : b = c ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h
      have heq (x : X) : conj (U b x i) * U b x i =
          if lost false x = b ∧ owner x = some i then conj (weight x) * weight x else 0 := by
        by_cases hx : lost false x = b ∧ owner x = some i <;> simp [U, hx]
      simp only [Matrix.conjTranspose_apply, eq_self, ite_true, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_one]
      change (∑ x, conj (U b x i) * U b x i) = _
      simp only [heq]
      rw [← Finset.sum_filter]
      exact balanced b i
    · have hzero (x : X) : conj (U b x i) * U c x j = 0 := by
        by_cases hb : lost false x = b ∧ owner x = some i
        · have hc : ¬ (lost false x = c ∧ owner x = some j) := fun hc ↦
            h ⟨hb.1.symm.trans hc.1, Option.some.inj (hb.2.symm.trans hc.2)⟩
          simp [U, hc]
        · simp [U, hb]
      change (∑ x, conj (U b x i) * U c x j) = _
      simp only [hzero, Finset.sum_const_zero]
      by_cases hbc : b = c
      · have hij : i ≠ j := fun h' ↦ h ⟨hbc, h'⟩
        simp [hbc, hij]
      · simp [hbc]
  have hA : A = U false + U true := by
    ext x i
    cases hx : lost false x <;> simp [A, U, hx]
  have hIso : Aᴴ * A = 1 := by
    rw [hA, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp [hGram, ← add_smul]
    norm_num
  let w : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  have hw : conj w * w = (1 / 2 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ))
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa [w] using h
  have hwn : w ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hw
    norm_num at hw
  let V (b : Bool) := w⁻¹ • (write (kept false) * U b)
  have hV (b c : Bool) : (V b)ᴴ * V c = if b = c then 1 else 0 := by
    have hcoef : star (w⁻¹) * w⁻¹ = 2 := by
      change conj w⁻¹ * w⁻¹ = 2
      rw [map_inv₀, ← mul_inv, hw]
      norm_num
    change (w⁻¹ • (write (kept false) * U b))ᴴ * (w⁻¹ • (write (kept false) * U c)) = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hcoef, Matrix.mul_assoc (U b)ᴴ,
      ← Matrix.mul_assoc (write (kept false))ᴴ, RouteOverlap.write_gram _ inject,
      Matrix.one_mul, hGram]
    split_ifs <;> norm_num [smul_smul]
  have hpack (r b : Bool) : lossBranch (lost r) (kept r) b * A = w • V b := by
    change _ = w • (w⁻¹ • (write (kept false) * U b))
    rw [smul_inv_smul₀ hwn]
    let rev : X ≃ X := ⟨R, R, hR, hR⟩
    cases r
    · rw [partition_mul]
      congr 1
      ext x i
      by_cases hx : lost false x = b <;> simp [A, U, hx]
    · ext y i
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv rev _ _ fun x ↦ ?_
      simp only [lossBranch, Matrix.of_apply, RouteOverlap.write_apply, U, A]
      have hrev : rev x = R x := rfl
      have hl : lost false (R x) = lost true x := by simpa only [hR x] using (transpose (R x)).symm
      have hk : kept false (R x) = kept true x := by simpa only [hR x] using (reflect (R x)).symm
      simp only [hrev, hl, hk, invariant, hweight]
      by_cases h₁ : lost true x = b <;> by_cases h₂ : kept true x = y <;> simp [h₁, h₂]
  obtain ⟨decode, hdecode, hexact⟩ :=
    exact_of_binary_images lost kept A V hV w (by rw [mul_comm, hw]) hpack a ha
  exact ⟨A, hIso, decode, hdecode, hexact⟩

/-- The row-weighted construction also works inside a larger register of physical
rows with any finite erased alphabet containing the two selected labels. -/
theorem exact_of_weighted_rows {C : Type*} [Fintype C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C ↪ X)
    (flag : Bool → C → Bool) (tag : Bool ↪ E)
    (htags : ∀ r x, lost r (ι x) = tag (flag r x))
    (R : C → C) (hR : Function.Involutive R)
    (transpose : ∀ x, flag true (R x) = flag false x)
    (reflect : ∀ x, kept true (ι (R x)) = kept false (ι x))
    (inject : Function.Injective (kept false ∘ ι))
    (owner : C → Option I) (invariant : ∀ x, owner (R x) = owner x)
    (weight : C → ℂ) (hweight : ∀ x, weight (R x) = weight x)
    (balanced : ∀ b i,
      (∑ x ∈ Finset.univ.filter (fun x ↦ flag false x = b ∧ owner x = some i),
        conj (weight x) * weight x) = 1 / 2)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix X I ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  obtain ⟨A, hA, decode, hdecode, hexact⟩ := exact_of_weighted_reflection flag
    (fun r x ↦ kept r (ι x)) R hR transpose reflect inject owner invariant weight hweight
    balanced a ha
  refine ⟨write ι * A, ?_, decode, hdecode, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (write ι)ᴴ,
      RouteOverlap.write_gram _ ι.injective, Matrix.one_mul, hA]
  · have hrenamed := exact_of_rename_loss flag (fun r x ↦ kept r (ι x)) tag tag.injective a
      (fun _ : Unit ↦ A) decode hexact
    exact (exact_extend_iff lost kept ι a (fun _ : Unit ↦ A) decode).mpr
      (by simpa only [htags] using hrenamed)

/-- Nonnegative rational masses give row amplitudes by taking square roots.
The balance conditions can be checked with rational arithmetic. -/
theorem exact_of_rational_mass_rows {C : Type*} [Fintype C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C ↪ X)
    (flag : Bool → C → Bool) (tag : Bool ↪ E)
    (htags : ∀ r x, lost r (ι x) = tag (flag r x))
    (R : C → C) (hR : Function.Involutive R)
    (transpose : ∀ x, flag true (R x) = flag false x)
    (reflect : ∀ x, kept true (ι (R x)) = kept false (ι x))
    (inject : Function.Injective (kept false ∘ ι))
    (owner : C → Option I) (invariant : ∀ x, owner (R x) = owner x)
    (mass : C → ℚ) (nonneg : ∀ x, 0 ≤ mass x) (hmass : ∀ x, mass (R x) = mass x)
    (balanced : ∀ b i,
      (∑ x ∈ Finset.univ.filter (fun x ↦ flag false x = b ∧ owner x = some i),
        mass x) = 1 / 2)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix X I ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  let weight (x : C) : ℂ := (Real.sqrt (mass x : ℝ) : ℝ)
  have hweight (x : C) : conj (weight x) * weight x = (mass x : ℂ) := by
    have hre : 0 ≤ (mass x : ℝ) := by exact_mod_cast nonneg x
    simpa [weight] using congrArg (fun v : ℝ ↦ (v : ℂ)) (Real.mul_self_sqrt hre)
  apply exact_of_weighted_rows lost kept ι flag tag htags R hR transpose reflect inject
    owner invariant weight (fun x ↦ by simp [weight, hmass]) _ a ha
  intro b i
  simpa [hweight, Rat.cast_sum] using congrArg (fun v : ℚ ↦ (v : ℂ)) (balanced b i)

end TDCSG.Physics.PairedLoss
