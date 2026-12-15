/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PairedLoss
import Mathlib.Tactic

/-! # Exact recovery on reflected supports with balanced lost fibres -/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate
open TDCSG.Physics.LossCirculation (lossBranch)
open TDCSG.Physics.RouteOverlap (write)

namespace TDCSG.Physics.PairedLoss

variable {X Y I E : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype E]
  [DecidableEq I] [DecidableEq Y] [Nonempty I]

omit [Fintype E] in
/-- Orthogonal isometric receiver images of the two erased labels can be
decoded coherently after either route. -/
theorem exact_of_binary_images
    (lost : Bool → X → Bool) (kept : Bool → X → Y) (A : Matrix X I ℂ)
    (V : Bool → Matrix Y I ℂ)
    (hV : ∀ b c, (V b)ᴴ * V c = if b = c then 1 else 0)
    (w : ℂ) (hw : w * conj w = (1 / 2 : ℂ))
    (hpack : ∀ r b, lossBranch (lost r) (kept r) b * A = w • V b)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
        CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  let S : Matrix Y Y ℂ := ∑ b, V b * (V b)ᴴ
  let Q := 1 - S
  have hS (b : Bool) : S * V b = V b := by
    simp only [S, Matrix.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_eq_single b]
    · simp [hV]
    · intro k _ hk
      simp [hV, hk]
    · simp
  have hSS : S * S = S := by
    change S * (∑ b, V b * (V b)ᴴ) = ∑ b, V b * (V b)ᴴ
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun b _ ↦ by rw [← Matrix.mul_assoc, hS])
  have hQ : Qᴴ = Q := by simp [Q, S, Matrix.conjTranspose_mul]
  have hQQ : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hSS]
  have hQV (b : Bool) : Q * V b = 0 := by simp [Q, Matrix.sub_mul, hS]
  let B (y : Y) : Matrix I Y ℂ := Matrix.single (Classical.arbitrary I) y 1
  let decode : Bool ⊕ Y → Matrix I Y ℂ := Sum.elim (fun b ↦ (V b)ᴴ) (fun y ↦ B y * Q)
  have hB : (∑ y, (B y)ᴴ * B y) = 1 := by
    simpa [B, Matrix.conjTranspose_single, Matrix.single_mul_single_same] using
      (Matrix.sum_single_one (m := Y) (α := ℂ))
  refine ⟨decode, ?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    change (∑ b, ((V b)ᴴ)ᴴ * (V b)ᴴ) + (∑ y, (B y * Q)ᴴ * (B y * Q)) = 1
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hQ]
    have hrest : (∑ y, (Q * (B y)ᴴ) * (B y * Q)) = Q := by
      calc
        _ = Q * (∑ y, (B y)ᴴ * B y) * Q := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = Q := by rw [hB, Matrix.mul_one, hQQ]
    rw [hrest]
    change S + (1 - S) = 1
    abel
  · have hbranch (d : Bool ⊕ Y) (r b : Bool) :
        decode d * (a r • lossBranch (lost r) (kept r) b) * A =
          if d = Sum.inl b then (a r * w) • 1 else 0 := by
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, hpack, smul_smul]
      cases d with
      | inl k =>
        change (a r * w) • ((V k)ᴴ * V b) = _
        by_cases hk : k = b <;> simp [hV, hk]
      | inr y =>
        change (a r * w) • ((B y * Q) * V b) = _
        simp [Matrix.mul_assoc, hQV]
    intro i j u v
    let term (d : Bool ⊕ Y) (r b : Bool) :=
      let M : Matrix I I ℂ := if d = Sum.inl b then (a r * w) • 1 else 0
      M i j * conj (M u v)
    have hsum (r b : Bool) : (∑ d, term d r b) =
        if i = j ∧ u = v then a r * conj (a r) * (1 / 2) else 0 := by
      rw [Finset.sum_eq_single (Sum.inl b)]
      · by_cases hij : i = j
        · by_cases huv : u = v
          · simp only [term, eq_self, ite_true, Matrix.smul_apply, Matrix.one_apply, hij, huv,
              smul_eq_mul, mul_one, map_mul, and_self]
            rw [← hw]
            ring
          · simp [term, huv]
        · simp [term, hij]
      · intro d _ hd
        simp [term, hd]
      · simp
    calc
      _ = ∑ d, ∑ r, ∑ b, term d r b := by
        simp only [Fintype.sum_prod_type, Fintype.sum_unique, hbranch, term]
      _ = ∑ r, ∑ b, ∑ d, term d r b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun r _ ↦ Finset.sum_comm)
      _ = _ := by
        simp only [hsum]
        split_ifs
        · simp only [Fintype.sum_bool]
          have ha' : a true * conj (a true) + a false * conj (a false) = 1 := by
            simpa [Fintype.sum_bool] using ha
          linear_combination ha'
        · simp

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
Reflection preserves its owner, and each lost label carries half the
squared norm of each column. -/
theorem exact_of_balanced_reflection (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (inject : Function.Injective (kept false))
    (owner : X → Option I) (invariant : ∀ x, owner (R x) = owner x)
    (weight : I → ℂ)
    (balanced : ∀ b i,
      ((Finset.univ.filter fun x ↦ lost false x = b ∧ owner x = some i).card : ℂ) *
        (conj (weight i) * weight i) = 1 / 2)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix X I ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  let A : Matrix X I ℂ := Matrix.of fun x i ↦ if owner x = some i then weight i else 0
  let U (b : Bool) : Matrix X I ℂ :=
    Matrix.of fun x i ↦ if lost false x = b ∧ owner x = some i then weight i else 0
  have hGram (b c : Bool) :
      (U b)ᴴ * U c = if b = c then (1 / 2 : ℂ) • 1 else 0 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases h : b = c ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h
      have heq (x : X) : conj (U b x i) * U b x i =
          if lost false x = b ∧ owner x = some i then conj (weight i) * weight i else 0 := by
        by_cases hx : lost false x = b ∧ owner x = some i <;> simp [U, hx]
      simp only [Matrix.conjTranspose_apply, eq_self, ite_true, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_one]
      change (∑ x, conj (U b x i) * U b x i) = _
      simp only [heq]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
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
      simp only [hrev, hl, hk, invariant]
      by_cases h₁ : lost true x = b <;> by_cases h₂ : kept true x = y <;> simp [h₁, h₂]
  obtain ⟨decode, hdecode, hexact⟩ :=
    exact_of_binary_images lost kept A V hV w (by rw [mul_comm, hw]) hpack a ha
  exact ⟨A, hIso, decode, hdecode, hexact⟩

omit [Fintype I] [DecidableEq Y] [Nonempty I] in
/-- Injectively renaming the erased labels adds only zero noise branches. -/
theorem exact_of_rename_loss {P D : Type*} [Fintype P] [Fintype D]
    (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (tag : Bool → E) (htag : Function.Injective tag) (a : Bool → ℂ)
    (encode : P → Matrix X I ℂ) (decode : D → Matrix I Y ℂ)
    (h : CrossCell.Exact lost kept a encode decode) :
    CrossCell.Exact (fun r x ↦ tag (lost r x)) kept a encode decode := by
  classical
  have hbranch (r b : Bool) :
      lossBranch (fun x ↦ tag (lost r x)) (kept r) (tag b) =
        lossBranch (lost r) (kept r) b := by
    ext y x
    simp [lossBranch, htag.eq_iff]
  have hzero (r : Bool) (e : E) (he : e ∉ Finset.univ.image tag) :
      lossBranch (fun x ↦ tag (lost r x)) (kept r) e = 0 := by
    ext y x
    have hne : tag (lost r x) ≠ e :=
      fun h ↦ he (Finset.mem_image.mpr ⟨lost r x, Finset.mem_univ _, h⟩)
    simp [lossBranch, hne]
  intro i j u v
  rw [← h i j u v]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image tag))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ htag h)]
    simp only [hbranch]
  · intro e _ he
    simp [hzero r e he]

omit [Fintype I] [DecidableEq Y] [Nonempty I] in
/-- Writing encoder columns into the full register factors the exactness
test through the corresponding restriction of the route data. -/
theorem exact_extend_iff {C P D : Type*} [Fintype C] [Fintype P] [Fintype D]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C → X) (a : Bool → ℂ)
    (encode : P → Matrix C I ℂ) (decode : D → Matrix I Y ℂ) :
    CrossCell.Exact lost kept a (fun p ↦ write ι * encode p) decode ↔
      CrossCell.Exact (fun r x ↦ lost r (ι x)) (fun r x ↦ kept r (ι x)) a encode decode := by
  have hmul (r : Bool) (e : E) (p : P) :
      lossBranch (lost r) (kept r) e * (write ι * encode p) =
        lossBranch (lost r ∘ ι) (kept r ∘ ι) e * encode p := by
    rw [← Matrix.mul_assoc, CrossCell.lossBranch_mul_write]
  simp only [CrossCell.Exact, Matrix.mul_assoc, Matrix.smul_mul, hmul, Function.comp_def]

/-- The balanced construction also works inside a larger register of physical
rows with any finite erased alphabet containing the two selected labels. -/
theorem exact_of_balanced_rows {C : Type*} [Fintype C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C ↪ X)
    (flag : Bool → C → Bool) (tag : Bool ↪ E)
    (htags : ∀ r x, lost r (ι x) = tag (flag r x))
    (R : C → C) (hR : Function.Involutive R)
    (transpose : ∀ x, flag true (R x) = flag false x)
    (reflect : ∀ x, kept true (ι (R x)) = kept false (ι x))
    (inject : Function.Injective (kept false ∘ ι))
    (owner : C → Option I) (invariant : ∀ x, owner (R x) = owner x)
    (weight : I → ℂ)
    (balanced : ∀ b i,
      ((Finset.univ.filter fun x ↦ flag false x = b ∧ owner x = some i).card : ℂ) *
        (conj (weight i) * weight i) = 1 / 2)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix X I ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Y → Matrix I Y ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  obtain ⟨A, hA, decode, hdecode, hexact⟩ := exact_of_balanced_reflection flag
    (fun r x ↦ kept r (ι x)) R hR transpose reflect inject owner invariant weight balanced a ha
  refine ⟨write ι * A, ?_, decode, hdecode, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (write ι)ᴴ,
      RouteOverlap.write_gram _ ι.injective, Matrix.one_mul, hA]
  · have hrenamed := exact_of_rename_loss flag (fun r x ↦ kept r (ι x)) tag tag.injective a
      (fun _ : Unit ↦ A) decode hexact
    exact (exact_extend_iff lost kept ι a (fun _ : Unit ↦ A) decode).mpr
      (by simpa only [htags] using hrenamed)

end TDCSG.Physics.PairedLoss
