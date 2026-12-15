/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RouteOverlap

/-!
# Two-cycle overlaps

A full overlap given by an involution is a direct sum of fixed rows and
transpositions. The exact hidden dimension is the number of orbits.
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.RouteOverlap

variable {X Y I P D J : Type*} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I] [Fintype P] [Fintype D] [Fintype J]

omit [DecidableEq Y] in
/-- The rank of either sign of a two-cycle overlap shifted by the identity
is at most the number of supplied orbit representatives. -/
theorem rank_shift_le_of_involution (kept : Bool → X → Y)
    (hk : Function.Injective (kept true)) (f : X → X) (hf : Function.Involutive f)
    (halign : ∀ x, kept false x = kept true (f x))
    (label : X → J) (rep : J → X) (hrep : ∀ x, rep (label x) = x ∨ rep (label x) = f x)
    (s : ℂ) (hs : s * s = 1) :
    (1 + s • overlap kept).rank ≤ Fintype.card J := by
  classical
  let T := overlap kept
  let U : Matrix X X ℂ := 1 + s • T
  let B : Matrix X J ℂ := Matrix.of fun x j ↦
    if label x = j then (if rep j = x then 1 else s) else 0
  have hU (x y : X) : U x y = (if x = y then 1 else 0) + s * (if f x = y then 1 else 0) := by
    have hm : kept false x = kept true y ↔ f x = y := ⟨fun h ↦ hk ((halign x).symm.trans h),
      fun h ↦ (halign x).trans (congrArg (kept true) h)⟩
    simp [U, T, Matrix.one_apply, overlap_apply, hm]
  have hfactor : U = B * U.submatrix rep id := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (label x)]
    · simp only [B, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      by_cases hx : rep (label x) = x
      · simp [hx]
      · have hfx := (hrep x).resolve_left hx
        have hne : f x ≠ x := fun he ↦ hx (hfx.trans he)
        simp only [hfx, hne, ↓reduceIte, hU, hf x]
        split_ifs <;> simp [hs, add_comm, mul_add]
    · intro j _ hj
      simp [B, Ne.symm hj]
    · simp
  change U.rank ≤ Fintype.card J
  rw [hfactor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

omit [DecidableEq X] in
/-- The involution bound applies to arbitrary mixed encoders and
trace-preserving decoders. -/
theorem card_le_of_involution (kept : Bool → X → Y) (hk : ∀ r, Function.Injective (kept r))
    (f : X → X) (hf : Function.Involutive f) (halign : ∀ x, kept false x = kept true (f x))
    (label : X → J) (rep : J → X) (hrep : ∀ x, rep (label x) = x ∨ rep (label x) = f x)
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix X I ℂ) (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Y ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact kept a encode decode) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  obtain ⟨p, hp⟩ := present
  obtain ⟨c, z, hc, hA, hT⟩ := compression_of_exact kept hk a ha encode decode complete h p hp
  apply (card_le_max_rank (encode p) (overlap kept) hc hA hT).trans
  apply max_le
  · simpa using
      rank_shift_le_of_involution kept (hk true) f hf halign label rep hrep 1 (by norm_num)
  · simpa [sub_eq_add_neg] using
      rank_shift_le_of_involution kept (hk true) f hf halign label rep hrep (-1) (by norm_num)

omit [DecidableEq X] [DecidableEq Y] in
/-- If both packed images agree on an isometric encoder, the shared image
has an adjoint decoder. The equality holds for every logical matrix. -/
theorem decoded_of_same_image (kept : Bool → X → Y) (hk : Function.Injective (kept false))
    (A : Matrix X I ℂ) (hA : Aᴴ * A = 1)
    (hagree : write (kept true) * A = write (kept false) * A)
    (a : Bool → ℂ) (ha : ∑ r, star (a r) * a r = 1) (ρ : Matrix I I ℂ) :
    let V := write (kept false) * A
    Vᴴ * (∑ r, (a r • (write (kept r) * A)) * ρ *
        (a r • (write (kept r) * A))ᴴ) * V = ρ := by
  classical
  let V := write (kept false) * A
  change Vᴴ * (∑ r, (a r • (write (kept r) * A)) * ρ *
    (a r • (write (kept r) * A))ᴴ) * V = ρ
  have hv (r : Bool) : write (kept r) * A = V := by
    cases r with
    | false => rfl
    | true => exact hagree
  have hV : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((write (kept false))ᴴ), write_gram _ hk,
      Matrix.one_mul, hA]
  simp only [hv, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.sum_smul, ha, one_smul]
  calc
    _ = (Vᴴ * V) * ρ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hV, Matrix.one_mul, Matrix.mul_one]

end TDCSG.Physics.RouteOverlap
