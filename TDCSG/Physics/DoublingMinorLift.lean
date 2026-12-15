/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DoublingMinor
import Mathlib.Tactic.Ring

/-!
# Lifting relations with a maximal minor

Border a maximal nonsingular minor by a row from the rational row span
and one more column. Expansion along the new column clears denominators
using only the determinant of the original minor.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.DoublingMinor

open Matrix Finset

variable {ι κ : Type*} {r p : ℕ} (M : Matrix ι κ ℤ)

private theorem injections (u : Fin r → ι) (x : Fin r → κ)
    (h : (M.submatrix u x).det ≠ 0) : Function.Injective u ∧ Function.Injective x := by
  constructor
  · intro i j hij
    by_contra hne
    apply h
    apply det_zero_of_row_eq hne
    funext k
    simp [hij]
  · intro i j hij
    by_contra hne
    apply h
    apply det_zero_of_column_eq hne
    intro k
    simp [hij]

private theorem maximal [Finite ι] :
    ∃ (r : ℕ) (u : Fin r ↪ ι) (x : Fin r ↪ κ), (M.submatrix u x).det ≠ 0 ∧
      ∀ (v : Fin (r + 1) → ι) (w : Fin (r + 1) → κ), (M.submatrix v w).det = 0 := by
  classical
  let := Fintype.ofFinite ι
  let P (n : ℕ) := ∃ (u : Fin n → ι) (x : Fin n → κ), (M.submatrix u x).det ≠ 0
  have hz : P 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  let r := Nat.findGreatest P (Fintype.card ι)
  obtain ⟨u, x, h⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card ι)) hz
  obtain ⟨hu, hx⟩ := injections M u x h
  refine ⟨r, ⟨u, hu⟩, ⟨x, hx⟩, h, ?_⟩
  intro v w
  by_contra hne
  have hb := Fintype.card_le_of_injective v (injections M v w hne).1
  rw [Fintype.card_fin] at hb
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self r) hb ⟨v, w, hne⟩

variable (u : Fin r → ι) (x : Fin r → κ)

private def border (v : κ → ℤ) (j : κ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ :=
  (Matrix.of (Fin.cons v (fun k => M (u k)))).submatrix id (Fin.cons (α := fun _ => κ) j x)

private theorem row_expansion (v : κ → ℤ) (j : κ) :
    (border M u x v j).det =
      ∑ l : Fin (r + 1), (-1) ^ l.val * v (Fin.cons (α := fun _ => κ) j x l) *
        (M.submatrix u ((Fin.cons (α := fun _ => κ) j x) ∘ l.succAbove)).det := by
  rw [det_succ_row_zero]
  apply sum_congr rfl
  intro l _
  have hs : (border M u x v j).submatrix Fin.succ l.succAbove =
      M.submatrix u ((Fin.cons (α := fun _ => κ) j x) ∘ l.succAbove) := by
    ext
    simp [border]
  rw [hs]
  rfl

private theorem span [Fintype ι]
    (hmax : ∀ (v : Fin (r + 1) → ι) (w : Fin (r + 1) → κ), (M.submatrix v w).det = 0)
    (y : ι → ℤ) (v : κ → ℤ) (hp : (p : ℤ) ≠ 0)
    (hy : ∀ j, ∑ i, y i * M i j = p * v j) (j : κ) : (border M u x v j).det = 0 := by
  have hz (i : ι) : (border M u x (M i) j).det = 0 := by
    have he : border M u x (M i) j =
        M.submatrix (Fin.cons i u) (Fin.cons (α := fun _ => κ) j x) := by
      ext k l
      cases k using Fin.cases <;> simp [border]
    rw [he, hmax]
  apply mul_left_cancel₀ hp
  rw [mul_zero, ← show ∑ i, y i * (border M u x (M i) j).det = 0 by simp [hz]]
  simp only [row_expansion, mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro l _
  rw [← mul_assoc, mul_left_comm _ _ (v _), ← hy, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

private def coeff (v : κ → ℤ) (k : Fin r) : ℤ :=
  (-1) ^ k.succ.val *
    ((Matrix.of (Fin.cons v (fun l => M (u l)))).submatrix k.succ.succAbove x).det

private theorem col_expansion (v : κ → ℤ) (j : κ) :
    (border M u x v j).det =
      (M.submatrix u x).det * v j + ∑ k, coeff M u x v k * M (u k) j := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have he : (border M u x v j).submatrix (0 : Fin (r + 1)).succAbove Fin.succ =
      M.submatrix u x := by
    ext
    simp [border]
  rw [he]
  congr 1
  · simp [border, mul_comm]
  · apply sum_congr rfl
    intro k _
    have hk : (border M u x v j).submatrix k.succ.succAbove Fin.succ =
        (Matrix.of (Fin.cons v (fun l => M (u l)))).submatrix k.succ.succAbove x := by
      ext
      simp [border]
    rw [hk, mul_right_comm]
    simp [border, coeff]

variable [Fintype ι]

private theorem correction (v : κ → ℤ)
    (h : ∀ j, (border M u x v j).det = 0) :
    ∃ w : ι → ℤ, ∀ j, (M.submatrix u x).det * v j + ∑ i, w i * M i j = 0 := by
  classical
  refine ⟨fun i => ∑ k, if u k = i then coeff M u x v k else 0, ?_⟩
  intro j
  have hj := h j
  rw [col_expansion] at hj
  refine Eq.trans ?_ hj
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem bezout (D : ℤ) (hp : p.Prime) (hd : ¬(p : ℤ) ∣ D) :
    ∃ a b : ℤ, a * D + b * p = 1 := by
  have hc : p.Coprime D.natAbs := hp.coprime_iff_not_dvd.mpr fun h =>
    hd (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have h := Int.gcd_eq_gcd_ab D p
  rw [Int.gcd_def, Int.natAbs_natCast, hc.symm.gcd_eq_one, Nat.cast_one] at h
  exact ⟨D.gcdA p, D.gcdB p, by rw [mul_comm _ D, mul_comm _ (p : ℤ)]; exact h.symm⟩

/-- Whenever a relation modulo a prime has no integral lift, a nonzero square
minor is divisible by that prime. Both selectors are injective. -/
theorem bad_minor (hp : p.Prime) (y : ι → ℤ)
    (hy : ∀ j, (p : ℤ) ∣ ∑ i, y i * M i j)
    (hn : ¬∃ z : ι → ℤ, (∀ j, ∑ i, z i * M i j = 0) ∧ (∀ i, (p : ℤ) ∣ z i - y i)) :
    ∃ (r : ℕ) (u : Fin r ↪ ι) (x : Fin r ↪ κ),
      (M.submatrix u x).det ≠ 0 ∧ (p : ℤ) ∣ (M.submatrix u x).det := by
  obtain ⟨s, f, g, hd, hmax⟩ := maximal M
  refine ⟨s, f, g, hd, ?_⟩
  by_contra h
  let D := (M.submatrix f g).det
  obtain ⟨a, b, hab⟩ := bezout D hp h
  have hv : ∀ j, ∃ v : ℤ, ∑ i, y i * M i j = p * v := hy
  choose v hv using hv
  obtain ⟨w, hw⟩ := correction M f g v
    (span M f g hmax y v (by exact_mod_cast hp.ne_zero) hv)
  apply hn
  refine ⟨fun i => a * (D * y i + p * w i), ?_, ?_⟩
  · intro j
    calc
      _ = a * (D * (∑ i, y i * M i j) + p * (∑ i, w i * M i j)) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ = a * p * (D * v j + ∑ i, w i * M i j) := by rw [hv]; ring
      _ = 0 := by rw [show D * v j + ∑ i, w i * M i j = 0 from hw j, mul_zero]
  · intro i
    refine ⟨a * w i - b * y i, ?_⟩
    calc
      _ = a * (D * y i + p * w i) - (a * D + b * p) * y i := by rw [hab, one_mul]
      _ = _ := by ring

end TDCSG.Physics.DoublingMinor
