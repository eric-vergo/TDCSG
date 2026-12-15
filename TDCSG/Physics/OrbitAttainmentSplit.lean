/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentDiagonal
import Mathlib.Tactic

/-! # Split injectivity alone does not suffice for attainment -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.PairedLoss.Split

open LossCirculation (lossBranch)

/-- Two row labels identified with the two logical coordinates. -/
abbrev Bit := Fin 2

/-- Erase the first coordinate on the false route and the second on the true route. -/
def lose (r : Bool) (x : Bit × Bit) : Bool := decide ((if r then x.2 else x.1) = 1)

/-- Pack only the surviving bit. -/
def keep (r : Bool) (x : Bit × Bit) : Bit := if r then x.1 else x.2

/-- The split record is injective on both routes and all reflection tests hold. -/
theorem table :
    Function.Involutive (Prod.swap (α := Bit) (β := Bit)) ∧
    (∀ x, lose true x.swap = lose false x) ∧
    (∀ x, keep true x.swap = keep false x) ∧
    (∀ r, Function.Injective fun x ↦ (lose r x, keep r x)) ∧
    ¬Function.Injective (keep false) ∧ orbitBound lose Prod.swap = 2 := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, by decide⟩
  · exact fun r {_ _} ↦ (by decide : ∀ r x y, (lose r x, keep r x) =
      (lose r y, keep r y) → x = y) r _ _
  · intro h
    exact (by decide : ((0, 0) : Bit × Bit) ≠ (1, 0)) (h rfl)

private def row (r : Bool) (x y : Bit) : Bit × Bit := if r then (y, x) else (x, y)

private theorem entry (A : Matrix (Bit × Bit) Bit ℂ) (r : Bool) (x y i : Bit) :
    (lossBranch (lose r) (keep r) (decide (x = 1)) * A) y i = A (row r x y) i := by
  have hl : ∀ r x y z, (lose r z = decide (x = (1 : Bit)) ∧ keep r z = y) ↔
      z = row r x y := by decide
  simp [Matrix.mul_apply, lossBranch, hl]

/-- Even without imposing decoder completeness, exact transmission of two
dimensions is impossible. The two slices of the encoder share each entry. -/
theorem impossible {P D : Type*} [Fintype P] [Fintype D] (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0)
    (encode : P → Matrix (Bit × Bit) Bit ℂ) (decode : D → Matrix Bit Bit ℂ) :
    ¬CrossCell.Exact lose keep a encode decode := by
  intro h
  have hz (d : D) (r : Bool) (b : Bool) (p : P) :
      decode d * (a r • lossBranch (lose r) (keep r) b) * encode p = 0 := by
    let B (s : Bool) (e : Bool) := lossBranch (lose s) (keep s) e * encode p
    have scalar (s e : Bool) : ∃ c : ℂ, decode d * B s e = c • 1 := by
      obtain ⟨c, hc⟩ := LossCirculation.branch_scalar_of_identity _ h (d, (s, e), p)
      change decode d * (a s • lossBranch (lose s) (keep s) e) * encode p =
        Matrix.diagonal (fun _ ↦ c) at hc
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.smul_one_eq_diagonal] at hc
      refine ⟨(a s)⁻¹ * c, ?_⟩
      rw [← inv_smul_smul₀ (ha s) (decode d * B s e)]
      exact (congrArg (fun M ↦ (a s)⁻¹ • M) hc).trans (smul_smul ..)
    choose c hc using scalar
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hc]
    suffices c r b = 0 by simp [this]
    by_contra hn
    let U := (c r b)⁻¹ • B r b
    have hU : decode d * U = 1 := by
      dsimp only [U]
      rw [Matrix.mul_smul, hc, inv_smul_smul₀ hn]
    have hB (s e : Bool) : B s e * decode d = c s e • 1 := by
      calc
        _ = U * (decode d * B s e) * decode d := by
          rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]
        _ = _ := by rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          mul_eq_one_comm.mp hU]
    obtain ⟨x, hx⟩ := (by decide : ∀ b : Bool, ∃ i : Bit, decide (i = 1) = b) b
    obtain ⟨y, hy⟩ := (by decide : ∀ i : Bit, ∃ j : Bit, i ≠ j) x
    have same : (B r b * decode d) y y =
        (B (!r) (decide (y = 1)) * decode d) x y := by
      rw [← hx, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      simp only [B, entry]
      cases r <;> rfl
    apply hn
    simpa [hB, Matrix.one_apply, hy] using same
  have bad := h 0 0 0 0
  simp only [hz] at bad
  simp at bad

theorem not_attainable (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0) : ¬attainable lose keep a 2 := by
  rintro ⟨A, _, S, _, decode, _, h⟩
  exact impossible a ha (fun _ : Unit ↦ A) decode h

/-- The actual maximum is one even though the orbit count gives two. -/
theorem sharp (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (hn : ∀ r, a r ≠ 0) :
    IsGreatest {k | attainable lose keep a k} 1 := by
  obtain ⟨inv, transpose, reflect, split, _, count⟩ := table
  constructor
  · have inj : Set.InjOn (keep false) {x | lose false x = false ∧ lose true x = false} := by
      intro x hx y hy h
      exact split false (Prod.ext (hx.1.trans hy.1.symm) h)
    exact attainable_of_diagonal lose keep Prod.swap inv transpose reflect false inj a ha
      (by decide) (by decide)
  · intro k h
    have hne : k ≠ 2 := by
      rintro rfl
      exact not_attainable a hn h
    obtain ⟨A, _, S, _, decode, complete, exact⟩ := h
    have hle := card_le_orbitBound lose keep Prod.swap inv transpose reflect (split false)
      a hn (fun _ : Unit ↦ A) decode complete exact
    rw [count, Fintype.card_fin] at hle
    omega

end TDCSG.Physics.PairedLoss.Split
