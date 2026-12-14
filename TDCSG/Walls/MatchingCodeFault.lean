/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeMotion

/-!
# Two flagged losses and a single unflagged fault

On either side of the correction equations the common monomial and the fault
can be chosen separately. At a faulty position we allow an arbitrary linear map.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace TDCSG.MatchingCode

variable {α : Type*}

/-- Restrict a monomial isometry to the three input colors. -/
structure Motion (α : Type*) where
  site : Color ↪ α
  phase : Color → Circle

/-- The surviving factors of the two-output inner product. -/
def overlap (p q : Slot) (g h : Motion α) (x y : Sheet) : ℂ := by
  classical
  exact ∏ r ∈ (univ.erase p).erase q, if g.site (word x r) = h.site (word y r)
    then conj (g.phase (word x r) : ℂ) * h.phase (word y r) else 0

/-- Select one of the nine erased strings on each side, including unequal ones. -/
def flagged (p q : Slot) (g h : Motion α) (a b : Color × Color) (x y : Sheet) : ℂ :=
  overlap p q g h x y * if (word x p, word x q) = a ∧ (word y p, word y q) = b then 1 else 0

/-- One arbitrary local matrix, at an unknown position, with common motion elsewhere. -/
structure Fault (α : Type*) extends Motion α where
  position : Slot
  localMap : Color → α → ℂ

/-- One factor of a corrupted tensor product in the output basis. -/
def Fault.apply (g : Fault α) (r : Slot) (a : Color) (z : α) : ℂ := by
  classical
  exact if r = g.position then g.localMap a z else if g.site a = z then g.phase a else 0

variable [Fintype α]

/-- The inner product of two six-fold pure tensors. -/
def rogue (g h : Fault α) (x y : Sheet) : ℂ :=
  ∏ r, ∑ z, conj (g.apply r (word x r) z) * h.apply r (word y r) z

/-- Full Knill–Laflamme test with no flag for the location of the fault. -/
def RogueKL (α : Type*) [Fintype α] : Prop := ∀ g h : Fault α, Scalar (rogue g h)

private def residual (f : Color → Circle) (a b : Color) : ℂ :=
  ((∏ i, (f i : ℂ)) ^ 2) / f a / f b

private theorem phase_residual (p q : Slot) (hpq : p ≠ q) (f : Color → Circle) (x : Sheet) :
    ∏ r ∈ (univ.erase p).erase q, (f (word x r) : ℂ) =
      residual f (word x p) (word x q) := by
  have he (u : Row) : ∏ i, (f (read u i) : ℂ) = ∏ i, (f i : ℂ) :=
    Fintype.prod_equiv (Equiv.ofBijective _ (read_bijective u)) _ _ fun _ ↦ rfl
  have h (s : Finset Slot) (r : Slot) (hr : r ∈ s) :
      ∏ t ∈ s.erase r, (f (word x t) : ℂ) =
        (∏ t ∈ s, (f (word x t) : ℂ)) / f (word x r) := by
    rw [eq_div_iff (Circle.coe_ne_zero _)]
    exact prod_erase_mul s _ hr
  rw [h _ _ (by simp [hpq.symm]), h _ _ (mem_univ _), Fintype.prod_prod_type,
    Fintype.prod_bool, residual, sq]
  change (∏ i, (f (read x.2 i) : ℂ)) * (∏ i, (f (read x.1 i) : ℂ)) / _ / _ = _
  rw [he, he]

omit [Fintype α] in
theorem motion_kl (p q : Slot) (hpq : p ≠ q) (g h : Motion α)
    (W : Color → Color → Color → Color → ℂ) :
    Scalar (fun x y ↦ overlap p q g h x y * W (word x p) (word x q) (word y p) (word y q)) := by
  classical
  convert twoSiteKL α p q hpq g.site h.site
    (fun a b c d ↦ conj (residual g.phase a b) * residual h.phase c d * W a b c d) using 1
  funext x y
  have he : (∀ r ∈ (univ.erase p).erase q, g.site (word x r) = h.site (word y r)) ↔
      ∀ r, r ≠ p → r ≠ q → g.site (word x r) = h.site (word y r) := by
    simp [and_comm]
  simp only [overlap, prod_ite_zero, he, prod_mul_distrib, ← map_prod, phase_residual p q hpq,
    kernel, ite_mul, zero_mul]

omit [Fintype α] in
theorem flagged_kl (p q : Slot) (hpq : p ≠ q) (g h : Motion α) (a b : Color × Color) :
    Scalar (flagged p q g h a b) :=
  motion_kl p q hpq g h (fun i j k l ↦ if (i, j) = a ∧ (k, l) = b then 1 else 0)

/-- The same decoder can serve every pair of positions and local maps. -/
theorem rogueKL (α : Type*) [Fintype α] : RogueKL α := by
  classical
  intro g h
  let p := g.position
  obtain ⟨q, hpq, hh⟩ : ∃ q : Slot, p ≠ q ∧ (h.position = p ∨ h.position = q) := by
    by_cases he : h.position = p
    · exact ⟨(!p.1, p.2), by simp [p, Prod.ext_iff], Or.inl he⟩
    exact ⟨h.position, Ne.symm he, Or.inr rfl⟩
  let L (r : Slot) (a b : Color) := ∑ z, conj (g.apply r a z) * h.apply r b z
  convert motion_kl p q hpq g.toMotion h.toMotion
    (fun a b c d ↦ L q b d * L p a c) using 1
  funext x y
  let F (r : Slot) := L r (word x r) (word y r)
  change (∏ r, F r) = _ * (F q * F p)
  rw [← prod_erase_mul univ F (mem_univ p), ← prod_erase_mul _ F
    (show q ∈ univ.erase p by simp [hpq.symm]), mul_assoc]
  congr 1
  apply prod_congr rfl
  intro r hr
  simp only [mem_erase, mem_univ, and_true] at hr
  have hg : r ≠ g.position := hr.2
  have hh' : r ≠ h.position := by rcases hh with e | e <;> rw [e] <;> tauto
  simp only [F, L, Fault.apply, hg, hh', ↓reduceIte, apply_ite (conj : ℂ →+* ℂ),
    map_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, mul_ite, mul_zero]

end TDCSG.MatchingCode
