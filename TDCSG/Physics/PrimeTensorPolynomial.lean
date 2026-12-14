/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimeTensorPair
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Irreducibility of the generating polynomial for principal minors

A pair of opposite nonzero matrix entries forces both variables into the same
factor. This suffices for any matrix whose bidirectional support is connected.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.PrimeTensor

open Matrix Finset MvPolynomial
open scoped ComplexConjugate

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K]

/-- Multiaffine determinant with an independent weight on each column. -/
def generator (H : Matrix α α K) : MvPolynomial α K :=
  ((1 : Matrix α α _) - Matrix.of (fun i j => C (H i j) * X j)).det

theorem multiaffine (H : Matrix α α K) (k : α) : degreeOf k (generator H) ≤ 1 := by
  rw [generator, det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [← map_intCast (C : K →+* MvPolynomial α K), degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ j : α, if k = j then 1 else 0 := by
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.sub_apply, Matrix.one_apply, of_apply]
      refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ((degreeOf_mul_le _ _ _).trans ?_))
      · split <;> simp
      · simp [degreeOf_X]
    _ = 1 := by simp

private def probe (i j : α) (x y : K) : α → K :=
  fun k => (if i = k then x else 0) + (if j = k then y else 0)

/-- Reduce a two-column evaluation to a two-dimensional determinant. -/
private theorem eval_probe (H : Matrix α α K) (i j : α) (x y : K) :
    eval (probe i j x y) (generator H) =
      (1 - x * H i i) * (1 - y * H j j) - x * H i j * (y * H j i) := by
  let A : Matrix α (Fin 2) K := Matrix.of fun k l => if l = 0 then H k i else H k j
  let B : Matrix (Fin 2) α K := Matrix.of fun l k =>
    if l = 0 then (if i = k then x else 0) else (if j = k then y else 0)
  change (eval (probe i j x y)) (Matrix.det _) = _
  rw [RingHom.map_det, map_sub, map_one]
  have he : (eval (probe i j x y)).mapMatrix (Matrix.of (fun k l => C (H k l) * X l)) =
      A * B := by
    ext k l
    change eval _ (C (H k l) * X l) = _
    simp only [map_mul, eval_C, eval_X, probe, A, B, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply]
    by_cases hi : i = l <;> by_cases hj : j = l <;> simp [hi, hj, mul_add]
  rw [he, det_one_sub_mul_comm, det_fin_two]
  simp [A, B, Matrix.mul_apply, ite_mul]

omit [Fintype α] [DecidableEq α] in
private theorem nonempty_vars {P : MvPolynomial α K} (hp : P ≠ 0) (hu : ¬ IsUnit P) :
    P.vars.Nonempty := by
  by_contra! he
  have hc := vars_eq_empty_iff_eq_C.mp he
  have hn : P.coeff 0 ≠ 0 := fun he => hp (by rw [hc, he, map_zero])
  exact hu (hc.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)

variable [Nontrivial α]

/-- Irreducibility already follows from connected bidirectional support. -/
theorem irreducible_generator {H : Matrix α α K}
    (h : ∀ s : Finset α, s.Nonempty → sᶜ.Nonempty → ∃ i ∈ s, ∃ j ∉ s, H i j * H j i ≠ 0) :
    Irreducible (generator H) := by
  have cross (i j : α) (hne : H i j * H j i ≠ 0) :
      eval (probe i j 0 0) (generator H) * eval (probe i j 1 1) (generator H) ≠
      eval (probe i j 1 0) (generator H) * eval (probe i j 0 1) (generator H) := by
    simp [eval_probe, hne]
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨i, _, j, _, hij⟩ := h {u} (singleton_nonempty u)
    ⟨v, mem_compl.mpr (by simp [huv.symm])⟩
  have hn : generator H ≠ 0 := by
    intro he
    exact cross i j hij (by simp [he])
  constructor
  · intro hu
    obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    exact cross i j hij (by simp [hc])
  intro P Q he
  by_contra! hu
  have hp : P ≠ 0 := fun h0 => hn (by rw [he, h0, zero_mul])
  have hq : Q ≠ 0 := fun h0 => hn (by rw [he, h0, mul_zero])
  have hd (k : α) (hk : k ∈ P.vars) : k ∉ Q.vars := by
    have hdeg := multiaffine H k
    rw [he, degreeOf_mul_eq hp hq] at hdeg
    rw [mem_vars_iff_degreeOf_ne_zero] at hk ⊢
    omega
  obtain ⟨k, hk⟩ := nonempty_vars hq hu.2
  obtain ⟨a, ha, b, hb, hab⟩ := h P.vars (nonempty_vars hp hu.1)
    ⟨k, mem_compl.mpr (fun h' => hd _ h' hk)⟩
  have hl (x y : K) : eval (probe a b x y) P = eval (probe a b x 0) P := by
    apply eval₂Hom_congr' rfl _ rfl
    intro l hl _
    simp [probe, show b ≠ l from fun e => hb (e ▸ hl)]
  have hr (x y : K) : eval (probe a b x y) Q = eval (probe a b 0 y) Q := by
    apply eval₂Hom_congr' rfl _ rfl
    intro l hl _
    simp [probe, show a ≠ l from fun e => hd _ ha (e ▸ hl)]
  apply cross a b hab
  rw [he, map_mul, map_mul, map_mul, map_mul, hl 1 1, hr 1 1, hr 1 0, hl 0 1]
  ring

/-- The generating determinant of every nonscalar prime Hermitian circulant is irreducible. -/
theorem irreducible_circ {n : ℕ} [Fact n.Prime] {F : ZMod n → ℂ}
    (hF : ∀ i, F (-i) = conj (F i)) (hf : ∃ a, a ≠ 0 ∧ F a ≠ 0) :
    Irreducible (generator (circ F)) := by
  apply irreducible_generator
  intro s hs hc
  by_contra! he
  have hz : cut (circ F) s = 0 := by
    ext i j
    have h := he j j.property i (mem_compl.mp i.property)
    have hc' : F (j.val - i.val) = conj (F (i.val - j.val)) := by simpa using hF (i.val - j.val)
    change F (i.val - j.val) = 0
    simpa [circ, hc', mul_eq_zero] using h
  have := cut_pos hf (card_pos.mpr hs) (card_pos.mpr hc)
  simp [hz] at this

end TDCSG.Physics.PrimeTensor
