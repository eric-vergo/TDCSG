/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.FactorQuantitative

/-! # Erasing a leaking bit costs entanglement fidelity -/

@[expose] public noncomputable section

open Set TDCSG.Physics TDCSG.Physics.Code TDCSG.Suspension TDCSG.Tiling.Distance
open scoped ComplexConjugate

namespace TDCSG.Tiling.FactorLeak

variable {n : ℕ} {L R B : Type} [Fintype L] [DecidableEq L] [Fintype R] [Fintype B]

/-- Amplitudes left in the environment after projecting the successful decoder output
onto the logical superposition with coefficients `c` on `i, j`. -/
def project (D : Decoder L R B) (i j : L) (c : Bool → ℂ) (x : R → ℂ) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun t ↦ conj (c false) * (D (WithLp.toLp 2 x)).snd (i, t) +
    conj (c true) * (D (WithLp.toLp 2 x)).snd (j, t)

omit [DecidableEq L] in
private theorem contraction (D : Decoder L R B) {i j : L} (hne : i ≠ j)
    {c : Bool → ℂ} (hc : overlap c c = 1) (x : R → ℂ) :
    ‖project D i j c x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ := by
  classical
  have hu : ‖c false‖ ^ 2 + ‖c true‖ ^ 2 = 1 := by
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_add, Complex.sq_norm, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self, Complex.ofReal_one, add_comm]
    simpa [overlap] using hc
  let y := D (WithLp.toLp 2 x)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← D.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  change ‖conj (c false) * y.snd (i, t) + conj (c true) * y.snd (j, t)‖ ^ 2 ≤ _
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset L)) (fun _ _ _ ↦ sq_nonneg _))
  rw [Finset.sum_pair hne]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  change _ ≤ ‖y.snd (i, t)‖ ^ 2 + ‖y.snd (j, t)‖ ^ 2
  nlinarith only [sq_nonneg (‖c false‖ * ‖y.snd (j, t)‖ - ‖c true‖ * ‖y.snd (i, t)‖),
    congrArg (fun z ↦ z * (‖y.snd (i, t)‖ ^ 2 + ‖y.snd (j, t)‖ ^ 2)) hu]

/-- Physical register after losing the specified site, conditioned on its bit. -/
def slice (x : (Fin n → Bool) → ℂ) (k : Fin n) (b : Bool) :
    EuclideanSpace ℂ ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) :=
  WithLp.toLp 2 (branch (fun _ : Unit ↦ x) {k} () (fun _ ↦ b))

theorem slice_sq (x : (Fin n → Bool) → ℂ) (k : Fin n) (b : Bool) :
    ‖slice x k b‖ ^ 2 = ∑ w, if w k = b then ‖x w‖ ^ 2 else 0 := by
  have h := congrFun (congrFun (cylinder_eq (fun _ : Unit ↦ x) {k} (fun _ ↦ b)) ()) ()
  simp only [cylinder, Finset.mem_singleton, forall_eq, unitGram, overlap] at h
  rw [EuclideanSpace.norm_sq_eq]
  apply Complex.ofReal_inj.mp
  simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  exact h.symm

private theorem slice_total (x : (Fin n → Bool) → ℂ) (k : Fin n) (hx : overlap x x = 1) :
    ‖slice x k true‖ ^ 2 + ‖slice x k false‖ ^ 2 = 1 := by
  rw [slice_sq, slice_sq, ← Finset.sum_add_distrib, ← total_mass hx]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases w k <;> simp

private theorem classical_bound {a b c d : ℝ} (h : a ^ 2 + b ^ 2 = 1)
    (g : c ^ 2 + d ^ 2 = 1) :
    (a + c) ^ 2 + (b + d) ^ 2 + (a ^ 2 - c ^ 2) ^ 2 ≤ 4 := by
  have hd : 2 * (a ^ 2 - c ^ 2) = (a - c) * (a + c) - (b - d) * (b + d) := by
    linear_combination h - g
  have h₁ : (a + c) ^ 2 + (b + d) ^ 2 ≤ 4 := by
    nlinarith only [h, g, sq_nonneg (a - c), sq_nonneg (b - d)]
  have h₂ : (2 * (a ^ 2 - c ^ 2)) ^ 2 ≤ ((a - c) ^ 2 + (b - d) ^ 2) * 4 := by
    rw [hd]
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity :
      0 ≤ (a - c) ^ 2 + (b - d) ^ 2))
    nlinarith only [sq_nonneg ((a - c) * (b + d) + (b - d) * (a + c))]
  nlinarith only [h, g, h₂]

variable {V : L → (Fin n → Bool) → ℂ} {i j : L}

/-- Failure probability of the maximally entangled state test in the basis `U`
of the logical plane `i,j`. The reference is a qubit. Sum incoherently over
the lost bit, keeping the two logical amplitudes coherent within each branch. -/
def infidelity (V : L → (Fin n → Bool) → ℂ) (i j : L) (U : Bool → Bool → ℂ)
    (k : Fin n) (D : Decoder L ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) B) : ℝ :=
  1 - (∑ b : Bool, ‖project D i j (U false) (slice (mix (V i) (V j) (U false)) k b).ofLp +
    project D i j (U true) (slice (mix (V i) (V j) (U true)) k b).ofLp‖ ^ 2) / 4

/-- A bit gap bounds recovery error from below for every decoder of the survivors. -/
theorem gap_le_infidelity (h : IsCode V) (hne : i ≠ j) (U : Bool → Bool → ℂ)
    (hU : ∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) (k : Fin n)
    (D : Decoder L ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) B) :
    (mass (mix (V i) (V j) (U false)) k - mass (mix (V i) (V j) (U true)) k) ^ 2 / 4 ≤
      infidelity V i j U k D := by
  let W := mix (V i) (V j) ∘ U
  have hn (b) : overlap (W b) (W b) = 1 := by simp [W, mix_overlap h hne, hU]
  have hb := classical_bound (slice_total _ k (hn false)) (slice_total _ k (hn true))
  have hm (b) : mass (W b) k = ‖slice (W b) k true‖ ^ 2 := (slice_sq _ _ _).symm
  have hp (b e : Bool) :
      ‖project D i j (U b) (slice (W b) k e).ofLp‖ ≤ ‖slice (W b) k e‖ :=
    contraction D hne (by simp [hU]) _
  have ht (e : Bool) : ‖project D i j (U false) (slice (W false) k e).ofLp +
      project D i j (U true) (slice (W true) k e).ofLp‖ ^ 2 ≤
      (‖slice (W false) k e‖ + ‖slice (W true) k e‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add (hp false e) (hp true e))) 2
  change (mass (W false) k - mass (W true) k) ^ 2 / 4 ≤ _
  rw [hm, hm, infidelity, Fintype.sum_bool]
  simp only [W, Function.comp_apply] at hb ht ⊢
  linarith only [hb, ht true, ht false]

/-- A single basis and erased site witness both the bit gap and the failure
of the entangled test, uniformly over decoder isometries and finite environments. -/
def Obstruction (V : L → (Fin n → Bool) → ℂ) (i j : L) : Prop :=
  ∃ (U : Bool → Bool → ℂ) (k : Fin n),
    (∀ b c, overlap (U b) (U c) = if b = c then 1 else 0) ∧
    2 / ((n : ℝ) * (n + 1)) ≤
      |mass (mix (V i) (V j) (U false)) k - mass (mix (V i) (V j) (U true)) k| ∧
    ∀ (B : Type) [Fintype B] (D : Decoder L ({l : Fin n // l ∉ ({k} : Finset _)} → Bool) B),
      1 / ((n : ℝ) * (n + 1)) ^ 2 ≤ infidelity V i j U k D

theorem obstruction {a : ℝ} (h : IsCode V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hV : ∀ l w, V l w ≠ 0 → Mechanical a w) (hne : i ≠ j) : Obstruction V i j := by
  obtain ⟨U, k, hU, hg⟩ := leakage h ha hV hne
  refine ⟨U, k, hU, hg, fun B _ D ↦ le_trans ?_ (gap_le_infidelity h hne U hU k D)⟩
  have hs := pow_le_pow_left₀ (by positivity) hg 2
  rw [sq_abs, div_pow] at hs
  rw [div_eq_mul_inv (2 ^ 2)] at hs
  rw [one_div]
  linarith

/-- Each supported word may start on a different genuine fivefold path. -/
theorem record_obstruction (h : IsCode V)
    (hV : ∀ l w, V l w ≠ 0 → ∃ x ∈ Ico (0 : ℝ) 1, ∃ s : ℕ,
      ∀ k, w k = Fibonacci.record x (s + k.val)) (hne : i ≠ j) : Obstruction V i j := by
  refine obstruction h (a := alpha) ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2.le⟩ ?_ hne
  intro l w hw
  obtain ⟨x, hx, s, he⟩ := hV l w hw
  rw [funext he]
  exact mechanical_record hx s

/-- Signed starting times and both seam conventions are allowed in the hull. -/
theorem hull_obstruction (h : IsCode V)
    (hV : ∀ l w, V l w ≠ 0 → ∃ u ∈ Fibonacci.hull, ∃ s : ℤ,
      ∀ k, w k = decide (u (s + k.val) = 1)) (hne : i ≠ j) : Obstruction V i j := by
  refine obstruction h (a := alpha) ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2.le⟩ ?_ hne
  intro l w hw
  obtain ⟨u, hu, s, he⟩ := hV l w hw
  rw [funext he]
  exact mechanical_hull hu s

end TDCSG.Tiling.FactorLeak
