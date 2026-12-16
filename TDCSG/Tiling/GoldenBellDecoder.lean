/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.GoldenLeak
public import TDCSG.Tiling.FactorQuantitativeRecovery

/-! # Bell-optimal decoding of the golden singleton erasures -/

@[expose] public noncomputable section

open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak
open TDCSG.Tiling.GoldenLeak
open scoped ComplexConjugate InnerProductSpace

namespace TDCSG.Tiling.GoldenBell

variable {m n : ℕ}

abbrev Survivor (k : Fin n) := ({l : Fin n // l ∉ ({k} : Finset _)} → Bool)

/-- The preparation basis for the maximally entangled test. -/
def bellBasis (i j : Bool) : ℂ := if i = j then 1 else 0

/-- Probability of the erased bit `e` in column `i`. -/
def probability (m : ℕ) (k : Fin n) (i e : Bool) : ℝ :=
  ‖slice (column m n i) k e‖ ^ 2

theorem probability_nonneg (m : ℕ) (k : Fin n) (i e : Bool) :
    0 ≤ probability m k i e := sq_nonneg _

theorem probability_true (m : ℕ) (k : Fin n) (i : Bool) :
    probability m k i true = mass (column m n i) k := by
  rw [probability, slice_sq, mass]

theorem probability_total (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) (i : Bool) :
    probability m k i true + probability m k i false = 1 := by
  simp only [probability, slice_sq, ← Finset.sum_add_distrib]
  rw [← total_mass (p := column m n i) (by simpa using isCode hm hn i i)]
  exact Finset.sum_congr rfl fun w _ ↦ by cases w k <;> simp

theorem sqrt_probability (m : ℕ) (k : Fin n) (i e : Bool) :
    Real.sqrt (probability m k i e) = ‖slice (column m n i) k e‖ :=
  Real.sqrt_sq (norm_nonneg _)

/-- The decoder sends each branch to its logical letter and a copy of the bit.
The coordinate amplitude is the norm of that branch. -/
def Decodes (m : ℕ) (k : Fin n) (D : Decoder Bool (Survivor k) Bool) : Prop :=
  ∀ i e, D (slice (column m n i) k e) =
    WithLp.toLp 2 (0, WithLp.toLp 2 fun z : Bool × Bool ↦
      if z = (i, e) then (Real.sqrt (probability m k i e) : ℂ) else 0)

theorem exists_decodes (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) :
    ∃ D : Decoder Bool (Survivor k) Bool, Decodes m k D := by
  let x (p : Bool × Bool) := slice (column m n p.1) k p.2
  let y (p : Bool × Bool) : EuclideanSpace ℂ (Bool × Bool) :=
    WithLp.toLp 2 fun z ↦ if z = p then (Real.sqrt (probability m k p.1 p.2) : ℂ) else 0
  have h (p q : Bool × Bool) : ⟪x p, x q⟫_ℂ = ⟪y p, y q⟫_ℂ := by
    by_cases hpq : p = q
    · subst q
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      norm_cast
      rw [EuclideanSpace.norm_sq_eq (y p)]
      simp only [y, apply_ite norm, norm_zero, apply_ite (· ^ 2),
        zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (probability_nonneg _ _ _ _)]
      rfl
    have hy : ⟪y p, y q⟫_ℂ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hz : z = p
      · simp [y, hz, hpq]
      · simp [y, hz]
    rw [hy]
    have hs : p.2 ≠ q.2 ∨ p.1 ≠ q.1 := by
      by_contra! he
      exact hpq (Prod.ext he.2 he.1)
    have hg := gram_zero hm hn k (fun _ ↦ p.2) (fun _ ↦ q.2) p.1 q.1
      (hs.imp_left fun h' h'' ↦ h' (congrFun h'' ⟨k, Finset.mem_singleton_self k⟩))
    simpa [x, slice, PiLp.inner_apply, RCLike.inner_apply, unitGram, overlap, branch,
      mul_comm] using hg
  obtain ⟨D, hD⟩ := (TDCSG.Physics.SiteDecoder.gram_iff_isometry x y).mp h
  exact ⟨D, fun i e ↦ hD (i, e)⟩

/-- The overlap of the two real syndrome amplitude vectors. -/
def coherence (m : ℕ) (k : Fin n) (i j : Bool) : ℝ :=
  ∑ e : Bool, Real.sqrt (probability m k i e) * Real.sqrt (probability m k j e)

theorem coherence_self (hm : 0 < m) (hn : 24 * m - 12 ≤ n) (k : Fin n) (i : Bool) :
    coherence m k i i = 1 := by
  simp only [coherence, Real.mul_self_sqrt (probability_nonneg m k i _), Fintype.sum_bool]
  exact probability_total hm hn k i

private def erasedBit (k : Fin n) : (({k} : Finset (Fin n)) → Bool) ≃ Bool where
  toFun e := e ⟨k, Finset.mem_singleton_self k⟩
  invFun b := fun _ ↦ b
  left_inv e := by
    funext s
    exact congrArg e (Subtype.ext (Finset.mem_singleton.mp s.property).symm)
  right_inv _ := rfl

variable {k : Fin n}

/-- The recovered channel has no failure component on the code, preserves the
diagonal matrix units and scales each off-diagonal unit by the syndrome overlap. -/
theorem Decodes.matrix_units {D : Decoder Bool (Survivor k) Bool} (hD : Decodes m k D) :
    (∀ i e, (D (WithLp.toLp 2 (branch (column m n) {k} i e))).fst = 0) ∧
      ∀ i j a b,
        ⟪env D (branch (column m n) {k}) j b, env D (branch (column m n) {k}) i a⟫_ℂ =
          if i = a ∧ j = b then (coherence m k i j : ℂ) else 0 := by
  have hd (i : Bool) (e : ({k} : Finset (Fin n)) → Bool) :
      D (WithLp.toLp 2 (branch (column m n) {k} i e)) =
        WithLp.toLp 2 (0, WithLp.toLp 2 fun z : Bool × Bool ↦
          if z = (i, erasedBit k e) then (Real.sqrt (probability m k i (erasedBit k e)) : ℂ)
          else 0) := by
    have he : (fun _ ↦ erasedBit k e) = e := (erasedBit k).left_inv e
    have h := hD i (erasedBit k e)
    simp only [slice, he] at h
    exact h
  refine ⟨fun i e ↦ congrArg (fun z ↦ z.fst) (hd i e), fun i j a b ↦ ?_⟩
  have hv (i a : Bool) (e : ({k} : Finset (Fin n)) → Bool) (r : Bool) :
      env D (branch (column m n) {k}) i a (e, r) =
        if a = i ∧ r = erasedBit k e then (Real.sqrt (probability m k i (erasedBit k e)) : ℂ)
        else 0 := by
    simp only [env, PiLp.toLp_apply, hd, WithLp.toLp_snd, Prod.mk.injEq]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, hv]
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b
      simp only [eq_self, true_and, ite_true]
      rw [coherence, Complex.ofReal_sum]
      apply Fintype.sum_equiv (erasedBit k)
      intro e
      rw [Finset.sum_eq_single (erasedBit k e)]
      · simp [Complex.conj_ofReal, ← Complex.ofReal_mul]
      · intro r _ hr
        simp [hr]
      · simp
    · simp [Ne.symm hj, hj]
  · simp [Ne.symm hi, hi]

/-- The recovered map tensored with the identity on any reference acts
entrywise by the same coefficient as the unassisted channel. -/
theorem Decodes.reference {D : Decoder Bool (Survivor k) Bool} (hD : Decodes m k D)
    {ι : Type*} (X : (Bool × ι) → (Bool × ι) → ℂ) (a b : Bool) (u v : ι) :
    (∑ i : Bool, ∑ j : Bool, X (i, u) (j, v) *
      ⟪env D (branch (column m n) {k}) j b, env D (branch (column m n) {k}) i a⟫_ℂ) =
      X (a, u) (b, v) * (coherence m k a b : ℂ) := by
  simp only [hD.matrix_units.2, ite_and, mul_ite, mul_zero]
  cases a <;> cases b <;> simp

/-- Squared Bell-projection loss for the best decoder. -/
def bellLoss (m : ℕ) (k : Fin n) : ℝ :=
  1 - (∑ e : Bool, (Real.sqrt (probability m k false e) +
    Real.sqrt (probability m k true e)) ^ 2) / 4

theorem mix_basis (i : Bool) :
    mix (column m n false) (column m n true) (bellBasis i) = column m n i := by
  funext w
  cases i <;> simp [mix, bellBasis]

private theorem project_basis {B : Type} [Fintype B] (k : Fin n)
    (D : Decoder Bool (Survivor k) B) (i : Bool) (x : Survivor k → ℂ) (b : B) :
    project D false true (bellBasis i) x b = (D (WithLp.toLp 2 x)).snd (i, b) := by
  cases i <;> simp [project, bellBasis]

private theorem project_basis_le {B : Type} [Fintype B] (k : Fin n)
    (D : Decoder Bool (Survivor k) B) (i : Bool) (x : Survivor k → ℂ) :
    ‖project D false true (bellBasis i) x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ _)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← D.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [project_basis]
  exact Finset.single_le_sum
    (f := fun j : Bool ↦ ∑ b : B, ‖(D (WithLp.toLp 2 x)).snd (j, b)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Every finite-environment survivor decoder obeys the Bell converse. -/
theorem loss_le_infidelity {B : Type} [Fintype B] (D : Decoder Bool (Survivor k) B) :
    bellLoss m k ≤ infidelity (column m n) false true bellBasis k D := by
  simp only [infidelity, mix_basis, bellLoss, sqrt_probability]
  gcongr
  rename_i e _
  exact (norm_add_le _ _).trans (add_le_add
    (project_basis_le k D false _) (project_basis_le k D true _))

/-- An isometry with the prescribed branch action attains the Bell converse. -/
theorem Decodes.infidelity_eq {D : Decoder Bool (Survivor k) Bool} (hD : Decodes m k D) :
    infidelity (column m n) false true bellBasis k D = bellLoss m k := by
  simp only [infidelity, mix_basis, bellLoss]
  congr 2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.add_apply, project_basis, WithLp.toLp_ofLp, hD false e, hD true e,
    WithLp.toLp_snd, PiLp.toLp_apply, Prod.mk.injEq, true_and]
  cases e <;> simp [← Complex.ofReal_add, Complex.norm_real, sq_abs]

end TDCSG.Tiling.GoldenBell
