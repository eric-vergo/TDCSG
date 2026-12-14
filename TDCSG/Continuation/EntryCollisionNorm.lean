/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.EntryCollisionGap
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# The paired gap in the Euclidean operator norm

The ordinary function space of the stride model has a different default norm.
Here the unit labels explicitly form an orthonormal basis. The character waves
are orthogonal for this inner product.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

open scoped ComplexConjugate

variable {N : ℕ} [NeZero N] {B C : ZMod N →* End ℂ (Space (ZMod N))}

/-- View an operator on the same unit coordinates equipped with the Euclidean norm. -/
def euclidean (A : End ℂ (Space (ZMod N))) :
    EuclideanSpace ℂ (ZMod N)ˣ →L[ℂ] EuclideanSpace ℂ (ZMod N)ˣ :=
  let e := WithLp.linearEquiv 2 ℂ (Space (ZMod N))
  (e.symm.toLinearMap.comp (A.comp e.toLinearMap)).toContinuousLinearMap

/-- Character wave in the Euclidean space of unit observables. -/
def vector (χ : DirichletCharacter ℂ N) : EuclideanSpace ℂ (ZMod N)ˣ :=
  (WithLp.linearEquiv 2 ℂ (Space (ZMod N))).symm (wave χ)

omit [NeZero N] in
theorem vector_ne (χ : DirichletCharacter ℂ N) : vector χ ≠ 0 := by
  intro he
  have h : χ ↑(1 : (ZMod N)ˣ) = 0 := congrArg (fun v : EuclideanSpace ℂ (ZMod N)ˣ ↦ v 1) he
  simp at h

theorem orthogonal {χ ψ : DirichletCharacter ℂ N} (he : χ ≠ ψ) :
    inner ℂ (vector χ) (vector ψ) = 0 := by
  obtain ⟨u, hu⟩ := not_forall.mp (mt MulChar.ext_iff.mpr he)
  have hc : χ ↑u * conj (χ ↑u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.unit_norm_eq_one]
    norm_num
  let s (v : (ZMod N)ˣ) := ψ ↑v * conj (χ ↑v)
  have ht : (ψ ↑u * conj (χ ↑u)) * ∑ v, s v = ∑ v, s v := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v ↦ ?_
    change _ = s (u * v)
    simp only [s, Units.val_mul, map_mul]
    ring
  have hne : ψ ↑u * conj (χ ↑u) ≠ 1 := fun h ↦
    hu (mul_right_cancel₀ (right_ne_zero_of_mul (hc ▸ one_ne_zero)) (hc.trans h.symm))
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  change ∑ v, s v = 0
  by_contra h
  exact hne (mul_right_cancel₀ h (ht.trans (one_mul _).symm))

private theorem energy [Fintype (DirichletCharacter ℂ N)] (c : DirichletCharacter ℂ N → ℂ) :
    ‖∑ χ, c χ • vector χ‖ ^ 2 = ∑ χ, ‖c χ • vector χ‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [inner_sum, sum_eq_single χ, inner_self_eq_norm_sq]
  · intro ψ _ h
    rw [inner_smul_left, inner_smul_right, orthogonal h.symm, mul_zero, mul_zero]
  simp

variable (h : Extends B) (g : Extends C) {q : ℚ}

theorem paired_vector (hq : 0 < q) (hq' : q < 1) (χ : DirichletCharacter ℂ N) :
    euclidean (weighted B q - weighted C q) (vector χ) =
      (h.reading q χ - g.reading q χ) • vector χ := by
  let e := WithLp.linearEquiv 2 ℂ (Space (ZMod N))
  change e.symm ((weighted B q - weighted C q) (wave χ)) = _
  rw [LinearMap.sub_apply, h.weighted_wave hq hq', g.weighted_wave hq hq',
    ← sub_smul, map_smul]
  rfl

/-- The Euclidean operator bound is equivalent to simultaneous paired line bounds. -/
theorem norm_le_iff (hq : 0 < q) (hq' : q < 1) {M : ℝ} (hM : 0 ≤ M) :
    ‖euclidean (weighted B q - weighted C q)‖ ≤ M ↔
      ∀ χ, ‖h.reading q χ - g.reading q χ‖ ≤ M := by
  classical
  let := Fintype.ofFinite (DirichletCharacter ℂ N)
  constructor
  · intro hb χ
    have he := (euclidean (weighted B q - weighted C q)).le_opNorm (vector χ)
    rw [paired_vector h g hq hq', norm_smul] at he
    exact (le_of_mul_le_mul_right he (norm_pos_iff.mpr (vector_ne χ))).trans hb
  intro hb
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  let b := Basis.mk (wave_independent (ZMod N)) (span_wave (ZMod N)).ge
  let e := WithLp.linearEquiv 2 ℂ (Space (ZMod N))
  let c := fun χ ↦ b.repr (e x) χ
  have hx : ∑ χ, c χ • vector χ = x := by
    have he := congrArg e.symm (b.sum_repr (e x))
    simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, b, Basis.mk_apply] at he
    exact he
  rw [← hx, map_sum]
  simp only [map_smul, paired_vector h g hq hq', smul_smul]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), energy, mul_pow, energy, mul_sum]
  refine sum_le_sum fun χ _ ↦ ?_
  rw [norm_smul, norm_mul, norm_smul, mul_assoc, mul_left_comm, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb χ) _) (sq_nonneg _)

include h g in
/-- The first disagreement on any label sets the scale of the calibrated operator gap. -/
theorem operator_gap {p : ℕ} (hp : 0 < p) (hneq : B (↑p) ≠ C (↑p))
    (hbefore : ∀ n : ℕ, 0 < n → n < p → B (↑n) = C (↑n))
    (hq : 0 < q) (hq' : q ≤ 1 / 2) :
    (q : ℝ) ^ p / 16 ≤ ‖euclidean (weighted B q - weighted C q)‖ ∧
      ‖euclidean (weighted B q - weighted C q)‖ ≤ 2 * (q : ℝ) ^ p := by
  have hl : q < 1 := by linarith
  have hn (χ : DirichletCharacter ℂ N) (n : ℕ) (hn : 0 < n) (hn' : n < p) :
      h.eigen χ (↑n) = g.eigen χ (↑n) := by
    change B (↑n) (wave χ) 1 = C (↑n) (wave χ) 1
    rw [hbefore n hn hn']
  constructor
  · have hex : ∃ χ, h.eigen χ (↑p) ≠ g.eigen χ (↑p) := by
      by_contra! hex
      apply hneq
      apply LinearMap.ext_on_range (span_wave (ZMod N))
      intro χ
      rw [h.diagonal, g.diagonal]
      exact congrArg (· • wave χ) (hex χ)
    obtain ⟨χ, hχ⟩ := hex
    exact (paired_gap h g χ ⟨hp, hχ, hn χ⟩ hq hq').1.trans
      ((norm_le_iff h g hq hl (norm_nonneg _)).mp le_rfl χ)
  rw [norm_le_iff h g hq hl (by positivity)]
  intro χ
  by_cases he : ∀ n : ℕ, h.eigen χ (↑n) = g.eigen χ (↑n)
  · rw [(h.reading_eq_iff g hq hl χ χ).mpr he, sub_self, norm_zero]
    positivity
  push Not at he
  have hex : ∃ k : ℕ, 0 < k ∧ h.eigen χ (↑k) ≠ g.eigen χ (↑k) := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k + N, by have := NeZero.pos N; omega, by simpa using hk⟩
  let k := Nat.find hex
  have hk : First h g χ k := by
    refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi hi' ↦ ?_⟩
    exact by_contra fun hne ↦ hi'.not_ge (Nat.find_min' hex ⟨hi, hne⟩)
  have hpk : p ≤ k := le_of_not_gt fun ht ↦ hk.ne (hn χ _ hk.pos ht)
  exact (paired_gap h g χ hk hq hq').2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by exact_mod_cast hl.le)
      hpk) (by norm_num))

end TDCSG.Continuation.EntryCollision
