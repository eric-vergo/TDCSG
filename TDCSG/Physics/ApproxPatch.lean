/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodePatch
import Mathlib.Tactic.Ring

/-!
# Recovery with partially matching erasure patterns

For a binary patch with unique retained rows and one permutation per bit,
the recovered channel tensored with the identity on any reference is a
random sign flip. Its flip probability is half the fraction of samples
whose lost patterns disagree under these permutations.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.Code.Patch

variable {I E R A : Type*} (P : Patch Bool I E R) (σ : Bool → Equiv.Perm I)
  [Fintype I] [DecidableEq E]

/-- Samples distinguishing the two logical bits after alignment. -/
def misses : Finset I :=
  Finset.univ.filter fun i => P.lost (false, σ false i) ≠ P.lost (true, σ true i)

/-- Decode by relabelling the retained rows and tracing out the sample. -/
def readout (ρ : R → R → ℂ) (b c : Bool) : ℂ :=
  ∑ i, ρ (P.kept (b, σ b i)) (P.kept (c, σ c i))

variable [DecidableEq R] [Fintype E]

omit [Fintype E] in
private theorem at_row (h : Function.Injective P.kept) (x : Bool → ℂ)
    (b : Bool) (i : I) (e : E) :
    P.encode x e (P.kept (b, i)) =
      if P.lost (b, i) = e then x b * uniform I else 0 := by
  unfold encode
  rw [Finset.sum_eq_single (b, i)]
  · simp
  · exact fun p _ hp => ite_eq_right fun he => hp (h he.1)
  · simp

variable [Nonempty I]

/-- Fraction of aligned samples with distinct erased strings. -/
def loss : ℝ := (P.misses σ).card / (Fintype.card I : ℝ)

omit [DecidableEq R] [Fintype E] in
theorem loss_bounds : 0 ≤ P.loss σ ∧ P.loss σ ≤ 1 := by
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hi.le, (div_le_iff₀ hi).2 ?_⟩
  rw [one_mul]
  exact_mod_cast (P.misses σ).card_le_univ

theorem readout_erase (h : Function.Injective P.kept) (x y : Bool → ℂ) (b c : Bool) :
    P.readout σ (Correctable.erase (P.encode x) (P.encode y)) b c =
      (if b = c then 1 else 1 - (P.loss σ : ℂ)) * (x b * conj (y c)) := by
  classical
  let z := x b * conj (y c)
  let u := conj (uniform I) * uniform I
  have hu : (Fintype.card I : ℂ) * u = 1 := uniform_normalized I
  have he (i : I) : (P.lost (b, σ b i) ≠ P.lost (c, σ c i)) ↔
      b ≠ c ∧ i ∈ P.misses σ := by
    cases b <;> cases c <;> simp [misses, ne_comm]
  calc
    _ = ∑ i : I, (u * z - if i ∈ P.misses σ then (if b = c then 0 else u * z) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold Correctable.erase
      rw [Finset.sum_eq_single (P.lost (c, σ c i))]
      · rw [P.at_row h, P.at_row h, ite_eq_left rfl]
        by_cases hm : i ∈ P.misses σ
        · rw [ite_eq_left hm]
          by_cases hne : b = c
          · subst c
            simp [u, z, map_mul]
            ring
          · simp [hne, (he i).mpr ⟨hne, hm⟩]
        · rw [ite_eq_right hm, ite_eq_left (of_not_not fun hn => hm ((he i).mp hn).2), map_mul]
          unfold u z
          ring
      · intro e _ he'
        simp [P.at_row h, Ne.symm he']
      · simp
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, hu, one_mul]
      have hv : u = (Fintype.card I : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm, hu])
      split
      · simp [z]
      · simp only [loss, Complex.ofReal_div, Complex.ofReal_natCast, hv, z]
        simp only [div_eq_mul_inv]
        ring

/-- Encoding followed by erasure, expanded in matrix units on the logical
bit. Reference indices pass through unchanged. -/
def transmit (ρ : Bool × A → Bool × A → ℂ) (s t : A) (r v : R) : ℂ :=
  ∑ b, ∑ c, ρ (b, s) (c, t) *
    Correctable.erase (P.encode (ket b)) (P.encode (ket c)) r v

/-- Conjugation by the diagonal matrix with entries 1 and -1 on the bit. -/
def phaseFlip (ρ : Bool × A → Bool × A → ℂ) (p q : Bool × A) : ℂ :=
  if p.1 = q.1 then ρ p q else -ρ p q

/-- The output for arbitrary matrices, including entangled inputs. -/
theorem random_flip (h : Function.Injective P.kept) (ρ : Bool × A → Bool × A → ℂ)
    (p q : Bool × A) :
    P.readout σ (P.transmit ρ p.2 q.2) p.1 q.1 =
      (1 - (P.loss σ : ℂ) / 2) * ρ p q + (P.loss σ : ℂ) / 2 * phaseFlip ρ p q := by
  calc
    _ = ∑ b, ∑ c, ρ (b, p.2) (c, q.2) * P.readout σ
        (Correctable.erase (P.encode (ket b)) (P.encode (ket c))) p.1 q.1 := by
      unfold readout transmit
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [P.readout_erase σ h]
      obtain ⟨b, s⟩ := p
      obtain ⟨c, t⟩ := q
      cases b <;> cases c <;> simp [ket, phaseFlip] <;> ring

omit [DecidableEq R] [Fintype E] [Nonempty I] in
/-- When matching lost strings must have the same aligned label, changing
the permutations cannot remove any of the mismatches. -/
theorem minimal_misses
    (h : ∀ i k, P.lost (false, σ false i) = P.lost (true, σ true k) → i = k)
    (τ : Bool → Equiv.Perm I) : (P.misses σ).card ≤ (P.misses τ).card := by
  let e := (σ false).trans (τ false).symm
  rw [← Finset.card_map (f := e.toEmbedding)]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
  simp only [misses, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro he
  have hf : τ false (e i) = σ false i := (τ false).apply_symm_apply _
  let k := (σ true).symm (τ true (e i))
  have hk : σ true k = τ true (e i) := (σ true).apply_symm_apply _
  have ht : P.lost (false, σ false i) = P.lost (true, σ true k) := by
    rw [← hf, hk]
    exact he
  exact hi (by rwa [← h i k ht] at ht)

end TDCSG.Physics.Code.Patch
