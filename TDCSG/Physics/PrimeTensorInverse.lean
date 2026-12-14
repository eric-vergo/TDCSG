/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimeTensor

/-!
# Two steps of the inverse without a rank-one cut

A nonzero off-diagonal pivot has strongly connected directed support on the
remaining sites. For dense circulants, matching two-site products and matching
oriented pivot data recover a character. The two results take separate inputs.
-/

@[expose] public section

namespace TDCSG.Physics.PrimeTensor

open Finset Matrix
open scoped ComplexConjugate

variable {n : ℕ} [Fact n.Prime]

/-- Every proper nonempty block of remaining rows has an outgoing edge after
pivoting. Here the block is the complement of `s` with the pivot row `i` removed. -/
theorem pivot_outgoing {F : ZMod n → ℂ} (hF : ∀ i, F (-i) = conj (F i))
    (hn : ¬ ∃ a b c, Geometric F a b c) {i j : ZMod n} (hp : F (i - j) ≠ 0)
    {s : Finset (ZMod n)} (hi : i ∉ s) (hj : j ∈ s) (hs : 2 ≤ s.card) (hc : 2 ≤ sᶜ.card) :
    ∃ k ∉ s, ∃ l ∈ s, k ≠ i ∧ l ≠ j ∧ F (k - l) - F (k - j) * F (i - l) / F (i - j) ≠ 0 := by
  by_contra! he
  have h : cut (circ F) s = vecMulVec (fun k => F (k.val - j))
      (fun l => F (i - l.val) / F (i - j)) := by
    ext k l
    change F (k.val - l.val) = _
    rw [vecMulVec_apply, ← mul_div_assoc]
    by_cases hk : k.val = i
    · rw [hk, mul_div_cancel_left₀ _ hp]
    by_cases hl : l.val = j
    · rw [hl, mul_div_cancel_right₀ _ hp]
    exact sub_eq_zero.mp (he _ (mem_compl.mp k.property) _ l.property hk hl)
  have hpos : 0 < (cut (circ F) s).rank := rank_pos hi hj hp
  have hr : (cut (circ F) s).rank = 1 :=
    le_antisymm (by rw [h]; exact rank_vecMulVec_le ..) hpos
  obtain ⟨a, ha, hp'⟩ := pair_of_cut hF hs hc hr
  exact hn ⟨a, geometric_of_pair hF ha hp'⟩

/-- With step one already chosen, the band ratios of two dense circulants form
a character once the two-site products and oriented pivot data agree. -/
theorem character_of_pivot {R S : ZMod n → ℂ} (hr : ∀ k, R k ≠ 0) (hs : ∀ k, S k ≠ 0)
    (hp : ∀ k, R k * R (-k) = S k * S (-k)) (h₀ : S 0 = R 0)
    (hc : ∀ k, k ≠ 0 → k ≠ 1 → S k * S (1 - k) / S 1 = R k * R (1 - k) / R 1) :
    ∃ u : ℂ, u ^ n = 1 ∧ ∀ k, S k = u ^ k.val * R k := by
  let v (k) := S k / R k
  have hv (k) : v k * v (-k) = 1 := by
    rw [show v k * v (-k) = S k * S (-k) / (R k * R (-k)) from div_mul_div_comm ..,
      hp, div_self (mul_ne_zero (hs _) (hs _))]
  have hstep (k) : v k * v (1 - k) = v 1 := by
    by_cases hk : k = 0
    · simp [hk, v, h₀, hr]
    by_cases hk' : k = 1
    · simp [hk', v, h₀, hr]
    rw [show v k * v (1 - k) = S k * S (1 - k) / (R k * R (1 - k))
      from div_mul_div_comm ..]
    exact (div_eq_div_iff (mul_ne_zero (hr _) (hr _)) (hr 1)).mpr
      (((div_eq_div_iff (hs 1) (hr 1)).mp (hc k hk hk')).trans (mul_comm ..))
  have hnat (m : ℕ) : v m = v 1 ^ m := by
    induction m with
    | zero => simp [v, h₀, hr]
    | succ m ih =>
      rw [Nat.cast_add_one, pow_succ, ← ih]
      have he := hstep ((m : ZMod n) + 1)
      rw [show 1 - ((m : ZMod n) + 1) = -(m : ZMod n) by abel] at he
      calc
        _ = v (m + 1) * (v m * v (-m)) := by rw [hv, mul_one]
        _ = v m * v 1 := by rw [← he]; ring
  refine ⟨v 1, ?_, fun k => ?_⟩
  · rw [← hnat, ZMod.natCast_self]
    exact div_eq_one_iff_eq (hr 0) |>.mpr h₀
  · rw [← hnat, ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ (hr k)).symm

end TDCSG.Physics.PrimeTensor
