/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenThreeCosets

import TDCSG.CriticalRadius.SevenCosetIndicators
import TDCSG.CriticalRadius.SevenDirectionSearch
import TDCSG.CriticalRadius.SevenIndicatorCertificate

/-!
# The order-seven obstruction to a four-coset cover

At radius at most `1.6236`, a four-coset cover satisfying the direction rank bound would
supply seven distinct indicators along an injective alternating switch walk.
The finite indicator certificate excludes such a path.
-/

@[expose] public section

open Complex Metric Set
open scoped BigOperators Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

private theorem eval_indicatorDirectionOffset (d : Fin 7) :
    (∑ j : Fin 6, indicatorDirectionOffset d j • ζ ^ ((j : ℕ) + 1)) = ζ ^ (d : ℕ) := by
  by_cases hd : d = 0
  · subst d
    have hζ : IsPrimitiveRoot ζ 7 := by
      simpa only [FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp 7 (by decide)
    have hsum : ∑ d : Fin 7, ζ ^ (d : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range, hζ.geom_sum_eq_zero (by decide)]
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, Fin.val_succ] at hsum
    change (∑ j : Fin 6, (-1 : ℤ) • ζ ^ ((j : ℕ) + 1)) = ζ ^ (0 : ℕ)
    simp only [neg_one_zsmul, Finset.sum_neg_distrib, pow_zero]
    linear_combination -hsum
  · let j := d.pred hd
    have hj : j.succ = d := Fin.succ_pred d hd
    rw [show (d : ℕ) = (j : ℕ) + 1 by rw [← hj, Fin.val_succ]]
    simp only [indicatorDirectionOffset, ite_eq_right hd]
    rw [Fintype.sum_eq_single j]
    · simp [hj]
    · intro k hk
      have hdk : d ≠ k.succ := fun h ↦ hk (Fin.succ_inj.1 (h.symm.trans hj.symm))
      rw [ite_eq_right hdk, zero_smul]

private theorem no_alternating_switch_walk_with_indicators {r : ℝ} (hr : r ≤ 1.6236)
    {p : ℂ} {a : ℕ → ℂ} {k : ℕ → Fin 7} {positive : ℕ → Bool}
    (hinj : Function.Injective fun i ↦ (a i, positive i))
    (hstart : positive 0 = true) (hflip : ∀ i, positive (i + 1) = !positive i)
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, a (i + 1) - a i =
      (if positive i then (2 : ℂ) else -2) * ζ ^ (k i : ℕ))
    {s : Fin 7 → Fin 7 → ℤ} {u : Fin 7 → ℕ → ℤ}
    (hsinj : Function.Injective s) (hsne : ∀ b, s b ≠ 0)
    (hsternary : ∀ b j, -1 ≤ s b j ∧ s b j ≤ 1) (hsbalance : ∀ b, ∑ j, s b j = 0)
    (hu₀ : ∀ b, u b 0 = 0) (huval : ∀ b i, u b i = 0 ∨ u b i = 1)
    (hustep : ∀ b i,
      u b (i + 1) = u b i + if positive i then s b (k i) else -s b (k i)) : False := by
  let shift : Fin 7 := 1 - k 0
  let d (i : ℕ) := k i + shift
  let rot := ζ ^ (shift : ℕ)
  -- Relabel each indicator so that its increments agree with the rotated directions.
  let s' (b j : Fin 7) := s b (j - shift)
  let delta (i : ℕ) (j : Fin 6) : ℤ :=
    if positive i then indicatorDirectionOffset (d i) j else -indicatorDirectionOffset (d i) j
  let z : ℕ → Fin 6 → ℤ := Nat.rec 0 fun i state j ↦ state j + delta i j
  let E (i : ℕ) : ℂ := ∑ j : Fin 6, z i j • ζ ^ ((j : ℕ) + 1)
  have hfirst : d 0 = 1 := by simp [d, shift]
  have hrotNorm : ‖rot‖ = 1 := by
    simp [rot, norm_pow, show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv]
  have hrotNe : rot ≠ 0 := norm_ne_zero_iff.1 (hrotNorm.symm ▸ one_ne_zero)
  have hroot (i : ℕ) : ζ ^ (d i : ℕ) = ζ ^ (k i : ℕ) * rot := by
    simp only [d, rot, Fin.val_add,
      ← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), pow_add]
  have hEval (i : ℕ) : 2 * E i = rot * (a i - a 0) := by
    induction i with
    | zero => simp [E, z]
    | succ i ih =>
      have he : E (i + 1) = E i + ∑ j : Fin 6, delta i j • ζ ^ ((j : ℕ) + 1) := by
        change (∑ j : Fin 6, (z i j + delta i j) • ζ ^ ((j : ℕ) + 1)) = _
        simp only [add_zsmul, Finset.sum_add_distrib, E]
      rw [he]
      have h := hstep i
      cases hi : positive i with
      | false =>
        simp only [delta, hi, Bool.false_eq_true, ite_false, neg_zsmul, Finset.sum_neg_distrib,
          eval_indicatorDirectionOffset, hroot] at h ⊢
        linear_combination ih - rot * h
      | true =>
        simp only [delta, hi, ite_true, eval_indicatorDirectionOffset, hroot] at h ⊢
        linear_combination ih - rot * h
  have hzinj : InjOn (fun i ↦ (z i, positive i)) (Iic 19) := by
    intro i _ j _ h
    have hz : z i = z j := congrArg (fun v : (Fin 6 → ℤ) × Bool ↦ v.1) h
    have hp : positive i = positive j := congrArg (fun v : (Fin 6 → ℤ) × Bool ↦ v.2) h
    have hEvalEq : E i = E j := by simp only [E, hz]
    have he : rot * (a i - a j) = 0 := by
      linear_combination hEval j - hEval i + 2 * hEvalEq
    have ha := sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hrotNe)
    exact hinj (Prod.ext ha hp)
  have hdist (i j : ℕ) : sevenOffsetNormSqLower (fun k ↦ z i k - z j k) ≤ 26360 := by
    have he : (∑ t : Fin 6, (z i t - z j t) • ζ ^ ((t : ℕ) + 1)) = E i - E j := by
      calc
        _ = ∑ t : Fin 6, (z i t • ζ ^ ((t : ℕ) + 1) - z j t • ζ ^ ((t : ℕ) + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ sub_zsmul _ _ _
        _ = _ := Finset.sum_sub_distrib _ _
    have hab : ‖a i - a j‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      linarith only [dist_triangle (a i) p (a j), hactive i, hactive j, dist_comm (a i) p]
    have hd : 2 * (E i - E j) = rot * (a i - a j) := by
      linear_combination hEval i - hEval j
    have hn : ‖E i - E j‖ ≤ 1.6236 := by
      have hn := congrArg norm hd
      rw [norm_mul, norm_mul, Complex.norm_two, hrotNorm, one_mul] at hn
      linarith only [hn, hab, hr]
    have hlower := sevenOffsetNormSqLower_sound (fun t ↦ z i t - z j t)
    simp only [he] at hlower
    by_contra! hbig
    have hint : (26361 : ℝ) ≤ (sevenOffsetNormSqLower (fun t ↦ z i t - z j t) : ℝ) := by
      exact_mod_cast (show (26361 : ℤ) ≤ sevenOffsetNormSqLower (fun t ↦ z i t - z j t) by omega)
    nlinarith only [hlower, pow_le_pow_left₀ (norm_nonneg _) hn 2, hint]
  have hperm : Function.Injective (fun f : Fin 7 → ℤ ↦ fun j ↦ f (j - shift)) := by
    intro f g hfg
    funext j
    obtain ⟨b, hb⟩ := (Equiv.subRight shift).surjective j
    exact hb ▸ congrFun hfg b
  have hsbalance' (b : Fin 7) : ∑ j, s' b j = 0 :=
    ((Equiv.subRight shift).sum_comp (s b)).trans (hsbalance b)
  exact no_alternating_offset_prefix_with_indicators z d positive rfl hstart hfirst
    (fun _ _ _ ↦ rfl) (fun i _ ↦ hflip i) hzinj (fun i j _ _ ↦ hdist i j)
    s' (hperm.comp hsinj)
    (fun b hb ↦ hsne b (hperm hb)) (fun b j ↦ hsternary b (j - shift)) hsbalance'
    u hu₀ (fun b i _ ↦ huval b i) (fun b i _ ↦ by
      simpa only [s', d, add_sub_cancel_right] using hustep b i)

/-- At radius at most `1.6236`, a finite coset cover of an infinite-range order-seven switch
walk needs at least five representatives when the subgroup satisfies the direction rank bound. -/
theorem five_le_card_switch_coset_cover_of_direction_rank {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (hrank : HasSevenDirectionRank H)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    5 ≤ A.card := by
  classical
  by_contra! hA
  obtain ⟨x, y, k, hxyinj, -, hsub, hy, hswitch, hx, hdir⟩ :=
    exists_injective_alternating_switch_walk_in_range hinf hcenter hactive hstep
  have hcenters (i : ℕ) :
      (y i = leftCenter ∧ y (i + 1) = rightCenter) ∨
        (y i = rightCenter ∧ y (i + 1) = leftCenter) := by
    have hi := hy i
    have hj := hy (i + 1)
    have hne := hswitch i
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (hne (hj.trans hi.symm)).elim
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hi, hj⟩
    · exact (hne (hj.trans hi.symm)).elim
  -- Start with a positive switch by choosing the left side among the first two vertices.
  obtain ⟨start, hstart⟩ : ∃ i, y i = leftCenter := by
    rcases hcenters 0 with h | h
    · exact ⟨0, h.1⟩
    · exact ⟨1, h.2⟩
  let a' (i : ℕ) := x (start + i)
  let c' (i : ℕ) := y (start + i)
  let k' (i : ℕ) := k (start + i)
  let positive (i : ℕ) : Bool := decide (c' i = leftCenter)
  have hpairInj : Function.Injective (fun i ↦ (a' i, c' i)) :=
    fun _ _ he ↦ Nat.add_left_cancel (hxyinj he)
  have hcne : (rightCenter : ℂ) ≠ leftCenter := by norm_num [leftCenter, rightCenter]
  have hdecode (i : ℕ) : c' i = if positive i then leftCenter else rightCenter := by
    rcases hcenters (start + i) with hi | hi <;> simp [positive, c', hi.1, hcne]
  have hposInj : Function.Injective (fun i ↦ (a' i, positive i)) := by
    intro i j he
    have ha : a' i = a' j := congrArg Prod.fst he
    have hpos : positive i = positive j := congrArg Prod.snd he
    apply hpairInj (Prod.ext ha ?_)
    change c' i = c' j
    rw [hdecode i, hdecode j, hpos]
  have hpositive : positive 0 = true := by simp [positive, c', hstart]
  have hflip (i : ℕ) : positive (i + 1) = !positive i := by
    rcases hcenters (start + i) with hi | hi <;>
      simp [positive, c', ← Nat.add_assoc, hi.1, hi.2, hcne]
  have hdir' (i : ℕ) : a' (i + 1) - a' i =
      (c' (i + 1) - c' i) * ζ ^ (k' i : ℕ) := by
    simpa only [a', c', k', Nat.add_assoc] using hdir (start + i)
  have hactive' (i : ℕ) : dist p (a' i) ≤ r := hx (start + i)
  have hall : Function.Surjective k' := by
    intro m
    obtain ⟨i, -, hi⟩ := exists_direction_in_first_fortyFive_switches hr hpairInj.injOn
      (fun i _ ↦ hy (start + i)) (fun i _ ↦ by
        simpa only [c', Nat.add_assoc] using hswitch (start + i))
      (fun i _ ↦ hactive' i) (fun i _ ↦ hdir' i) m
    exact ⟨i, hi⟩
  have hstep' (i : ℕ) : a' (i + 1) - a' i =
      (if positive i then (2 : ℂ) else -2) * ζ ^ (k' i : ℕ) := by
    rw [hdir' i]
    rcases hcenters (start + i) with hi | hi <;>
      norm_num [positive, c', ← Nat.add_assoc, hi.1, hi.2, hcne, leftCenter, rightCenter]
  have hcoset' (i : ℕ) : ∃ b ∈ A, a' i - b ∈ H := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self (start + i))
    change ∃ b ∈ A, x (start + i) - b ∈ H
    exact hj ▸ hcoset j
  have hcard : A.card ≤ 4 := by omega
  obtain ⟨s, u, hsinj, hsne, hsval, hsbalance, hu₀, huval, hustep⟩ :=
    exists_coset_indicator_traces_of_direction_rank hrank hcard hcoset' hflip hstep' hall
  exact no_alternating_switch_walk_with_indicators hr hposInj hpositive hflip hactive' hstep'
    hsinj hsne (fun b j ↦ by rcases hsval b j with h | h | h <;> omega) hsbalance hu₀ huval hustep

/-- At radius at most `1.6236`, a finite cover of an infinite-range order-seven switch walk
by cosets of a subgroup with a proper integer height needs at least five representatives. -/
theorem five_le_card_switch_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    5 ≤ A.card :=
  five_le_card_switch_coset_cover_of_direction_rank
    (hasSevenDirectionRank_of_proper_height h hproper) hr hinf hcoset hcenter hactive hstep

/-- At radius at most `1.6236`, an infinite-range order-seven switch walk visits at least
five cosets of every subgroup with a proper integer height. -/
theorem five_le_encard_switch_cosets_of_radius_le {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    5 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact le_encard_of_le_card_coset_covers (m := 5) fun _ hcoset ↦
    five_le_card_switch_coset_cover h hproper hr hinf hcoset hcenter hactive hstep

end TDCSG.Seven

end
