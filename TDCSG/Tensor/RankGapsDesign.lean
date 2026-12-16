/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankGapsBlocks
public import TDCSG.Tensor.RankGapsWalk

/-! # A logarithmic saving on stable menus of maximum size -/

@[expose] public section

open TDCSG.Five TDCSG.Supercritical

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

open Laminar.CrossingExample (reading)

variable {m q : ℕ} {z : Fin m × Site → ℂ}

namespace Blocks

variable {k : ℕ} {L : ℕ → ℕ}

/-- The gains Lᵢ−1 are positive and each exceeds the sum of its predecessors. -/
def Dominates (k : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ i : Fin k, 2 ≤ L i.val ∧ start L i.val + 2 ≤ i.val + L i.val

private theorem decode (h : Dominates k L) (x : Fin k → ℤ) (hx : Signed x)
    (hs : ∑ i, ((L i.val : ℤ) - 1) * x i = 0) : ∀ i, x i = 0 := by
  induction k with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ k ih =>
    rw [Fin.sum_univ_castSucc] at hs
    let f (i : Fin k) := ((L i.val : ℤ) - 1) * x i.castSucc
    have bound : |∑ i, f i| ≤ (start L k : ℤ) - k := by
      calc
        _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, ((L i.val : ℤ) - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : 2 ≤ L i.val := (h i.castSucc).1
          have hx' := Set.mem_Icc.mp (hx i.castSucc)
          unfold f
          rw [abs_mul, abs_of_nonneg (show 0 ≤ (L i.val : ℤ) - 1 by omega)]
          rcases (show x i.castSucc = -1 ∨ x i.castSucc = 0 ∨ x i.castSucc = 1 by omega)
            with e | e | e <;> simp [e]
          omega
        _ = _ := by
          simp [Finset.sum_sub_distrib, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range, start]
    have he : x (Fin.last k) = 0 := by
      have hl : start L k + 2 ≤ k + L k := (h (Fin.last k)).2
      have hx' := Set.mem_Icc.mp (hx (Fin.last k))
      change ∑ i, f i + ((L k : ℤ) - 1) * x (Fin.last k) = 0 at hs
      rw [abs_le] at bound
      by_contra hn
      rcases (show x (Fin.last k) = -1 ∨ x (Fin.last k) = 1 by omega) with e | e <;>
        rw [e] at hs <;> omega
    rw [he, mul_zero, add_zero] at hs
    exact Fin.lastCases he (ih (fun i ↦ h i.castSucc) (fun i ↦ x i.castSucc)
      (fun i ↦ hx i.castSucc) hs)

private theorem separates (h : Dominates k L) (c : Label k L ≃ Fin m)
    (T : Fin (start L k + 1) → Word m) (hz : ∀ j, T 0 j = false)
    (hs : ∀ p r : Short k L, T (pos p).succ (c (.inr r)) = true ↔ r = p)
    (hb : ∀ (p : Short k L) (i : Fin k), T (pos p).succ (c (.inl i)) = true ↔ p.1 = i) :
    Separates T := by
  rw [separates_iff _ 0]
  intro y hy ht hm
  let x (i : Fin k) := y (c (.inl i))
  have he (p : Short k L) : y (c (.inr p)) = -x p.1 := by
    specialize hm (pos p).succ
    unfold mass at hm
    rw [← c.sum_comp, Fintype.sum_sum_type] at hm
    simp [hz, hs, hb] at hm
    unfold x
    omega
  rw [← c.sum_comp, Fintype.sum_sum_type, Fintype.sum_sigma] at ht
  have hd : ∀ i, x i = 0 := by
    apply decode h _ (fun i ↦ hy _)
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_neg, Finset.sum_neg_distrib] at ht
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, x] at *
    omega
  funext j
  obtain ⟨i | p, rfl⟩ := c.surjective j
  · exact hd i
  · simp [he, hd]

/-- Realize every dominating sequence, with all intervening rows distinct. -/
theorem realize (h : Dominates k L) (hm : 0 < m) (hc : k + start L k = m)
    {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin m × Site → ℂ, Menu s z ∧ Resolves z (start L k + 1) := by
  let c : Label k L ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, count, Fintype.card_fin, hc])
  let a := Equiv.prodCongr c.symm (Equiv.refl Bool)
  let t := time ∘ a
  have hl (i : Fin k) := (h i).1
  obtain ⟨e, he, hu⟩ := compress t ((unique hl).comp a.injective)
  have hr (p : Short k L) : ∃ i, ∀ j, e j < i ↔ t j < 6 * (pos p).val + 4 := by
    apply hu
    exact ⟨(c (.inr p), true), by simp [t, a, time]⟩
  choose r h' using hr
  let b := Equiv.ofBijective (pos (k := k) (L := L)) pos_bijective
  let f : Fin (start L k + 1) → Fin (2 * m) := Fin.cases ⟨0, by omega⟩ (r ∘ b.symm)
  apply design hs hm e (fun _ ↦ false) f (distinct_of_linked he (connected hl c) _)
  have ff (p : Short k L) : f (pos p).succ = r p := by
    change f (b p).succ = _
    simp [f]
  have read (p : Short k L) (j : Label k L) :
      walk e (fun _ ↦ false) (f (pos p).succ).val (c j) = true ↔
      (time (j, false) < 6 * (pos p).val + 4 ↔ ¬time (j, true) < 6 * (pos p).val + 4) := by
    rw [ff]
    have htime (d : Bool) :
        (e (c j, d)).val < (r p).val ↔ time (j, d) < 6 * (pos p).val + 4 := by
      simpa [t, a] using h' p (c j, d)
    simp [walk, htime, Bool.xor]
    omega
  apply separates h c
  · intro j
    simp [walk, f]
  · intro p r
    rw [read]
    simp only [time, ← pos_bijective.1.eq_iff, Fin.ext_iff]
    omega
  · intro p i
    rw [read, ← inside]
    simp only [time]
    have : start L i.val ≤ start L (i.val + 1) := mono L (Nat.le_succ i.val)
    omega

private theorem sizes (k d : ℕ) (hk : 0 < k) :
    ∃ L, Dominates k L ∧ start L k + 1 = 2 ^ k + k + d := by
  let L (i : ℕ) := 2 ^ i + 1 + if i + 1 = k then d else 0
  have hp (j : ℕ) (hj : j < k) : start L j + 1 = 2 ^ j + j := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      specialize ih (by omega)
      rw [step, pow_succ]
      rw [show L j = 2 ^ j + 1 by simp [L, hj.ne]]
      omega
  refine ⟨L, fun i ↦ ?_, ?_⟩
  · have := hp i i.isLt
    have : 0 < 2 ^ i.val := by positivity
    unfold L at *
    split <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := hp j (by omega)
    rw [step, pow_succ]
    rw [show L j = 2 ^ j + 1 + d by simp [L]]
    omega

end Blocks

/-- At width m at least 2 ^ k+2k−1, k−1 reads can be saved relative to the antipodal
menu without sacrificing any of the 2m different partition words. -/
theorem logarithmic {k : ℕ} (hk : 0 < k) (hm : 2 ^ k + 2 * k ≤ m + 1)
    {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin m × Site → ℂ, Menu s z ∧ Resolves z (m + 1 - k) := by
  obtain ⟨L, h, he⟩ := Blocks.sizes k (m + 1 - (2 ^ k+2 * k)) hk
  rw [show m + 1 - k = Blocks.start L k + 1 by omega]
  exact Blocks.realize h (by omega) (by omega) hs

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
