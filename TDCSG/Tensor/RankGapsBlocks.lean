/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankGapsOrder

/-! # Block intervals interlaced with short intervals -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

open Laminar.CrossingExample (reading)

variable {m q : ℕ} {z : Fin m × Site → ℂ}

namespace Blocks

variable {k : ℕ} {L : ℕ → ℕ}

/-- One short interval for each position of each block. -/
abbrev Short (k : ℕ) (L : ℕ → ℕ) := Σ i : Fin k, Fin (L i.val)

/-- One long interval per block in addition to all the short intervals. -/
abbrev Label (k : ℕ) (L : ℕ → ℕ) := Fin k ⊕ Short k L

/-- Number of short intervals before a block. -/
def start (L : ℕ → ℕ) (i : ℕ) := ∑ j ∈ Finset.range i, L j

theorem step (L : ℕ → ℕ) (i : ℕ) : start L (i + 1) = start L i + L i :=
  Finset.sum_range_succ _ _

theorem mono (L : ℕ → ℕ) : Monotone (start L) :=
  monotone_nat_of_le_succ fun i ↦ by rw [step]; omega

theorem count : Fintype.card (Short k L) = start L k := by
  simp [Short, Fintype.card_sigma, start, Fin.sum_univ_eq_sum_range]

/-- Index of a short interval in concatenation order. -/
def pos (p : Short k L) : Fin (start L k) :=
  ⟨start L p.1.val + p.2.val,
    (Nat.add_lt_add_left p.2.isLt _).trans_le ((step L _).symm.le.trans
      (mono L (Nat.succ_le_of_lt p.1.isLt)))⟩

private theorem bounds (p : Short k L) :
    start L p.1.val ≤ (pos p).val ∧ (pos p).val < start L (p.1.val + 1) := by
  rw [step]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left p.2.isLt _⟩

theorem inside (p : Short k L) (i : Fin k) :
    start L i.val ≤ (pos p).val ∧ (pos p).val < start L (i.val + 1) ↔ p.1 = i := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bounds p⟩
  rcases lt_trichotomy p.1 i with hl | he | hg
  · exact ((bounds p).2.not_ge ((mono L (show p.1.val + 1 ≤ i.val from hl)).trans h.1)).elim
  · exact he
  · exact (h.2.not_ge ((mono L (show i.val + 1 ≤ p.1.val from hg)).trans (bounds p).1)).elim

theorem pos_bijective : Function.Bijective (pos (k := k) (L := L)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [count, Fintype.card_fin]⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have he : i = j := (inside ⟨i, a⟩ j).mp (by rw [h]; exact bounds (⟨j, b⟩ : Short k L))
  subst j
  have he' : a = b := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [he']

/-- The read at time 6j+4 sees only short interval j and its block. -/
def time : Label k L × Bool → ℕ
  | (.inl i, false) => 6 * start L i.val + 2
  | (.inl i, true) => 6 * start L (i.val + 1) - 1
  | (.inr p, false) => 6 * (pos p).val
  | (.inr p, true) => 6 * (pos p).val + 7

variable (hl : ∀ i : Fin k, 2 ≤ L i.val)

include hl

private theorem strict {i j : Fin k} (h : i < j) :
    start L i.val < start L j.val ∧ start L (i.val + 1) < start L (j.val + 1) := by
  have := mono L (show i.val + 1 ≤ j.val from h)
  rw [step] at this
  rw [step, step]
  have := hl i
  have := hl j
  omega

theorem unique : Function.Injective (time (k := k) (L := L)) := by
  have he (i : Fin k) : 2 ≤ start L (i.val + 1) := by rw [step]; have := hl i; omega
  have hs (i j : Fin k) :
      start L i.val = start L j.val ∨ start L (i.val + 1) = start L (j.val + 1) → i = j := by
    intro h
    rcases lt_trichotomy i j with h' | h' | h'
    · have := strict hl h'
      omega
    · exact h'
    · have := strict hl h'
      omega
  rintro ⟨i | p, a⟩ ⟨j | r, b⟩ h
  · have := he i
    have := he j
    cases a <;> cases b <;> simp only [time] at h <;> try omega
    all_goals rw [hs i j (by omega)]
  · have := he i
    cases a <;> cases b <;> simp only [time] at h <;> omega
  · have := he j
    cases a <;> cases b <;> simp only [time] at h <;> omega
  · cases a <;> cases b <;> simp only [time] at h <;> try omega
    all_goals rw [show p = r from pos_bijective.1 (Fin.ext (by omega))]

theorem connected (c : Label k L ≃ Fin m) :
    Linked (time ∘ (Equiv.prodCongr c.symm (Equiv.refl Bool))) := by
  intro P h a b ha
  have same (p r : Short k L) (hpr : (pos p).val + 1 = (pos r).val) :
      P (c (.inr p)) ↔ P (c (.inr r)) := by
    apply h
    simp [Cross, time]
    omega
  have chain (p r : Short k L) : P (c (.inr p)) ↔ P (c (.inr r)) := by
    let e := Equiv.ofBijective (pos (k := k) (L := L)) pos_bijective
    have hpos : 0 < start L k := Nat.zero_lt_of_lt (pos p).isLt
    have all (i : Fin (start L k)) :
        P (c (.inr (e.symm i))) ↔ P (c (.inr (e.symm ⟨0, hpos⟩))) := by
      rcases i with ⟨i, hi⟩
      induction i with
      | zero => rfl
      | succ i ih =>
        refine Iff.trans (Iff.symm (same (e.symm ⟨i, by omega⟩) _ ?_)) (ih (by omega))
        change (e _).val + 1 = (e _).val
        simp
    simpa using (all (e p)).trans (all (e r)).symm
  have link (j : Fin m) : ∃ p : Short k L, P j ↔ P (c (.inr p)) := by
    obtain ⟨i | p, rfl⟩ := c.surjective j
    · have hi := hl i
      refine ⟨⟨i, ⟨0, by omega⟩⟩, Iff.symm (h _ _ ?_)⟩
      simp [Cross, time, pos, step]
      omega
    · exact ⟨p, Iff.rfl⟩
  obtain ⟨p, hp⟩ := link a
  obtain ⟨r, hr⟩ := link b
  exact hr.mpr ((chain p r).mp (hp.mp ha))

end Blocks

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
