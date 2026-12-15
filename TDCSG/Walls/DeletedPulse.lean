/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.IndexedPulseEight
public import TDCSG.Walls.IndexedPulseDuration
public import TDCSG.Walls.PulseDurationDisk

/-!
# Radius-two flags with a single lost tick
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open PulseDuration EdgeCrossover MarkedMean

/-- Original clock at surviving index `i` if tick `d` was lost. -/
def tick (d i : ℕ) : ℕ := if i < d then i else i + 1

/-- Use only the first `L - 1` values for nominal length `L`. -/
def dropTick (d : ℕ) (x : ℕ → Bool) : ℕ → Bool := x ∘ tick d

/-- The observer sees neither loss position. Each explanation pays for substitutions
on the surviving record. Zero nominal length does not permit a loss. -/
def Identifies (K t L : ℕ) : Prop :=
  0 < L ∧ ∀ ⦃n m u v a b d e : ℕ⦄, 3 ≤ n → n < m → m ≤ K →
    AdmissibleWidth n u → AdmissibleWidth m v → d < L → e < L →
    ∀ z, errors (L - 1) (dropTick d (pulse n u a)) z ≤ t →
      errors (L - 1) (dropTick e (pulse m v b)) z ≤ t → False


variable {K t L n m u v a b d e i : ℕ} {x y z : ℕ → Bool}

/-- On a calibrated circle the survivor still reads the orbit after the original
number of turns. A lost reading never suppresses a turn. -/
theorem placement [NeZero n] (P : Placement n 2 u) (a d i : ℕ) :
    dropTick d (pulse n u a) i = true ↔ (genA n 2)^[tick d i] (P.site a) ∈ rightDisk 2 := by
  change decide ((tick d i + a) % n < u) = true ↔ _
  rw [decide_eq_true_eq, P.turns]
  simpa [flag, ← Nat.cast_add, ZMod.val_natCast, Nat.add_comm] using
    (P.accepts ((a : ZMod n) + (tick d i : ZMod n))).symm

private theorem errors_eq (h : ∀ i < L, x i = y i) : errors L x z = errors L y z := by
  unfold errors
  rw [Finset.filter_congr (s := Finset.range L) (q := fun i ↦ y i ≠ z i)
    (fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)])]

private theorem truncate (d : ℕ) (x z : ℕ → Bool) (i : ℕ) :
    errors i (dropTick (min d i) x) z = errors i (dropTick d x) z := by
  apply errors_eq
  intro j hj
  simp [dropTick, tick, hj]

/-- Extending a record retains identifiability. A later loss truncates to a
loss at the new final tick. -/
theorem Identifies.mono {M : ℕ} (h : Identifies K t L) (hl : L ≤ M) :
    Identifies K t M := by
  refine ⟨h.1.trans_le hl, ?_⟩
  intro n m u v a b d e hn hg hm hu hv _ _ z hx hy
  have := h.1
  obtain ⟨_, h⟩ := h
  apply h (a := a) (b := b) hn hg hm hu hv
    (show min d (L - 1) < L by omega) (show min e (L - 1) < L by omega) z
  · rw [truncate]
    exact (errors_mono (by omega) _ _).trans hx
  · rw [truncate]
    exact (errors_mono (by omega) _ _).trans hy

/-- A direct obstruction, also valid at every shorter nominal length. -/
theorem obstruction {M : ℕ} (hn : 3 ≤ n) (hg : n < m) (hm : m ≤ K)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (hd : d < M) (he : e < M)
    (hc : errors (M - 1) (dropTick d (pulse n u a)) (dropTick e (pulse m v b)) ≤ 2 * t)
    (hl : L ≤ M) : ¬Identifies K t L := by
  obtain ⟨z, hx, hy⟩ := common_record_iff.mpr hc
  exact fun h ↦ (h.mono hl).2 hn hg hm hu hv hd he z hx hy

private theorem window (x : ℕ → Bool) (s i : ℕ) :
    errors i (fun j ↦ x (s + j)) (fun j ↦ z (s + j)) ≤ errors (s + i) x z := by
  change count _ _ ≤ count _ _
  rw [count_sum, count_sum, Finset.sum_range_add]
  exact Nat.le_add_left _ _

/-- Three runs suffice even with substitutions. Each run has a fixed phase on
both clocks. In particular, no constraint on the distance between losses is needed. -/
theorem sufficient (hl : 3 * IndexedPulse.duration K t ≤ L) (hp : 0 < L) :
    Identifies K t L := by
  refine ⟨hp, ?_⟩
  intro n m u v a b d e hn hg hm hu hv hd he z hx hy
  let D := IndexedPulse.duration K t
  have hD : 3 * D ≤ L := hl
  obtain ⟨s, hs, h₁, h₂⟩ : ∃ s, s + D ≤ L - 1 ∧
      (s + D ≤ d ∨ d ≤ s) ∧ (s + D ≤ e ∨ e ≤ s) := by
    by_cases h : D ≤ d ∧ D ≤ e
    · exact ⟨0, by omega⟩
    by_cases h' : max d e + D ≤ L - 1
    · exact ⟨max d e, by omega⟩
    exact ⟨min d e, by omega⟩
  have fit (d n u a : ℕ) (h : s + D ≤ d ∨ d ≤ s)
      (hz : errors (L - 1) (dropTick d (pulse n u a)) z ≤ t) :
      ∃ c, errors D (pulse n u c) (fun j ↦ z (s + j)) ≤ t := by
    refine ⟨tick d s + a, ?_⟩
    refine le_trans (le_of_eq (errors_eq ?_)) ((window _ s D).trans
      ((errors_mono hs _ _).trans hz))
    intro j hj
    simp only [dropTick, Function.comp_apply, pulse, tick]
    congr 3; split_ifs <;> omega
  obtain ⟨c, hc⟩ := fit _ _ _ _ h₁ hx
  obtain ⟨f, hf⟩ := fit _ _ _ _ h₂ hy
  exact (IndexedPulse.duration_iff.mpr le_rfl) hn hg hm hu hv _ hc hf

end TDCSG.Walls.DeletedPulse
