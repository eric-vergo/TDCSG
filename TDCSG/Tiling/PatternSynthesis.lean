/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternSynthesisPeriod
public import TDCSG.Walls.AdaptiveRow

/-! # A common maximal table on return times and surviving fivefold sites -/

@[expose] public noncomputable section

open Set Metric TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Suspension
open TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.AdaptiveRow

namespace TDCSG.Tiling.PatternSynthesis

variable {m d : ℕ} {r : ℝ} {E : Set ℂ} {u : Fin m → ℂ}

/-- The installed sites read one ordered table throughout all closed seed packets. -/
def Installed (r : ℝ) (E : Set ℂ) (u : Fin m → ℂ) : Prop :=
  (∀ j, u j ∉ E) ∧ ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (width r (2 * m)),
    ∀ j, u j ∈ sample z 0 r ↔ row i j = true

theorem install (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) (m : ℕ) :
    ∃ a : Fin m → Label, (∀ j, weight (a j) = 0) ∧ Installed r E (internal ∘ a) := by
  choose a ha hs he using fun j : Fin m ↦
    interval_test hr (2 * m) hE (j.val + 1) (j.val + m + 1) (by omega)
  refine ⟨a, ha, hs, fun i z hz j ↦ ?_⟩
  rw [Function.comp_apply, he j i z hz, row_true]
  omega

theorem Installed.injective (h : Installed r E u) (hr : necklaceRadius 5 ≤ r) :
    Function.Injective u := by
  intro j k e
  have le (j k : Fin m) (he : u j = u k) : k.val ≤ j.val := by
    let i : Fin (2 * m) := ⟨j.val + 1, by omega⟩
    have hit := h.2 i _ (mem_closedBall_self (width_pos hr _).le)
    have hk := hit k
    rw [← he, hit j, row_true, row_true] at hk
    dsimp [i] at hk
    omega
  exact Fin.ext (Nat.le_antisymm (le k j e.symm) (le j k e))

private theorem half (hm : 0 < m) (hu : ∀ j, u j ∉ E) (rev : Bool) (d l : ℕ)
    (hlow : rev = true → m ≤ l) :
    ∃ t : Tree E d, t.Uses u ∧ ∀ i : Fin (2 * m), l ≤ i.val → i.val < l + 2 ^ d →
      (rev = true ↔ m ≤ i.val) → ∀ S : Set ℂ, (∀ j, u j ∈ S ↔ row i j = true) →
        t.run S = i.val := by
  induction d generalizing l with
  | zero =>
    refine ⟨.leaf l, trivial, fun i hl hh _ _ _ ↦ ?_⟩
    rw [Tree.run]
    omega
  | succ d ih =>
    let q := l + 2 ^ d
    obtain ⟨a, ha, ha'⟩ := ih l hlow
    obtain ⟨b, hb, hb'⟩ := ih q (fun h ↦ (hlow h).trans (Nat.le_add_right _ _))
    have hq : q = l + 2 ^ d := rfl
    have hp : 0 < 2 ^ d := by positivity
    cases rev
    · let j : Fin m := ⟨min m q - 1, by omega⟩
      refine ⟨.node (u j) (hu j) b a, ⟨mem_range_self _, hb, ha⟩,
        fun i hl hh hi S hs ↦ ?_⟩
      simp only [Tree.run, hs, row_true]
      rw [pow_succ] at hh
      have hi' : i.val < m := not_le.mp fun h ↦ Bool.false_ne_true (hi.mpr h)
      have hj : j.val = min m q - 1 := rfl
      split
      · exact hb' i (by omega) (by omega) hi S hs
      · exact ha' i hl (by omega) hi S hs
    · let j : Fin m := ⟨min (m - 1) (q - m - 1), by omega⟩
      refine ⟨.node (u j) (hu j) a b, ⟨mem_range_self _, ha, hb⟩,
        fun i hl hh hi S hs ↦ ?_⟩
      simp only [Tree.run, hs, row_true]
      rw [pow_succ] at hh
      have hlm := hlow rfl
      have hi' := hi.mp rfl
      have hj : j.val = min (m - 1) (q - m - 1) := rfl
      split
      · exact ha' i hl (by omega) hi S hs
      · exact hb' i (by omega) (by omega) hi S hs

/-- A decoder for any oracle returning these bits. At the root, the last bit
selects a half. In each half the remaining inequalities are monotone. -/
theorem decoder (hm : 0 < m) (hu : ∀ j, u j ∉ E) (hd : 2 * m ≤ 2 ^ d) :
    ∃ t : Tree E d, t.Uses u ∧ ∀ i : Fin (2 * m), ∀ S : Set ℂ,
      (∀ j, u j ∈ S ↔ row i j = true) → t.run S = i.val := by
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ] at hd
    let j : Fin m := ⟨m - 1, by omega⟩
    obtain ⟨a, ha, ha'⟩ := half hm hu false d 0 (by simp)
    obtain ⟨b, hb, hb'⟩ := half hm hu true d m (fun _ ↦ le_rfl)
    refine ⟨.node (u j) (hu j) b a, ⟨mem_range_self _, hb, ha⟩, fun i S hs ↦ ?_⟩
    simp only [Tree.run, hs, row_true]
    have hj : j.val = m - 1 := rfl
    split
    · exact hb' i (by omega) (by omega) (by simp; omega) S hs
    · exact ha' i (by omega) (by omega) (by simp; omega) S hs

/-- The very same installed sites attain every possible depth. -/
theorem Installed.depth_iff (h : Installed r E u) (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) :
    (∃ t : Tree E d, t.Uses u ∧ ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (width r (2 * m)),
      t.run (sample z 0 r) = i.val) ↔ 2 * m ≤ 2 ^ d := by
  constructor
  · rintro ⟨t, -, he⟩
    exact Adaptive.card_le ⟨t, he⟩ (width_pos hr _).le
  · intro hd
    obtain ⟨t, ht, he⟩ := decoder hm h.1 hd
    exact ⟨t, ht, fun i z hz ↦ he i _ (h.2 i z hz)⟩

/-- The correspondence is entrywise. The seed, path return and rational control
are three separate experiments, and the two strides can differ. -/
theorem common_table (hm : 0 < m) (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) :
    ∃ (k : ℕ) (u : Fin m → ℂ), 0 < k ∧ Installed r E u ∧ Function.Injective u ∧
      language alpha (fun j : Fin m ↦ j.val * k) =
        language (slope m) (fun j : Fin m ↦ j.val * 2) ∧
      ∀ N : ℕ, ∃ s : Fin (2 * m) → ℕ, (∀ i, N ≤ s i) ∧
        ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (width r (2 * m)), ∀ j : Fin m,
          (u j ∈ sample z 0 r ↔ Fibonacci.record 0 (s i + j.val * k) = true) ∧
          Fibonacci.record 0 (s i + j.val * k) = bit (slope m) 0 (start i + j.val * 2) := by
  obtain ⟨a, -, hu⟩ := install hr hE m
  obtain ⟨k, hk, he, hs⟩ := fivefold hm
  refine ⟨k, _, hk, hu, hu.injective hr, he.trans ((periodic_table hm).exhaust hm).symm,
    fun N ↦ ?_⟩
  obtain ⟨s, hs, ht⟩ := hs N
  refine ⟨s, hs, fun i z hz j ↦ ?_⟩
  rw [hu.2 i z hz j, ht i j, periodic_table hm i j]
  exact ⟨Iff.rfl, rfl⟩

end TDCSG.Tiling.PatternSynthesis
