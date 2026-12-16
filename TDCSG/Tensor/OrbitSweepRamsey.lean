/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Homogeneous triples for the planar sweep construction -/

public section

open Filter Ultrafilter

namespace TDCSG.Tensor.SweepRamsey

variable {α : Type*} (f : ℕ → ℕ → ℕ → α)

/-- Retain the colour when the last one or two entries are left to be chosen. -/
private lemma extend {a : α}
    (ha : ∀ᶠ x in hyperfilter ℕ, ∀ᶠ y in hyperfilter ℕ, ∀ᶠ z in hyperfilter ℕ, f x y z = a)
    (m : ℕ) :
    ∃ g : Fin m → ℕ, StrictMono g ∧
      (∀ i, ∀ᶠ y in hyperfilter ℕ, ∀ᶠ z in hyperfilter ℕ, f (g i) y z = a) ∧
      (∀ i j, i < j → ∀ᶠ z in hyperfilter ℕ, f (g i) (g j) z = a) ∧
      (∀ i j k, i < j → j < k → f (g i) (g j) (g k) = a) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨g, hg, h₁, h₂, h₃⟩ := ih
    have hn : ∀ᶠ z in hyperfilter ℕ, ∀ i, g i < z := eventually_all.mpr
      fun i ↦ (eventually_gt_atTop (g i)).filter_mono Nat.hyperfilter_le_atTop
    have hp : ∀ᶠ z in hyperfilter ℕ, ∀ i j, i < j → f (g i) (g j) z = a :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr (h₂ i j)
    obtain ⟨z, hz, hz₁, hz₂, hz₃⟩ :=
      (hn.and (ha.and ((eventually_all.mpr h₁).and hp))).exists
    refine ⟨Fin.snoc (α := fun _ ↦ ℕ) g z, ?_, ?_, ?_, ?_⟩
    · intro i j
      cases i using Fin.lastCases with
      | last => exact fun h ↦ ((Fin.le_last j).not_gt h).elim
      | cast i =>
        cases j using Fin.lastCases with
        | last => simp [hz]
        | cast j => simpa using (show i < j → g i < g j from fun hij ↦ hg hij)
    · simpa [Fin.forall_fin_succ'] using And.intro h₁ hz₁
    · simpa [Fin.forall_fin_succ', hz₂, (Fin.le_last _).not_gt] using h₂
    · simpa [Fin.forall_fin_succ', (Fin.le_last _).not_gt] using
        (fun i j ↦ And.intro (h₃ i j) (hz₃ i j))

/-- Every finite colouring of increasing triples of naturals admits a strictly
increasing homogeneous sequence of any requested finite length. -/
theorem triples [Finite α] (m : ℕ) :
    ∃ (g : Fin m → ℕ) (a : α), StrictMono g ∧
      ∀ i j k, i < j → j < k → f (g i) (g j) (g k) = a := by
  have h : ∃ a, ∀ᶠ x in hyperfilter ℕ, ∀ᶠ y in hyperfilter ℕ, ∀ᶠ z in hyperfilter ℕ,
      f x y z = a := by
    apply eventually_exists_iff.mp
    refine Eventually.of_forall fun x ↦ eventually_exists_iff.mp ?_
    refine Eventually.of_forall fun y ↦ eventually_exists_iff.mp ?_
    exact Eventually.of_forall fun z ↦ ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := h
  obtain ⟨g, hg, -, -, hc⟩ := extend f ha m
  exact ⟨g, a, hg, hc⟩

end TDCSG.Tensor.SweepRamsey
