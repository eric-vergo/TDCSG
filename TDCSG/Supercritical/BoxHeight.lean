/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.MixedHeightBasic
import TDCSG.Supercritical.BoxHeightPaths
import TDCSG.Supercritical.BoxHeightData

/-!
# Mixed orders below twenty

For each of the seventy-eight pairs with `7 ≤ m < n ≤ 19`, a finite
sector cover supplies a legal path with strictly positive height gain
at every normalized starting point and in every orientation.
-/

namespace TDCSG.Supercritical.Height.Mixed

open Boxes

private theorem contains_child {c : Cell} {z : ℂ} (hz : Contains c z) :
    Contains (c.child false false) z ∨ Contains (c.child false true) z ∨
    Contains (c.child true false) z ∨ Contains (c.child true true) z := by
  obtain ⟨hx, ht, t, hl, hu, hb, ht', hy⟩ := hz
  have h₁ : c.lo ≤ c.hi := by exact_mod_cast (show (c.lo : ℝ) ≤ c.hi by linarith)
  have h₂ : c.bot ≤ c.top := by exact_mod_cast (show (c.bot : ℝ) ≤ c.top by linarith)
  have hx' : 0 ≤ (c.lo + c.hi) / 2 := by omega
  have hy' : 0 ≤ (c.bot + c.top) / 2 := by omega
  rcases le_total z.re (((c.lo + c.hi) / 2 : ℤ) / (4000 : ℝ)) with h | h <;>
    rcases le_total t (((c.bot + c.top) / 2 : ℤ) / (400 : ℝ)) with h' | h'
  · exact Or.inl ⟨hx, ht, t, hl, h, hb, h', hy⟩
  · exact Or.inr (Or.inl ⟨hx, hy', t, hl, h, h', ht', hy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx', ht, t, h, hu, hb, h', hy⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx', hy', t, h, hu, h', ht', hy⟩))

private theorem triple_of_cover {F : Frame} {α β z : ℂ} {c : Cell}
    (hα : Represents F.p F.a α) (hβ : Represents F.q F.b β)
    (hz : Contains c z) (T : Cover) (hc : T.check F c) : Triple F.a F.b F.k z := by
  induction T generalizing c with
  | leaf p q r =>
    rw [Cover.check] at hc
    exact triple_of_checked hα hβ hz hc
  | node _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hc
    rcases contains_child hz with h | h | h | h
    · exact ih₁ h h₁
    · exact ih₂ h h₂
    · exact ih₃ h h₃
    · exact ih₄ h h₄

private theorem root_exists {a : ℕ} (ha : 7 ≤ a) (ha' : a ≤ 19) :
    ∃ α : ℂ, Represents (proposal a) a α := by
  have h := List.all_eq_true.mp roots_checked a (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact represents_of_test (by omega) ha' _ (h.resolve_left ha.not_gt)

private theorem switches_of_cover {a b k : ℕ} {T : Cover} (ha : 7 ≤ a) (ha' : a ≤ 19)
    (hb : 7 ≤ b) (hb' : b ≤ 19)
    (hc : T.check ⟨a, b, k, proposal a, proposal b⟩ (initial (slopeBound a))) :
    TwoOrFourSwitches a b k := by
  obtain ⟨α, hα⟩ := root_exists ha ha'
  obtain ⟨β, hβ⟩ := root_exists hb hb'
  apply twoOrFourSwitches_of_triple ha hb
  intro z hl hu hi hs _
  have hx : 0 < z.re := by linarith
  have hz : Contains (initial (slopeBound a)) z := by
    refine ⟨by norm_num [initial], by norm_num [initial], z.im / z.re, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [initial]; linarith
    · norm_num [initial]; linarith
    · simpa [initial] using div_nonneg hi hx.le
    · rw [div_le_iff₀ hx]
      norm_num [initial]
      linarith
    · rw [mul_div_cancel₀ _ hx.ne']
  exact triple_of_cover (F := ⟨a, b, k, proposal a, proposal b⟩) hα hβ hz T hc

/-- The bound works in both assignments of the two orders to the two centres. -/
public theorem overlap_le_of_small_ne {m n : ℕ} (hm : 7 ≤ min m n) (hmn : m ≠ n)
    (hn : max m n ≤ 19) : overlapSuperRadius m n ≤ 1.98 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp complete (max m n)
    (List.mem_range.mpr (by omega))) (min m n) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b, k, T⟩, hrow, hfit⟩ := List.any_eq_true.mp (h.resolve_left hm.not_gt)
  have hvalid := List.all_eq_true.mp verified _ hrow
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hfit
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  have hab : (a = m ∧ b = n) ∨ (a = n ∧ b = m) := by omega
  exact overlap_le_of_twoOrFourSwitches (by omega) (by omega) hab hvalid.1
    (switches_of_cover (by omega) (by omega) (by omega) (by omega) hvalid.2)

/-- Every overlap orbit is infinite at radius 1.98 for distinct orders
from seven through nineteen. -/
public theorem overlap_le_of_small {m n : ℕ} (hm : 7 ≤ m) (hmn : m < n) (hn : n ≤ 19) :
    overlapSuperRadius m n ≤ 1.98 :=
  overlap_le_of_small_ne (by omega) hmn.ne (by omega)

end TDCSG.Supercritical.Height.Mixed
