/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcGridBasic

/-! # Exact tap span by translating residues around the period -/

@[expose] public section

open TDCSG.Tensor.CrossingPower TDCSG.Tiling.ArcTest
open TDCSG.CriticalRadius.Sturmian

namespace TDCSG.Tiling.ArcGrid

variable {m p q B : ℕ} {T : Fin (2 * m) → Word m} {tap : Fin m → ℕ}

private theorem gridBit_mod_tap (k n : ℕ) :
    gridBit p q k (n % q) = gridBit p q k n := by
  unfold gridBit
  rw [Nat.add_mod, Nat.mul_mod (n % q), Nat.mod_mod,
    ← Nat.mul_mod, ← Nat.add_mod]

theorem readsAt_mod_taps (hpq : p < q) :
    ReadsAt T ((p : ℝ) / q) (fun j ↦ tap j % q) ↔ ReadsAt T ((p : ℝ) / q) tap := by
  rw [readsAt_iff_gridReads hpq, readsAt_iff_gridReads hpq]
  simp only [GridReads, gridBit_mod_tap]

private theorem readsAt_shift {a : ℝ} (c : ℕ) :
    ReadsAt T a (fun j ↦ c + tap j) ↔ ReadsAt T a tap := by
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h i
    exact ⟨x + c * a, fun j ↦ (PatternSynthesis.bit_shift _ _ _ _).symm.trans (hx j)⟩
  · intro h i
    obtain ⟨x, hx⟩ := h i
    refine ⟨x - c * a, fun j ↦ ?_⟩
    rw [PatternSynthesis.bit_shift, sub_add_cancel, hx]

/-- For arbitrary phases the minimum tap can be moved to zero, and every tap can
then be reduced modulo the denominator. This finite test also works for partial tables. -/
theorem span_iff (hm : 0 < m) (hpq : p < q) :
    (∃ tap, SpanLE tap B ∧ ReadsAt T ((p : ℝ) / q) tap) ↔
      ∃ s : Fin m → Fin q, (∃ j, (s j).val = 0) ∧ (∀ j, (s j).val ≤ B) ∧
        GridReads T p q (fun j ↦ (s j).val) := by
  have hq : 0 < q := by omega
  constructor
  · rintro ⟨tap, hB, hread⟩
    obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image tap
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    let t (j : Fin m) := tap j - tap k
    have he : (fun j ↦ tap k + t j) = tap := funext fun j ↦ by
      exact Nat.add_sub_of_le (hk j (Finset.mem_univ _))
    have ht : ReadsAt T ((p : ℝ) / q) t := by
      apply (readsAt_shift (tap k)).mp
      rwa [he]
    exact ⟨fun j ↦ ⟨t j % q, Nat.mod_lt _ hq⟩, ⟨k, by simp [t]⟩,
      fun j ↦ (Nat.mod_le _ _).trans (by dsimp [t]; have := hB j k; omega),
      (readsAt_iff_gridReads hpq).mp ((readsAt_mod_taps hpq).mpr ht)⟩
  · rintro ⟨s, -, hB, hread⟩
    exact ⟨_, fun j k ↦ (hB j).trans (Nat.le_add_left B (s k).val),
      (readsAt_iff_gridReads hpq).mpr hread⟩

/-- When cutting the circle immediately before tap `j`, this is the distance
from its previous distinct occupied residue, or the full period for one residue. -/
def precedingGap (s : Fin m → Fin q) (j : Fin m) : ℕ :=
  q - Finset.univ.sup (fun k ↦ ((s k).val + q - (s j).val) % q)

/-- The largest empty gap between consecutive occupied residues. -/
def largestGap (s : Fin m → Fin q) : ℕ :=
  Finset.univ.sup (precedingGap s)

private theorem gridReads_rotate (hpq : p < q) (s : Fin m → Fin q) (j : Fin m) :
    GridReads T p q (fun k ↦ ((s k).val + q - (s j).val) % q) ↔
      GridReads T p q (fun k ↦ (s k).val) := by
  rw [← readsAt_iff_gridReads hpq, ← readsAt_iff_gridReads hpq, readsAt_mod_taps hpq,
    ← readsAt_shift (s j).val]
  have he : (fun k ↦ (s j).val + ((s k).val + q - (s j).val)) = fun k ↦ (s k).val + q := by
    funext k
    have := (s j).isLt
    omega
  rw [he, ← readsAt_mod_taps hpq]
  simp only [Nat.add_mod_right, Nat.mod_eq_of_lt (Fin.isLt _)]

/-- The span is attainable exactly when a realizing set of residues can be
cut at a gap at least as large as the period minus the span. -/
theorem span_iff_largestGap (hm : 0 < m) (hpq : p < q) :
    (∃ tap, SpanLE tap B ∧ ReadsAt T ((p : ℝ) / q) tap) ↔
      ∃ s : Fin m → Fin q, GridReads T p q (fun j ↦ (s j).val) ∧ q ≤ B + largestGap s := by
  have hq : 0 < q := by omega
  rw [span_iff hm hpq]
  constructor
  · rintro ⟨s, ⟨j, hj⟩, hB, hread⟩
    refine ⟨s, hread, ?_⟩
    have hsup : Finset.univ.sup (fun k ↦ ((s k).val + q - (s j).val) % q) ≤ B := by
      apply Finset.sup_le
      intro k _
      simpa [hj, Nat.mod_eq_of_lt (s k).isLt] using hB k
    have hj' : precedingGap s j ≤ largestGap s := Finset.le_sup (Finset.mem_univ j)
    unfold precedingGap at hj'
    omega
  · rintro ⟨s, hread, hB⟩
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (precedingGap s)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hgap : largestGap s ≤ precedingGap s j := Finset.sup_le fun k hk ↦ hj k hk
    let t (k : Fin m) : Fin q := ⟨((s k).val + q - (s j).val) % q, Nat.mod_lt _ hq⟩
    refine ⟨t, ⟨j, by simp [t]⟩, fun k ↦ ?_,
      (gridReads_rotate hpq s j).mpr hread⟩
    have hsup : (t k).val ≤ Finset.univ.sup (fun l ↦ (t l).val) :=
      Finset.le_sup (f := fun l ↦ (t l).val) (Finset.mem_univ k)
    have hs : Finset.univ.sup (fun l ↦ (t l).val) < q := by
      apply lt_of_le_of_lt (b := q - 1)
      · exact Finset.sup_le fun l _ ↦ by have := (t l).isLt; omega
      · omega
    change largestGap s ≤ q - Finset.univ.sup (fun l ↦ (t l).val) at hgap
    omega

end TDCSG.Tiling.ArcGrid
