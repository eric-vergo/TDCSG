/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.FactorLeak

/-! # Arbitrary common samples of a mechanical word

On three sites at most seven patterns occur, counting the phase origin
and the two possible floor changes for each site.
-/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Suspension TDCSG.Tiling.Distance

namespace TDCSG.Tiling.FactorLeak

variable {S : Type}

private def cut (b : ℝ) := 1 - Int.fract b

private theorem floor_same {x y b : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1)
    (hc : cut b ≤ x → cut b ≤ y) : ⌊x + b⌋ = ⌊y + b⌋ := by
  refine le_antisymm ?_ (Int.floor_mono (by linarith))
  have h : ⌊x + b⌋ ≤ ⌊b⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  by_cases he : ⌊x + b⌋ ≤ ⌊b⌋
  · exact he.trans (Int.floor_mono (by linarith))
  have hl : ⌊b⌋ + 1 ≤ ⌊x + b⌋ := by omega
  apply h.trans
  rw [Int.le_floor, Int.cast_add, Int.cast_one] at hl ⊢
  unfold cut Int.fract at hc
  linarith [hc (by linarith)]

private def cuts (a : ℝ) (t : S → ℕ) (s : Finset S) : Finset ℝ :=
  insert 0 ((s.image fun k ↦ cut (t k * a)) ∪
    (s.image fun k ↦ cut ((↑(t k + 1 : ℕ) : ℝ) * a)))

private theorem cuts_card (a : ℝ) (t : S → ℕ) (s : Finset S) :
    (cuts a t s).card ≤ s.card + s.card + 1 := by
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _

private theorem sample_cut (a x : ℝ) (t : S → ℕ) (s : Finset S) :
    ∃ y ∈ cuts a t s, ∀ k ∈ s, bit a x (t k) = bit a y (t k) := by
  let T := (cuts a t s).filter (· ≤ Int.fract x)
  have h0 : 0 ∈ T := Finset.mem_filter.mpr ⟨by simp [cuts], Int.fract_nonneg _⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image T id ⟨0, h0⟩
  obtain ⟨hy, hyx⟩ := Finset.mem_filter.mp hy
  have he (b : ℝ) (hb : cut b ∈ cuts a t s) : ⌊Int.fract x + b⌋ = ⌊y + b⌋ :=
    floor_same (hmax 0 h0) hyx (Int.fract_lt_one x)
      fun h ↦ hmax _ (Finset.mem_filter.mpr ⟨hb, h⟩)
  refine ⟨y, hy, fun k hk ↦ ?_⟩
  have hbit : bit a x (t k) = bit a (Int.fract x) (t k) := by
    simp only [bit, Int.fract, sub_add_eq_add_sub, Int.floor_sub_intCast,
      sub_sub_sub_cancel_right]
  rw [hbit, bit, bit, he _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hk))), he _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)))]

variable [Fintype S] [DecidableEq S]

/-- Occupied sets obtained by sampling all intercepts at the prescribed times. -/
def samples (a : ℝ) (t : S → ℕ) : Finset (Finset S) := by
  classical
  exact Finset.univ.filter fun u ↦ ∃ x, u = occupied (fun k ↦ bit a x (t k))

/-- No choice of three sample times can realize every three-bit string. -/
theorem samples_vcDim_le_two (a : ℝ) (t : S → ℕ) : (samples a t).vcDim ≤ 2 := by
  classical
  apply Finset.sup_le
  intro u hu
  by_contra! h
  obtain ⟨s, hsu, hs⟩ := Finset.exists_subset_card_eq (show 3 ≤ u.card by omega)
  have hsh := Finset.Shatters.mono_right hsu (Finset.mem_shatterer.mp hu)
  have hsub : s.powerset ⊆ (cuts a t s).image
      (fun y ↦ s ∩ occupied (fun k ↦ bit a y (t k))) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hsh (Finset.mem_powerset.mp hv)
    obtain ⟨x, rfl⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨y, hy, he⟩ := sample_cut a x t s
    refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
    ext k
    by_cases hk : k ∈ s
    · simp [hk, mem_occupied, he k hk]
    · simp [hk]
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (cuts_card a t s))
  rw [Finset.card_powerset, hs] at hcard
  norm_num at hcard

variable {L : Type} [DecidableEq L] [Nontrivial L] {V : L → (S → Bool) → ℂ}

/-- Every code on one common sample list at a fixed slope has distance at most two. -/
theorem sample_distance_le_two (h : IsCode V) (a : ℝ) (t : S → ℕ)
    (hV : ∀ i w, V i w ≠ 0 → ∃ x, ∀ k, w k = bit a x (t k)) : distance V ≤ 2 := by
  classical
  apply le_trans _ (samples_vcDim_le_two a t)
  apply h.distance_le_vcDim
  intro i w hw
  obtain ⟨x, hx⟩ := hV i w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, congrArg occupied (funext hx)⟩

/-- In particular, arbitrary common samples of actual fivefold return records obey the bound. -/
theorem record_sample_distance_le_two (h : IsCode V) (t : S → ℕ)
    (hV : ∀ i w, V i w ≠ 0 → ∃ x ∈ Ico (0 : ℝ) 1, ∀ k, w k = Fibonacci.record x (t k)) :
    distance V ≤ 2 := by
  apply sample_distance_le_two h alpha t
  intro i w hw
  obtain ⟨x, hx, he⟩ := hV i w hw
  refine ⟨x, fun k ↦ ?_⟩
  rw [he, Bool.eq_iff_iff, Fibonacci.record_eq hx, Fibonacci.lower, bit, decide_eq_true_eq,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one]

end TDCSG.Tiling.FactorLeak
