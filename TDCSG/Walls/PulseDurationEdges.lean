/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PulseDurationBasic

/-!
# Coincidences of two pulse trains

Send a coincident transition to the next transition of the long record. The last
coincidence may need an extra place. When the shorter period divides neither the longer
period nor its double, the preceding transition can take that last coincidence.
-/

@[expose] public section

namespace TDCSG.Walls.PulseDuration

open Finset

variable {n m L q δ : ℕ} {x y : ℕ → Bool}

private theorem charge (hx : Pulse n x) (hy : Pulse m y) (c : Bool) (hd : ¬n ∣ m)
    (hδ : δ = 0 → 2 * m ≤ L ∧ ¬n ∣ 2 * m) :
    2 * count L (hits x y c) ≤ count L (edge y c) + δ := by
  obtain ⟨r, _, he⟩ := hx c
  obtain ⟨s, hs, hf⟩ := hy c
  let S := {i ∈ range L | hits x y c i}
  let T := {i ∈ range L | edge y c i}
  let U : Finset ℕ := if δ = 0 then ∅ else {L}
  let f (i : ℕ) := if i + m < L then i + m else if δ = 0 then i - m else L
  have hst : S ⊆ T := fun i hi ↦ by
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, ha.2⟩
  have aux (i : ℕ) (hi : i ∈ S) : i < L ∧ i % n = r ∧ i % m = s := by
    obtain ⟨hi, ha⟩ := mem_filter.mp hi
    exact ⟨mem_range.mp hi, (he i).mp ha.1, (hf i).mp ha.2⟩
  have sep (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) : n ∣ j - i ∧ m ∣ j - i := by
    obtain ⟨_, ha, hb⟩ := aux i hi
    obtain ⟨_, hc, hd⟩ := aux j hj
    exact ⟨Nat.ModEq.dvd' (ha.trans hc.symm), Nat.ModEq.dvd' (hb.trans hd.symm)⟩
  have hmap : Set.MapsTo f ↑S ↑((T \ S) ∪ U) := by
    intro i hi
    obtain ⟨hl, _, hm⟩ := aux i hi
    apply mem_union.mpr
    dsimp [f]
    split
    · left
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ‹_›, (hf _).mpr (by simpa)⟩, ?_⟩
      intro hj
      exact hd (by simpa using (sep i _ hi hj).1)
    · split
      · have hle : m ≤ i := by have := (hδ ‹_›).1; omega
        left
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
          (hf _).mpr ((Nat.mod_eq_sub_mod hle).symm.trans hm)⟩, ?_⟩
        intro hj
        exact hd (by simpa [show i - (i - m) = m by omega] using (sep _ i hj hi).1)
      · right
        simp [U, *]
  have hinj : Set.InjOn f ↑S := by
    have ord (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) : f i ≠ f j := by
      obtain ⟨hl, _, _⟩ := aux j hj
      have hm := Nat.le_of_dvd (by omega : 0 < j - i) (sep i j hi hj).2
      have hif : i + m < L := by omega
      simp only [f, ite_eq_left hif]
      split_ifs with h e
      · omega
      · intro h
        exact (hδ e).2 (by rw [← show j - i = 2 * m by omega]; exact (sep i j hi hj).1)
      · omega
    intro i hi j hj hij
    exact le_antisymm (le_of_not_gt fun h ↦ ord j i hj hi h hij.symm)
      (le_of_not_gt fun h ↦ ord i j hi hj h hij)
  have hcard := (card_le_card_of_injOn f hmap hinj).trans (card_union_le _ _)
  have hu : #U ≤ δ := by unfold U; split <;> simp; omega
  rw [card_sdiff_of_subset hst] at hcard
  have := card_le_card hst
  change 2 * #S ≤ #T + δ
  omega

/-- Two records with a nondividing pair of periods. A one-period reserve can pay for
the last unpaired coincidence when a double is divisible or the interval is short. -/
theorem nondividing (hx : Pulse n x) (hy : Pulse m y) (hd : ¬n ∣ m)
    (hδ : δ = 0 → 2 * m ≤ L - 1 ∧ ¬n ∣ 2 * m) (hl : (q + δ) * n ≤ L) :
    q ≤ errors L x y := by
  have := hx.edges hl
  have := edge_bound x y L
  have := charge hx hy false hd hδ
  have := charge hx hy true hd hδ
  omega

/-- Comparing short-period edge counts against all available long-period edges. -/
theorem surplus {b : ℕ} (hx : Pulse n x) (hy : Pulse m y)
    (h₁ : (q + b) * n ≤ L) (h₂ : L ≤ b * m) : q ≤ errors L x y := by
  have aux (c : Bool) :
      count (L - 1) (hits x y c) ≤ count (L - 1) (edge y c) ∧
      count (L - 1) (edge y c) ≤ b := by
    refine ⟨card_le_card ?_, (count_mono (by omega : L - 1 ≤ b * m) _).trans
      (hy.edge_count c b).le⟩
    intro i hi
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, he.2⟩
  have := aux false
  have := aux true
  have := hx.edges h₁
  have := edge_bound x y L
  omega

/-- Hamming distance is monotone with observation time. -/
theorem errors_mono {s : ℕ} (h : s ≤ L) (x y : ℕ → Bool) : errors s x y ≤ errors L x y :=
  count_mono h (fun i ↦ x i ≠ y i)

/-- Exact data suffice at twice the largest period minus two. -/
theorem clean {K : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ K)
    (hx : Pulse n x) (hy : Pulse m y) : 1 ≤ errors (2 * K - 2) x y := by
  by_cases hd : n ∣ m
  · have h : 2 * n ≤ m := by
      have := Nat.le_of_dvd (by omega : 0 < m - n) (Nat.dvd_sub hd (dvd_refl n))
      omega
    exact surplus (b := 2) hx hy (L := 2 * m - 2) (by omega) (by omega) |>.trans
      (errors_mono (by omega) _ _)
  · exact nondividing (δ := 1) hx hy hd (by omega) (by omega)

private theorem double_reserve {D : ℕ} (hnm : n < m) (hm : m ≤ D + 1)
    (hD : 6 ≤ D) (hq : 3 ≤ q) (hd : n ∣ 2 * m) : (q + 1) * n ≤ q * D := by
  have h : 3 * n ≤ 2 * m := by
    have := Nat.le_of_dvd (by omega : 0 < 2 * m - 2 * n)
      (Nat.dvd_sub hd (dvd_mul_left n 2))
    omega
  have he : 4 * n ≤ 3 * D := by omega
  have hq' := Nat.mul_le_mul_right (D - n) hq
  rw [Nat.mul_sub, Nat.mul_sub] at hq'
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_left q (by omega : n ≤ D)
  omega

/-- The positive-error separation. The even cutoff also works for its odd successor. -/
theorem noisy {K : ℕ} (hK : 6 ≤ K) (hq : 3 ≤ q) (hnm : n < m) (hm : m ≤ K)
    (hx : Pulse n x) (hy : Pulse m y) :
    q ≤ errors (q * (2 * (K / 2))) x y := by
  let D := 2 * (K / 2)
  change q ≤ errors (q * D) x y
  have hD : 6 ≤ D ∧ m ≤ D + 1 := by unfold D; omega
  by_cases hd : n ∣ m
  · have h : 2 * n ≤ D ∧ 2 * n ≤ m := by
      have := Nat.le_of_dvd (by omega : 0 < m - n) (Nat.dvd_sub hd (dvd_refl n))
      by_cases h : 2 * n = m
      · unfold D
        omega
      · omega
    apply (surplus (b := q) (L := q * min m D) hx hy ?_ ?_).trans
      (errors_mono (Nat.mul_le_mul_left _ (min_le_right _ _)) _ _)
    · rw [← two_mul, Nat.mul_comm 2 q, Nat.mul_assoc]
      exact Nat.mul_le_mul_left q (le_min h.2 h.1)
    · exact Nat.mul_le_mul_left q (min_le_left _ _)
  by_cases hd' : n ∣ 2 * m
  · exact nondividing (δ := 1) hx hy hd (by omega) (double_reserve hnm hD.2 hD.1 hq hd')
  · apply nondividing (δ := 0) hx hy hd
    · have := Nat.mul_le_mul_right D hq
      omega
    · exact Nat.mul_le_mul_left _ (by omega)

end TDCSG.Walls.PulseDuration
