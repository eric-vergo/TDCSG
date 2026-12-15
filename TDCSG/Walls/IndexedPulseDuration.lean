/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Walls.IndexedPulseCutoff

/-!
# Sharp order recovery by a finite maximum of cyclic gaps
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration EdgeCrossover PulseCutoff

variable {K t L n m u v r P : ℕ} {s : List ℕ}

/-- Each period paired with its mismatch positions, up to joint translation. -/
def rows (K : ℕ) : List (ℕ × List ℕ) :=
  (List.range (K + 1)).flatMap fun m ↦
    ((List.range m).filter (fun n ↦ decide (3 ≤ n))).flatMap fun n ↦
      ((List.range (n + 1)).filter (fun u ↦ decide (n / 3 ≤ u ∧ u ≤ (n + 1) / 2))).flatMap
        fun u ↦ ((List.range (m + 1)).filter (fun v ↦ decide (m / 3 ≤ v ∧ v ≤ (m + 1) / 2))).flatMap
          fun v ↦ (List.range (n.gcd m)).map fun r ↦ (n.lcm m, row n m u v r)

/-- Required length on the original observation clock, including arbitrary phase. -/
def duration (K t : ℕ) : ℕ :=
  (rows K).toFinset.sup fun p ↦ gap p.2 p.1 (2 * t + 1)

theorem mem_rows :
    (P, s) ∈ rows K ↔ ∃ n m u v r, 3 ≤ n ∧ n < m ∧ m ≤ K ∧ AdmissibleWidth n u ∧
      AdmissibleWidth m v ∧ r < n.gcd m ∧ n.lcm m = P ∧ row n m u v r = s := by
  simp only [rows, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq,
    List.mem_map, Prod.mk.injEq, AdmissibleWidth]
  constructor
  · rintro ⟨m, hm, n, ⟨hnm, hn⟩, u, ⟨_, hu⟩, v, ⟨_, hv⟩, r, hr, hp⟩
    exact ⟨n, m, u, v, r, hn, hnm, by omega, hu, hv, hr, hp⟩
  rintro ⟨n, m, u, v, r, hn, hnm, hm, hu, hv, hr, hp⟩
  exact ⟨m, by omega, n, ⟨hnm, hn⟩, u, ⟨by omega, hu⟩, v, ⟨by omega, hv⟩, r, hr, hp⟩

theorem row_bounds (h : (P, s) ∈ rows K) :
    0 < s.length ∧ s.length ≤ P ∧ P ≤ K * K := by
  obtain ⟨n, m, u, v, r, hn, hnm, hm, hu, hv, hr, rfl, rfl⟩ := mem_rows.mp h
  have hv' : ∀ a b, 2 * 0 < errors (n + (2 * m + 2) / 3 + 1)
      (pulse n u a) (pulse m v b) := fun a b ↦ clean hn hnm hv (by omega)
  refine ⟨((phases_iff (by omega) (by omega)).mpr hv' r hr).1, ?_,
    (Nat.lcm_le_mul (by omega) (by omega)).trans (Nat.mul_le_mul (by omega) hm)⟩
  simpa only [row, ticks, List.length_range] using List.length_filter_le
    (fun i ↦ pulse n u 0 i != pulse m v r i) (List.range (n.lcm m))

theorem identifies_iff_rows :
    EdgeCrossover.Identifies K t L ↔
      ∀ ⦃P s⦄, (P, s) ∈ rows K → Valid s P (2 * t + 1) L := by
  constructor
  · intro h P s hs
    obtain ⟨n, m, u, v, r, hn, hnm, hm, hu, hv, hr, rfl, rfl⟩ := mem_rows.mp hs
    refine (phases_iff (by omega) (by omega)).mpr ?_ r hr
    intro a b
    by_contra! he
    obtain ⟨z, hx, hy⟩ := common_record_iff.mpr he
    exact h hn hnm hm hu hv z hx hy
  intro h n m u v a b hn hnm hm hu hv z hx hy
  have hd : 2 * t < errors L (pulse n u a) (pulse m v b) := by
    apply (phases_iff (by omega) (by omega)).mp _ a b
    exact fun r hr ↦ h (mem_rows.mpr ⟨n, m, u, v, r, hn, hnm, hm, hu, hv, hr, rfl, rfl⟩)
  exact hd.not_ge (common_record_iff.mp ⟨z, hx, hy⟩)

/-- Exact gap maximum for every cutoff and every substitution budget. -/
theorem duration_iff : EdgeCrossover.Identifies K t L ↔ duration K t ≤ L := by
  rw [identifies_iff_rows, duration, Finset.sup_le_iff]
  simp only [List.mem_toFinset]
  constructor
  · rintro h ⟨P, s⟩ hs
    exact (h hs).2
  exact fun h _ _ hs ↦ ⟨(row_bounds hs).1, h _ hs⟩

end TDCSG.Walls.IndexedPulse
