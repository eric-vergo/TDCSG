/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FiniteWindowPaths

/-!
# Finite tests for the number of accessible frames

Explore a connected family of frames, adding the first missing frame along
a path. Only a left edge needs a new disk test. The resulting short paths
give finitely many candidate supports independent of the radius and seed.
-/

@[expose] public section

open Complex Metric Set
open TDCSG.CriticalRadius.ProjectionHeight (Turn)

namespace TDCSG.CriticalRadius.FiniteWindow

variable {m n i k : ℕ} {x : ℂ} {h : ℝ} {A : Set ℂ} {f : ℂ × ℂ}

private theorem exit {F : Finset (ℂ × ℂ)} (hroot : (1, 0) ∈ F)
    (h : Path m n A i f) (hout : f ∉ F) :
    ∃ (u b c : ℂ) (j : ℕ), (u, b) ∈ F ∧ Turn m n j c ∧ (c = rightCenter ∨ (c - b) / u ∈ A) ∧
      (Letter.factor j .a * u, c + Letter.factor j .a * (b - c)) ∉ F := by
  induction h with
  | one => contradiction
  | @step i j u b c _ ht ha ih =>
    by_cases h : (u, b) ∈ F
    · exact ⟨u, b, c, j, h, ht, ha, hout⟩
    · exact ih h

/-- Grow a connected family by the first edge leaving it. The short stored path
to the predecessor replaces the possibly long original prefix. -/
theorem short_support (hN : m.lcm n ≠ 0) (k : ℕ)
    (h : ((k + 1 : ℕ) : ℕ∞) ≤ (frames m n A).encard) :
    ∃ (F : Finset (ℂ × ℂ)) (B : Finset ℂ), (1, 0) ∈ F ∧ F.card = k + 1 ∧
      B.card ≤ k ∧ (B : Set ℂ) ⊆ A ∧ (∀ a ∈ B, CyclotomicSize (m.lcm n) (2 * k - 1) a) ∧
      ∀ f ∈ F, ∃ i ≤ k, Path m n B i f := by
  classical
  induction k with
  | zero =>
    refine ⟨{(1, 0)}, ∅, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro f hf
    rw [Finset.mem_singleton.mp hf]
    exact ⟨0, le_rfl, .one⟩
  | succ k ih =>
    have hlt := (ENat.natCast_lt_natCast.2 (Nat.lt_succ_self (k + 1))).trans_le h
    obtain ⟨F, B, hroot, hF, hB, hsub, hsize, hpaths⟩ := ih hlt.le
    have hnot : ¬frames m n A ⊆ (F : Set (ℂ × ℂ)) := by
      intro hsub'
      apply hlt.not_ge
      simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard hsub'
    obtain ⟨f, ⟨i, hi⟩, hout⟩ := not_subset.1 hnot
    obtain ⟨u, b, c, j, hprev, ht, ha, hnew⟩ := exit hroot hi hout
    obtain ⟨l, hl, hpath⟩ := hpaths _ hprev
    let a := (c - b) / u
    let g := (Letter.factor j .a * u, c + Letter.factor j .a * (b - c))
    have hnext : ∃ C : Finset ℂ, (B : Set ℂ) ⊆ C ∧ C.card ≤ k + 1 ∧ (C : Set ℂ) ⊆ A ∧
        (∀ z ∈ C, CyclotomicSize (m.lcm n) (2 * (↑(k + 1 : ℕ) : ℝ) - 1) z) ∧
        (c = rightCenter ∨ a ∈ C) := by
      have hold (z) (hz : z ∈ B) := (hsize z hz).mono
        (show 2 * (k : ℝ) - 1 ≤ 2 * (↑(k + 1 : ℕ) : ℝ) - 1 by push_cast; linarith)
      rcases ha with ha | ha
      · exact ⟨B, Subset.rfl, by omega, hsub, hold, Or.inl ha⟩
      refine ⟨insert a B, fun _ hx ↦ Finset.mem_insert_of_mem hx,
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hB),
        by simpa only [Finset.coe_insert, insert_subset_iff] using And.intro ha hsub, ?_,
        Or.inr (Finset.mem_insert_self _ _)⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hpath.unrestricted.test_size hN ht).mono (by
          push_cast; linarith [show (l : ℝ) ≤ k by exact_mod_cast hl])
      exact hold z hz
    obtain ⟨C, hinc, hC, hsub', hb, hc⟩ := hnext
    refine ⟨insert g F, C, Finset.mem_insert_of_mem hroot,
      by rw [Finset.card_insert_of_notMem hnew, hF], hC, hsub', hb, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨l + 1, Nat.succ_le_succ hl, .step (hpath.mono hinc) ht hc⟩
    obtain ⟨t, hle, hp⟩ := hpaths _ hx
    exact ⟨t, Nat.le_succ_of_le hle, hp.mono hinc⟩

/-- A certificate for more than `d` frames using paths of length at most `d`. -/
def Supports (m n d : ℕ) (A : Set ℂ) : Prop :=
  A.ncard ≤ d ∧ (∀ a ∈ A, CyclotomicSize (m.lcm n) (2 * d - 1) a) ∧
    ∃ F : Finset (ℂ × ℂ), F.card = d + 1 ∧ ∀ f ∈ F, ∃ i ≤ d, Path m n A i f

theorem Supports.count (ha : Supports m n k A) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (frames m n A).encard := by
  obtain ⟨_, _, F, hF, hp⟩ := ha
  have hsub : (F : Set (ℂ × ℂ)) ⊆ frames m n A := by
    intro f hf
    obtain ⟨i, _, hi⟩ := hp f hf
    exact ⟨i, hi⟩
  simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard hsub

theorem count_iff (hN : m.lcm n ≠ 0) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (frames m n A).encard ↔ ∃ B ⊆ A, Supports m n k B := by
  constructor
  · intro hc
    obtain ⟨F, B, _, hF, hb, hs, hz, hp⟩ := short_support hN k hc
    exact ⟨B, hs, by simpa using hb, fun a ha ↦ hz a ha, F, hF, hp⟩
  · rintro ⟨B, hs, hb⟩
    exact hb.count.trans (encard_le_encard (frames_mono hs))

theorem finite_supports (hN : 3 ≤ m.lcm n) (d : ℕ) :
    {A | Supports m n d A}.Finite :=
  (finite_cyclotomicSize hN (2 * d - 1)).finite_subsets.subset fun _ ha ↦
    fun a hb ↦ ha.2.1 a hb

theorem Supports.finite (ha : Supports m n k A) (hN : 3 ≤ m.lcm n) : A.Finite :=
  (finite_cyclotomicSize hN (2 * k - 1)).subset fun a hb ↦ ha.2.1 a hb

theorem encard_lt (m n k : ℕ) : (m.lcm n : ℕ∞) < ((m.lcm n + k + 1 : ℕ) : ℕ∞) :=
  ENat.natCast_lt_natCast.mpr (by omega)

theorem Supports.nonempty (ha : Supports m n (m.lcm n + k) A) (hN : m.lcm n ≠ 0) :
    A.Nonempty := by
  by_contra hn
  have hs : A ⊆ closedBall (0 : ℂ) (-3) := fun a hb ↦ (hn ⟨a, hb⟩).elim
  exact (encard_lt m n k).not_ge (ha.count.trans (encard_frames_outside hN hs
    (by norm_num [rightDisk, rightCenter])))

/-- Seeds reaching strictly more than the slope budget plus `k` frames. -/
def seeds (m n k : ℕ) (h : ℝ) : Set ℂ :=
  {x | ((m.lcm n + k + 1 : ℕ) : ℕ∞) ≤ (frames m n (closedBall x h)).encard}

theorem seeds_subset (hN : m.lcm n ≠ 0) : seeds m n k h ⊆ rightDisk (h + 2) := by
  intro x hx
  by_contra hbad
  exact (encard_lt m n k).not_ge (le_trans hx (encard_frames_outside hN Subset.rfl hbad))

theorem isClosed_seeds (hN : 3 ≤ m.lcm n) (k : ℕ) (h : ℝ) : IsClosed (seeds m n k h) := by
  have he : seeds m n k h =
      ⋃ A ∈ {A | Supports m n (m.lcm n + k) A}, ⋂ a ∈ A, closedBall a h := by
    ext x
    rw [seeds, mem_ofPred_eq, count_iff (by omega), mem_iUnion₂]
    simp only [mem_iInter, mem_ofPred_eq, exists_prop, subset_def, mem_closedBall, dist_comm x]
    exact exists_congr fun A ↦ and_comm
  rw [he]
  exact (finite_supports hN _).isClosed_biUnion fun _ _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closedBall

end TDCSG.CriticalRadius.FiniteWindow

end
