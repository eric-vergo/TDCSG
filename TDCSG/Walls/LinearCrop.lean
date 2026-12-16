/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.LinearCropGeometry
public import TDCSG.Tiling.PatternSynthesis

/-! # The sharp common table in a surviving linear crop -/

@[expose] public noncomputable section

open Set Metric TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Suspension
open TDCSG.Supercritical
open TDCSG.Five TDCSG.Five.Label
open TDCSG.Tiling TDCSG.Tiling.PatternSynthesis
open TDCSG.Walls.AdaptiveRow TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.Walls.LinearCrop

variable {m d : ℕ} {r N : ℝ} {E : Set ℂ} {c : ℂ} {u : Fin m → ℂ}

/-- The surviving part of chart zero in a closed internal crop. -/
def observation (r : ℝ) (E : Set ℂ) (c : ℂ) (N : ℝ) (z : ℂ) : Set ℂ :=
  (sample z 0 r ∩ closedBall c N) \ E

/-- One list realizes the common table throughout the enlarged physical packets. -/
def InstalledInCrop (r : ℝ) (E : Set ℂ) (c : ℂ) (N : ℝ) (u : Fin m → ℂ) : Prop :=
  (∀ j, u j ∈ closedBall c N \ E) ∧
    ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (2 * tolerance r m),
      ∀ j, u j ∈ sample z 0 r ↔ PatternSynthesis.row i j = true

theorem InstalledInCrop.mem_observation_iff (h : InstalledInCrop r E c N u)
    (i : Fin (2 * m)) {z : ℂ} (hz : z ∈ closedBall (seed i) (2 * tolerance r m)) (j : Fin m) :
    u j ∈ observation r E c N z ↔ PatternSynthesis.row i j = true := by
  have hj := h.1 j
  exact ⟨fun ht ↦ (h.2 i z hz j).mp ht.1.1, fun ht ↦ ⟨⟨(h.2 i z hz j).mpr ht, hj.1⟩, hj.2⟩⟩

theorem InstalledInCrop.installed (h : InstalledInCrop r E c N u)
    (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) : Installed r E u := by
  refine ⟨fun j ↦ (h.1 j).2, fun i z hz ↦ h.2 i z (mem_closedBall.mpr ?_)⟩
  have hw := width_le_tolerance hr hm
  exact (mem_closedBall.mp hz).trans (by linarith [tolerance_pos hr m])

theorem InstalledInCrop.injective (h : InstalledInCrop r E c N u)
    (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) : Function.Injective u :=
  (h.installed hr hm).injective hr

/-- All leaves together must accommodate every packet, even on its center. -/
theorem InstalledInCrop.depth_iff (h : InstalledInCrop r E c N u)
    (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) :
    (∃ t : Tree E d, t.Uses u ∧
      ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (2 * tolerance r m),
        t.run (observation r E c N z) = i.val) ↔ 2 * m ≤ 2 ^ d := by
  constructor
  · rintro ⟨t, hu, ht⟩
    have hcard : Adaptive r (2 * m) (2 * tolerance r m) E d := by
      refine ⟨t, fun i z hz ↦ ?_⟩
      have same : ∀ {k : ℕ} (a : Tree E k), a.Uses u →
          a.run (observation r E c N z) = a.run (sample z 0 r) := by
        intro k a ha
        induction a with
        | leaf => rfl
        | node w hw yes no hy hn =>
          rw [Tree.Uses] at ha
          obtain ⟨j, rfl⟩ := ha.1
          have he := (h.mem_observation_iff i hz j).trans (h.2 i z hz j).symm
          by_cases hs : u j ∈ sample z 0 r
          · simp only [Tree.run, hs, he.mpr hs, ite_true, hy ha.2.1]
          · simp only [Tree.run, hs, mt he.mp hs, ite_false, hn ha.2.2]
      rw [← same t hu]
      exact ht i z hz
    exact hcard.card_le (by positivity [tolerance_pos hr m])
  · intro hd
    obtain ⟨t, ht, ht'⟩ := decoder hm (fun j ↦ (h.1 j).2) hd
    exact ⟨t, ht, fun i z hz ↦ ht' i _ (h.mem_observation_iff i hz)⟩

/-- An erasure with no uniform bound on its gaps leaves a closed ball of every
positive radius disjoint from it. -/
theorem exists_surviving_crop (hE : ¬ RelativelyDense E) (hN : 0 < N) :
    ∃ c : ℂ, closedBall c N ⊆ Eᶜ := by
  by_contra! h
  apply hE
  refine ⟨N, hN, fun c ↦ ?_⟩
  obtain ⟨w, hw, he⟩ := not_subset.mp (h c)
  exact ⟨w, by simpa only [mem_compl_iff, not_not] using he,
    by rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hw⟩

/-- The crop centre and the erasure can be arbitrary, provided the closed ball survives. -/
theorem install (hr : necklaceRadius 5 ≤ r) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ), 0 < m → ∀ (E : Set ℂ) (c : ℂ),
      closedBall c (C * m) ⊆ Eᶜ →
      ∃ a : Fin m → Label, (∀ j, weight (a j) = 0) ∧
        InstalledInCrop r E c (C * m) (internal ∘ a) := by
  obtain ⟨C, hC, hs⟩ := exists_crop_factor hr
  refine ⟨C, hC, fun m hm E c hE ↦ ?_⟩
  choose a ha hc hb using hs m hm c
  exact ⟨a, ha, fun j ↦ ⟨hc j, hE (hc j)⟩,
    fun i z hz j ↦ (hb j i z hz).trans (row_true i j).symm⟩

/-- The same columns admit golden return times, a rational control and placement
in any surviving closed crop of the specified radius. -/
theorem common_table (hr : necklaceRadius 5 ≤ r) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ), 0 < m → ∃ k > 0,
      language alpha (fun j : Fin m ↦ j.val * k) =
        language (slope m) (fun j : Fin m ↦ j.val * 2) ∧
      ∀ (E : Set ℂ) (c : ℂ), closedBall c (C * m) ⊆ Eᶜ →
        ∃ u : Fin m → ℂ, InstalledInCrop r E c (C * m) u ∧
          ∀ L : ℕ, ∃ s : Fin (2 * m) → ℕ, (∀ i, L ≤ s i) ∧
            ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) (2 * tolerance r m), ∀ j : Fin m,
              (u j ∈ observation r E c (C * m) z ↔ Fibonacci.record 0 (s i + j.val * k) = true) ∧
              Fibonacci.record 0 (s i + j.val * k) = bit (slope m) 0 (start i + j.val * 2) := by
  obtain ⟨C, hC, hc⟩ := install hr
  refine ⟨C, hC, fun m hm ↦ ?_⟩
  obtain ⟨k, hk, he, hs⟩ := fivefold hm
  refine ⟨k, hk, he.trans ((periodic_table hm).exhaust hm).symm, fun E c hE ↦ ?_⟩
  obtain ⟨a, -, ha⟩ := hc m hm E c hE
  refine ⟨_, ha, fun L ↦ ?_⟩
  obtain ⟨s, hs, ht⟩ := hs L
  refine ⟨s, hs, fun i z hz j ↦ ?_⟩
  rw [ha.mem_observation_iff i hz j, ht i j, periodic_table hm i j]
  exact ⟨Iff.rfl, rfl⟩

end TDCSG.Walls.LinearCrop
