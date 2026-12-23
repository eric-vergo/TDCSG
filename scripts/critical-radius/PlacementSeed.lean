/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SturmianTwoRimsMixed
import TDCSG.Supercritical.Thresholds

/-!
# Two contacts and the orbit of the starting point

Run `lake env lean scripts/critical-radius/PlacementSeed.lean`.
-/

namespace PlacementSeedChecks

open TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Supercritical TDCSG.Suspension Metric

/-- The first seed of an optimal fivefold track with two rim contacts can
already have an infinite orbit at a strictly smaller radius. -/
theorem same_seed (B : ℝ) :
    ∃ (u : Bool → List Letter) (R : ℝ) (z : ℕ → ℂ), B < R ∧
      (∀ x r, R ≤ r ↔ ∃ y, Tracks 5 r u (bit alpha x) y) ∧
      Tracks 5 R u (bit alpha (1 - alpha)) z ∧
      (∀ i, wordCost 5 (u (bit alpha (1 - alpha) i)) (z i) = R ↔ i ≤ 1) ∧
      ∃ s < R, (orbit 5 5 s s (z 0)).Infinite := by
  obtain ⟨hp, ho⟩ := alpha_mem_Ioo
  obtain ⟨h, w, hh, hw⟩ := spell_pair (n := 5) (by decide) hp
    ((alpha_mem_iff (by decide)).mpr (by decide))
  obtain ⟨k, R, hR, _, _, hl, ht, c, _, H, he⟩ :=
    Seam.two_rims hw (by decide) alpha_irrational hp ho hh
      (max (max B (superRadius 5 5)) (selectedCost 5 w alpha 0 h))
  obtain ⟨hBR, hA⟩ := max_lt_iff.mp hR
  obtain ⟨hB, hT⟩ := max_lt_iff.mp hBR
  refine ⟨_, R, _, hB, ht, H, he, ?_⟩
  have hc := (selectedCost_le_iff alpha_irrational hp ho H.pos.le _ _ c h).mpr H.1
  rw [Seam.selectedCost_pair hw hp ho, max_le_iff] at hc
  -- An empty excursion would permit the old placement at zero.
  have hk : k ≠ 0 := by
    intro hk
    have ha := hl.2 ⟨0, rfl⟩
    simp [hk, Seam.pair, Seam.path] at ha
    exact hA.not_ge ha
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hwne : w true ≠ [] := by
    intro hwne
    have heq := hw true 0
    simp [hwne, globalWord, hh] at heq
    exact ho.ne (by exact_mod_cast sub_eq_zero.mp heq)
  obtain ⟨l, v, hlv⟩ := List.exists_cons_of_ne_nil hwne
  -- The true word starts at the far endpoint in the old cost and at
  -- the base in the first step of the excursion.
  have hu : c + h ∈ closedBall l.center R := by
    have hu : wordCost 5 (w true) (c + h) ≤ R :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hc.1)
    rw [hlv, wordCost_cons] at hu
    exact mem_closedBall.mpr ((le_max_left _ _).trans hu)
  have hd : c ∈ closedBall l.center R := by
    have hd := hc.2
    rw [hj, show Seam.path w (j + 1) = Seam.step w ++ Seam.path w j by
      simp [Seam.path, List.replicate_succ], Seam.step, hlv, List.cons_append, List.cons_append,
      wordCost_cons] at hd
    exact mem_closedBall.mpr ((le_max_left _ _).trans hd)
  have hs : c + site h alpha (1 - alpha) 0 ∈ openSegment ℝ c (c + h) := by
    rw [openSegment_eq_image']
    have ha : 1 - alpha ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ho, sub_lt_self 1 hp⟩
    exact ⟨_, ha, by simp [site, Int.fract_eq_self.mpr ⟨ha.1.le, ha.2⟩]⟩
  have hi := (strictConvex_closedBall ℝ l.center R).openSegment_subset hd hu (by simp [hh]) hs
  rw [interior_closedBall' l.center R, mem_ball] at hi
  refine ⟨_, max_lt hT hi, ?_⟩
  have had : Admissible 5 5 := by
    unfold Admissible
    decide
  apply ((allInfinite_closedUnion_iff had).mpr (le_max_left _ _)).2
  cases l
  · exact Or.inl (mem_closedBall.mpr (le_max_right _ _))
  · exact Or.inl (mem_closedBall.mpr (le_max_right _ _))
  · exact Or.inr (mem_closedBall.mpr (le_max_right _ _))
  · exact Or.inr (mem_closedBall.mpr (le_max_right _ _))

open Physics.SpinMask Walls.MixedSpelling

/-- With orders two and five, both words can retain two signed left
turns and still force the two contacts at their placement minimum. -/
theorem nonzero_turns (B : ℝ) :
    ∃ (u : Bool → Word) (R : ℝ) (z : ℕ → ℂ), B < R ∧
      (∀ b, turns (u b) false = 2) ∧
      (∀ x r, R ≤ r ↔ ∃ y, MixedTracks 2 5 r u (bit alpha x) y) ∧
      MixedTracks 2 5 R u (bit alpha (1 - alpha)) z ∧
      ∀ i, (¬ ∃ s < R, Active 2 5 s (u (bit alpha (1 - alpha) i)) (z i)) ↔ i ≤ 1 := by
  have hN : Nat.lcm 2 5 ≠ 0 := by decide
  obtain ⟨hp, ho⟩ := alpha_mem_Ioo
  obtain ⟨h, w, hh, ht, hw⟩ := spell_mixed_pair (m := 2) (n := 5) (by decide) (by decide) hp
    ((alpha_mem_iff hN).mpr (by decide))
  -- The rightmost block executes first. Its global map is the identity.
  let v : Bool → Word := fun b ↦ w b ++ [(false, 2)]
  have hr : root 2 ^ (2 : ℤ) = 1 := by
    change root 2 ^ ((2 : ℕ) : ℤ) = 1
    rw [zpow_natCast]
    exact (isPrimitiveRoot_factor (by decide : 2 ≠ 0)).pow_eq_one
  have hv (b y) : point 2 5 (v b) y = y + (if b then alpha - 1 else alpha) • h := by
    simp [v, point, rot, order, hr, hw]
  obtain ⟨u, _, hu, R, hB, _, _, hmin, _, _, H, he⟩ :=
    unbounded_mixed_two_rims hN alpha_irrational hp ho hh hv B
  refine ⟨_, R, _, hB, fun b ↦ ?_, hmin, H, he⟩
  rw [hu]
  simp [v, ht, turns]

#print axioms same_seed
#print axioms nonzero_turns

end PlacementSeedChecks
