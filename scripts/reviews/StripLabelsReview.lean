/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream counterprobes for the strip labels -/

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Physics.Code

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels.Review

open RankGaps SeparatedMasks

/-- Exchange the first pair at width four and leave the second pair in order. -/
def firstPair : Word 2 := fun i ↦ decide (i = 0)

/-- The binary word whose only one is in position `j`. -/
def oneAt (j : Fin 4) : Word 4 := fun i ↦ decide (i = j)

theorem sameSites :
    Set.range (relabel firstPair) = Set.range (OffLine.placement 4) ∧
      Function.Injective (relabel firstPair) ∧ offLine (relabel firstPair) (0, 1) = 6 :=
  ⟨relabel_range _, relabel_injective _, relabel_count _ (by decide)⟩

theorem singleEndpoint (x : Fin 4 × Site) :
    full 4 x = OffLine.placement 4 x + if x = (2, true, true) then Complex.I else 0 := by
  obtain ⟨j, a, c⟩ := x
  fin_cases j <;> cases a <;> cases c <;>
    apply Complex.ext <;>
    norm_num [full, raised, OffLine.placement, OffLine.strip, linkLabel, FiniteSwitch.twice,
      finTwoEquiv]

theorem lastRow :
    let w := PatternSynthesis.row (m := 4) 7
    ¬Realizable (OffLine.placement 4) w ∧
      ∃ U : Set (Fin 4 × Site → ℂ), IsOpen U ∧ full 4 ∈ U ∧
        ∃ θ t b, ∀ z ∈ U, StrictCut z θ t w b := by
  dsimp only
  constructor
  · intro h
    obtain ⟨r, hr, he⟩ := (strip_menu (by decide : 0 < 4) _).mp h
    have heq := PatternSynthesis.row_injective 4 he
    subst r
    exact (by decide : ¬(7 : Fin 8).val + 2 ≤ 8) hr
  · obtain ⟨U, hU, hz, _, hc⟩ := full_movable (by decide : 0 < 4)
    exact ⟨U, hU, hz, hc 7⟩

theorem middleRows :
    ¬Realizable (relabel firstPair) (prefixWord (1 : Fin 5)) ∧
      Realizable (relabel firstPair) (prefixWord (3 : Fin 5)) := by
  constructor
  · intro h
    have he := ((relabel_menu (by decide) firstPair _).mp h).2 (left (0 : Fin 2))
    rw [partner_left (rfl : firstPair 0 = true)] at he
    exact (by decide : prefixWord (1 : Fin 5) (right (0 : Fin 2)) ≠
      prefixWord (1 : Fin 5) (left (0 : Fin 2))) he
  · exact prefix_realized (by decide) firstPair 3 (by decide)

theorem mixedProfiles :
    oneAt 0 ≠ oneAt 1 ∧
      profile (relabel firstPair) (oneAt 0) = profile (relabel firstPair) (oneAt 1) ∧
      profile (relabel firstPair) (oneAt 2) ≠ profile (relabel firstPair) (oneAt 3) := by
  refine ⟨fun h ↦ (by decide : oneAt 0 0 ≠ oneAt 1 0) (congrFun h 0), ?_, ?_⟩
  · apply (record_iff (by decide)).mpr
    funext i
    fin_cases i <;> decide
  · intro h
    have he := profile_iff.mp h _ middleRows.2
    exact (by decide : mismatches (oneAt 2) (prefixWord (3 : Fin 5)) ≠
      mismatches (oneAt 3) (prefixWord (3 : Fin 5))) he

theorem budgets :
    ¬Resolves (OffLine.placement 4) 3 ∧ Resolves (OffLine.placement 4) 4 ∧
      (∀ q, ¬Resolves (relabel firstPair) q) ∧
      ¬Extracts (relabel firstPair) 2 ∧ Extracts (relabel firstPair) 3 ∧
      Nat.card (Set.range (profile (relabel firstPair))) = 12 := by
  have hk : 2 ≤ (2 : ℕ) := le_rfl
  have hs : (Finset.univ.filter fun i ↦ firstPair i = true).card = 1 := by decide
  refine ⟨fun h ↦ (by decide : ¬4 ≤ 3) ((strip_read_iff hk).mp h),
    (strip_read_iff hk).mpr le_rfl, ?_, ?_, ?_, ?_⟩
  · intro q h
    exact Bool.noConfusion (((relabel_read_iff hk firstPair q).mp h).1 0)
  · rw [extract_iff hk, hs]
    decide
  · rw [extract_iff hk, hs]
  · rw [classes hk, Fin.prod_univ_two]
    decide

theorem commonAndExtra :
    let V := PatternCapacity.column 4
    Optimal (k := 2) (OffLine.placement 4) V ∧ Optimal (relabel firstPair) V ∧
      Optimal (paired 2) V ∧ Optimal (k := 2) (full 4) V ∧
      Recoverable V {0} ∧ ¬Recoverable V {0, 1} ∧
      ∃ W, Optimal (k := 2) (full 4) W ∧ ¬Optimal (relabel firstPair) W := by
  have hk : 2 ≤ (2 : ℕ) := le_rfl
  obtain ⟨hc, hs, hr⟩ := common_code hk
  have hsingle (j : Fin 4) : Recoverable (PatternCapacity.column 4) {j} :=
    (hr {j}).mpr (by simp)
  refine ⟨⟨hc, fun i w h ↦ (hs i w h).1, hsingle⟩,
    ⟨hc, fun i w h ↦ (hs i w h).2.1 firstPair, hsingle⟩,
    ⟨hc, fun i w h ↦ (hs i w h).2.1 (fun _ ↦ true), hsingle⟩,
    ⟨hc, fun i w h ↦ (hs i w h).2.2, hsingle⟩,
    hsingle 0, fun h ↦ (by decide : ¬({0, 1} : Finset (Fin 4)).card ≤ 1) ((hr _).mp h), ?_⟩
  obtain ⟨W, hf, ho⟩ := extra_code hk
  exact ⟨W, hf, fun h ↦ ho ((optimal_iff hk).mp h)⟩

theorem supportSaturation (V : Fin 2 → Word 4 → ℂ) (h : Optimal (relabel firstPair) V) :
    (∃ i, V i (PatternSynthesis.row (m := 4) 2) ≠ 0) ∧
      ∀ i, V i (PatternSynthesis.row (m := 4) 3) = 0 := by
  have hk : 2 ≤ (2 : ℕ) := le_rfl
  have hocc := strip_support hk ((optimal_iff hk).mp h)
  constructor
  · exact (hocc _).mpr ((paired_menu (by decide) _).mpr ⟨2, rfl, rfl⟩)
  · intro i
    by_contra hi
    obtain ⟨r, hp, hr⟩ := (paired_menu (by decide) _).mp ((hocc _).mp ⟨i, hi⟩)
    have heq := PatternSynthesis.row_injective 4 hr
    subst r
    exact (by decide : (3 : Fin 8).val % 2 ≠ 0) hp

section

set_option linter.hashCommand false

#print axioms sameSites
#print axioms singleEndpoint
#print axioms lastRow
#print axioms middleRows
#print axioms mixedProfiles
#print axioms budgets
#print axioms commonAndExtra
#print axioms supportSaturation

end

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels.Review
