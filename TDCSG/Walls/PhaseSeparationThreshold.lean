/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PhaseSeparation
public import TDCSG.Continuation.Seven
public import TDCSG.Walls.FiniteErrors
import TDCSG.CriticalRadius.RadiusLens

/-!
# Stabilizer separation and point codes above the threshold
-/

public section

open Set Metric TDCSG.CriticalRadius TDCSG.Family TDCSG.Continuation

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p q : ℂ}

/-- Above the threshold, every open seed can approximate the entire union by
strict turns. Choose a smaller supercritical radius containing the seed and
any given open target. -/
theorem strict_dense_of_superRadius_lt (hn : Admissible n n) (hr : superRadius n n < r)
    (hp : p ∈ openUnion r) : closedUnion r ⊆ closure (strictOrbit n r p) := by
  have h : 0 < r := by linarith [two_le_superRadius hn]
  rw [← closure_openUnion h]
  refine closure_minimal ?_ isClosed_closure
  intro y hy
  have hmem (z : ℂ) (hz : z ∈ openUnion r) :
      ∃ t < r, ∀ s ≥ t, z ∈ closedUnion s := by
    rcases hz with hz | hz
    · exact ⟨_, mem_ball.mp hz, fun _ hs ↦ Or.inl (mem_closedBall.mpr hs)⟩
    · exact ⟨_, mem_ball.mp hz, fun _ hs ↦ Or.inr (mem_closedBall.mpr hs)⟩
  obtain ⟨t, ht, htp⟩ := hmem _ hp
  obtain ⟨u, hu, huy⟩ := hmem _ hy
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hr (max_lt ht hu))
  have ⟨hs', hs''⟩ := max_lt_iff.mp hs
  obtain ⟨hts, hus⟩ := max_lt_iff.mp hs''
  have hd := (allDense_of_superRadius_lt hn hs').2 p (htp s hts.le) (huy s hus.le)
  exact closure_mono (show orbit n n s s p ⊆ strictOrbit n r p from fun _ hz ↦ ⟨s, hsr, hz⟩) hd

theorem strict_dense_leftCenter_of_superRadius_lt (hn : Admissible n n)
    (hr : superRadius n n < r) : closedUnion r ⊆ closure (strictOrbit n r leftCenter) :=
  strict_dense_of_superRadius_lt hn hr (.inl (mem_ball_self (by linarith [two_le_superRadius hn])))

/-- Above the threshold a conjugated turn can cycle either site while fixing the other. -/
theorem exists_conjugate_cycle_of_superRadius_lt (hn : Admissible n n)
    (hr : superRadius n n < r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p) :=
  exists_conjugate_cycle_of_dense (by linarith [hn.left_le])
    (by linarith [two_le_superRadius hn]) ((allDense_of_superRadius_lt hn hr).2 p hp)
    (strict_dense_leftCenter_of_superRadius_lt hn hr) hq hne

/-- Comparable point stabilizers separate all sites in the closed union
strictly above the supercritical threshold. -/
theorem eq_of_stabilizer_inclusion_of_superRadius_lt (hn : Admissible n n)
    (hr : superRadius n n < r) (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r)
    (h : ∀ g : GG n n r r, g.val q = q → g.val p = p) : p = q := by
  by_contra hne
  obtain ⟨g, -, hg, hm, -⟩ := exists_conjugate_cycle_of_superRadius_lt hn hr hp hq hne
  exact hm (h g hg)

private theorem center_notMem_necklace (hn : 5 ≤ n) :
    leftCenter ∉ necklaceLeft n ∪ Neg.neg '' necklaceLeft n := by
  have hcos := three_quarters_le_cos_pi_div hn
  have hpos : 0 < Real.cos (Real.pi / n) := by linarith
  have hi : (Real.cos (Real.pi / n))⁻¹ < 2 := by
    rw [inv_eq_one_div, div_lt_iff₀ hpos]
    linarith
  rintro (hx | ⟨x, hx, he⟩)
  · have h := Necklace.necklaceLeft_dist hn hx
    rw [dist_self] at h
    exact (inv_pos.mpr hpos).ne h
  · have hx' : x = 1 := neg_injective he
    have h := (Necklace.necklaceLeft_dist hn hx).trans_lt hi
    rw [hx', leftCenter, dist_eq_norm] at h
    norm_num at h

theorem strict_dense_leftCenter_five (hr : necklaceRadius 5 ≤ r) :
    closedUnion r ⊆ closure (strictOrbit 5 r leftCenter) := by
  rcases hr.eq_or_lt with rfl | hr
  · by_contra h
    have hp : leftCenter ∈ openUnion (necklaceRadius 5) :=
      .inl (mem_ball_self (by linarith [two_lt_necklaceRadius_five]))
    exact center_notMem_necklace (n := 5) le_rfl
      (five_exceptional_set.subset ⟨hp, fun he ↦ h he.ge⟩)
  · exact strict_dense_leftCenter_of_superRadius_lt five_admissible
      (superRadius_five_eq_necklaceRadius.trans_lt hr)

theorem strict_dense_leftCenter_seven (hr : necklaceRadius 7 ≤ r) :
    closedUnion r ⊆ closure (strictOrbit 7 r leftCenter) := by
  rcases hr.eq_or_lt with rfl | hr
  · by_contra h
    have hp : leftCenter ∈ openUnion (necklaceRadius 7) :=
      .inl (mem_ball_self (by linarith [two_lt_necklaceRadius_seven]))
    exact center_notMem_necklace (n := 7) (by decide)
      (seven_exceptional_set.subset ⟨hp, fun he ↦ h he.ge⟩)
  · exact strict_dense_leftCenter_of_superRadius_lt seven_admissible (superRadius_seven.trans_lt hr)

/-- At and above the fivefold endpoint a single conjugated turn gives five images. -/
theorem exists_conjugate_cycle_five (hr : necklaceRadius 5 ≤ r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG 5 5 r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin 5 ↦ (g ^ i.val).val p) :=
  exists_conjugate_cycle_of_dense (by decide) (by linarith [two_lt_necklaceRadius_five])
    ((allDense_necklaceRadius_five.mono_radius (by decide) (by decide) (by decide)
      two_lt_necklaceRadius_five.le hr).2 p hp) (strict_dense_leftCenter_five hr) hq hne

/-- Separation holds also at the exact order-five endpoint. -/
theorem eq_of_stabilizer_inclusion_five (hr : necklaceRadius 5 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (h : ∀ g : GG 5 5 r r, g.val q = q → g.val p = p) : p = q := by
  by_contra hne
  obtain ⟨g, -, hg, hm, -⟩ := exists_conjugate_cycle_five hr hp hq hne
  exact hm (h g hg)

/-- At and above the sevenfold endpoint a single conjugated turn gives seven images. -/
theorem exists_conjugate_cycle_seven (hr : necklaceRadius 7 ≤ r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG 7 7 r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin 7 ↦ (g ^ i.val).val p) :=
  exists_conjugate_cycle_of_dense (by decide) (by linarith [two_lt_necklaceRadius_seven])
    ((allDense_necklaceRadius_seven.mono_radius (by decide) (by decide) (by decide)
      two_lt_necklaceRadius_seven.le hr).2 p hp) (strict_dense_leftCenter_seven hr) hq hne

/-- Separation holds also at the exact order-seven endpoint. -/
theorem eq_of_stabilizer_inclusion_seven (hr : necklaceRadius 7 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (h : ∀ g : GG 7 7 r r, g.val q = q → g.val p = p) : p = q := by
  by_contra hne
  obtain ⟨g, -, hg, hm, -⟩ := exists_conjugate_cycle_seven hr hp hq hne
  exact hm (h g hg)

variable {ι : Type*} [Nontrivial ι] {P : ι → ℂ}

open Classical in
/-- Every point alphabet with two or more symbols fails the Knill–Laflamme
equations for some family consisting of the identity and one permutation.
Repeated sites fail even for the identity alone. -/
theorem exists_not_kl_of_dense (hn : 1 < n) (hr : 0 < r)
    (ha : AllDense n n r (closedUnion r))
    (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hP : ∀ i, P i ∈ closedUnion r) :
    ∃ g : GG n n r r, ¬ FiniteErrors.KL {1, g} P := by
  by_contra! hkl
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have he := eq_of_stabilizer_inclusion_of_dense hn hr (ha.2 _ (hP i)) hc (hP j)
    (fun g ↦ ((hkl g).same_fixing (by simp) (by simp) j i).mp)
  have hs := (FiniteErrors.kl_iff_common_syndrome i).mp (hkl 1)
  exact hij ((hs 1 (by simp) 1 (by simp) i j).mp he).1

/-- For a fixed alphabet, some finite error budget already detects failure. -/
theorem exists_wordBall_not_kl_of_dense (hn : 1 < n) (hr : 0 < r)
    (ha : AllDense n n r (closedUnion r))
    (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hP : ∀ i, P i ∈ closedUnion r) : ∃ B, ¬ FiniteErrors.KL (FiniteErrors.wordBall n r B) P := by
  classical
  obtain ⟨g, hg⟩ := exists_not_kl_of_dense hn hr ha hc hP
  obtain ⟨B, hB⟩ := FiniteErrors.exists_subset_wordBall {1, g}
  exact ⟨B, fun h ↦ hg (h.mono hB)⟩

open Classical in
theorem exists_not_kl_of_superRadius_lt (hn : Admissible n n)
    (hr : superRadius n n < r) (hP : ∀ i, P i ∈ closedUnion r) :
    ∃ g : GG n n r r, ¬ FiniteErrors.KL {1, g} P :=
  exists_not_kl_of_dense (by linarith [hn.left_le]) (by linarith [two_le_superRadius hn])
    (allDense_of_superRadius_lt hn hr) (strict_dense_leftCenter_of_superRadius_lt hn hr) hP

open Classical in
theorem exists_not_kl_five (hr : necklaceRadius 5 ≤ r) (hP : ∀ i, P i ∈ closedUnion r) :
    ∃ g : GG 5 5 r r, ¬ FiniteErrors.KL {1, g} P :=
  exists_not_kl_of_dense (by decide) (by linarith [two_lt_necklaceRadius_five])
    (allDense_necklaceRadius_five.mono_radius (by decide) (by decide) (by decide)
      two_lt_necklaceRadius_five.le hr) (strict_dense_leftCenter_five hr) hP

open Classical in
theorem exists_not_kl_seven (hr : necklaceRadius 7 ≤ r) (hP : ∀ i, P i ∈ closedUnion r) :
    ∃ g : GG 7 7 r r, ¬ FiniteErrors.KL {1, g} P :=
  exists_not_kl_of_dense (by decide) (by linarith [two_lt_necklaceRadius_seven])
    (allDense_necklaceRadius_seven.mono_radius (by decide) (by decide) (by decide)
      two_lt_necklaceRadius_seven.le hr) (strict_dense_leftCenter_seven hr) hP

end TDCSG.Supercritical
