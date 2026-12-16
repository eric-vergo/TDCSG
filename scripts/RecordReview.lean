/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks on golden factors and closed-disk transcripts -/

namespace TDCSG.RecordReview

open Physics Tiling.Distance Tiling.FactorLeak Tiling.GoldenLeak
open CriticalRadius Metric Scan Scan.SwapTranscript Five Five.EdgeTranscript Five.PricedEdge

noncomputable section

/-- One site beyond the sufficient length, the signed gap first vanishes at index ten. -/
theorem length_109 :
    Quiet 109 (1 / 25) ∧ ¬ Quiet 109 (1 / 6000) ∧
    mass (column 5 109 false) 9 - mass (column 5 109 true) 9 = -1 / 25 ∧
    mass (column 5 109 false) 10 = mass (column 5 109 true) 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := attain (m := 5) (n := 109) (by decide) (by decide)
    norm_num at h
    exact h
  · intro h
    have := h.lower
    norm_num at this
  · rw [mass_difference]
    change weight 5 10 - weight 5 9 = _
    norm_num [weight]
  · apply sub_eq_zero.mp
    rw [mass_difference]
    change weight 5 11 - weight 5 10 = _
    norm_num [weight]

/-- Both peak words occur in the support, arbitrarily late in disjoint windows.
Erasing the two adjacent sites removes every difference between them. -/
theorem peak_words (N : ℕ) :
    let w := fun b ↦ word 109 b 5
    (∀ b, column 5 109 b (w b) ≠ 0) ∧
    (∀ i, w false i ≠ w true i ↔ i = 4 ∨ i = 5) ∧
    ∃ s ≥ N, ∃ t ≥ s + 109, ∀ i,
      w false i = Fibonacci.record 0 (s + i.val) ∧
      w true i = Fibonacci.record 0 (t + i.val) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold column
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr _).ne'
    refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨5, by decide, ?_⟩
    · unfold weight
      split <;> positivity
    · norm_num [weight]
  · intro i
    have h := bit_difference (t := 5) (by decide) i
    rw [Fin.ext_iff, Fin.ext_iff]
    change _ ↔ i.val = 4 ∨ i.val = 5
    have he (a b : Bool) :
        a ≠ b ↔ ((if a then 1 else 0) : ℝ) - (if b then 1 else 0) ≠ 0 := by
      cases a <;> cases b <;> norm_num
    rw [he, h]
    split_ifs <;> norm_num <;> omega
  · obtain ⟨s, hs, h₁⟩ := word_record 109 false (t := 5) (by decide) N
    obtain ⟨t, ht, h₂⟩ := word_record 109 true (t := 5) (by decide) (s + 109)
    exact ⟨s, hs, t, ht, fun i ↦ ⟨h₁ i, h₂ i⟩⟩

/-- A different orthonormal basis has no population gap at any site. -/
theorem hidden_basis :
    ∃ U : Bool → Bool → ℂ,
      let V := fun b ↦ mix (column 5 109 false) (column 5 109 true) (U b)
      IsCode V ∧ ∀ k, mass (V false) k = mass (V true) k := by
  let a := (1 + Complex.I) / 2
  let U := fun b c : Bool ↦ if b && c then -a else a
  have hv := isCode (m := 5) (n := 109) (by decide) (by decide)
  refine ⟨U, ?_, ?_⟩
  · intro b c
    rw [mix_overlap hv (by decide)]
    cases b <;> cases c <;> simp [Code.overlap, U, a, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · intro k
    rw [mass_mix (by decide) (by decide), mass_mix (by decide) (by decide)]
    simp [U]

private theorem half_turn {r : ℝ} (h : (0 : ℂ) ∈ closedBall Letter.a.center r) :
    Letter.a.perm 2 r 0 = -2 := by
  rw [Letter.perm_apply_of_mem h, Letter.glob, Letter.factor,
    show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num [Letter.center, leftCenter]

/-- At tangency the first turn fires on the rim and the second idles.
The crossing translates the arrival by four, but moves zero differently. -/
theorem rim_crossing :
    let u : List Letter := [.a, .b]
    bits 2 1 u 0 = [true, false] ∧ applyWord 2 1 u 0 = -2 ∧
    applyWord 2 1 (crossing u) (-2) = 2 ∧ applyWord 2 1 (crossing u) 0 ≠ 4 := by
  dsimp only
  have h : (0 : ℂ) ∈ closedBall Letter.a.center 1 := by
    simp [Letter.center, leftCenter, mem_closedBall]
  have h₁ := half_turn h
  have h₂ : (-2 : ℂ) ∉ closedBall Letter.b.center 1 := by
    rw [mem_closedBall, dist_eq_norm, Letter.center, rightCenter,
      show (-2 : ℂ) - 1 = -3 by norm_num]
    norm_num
  have hz : applyWord 2 1 [.a, .b] 0 = -2 := by
    simp only [applyWord, h₁]
    exact diskRotation_of_notMem h₂
  refine ⟨by simp [bits, h, h₁, h₂], hz, ?_, ?_⟩
  · rw [crossing_translation hz rfl]
    norm_num
  · intro he
    have ho := applyWord_mem_orbit (crossing [.a, .b]) (mem_orbit_self 2 2 1 1 0)
    rw [he] at ho
    obtain ⟨g, hg, hg'⟩ := ho
    have hb := norm_le_of_mem_diskUnion (apply_mem_diskUnion hg (Or.inl h))
    rw [hg'] at hb
    norm_num at hb

/-- Two different seeds share the crossing branch. The second seed starts at
the left center and lies on the rim of the right disk at the last test. -/
theorem shared_crossing :
    let q := crossing [.a]
    bits 2 2 q (-2) = bits 2 2 q (-1) ∧
    applyWord 2 2 q (-2) = 2 ∧ applyWord 2 2 q (-1) = 3 := by
  have h : (0 : ℂ) ∈ closedBall Letter.a.center 2 := by
    norm_num [Letter.center, leftCenter, mem_closedBall]
  have hz : applyWord 2 2 [.a] 0 = -2 := half_turn h
  have h₁ : Letter.aInv.perm 2 2 (-2) = 0 := by
    have ht := apply_undo 2 2 [.a] 0
    rw [hz] at ht
    exact ht
  have h₂ : Letter.aInv.perm 2 2 (-1) = -1 := by
    rw [Letter.perm_apply_of_mem (by simp [Letter.center, leftCenter, mem_closedBall])]
    simp [Letter.glob, Letter.center, leftCenter]
  have hb : bits 2 2 (crossing [.a]) (-2) = bits 2 2 (crossing [.a]) (-1) := by
    change bits 2 2 [.aInv, .b] (-2) = bits 2 2 [.aInv, .b] (-1)
    rw [bits_cons_eq, h₁, h₂, bits_cons_eq]
    norm_num [bits, Letter.center, leftCenter, rightCenter, mem_closedBall, dist_eq_norm,
      show (-1 : ℂ) - 1 = -2 by norm_num, show (-2 : ℂ) + 1 = -1 by norm_num]
  refine ⟨hb, ?_, ?_⟩
  · rw [crossing_translation hz rfl]
    norm_num
  · rw [crossing_translation hz hb]
    norm_num

/-- Any finite decision at the origin persists for some arbitrarily expensive
competitor in the first slot. Once given both candidates, one fixed returning
experiment distinguishes them. -/
theorem adaptive_and_returning {f : Rule} {out : Bool}
    (hrun : Halts (5 / 2) f 0 0 [] out) (N L : ℕ) :
    ∃ x : ℂ, ∃ hx : x ∈ orbit 5 5 (5 / 2) (5 / 2) 0,
      x ≠ 0 ∧ L < zeroCost hx ∧ Same 5 (5 / 2) N 0 x ∧ Halts (5 / 2) f x 0 [] out ∧
      ∃ w : List Letter, w.length ≤ 8 * (28 * zeroCost hx ^ 2 + 5 * zeroCost hx) ∧
        (∀ z, applyWord 5 (5 / 2) w z = z) ∧ bits 5 (5 / 2) w 0 ≠ bits 5 (5 / 2) w x := by
  obtain ⟨D, hD⟩ := hrun.exists_depth
  let M := max (max D N) (28 * L ^ 2 + 5 * L)
  have hc : (0 : ℂ) ∈ Central (5 / 2) :=
    ⟨mem_orbit_self .., by simpa [mem_ball] using criticalRadius_lt_five_halves⟩
  have hr := offRims_of_not_isIntegral (N := M) not_isIntegral_five_halves_sq hc.1
  obtain ⟨j, -, hj⟩ := exists_collision (S := {0})
    (fun _ ↦ (Set.finite_singleton _).inter_of_left _) hc hc hr hr zero_lt_one
  let x := 0 + chordScale j
  have hx : x ∈ orbit 5 5 (5 / 2) (5 / 2) 0 := hj.1.1.1
  have hn : x ≠ 0 := hj.1.2
  have hs (d : ℕ) (hd : d ≤ M) : Same 5 (5 / 2) d 0 x :=
    fun w hw ↦ hj.2.2.1 w (hw.trans hd)
  have hz (l : ℕ) : (0 : ℂ) ∈ depthImage (5 / 2) l := ⟨[], Nat.zero_le _, rfl⟩
  refine ⟨x, hx, hn, cost_gt_of_same_five_halves (hz L) hx hn.symm (hs _ (le_max_right ..)),
    hs _ (le_trans (le_max_right ..) (le_max_left ..)),
    hD _ _ (hs _ (le_trans (le_max_left ..) (le_max_left ..))) (fun _ _ ↦ rfl), ?_⟩
  obtain ⟨w, hw, hw', hsep⟩ := exists_returning_word_five_halves (L := zeroCost hx) [0, x]
    (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hz _
      · exact mem_depthImage_zeroCost hx)
  refine ⟨w, ?_, hw', fun he ↦ hn (hsep 0 (by simp) x (by simp) he).symm⟩
  simpa [← Nat.mul_assoc] using hw

#print axioms length_109
#print axioms peak_words
#print axioms hidden_basis
#print axioms rim_crossing
#print axioms shared_crossing
#print axioms adaptive_and_returning

end

end TDCSG.RecordReview
