/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Independent checks of returning fivefold membership experiments
-/

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five
  TDCSG.Five.EdgeTranscript TDCSG.Scan TDCSG.Supercritical
open scoped Topology

namespace RegistrationReview

local notation "R" => criticalRadius 5

theorem zero_mem_central_four : (0 : ℂ) ∈ Central 4 :=
  ⟨mem_orbit_self .., mem_ball_self (by linarith [criticalRadius_lt_five_halves])⟩

/-- Every neighborhood of zero contains another central orbit site matching any prescribed
depth, while the complement of that marked site has pointwise positive certificates. -/
theorem marked_zero (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∃ y ∈ Central 4, 0 < dist (0 : ℂ) y ∧ dist 0 y < ε ∧ Same 5 4 N 0 y) ∧
      (∀ y : Central 4, y.val ≠ 0 → Certificate 5 4 {z : Central 4 | z.val ≠ 0} y) ∧
      ¬ Certificate 5 4 {z : Central 4 | z.val = 0} ⟨0, zero_mem_central_four⟩ := by
  have hfinite (L : ℝ) : (({0} : Set ℂ) ∩ closedBall 0 L).Finite :=
    (finite_singleton _).inter_of_left _
  have hoff : OffRims 5 4 N 0 := offRims_four zero_mem_central_four.1
  obtain ⟨k, hk, hc⟩ := exists_collision hfinite zero_mem_central_four zero_mem_central_four
    hoff hoff hε
  have hclosed : IsClosed {y : Central 4 | y.val = 0} :=
    isClosed_singleton.preimage continuous_subtype_val
  have hcert := (certificates_four_iff_isOpen (D := Central 4) inter_subset_left).mpr
    hclosed.isOpen_compl
  refine ⟨⟨chordScale k, by simpa using hc.1.1,
    by simp [dist_eq_norm, chordScale_ne_zero], by simpa [dist_eq_norm] using hk,
    by simpa using hc.2.2.1⟩, hcert, ?_⟩
  exact no_certificate_four hfinite _

/-- Localization at critical zero tests every competitor in the ambient plane.
The converse uses stability, even though the full plane includes sites with reachable rims. -/
theorem critical_zero_plane (S : Set ℂ) :
    (∃ w : List Letter, (∀ p, applyWord 5 R w p = p) ∧
      ∀ y : ℂ, bits 5 R w 0 = bits 5 R w y → y ∈ S) ↔ S ∈ 𝓝 (0 : ℂ) := by
  let z : (Set.univ : Set ℂ) := ⟨0, mem_univ _⟩
  let T : Set (Set.univ : Set ℂ) := Subtype.val ⁻¹' S
  have hz : z.val ∈ orbit 5 5 R R 0 := mem_orbit_self ..
  have h := certificate_critical_iff_mem_nhds (x := z) (S := T)
    (infinite_orbit_zero_five criticalRadius_five.ge) (fun _ ↦ offRims_critical hz)
  have hT : T ∈ 𝓝 z ↔ S ∈ 𝓝 (0 : ℂ) := by
    change Subtype.val ⁻¹' S ∈ 𝓝 z ↔ S ∈ 𝓝 z.val
    rw [← Filter.mem_map, map_nhds_subtype_val, nhdsWithin_univ]
  rw [← hT, ← h]
  constructor
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, hw, fun y hy ↦ hs y hy⟩
  · rintro ⟨w, hw, hs⟩
    exact ⟨w, hw, fun y hy ↦ hs ⟨y, mem_univ y⟩ hy⟩

/-- For distinct inputs, an actual halting decision also holds at distinct nearby inputs
with the same nonzero displacement, both outside the original two-site set. -/
theorem distinct_halting_collision {x y : ℂ} (hx : x ∈ Central 4) (hy : y ∈ Central 4)
    (hxy : x ≠ y) {f : Rule} {out : Bool} (hrun : Halts 4 f x y [] out) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℂ, a ∈ Central 4 \ ({x, y} : Set ℂ) ∧ b ∈ Central 4 \ ({x, y} : Set ℂ) ∧
      a ≠ b ∧ b - a = y - x ∧ 0 < dist x a ∧ dist x a < ε ∧ 0 < dist y b ∧
      dist y b < ε ∧ Halts 4 f a b [] out := by
  have hfinite (L : ℝ) : (({x, y} : Set ℂ) ∩ closedBall 0 L).Finite :=
    (finite_singleton y |>.insert x).inter_of_left _
  obtain ⟨k, hk, hnear⟩ := ((hrun.eventually_off_target_four hfinite hx hy).and
    (tendsto_chordScale.norm.eventually_lt_const (by simpa using hε))).exists
  have hd (z : ℂ) : dist z (z + chordScale k) = ‖chordScale k‖ := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  refine ⟨_, _, hk.1, hk.2.1, fun h ↦ hxy (add_right_cancel h), by ring, ?_⟩
  rw [hd, hd]
  exact ⟨norm_pos_iff.mpr (chordScale_ne_zero k), hnear,
    norm_pos_iff.mpr (chordScale_ne_zero k), hnear, hk.2.2⟩

/-- A rule may start with a signed query on the first endpoint and, after a hit,
query the second one. -/
def twoProbes : Rule
  | [] => .inr ⟨false, [], .aInv⟩
  | [true] => .inr ⟨true, [], .b⟩
  | [true, true] => .inl true
  | _ => .inl false

private theorem probe_answer_of_dist {q : Probe} {x y : ℂ} (hq : q.word = [])
    (hd : dist (if q.second then y else x) q.letter.center ≤ 4) : q.answer 4 x y = true := by
  classical
  simpa [Probe.answer, hq, applyWord, bits, mem_closedBall] using hd

/-- The accepting branch of the two-endpoint rule is realized by distinct central sites. -/
theorem twoProbes_accepts_distinct :
    ∃ y ∈ Central 4, y ≠ 0 ∧ Halts 4 twoProbes 0 y [] true := by
  obtain ⟨⟨y, hy, hpos, hdist, -⟩, -, -⟩ :=
    marked_zero 1 (by norm_num : 0 < (1 : ℝ))
  have ha : (Probe.mk false [] .aInv).answer 4 0 y = true := by
    apply probe_answer_of_dist rfl
    norm_num [Letter.center, leftCenter, dist_eq_norm]
  have hb : (Probe.mk true [] .b).answer 4 0 y = true := by
    apply probe_answer_of_dist rfl
    calc
      dist y Letter.b.center ≤ dist y 0 + dist 0 Letter.b.center := dist_triangle ..
      _ ≤ 4 := by
        rw [dist_comm y 0, show dist (0 : ℂ) Letter.b.center = 1 by
          norm_num [Letter.center, rightCenter, dist_eq_norm]]
        linarith
  refine ⟨y, hy, (dist_pos.mp hpos).symm, .ask (q := ⟨false, [], .aInv⟩) rfl ?_⟩
  rw [ha]
  apply Halts.ask (q := ⟨true, [], .b⟩) rfl
  rw [hb]
  exact .stop rfl

end RegistrationReview

#print axioms RegistrationReview.zero_mem_central_four
#print axioms RegistrationReview.marked_zero
#print axioms RegistrationReview.critical_zero_plane
#print axioms RegistrationReview.distinct_halting_collision
#print axioms RegistrationReview.twoProbes_accepts_distinct
