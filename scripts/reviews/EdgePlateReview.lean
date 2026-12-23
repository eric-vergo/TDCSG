/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-!
# Independent checks of edge transcripts and the nine-qubit plate
-/

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Five.EdgeTranscript TDCSG.Scan TDCSG.Tiling.Rhombs
open TDCSG.Supercritical TDCSG.Tiling TDCSG.Tiling.TripleCode
open TDCSG.Tiling.Distance TDCSG.Walls.StarModel

namespace EdgePlateReview

local notation "r" => (5 / 2 : ℝ)

private def leftProbe : Probe := ⟨false, [], .a⟩
private def rightProbe : Probe := ⟨true, [.b, .bInv], .b⟩

/-- A left hit prompts a separate right-endpoint query after two signed turns. -/
def probeRule : Rule
  | [] => .inr leftProbe
  | [true] => .inr rightProbe
  | [true, true] => .inl true
  | _ => .inl false

private theorem central_mem_disk {x : ℂ} (hx : x ∈ Central r) (l : Letter) :
    x ∈ closedBall l.center r := by
  have hR : (1 : ℝ) < criticalRadius 5 := by
    rw [criticalRadius_five]
    exact Real.lt_sqrt_of_sq_lt (by linarith [Real.one_lt_goldenRatio])
  have hx' : ‖x‖ < r - criticalRadius 5 := by
    simpa only [mem_ball, dist_zero_right] using hx.2
  have hl : dist (0 : ℂ) l.center = 1 := by
    cases l <;> simp [Letter.center, leftCenter, rightCenter]
  exact mem_closedBall.mpr ((dist_triangle x 0 l.center).trans (by
    rw [dist_zero_right, hl]
    linarith))

private theorem probeRule_accepts {x y : ℂ} (hx : x ∈ Central r) (hy : y ∈ Central r) :
    Halts r probeRule x y [] true := by
  classical
  have hleft : leftProbe.answer r x y = true := by
    simpa [leftProbe, Probe.answer, Scan.bits, applyWord] using central_mem_disk hx .a
  have hundo : applyWord 5 r [.b, .bInv] y = y := by
    change (permB 5 r).symm (permB 5 r y) = y
    exact Equiv.symm_apply_apply _ _
  have hright : rightProbe.answer r x y = true := by
    simpa [rightProbe, Probe.answer, Scan.bits, hundo] using central_mem_disk hy .b
  apply Halts.ask (q := leftProbe) rfl
  rw [hleft]
  apply Halts.ask (q := rightProbe) rfl
  rw [hright]
  exact Halts.stop rfl

/-- The same rule rejects on its first bit when the left seed is outside its disk. -/
theorem probeRule_rejects (y : ℂ) :
    Halts r probeRule 4 y [] false ∧ ¬ Halts r probeRule 4 y [] true := by
  classical
  have hleft : leftProbe.answer r 4 y = false := by
    have h : (4 : ℂ) ∉ closedBall Letter.a.center r := by
      norm_num [Letter.center, leftCenter, mem_closedBall, dist_eq_norm, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_sub, Complex.norm_real]
    simpa [leftProbe, Probe.answer, Scan.bits, applyWord] using h
  refine ⟨Halts.ask (q := leftProbe) rfl ?_, ?_⟩
  · rw [hleft]
    exact Halts.stop rfl
  · intro h
    cases h with
    | stop hs => cases hs
    | ask hq hrun =>
      have he : _ = leftProbe := Sum.inr.inj hq.symm
      subst he
      rw [hleft] at hrun
      cases hrun with
      | stop hs => cases hs
      | ask hs _ => cases hs

/-- An actual placed rhomb gives a distinct side, a nonempty transport word and
a nearby unused pair that accepts the two-probe rule and reuses that word. -/
theorem transported_acceptance :
    ∃ (t : rhombTiles (penroseSide 1)) (z : ℂ) (i j : Fin 5),
      (0 : ℂ) ∈ (place t : Set ℂ) ∧ (place t : Set ℂ) = gridRhomb z i j ∧ i ≠ j ∧
      ∀ᶠ k : ℕ in atTop,
        let a := chordScale k * z
        let b := chordScale k * (z + dir i)
        let S := (chordScale k * ·) '' penroseSide 1
        a ∈ S ∧ b ∈ S ∧ Halts r probeRule a b [] true ∧
          ∃ w : List Letter, w ≠ [] ∧ WordValid 5 r w a a ∧ applyWord 5 r w a = b ∧
            ∀ ε > (0 : ℝ), ∃ c d : ℂ, c ∈ Central r \ S ∧ d ∈ Central r \ S ∧
              d - c = b - a ∧ 0 < dist c a ∧ dist c a < ε ∧
              WordValid 5 r w c c ∧ applyWord 5 r w c = d ∧ Halts r probeRule c d [] true := by
  obtain ⟨t, z, i, j, ht, hij, he, hs, hk⟩ := exists_placed_edge_at_five_halves 1
  refine ⟨t, z, i, j, ht, he, hij, ?_⟩
  filter_upwards [hk] with k hk
  obtain ⟨ha, hb, w, hw, hab, hshift⟩ := hk
  have hne : w ≠ [] := by
    rintro rfl
    change chordScale k * z = chordScale k * (z + dir i) at hab
    apply dir_ne_zero i
    have heq := mul_left_cancel₀ (chordScale_ne_zero k) hab
    exact add_left_cancel (show z + dir i = z + 0 by simpa using heq.symm)
  have hrun := probeRule_accepts ha hb
  refine ⟨mem_image_of_mem _ hs.1, mem_image_of_mem _ hs.2.1, hrun, w, hne, hw, hab, ?_⟩
  intro ε hε
  obtain ⟨l, ⟨hl, hr⟩, hnear⟩ := ((hshift 0).and
    (hrun.eventually_off_target not_isIntegral_five_halves_sq (finite_scaled_penrose 1 k) ha hb)
    |>.and (tendsto_chordScale.norm.eventually_lt_const (by simpa using hε))).exists
  refine ⟨_, _, hr.1, hr.2.1, by ring, ?_, ?_, hl.2.1, hl.2.2, hr.2.2⟩ <;>
    rw [dist_eq_norm, add_sub_cancel_left]
  · exact norm_pos_iff.mpr (chordScale_ne_zero l)
  · exact hnear

private theorem necklace_le_three : necklaceRadius 5 ≤ 3 := by
  rw [necklaceRadius_five]
  have hs : (2 : ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht : √(4 - √5) ≤ (3 / 2 : ℝ) := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  linarith

/-- At fixed addresses, the empty row and the row with only the middle class
occupied use different physical seeds in the same zero orbit. -/
theorem distinct_registered_seeds :
    ∃ a : Site → Label, Function.Injective (internal ∘ a) ∧
      ∃ x y : ℂ, x ≠ y ∧ x ∈ orbit 5 5 3 3 0 ∧ y ∈ orbit 5 5 3 3 0 ∧
        (∀ j, internal (a j) ∉ sample x 0 3) ∧
        (∀ j, internal (a j) ∈ sample y 0 3 ↔ j.1 = 1) := by
  obtain ⟨a, _, ha, hrows⟩ := OneChart.repeated necklace_le_three 3
  obtain ⟨_, _, hzero⟩ := hrows (fun _ ↦ false)
  obtain ⟨_, _, hone⟩ := hrows (fun k ↦ decide (k = 1))
  obtain ⟨_, ⟨b, hb, rfl, hrowb⟩, _⟩ := hzero 0
  obtain ⟨_, ⟨c, hc, rfl, hrowc⟩, _⟩ := hone 0
  have hb' (j : Site) : internal (a j) ∉ sample (-(2 * proj b)) 0 3 := by
    simpa using (hb.2.2 (internal (a j))).symm.trans (hrowb j)
  have hc' (j : Site) : internal (a j) ∈ sample (-(2 * proj c)) 0 3 ↔ j.1 = 1 := by
    simpa using (hc.2.2 (internal (a j))).symm.trans (hrowc j)
  refine ⟨a, ha, _, _, ?_, hb.2.1, hc.2.1, hb', hc'⟩
  intro he
  apply hb' (1, 0)
  rw [he]
  exact (hc' (1, 0)).mpr rfl

/-- Four losses with a clean class are correctable. Four losses meeting each
class are uncorrectable even when each class keeps at least one site. -/
theorem four_erasures :
    Recoverable column ({(1, 0), (1, 2), (2, 1), (2, 2)} : Finset Site) ∧
      ¬ Recoverable column ({(0, 0), (0, 2), (1, 1), (2, 2)} : Finset Site) ∧
      (∀ k : Fin 3, ∃ l : Fin 3, (k, l) ∉
        ({(0, 0), (0, 2), (1, 1), (2, 2)} : Finset Site)) := by
  rw [TripleCode.recoverable_iff, TripleCode.recoverable_iff]
  decide +kernel

#print axioms probeRule_rejects
#print axioms transported_acceptance
#print axioms distinct_registered_seeds
#print axioms four_erasures
#print axioms eventually_penrose_edge_transport
#print axioms Halts.exists_depth
#print axioms Halts.exists_off_target
#print axioms OneChart.repeated
#print axioms TripleCode.recoverable_iff

end EdgePlateReview
