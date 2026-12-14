/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimGeometry
public import TDCSG.Smoothing.RimContraction

/-!
# Exact classification of the two-sided rim orbits
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h : ℝ} {p q : Path} {z w : ℤ → ℂ}

theorem coord_sq (hh : 0 < h) (a : ℂ) : ‖a‖ ^ 2 = 1 + h * coord h a := by
  rw [coord, mul_div_cancel₀ _ hh.ne']
  ring

theorem Orbit.prev (hz : Orbit h z) (j : ℤ) : ‖1 - z j‖ = ‖z (j - 1)‖ := by
  have he := hz.2 (j - 1)
  rw [sub_add_cancel] at he
  conv_lhs => rw [← he]
  simp [step, twist]

theorem Orbit.patch (hh : 0 < h) (hs : h ≤ 1 / 100) (hz : Orbit h z) (j : ℤ) :
    z j ∈ Horseshoe.patch := by
  have hmem (i : ℤ) : ‖z i‖ ∈ Icc a b := by
    have hi : |coord h (z i)| ≤ 3 := hz.1 i
    obtain ⟨hl, hu⟩ := sq_bounds hh hs hi
    rw [← coord_sq hh] at hl hu
    unfold a b
    constructor <;> nlinarith [norm_nonneg (z i)]
  exact ⟨hmem j, by rw [norm_sub_rev, hz.prev]; exact hmem _⟩

theorem Orbit.reconstruct (hh : 0 < h) (hs : h ≤ 1 / 100) (hz : Orbit h z) (j : ℤ)
    {s : ℝ} (hsig : |s| = 1) (hi : 0 < s * (z j).im) :
    z j = vertex h s (coord h (z j)) (coord h (z (j - 1))) :=
  eq_vertex hh hs (hz.1 j) (hz.1 (j - 1)) hsig (coord_sq hh _) (by rw [hz.prev, coord_sq hh]) hi

/-- Existence and uniqueness for the actual two-sided dynamics. -/
theorem unique_orbit (hh : 0 < h) (hs : h ≤ 1 / 100) (hp : Legal p) :
    ∃! z, Orbit h z ∧ Reads h p z := by
  obtain ⟨x, ⟨hx, he⟩, hu⟩ := unique_radii hh hs hp
  let z := fun j ↦ vertex h (p j).1 (x j) (x (j - 1))
  have ec : coord h ∘ z = x := funext fun j ↦ coord_vertex hh hs (hx j) _ _
  refine ⟨z, ⟨⟨ec.symm ▸ hx, fun j ↦ ?_⟩, fun j ↦ ?_⟩, ?_⟩
  · dsimp only [z]
    rw [add_sub_cancel_right, step_vertex_iff hh hs (hx j) (hx (j + 1)) (hp (j + 1)).abs_sign]
    exact ⟨(p j).2, he j⟩
  · refine ⟨vertex_sign hh hs (hx j) (hx (j - 1)) (hp j).abs_sign, ?_⟩
    rw [ec, ← Function.comp_apply (f := coord h), ec, he]
  · rintro w ⟨hw, hr⟩
    have ew : coord h ∘ w = x := hu _ ⟨hw.1, fun j ↦ (hr j).2⟩
    funext j
    rw [hw.reconstruct hh hs j (hp j).abs_sign (hr j).1]
    exact congrArg₂ (vertex h (p j).1) (congrFun ew j) (congrFun ew (j - 1))

private theorem edge_of_bounds {s t a b r : ℝ} {m : ℤ} (hs : |s| = 1) (ht : |t| = 1)
    (ha : 1 / 8 < a ∧ a < 5 / 24) (hb : 1 / 8 < b ∧ b < 5 / 24)
    (hr : 1 / 12 < r ∧ r < 23 / 12) (he : r = m - (s * a + t * b)) :
    Edge s t m := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hr, hr'⟩ := hr
  rcases (abs_eq (by norm_num)).mp hs with rfl | rfl <;>
    rcases (abs_eq (by norm_num)).mp ht with rfl | rfl
  · have hl : (0 : ℝ) < m := by linarith
    have hu : (m : ℝ) < 3 := by linarith
    norm_cast at hl hu
    exact .inl ⟨rfl, rfl, by omega⟩
  · have hl : (0 : ℝ) < m := by linarith
    have hu : (m : ℝ) < 2 := by linarith
    norm_cast at hl hu
    exact .inr (.inr (.inl ⟨rfl, rfl, by omega⟩))
  · have hl : (0 : ℝ) < m := by linarith
    have hu : (m : ℝ) < 2 := by linarith
    norm_cast at hl hu
    exact .inr (.inr (.inr ⟨rfl, rfl, by omega⟩))
  · have hl : (-1 : ℝ) < m := by linarith
    have hu : (m : ℝ) < 2 := by linarith
    norm_cast at hl hu
    exact .inr (.inl ⟨rfl, rfl, by omega⟩)

theorem Reads.eq (hp : Legal p) (hq : Legal q) (hpz : Reads h p z) (hqz : Reads h q z) :
    p = q := by
  have sign (j : ℤ) : (p j).1 = (q j).1 := by
    have h1 := (hpz j).1
    have h2 := (hqz j).1
    rcases (abs_eq (by norm_num)).mp (hp j).abs_sign with e | e <;>
      rcases (abs_eq (by norm_num)).mp (hq j).abs_sign with f | f <;>
      rw [e] at h1 <;> rw [f] at h2 <;> linarith
  funext j
  refine Prod.ext (sign j) ?_
  have he := (hpz j).2.symm.trans (hqz j).2
  rw [target, target, sign j, sign (j + 1), sub_left_inj] at he
  exact_mod_cast he

/-- No other itinerary occurs anywhere in the full scaled layer. -/
theorem unique_path (hh : 0 < h) (hs : h ≤ 1 / 100) (hz : Orbit h z) :
    ∃! p, Legal p ∧ Reads h p z := by
  have hex (j : ℤ) : ∃ s : ℝ, |s| = 1 ∧ 0 < s * (z j).im := by
    have hi := im_gap (hz.patch hh hs j)
    rcases le_total 0 (z j).im with he | he
    · rw [abs_of_nonneg he] at hi
      exact ⟨1, by norm_num, by linarith⟩
    · rw [abs_of_nonpos he] at hi
      exact ⟨-1, by norm_num, by linarith⟩
  choose s hsign hi using hex
  let x := coord h ∘ z
  have ew (j : ℤ) : ∃ m : ℤ, turn (x j) =
      m - (s j * angle h (x j) (x (j - 1)) + s (j + 1) * angle h (x j) (x (j + 1))) := by
    apply (step_vertex_iff hh hs (hz.1 j) (hz.1 (j + 1)) (hsign (j + 1)) (s j)
      (x (j - 1))).mp
    have e := hz.reconstruct hh hs (j + 1) (hsign _) (hi _)
    rw [add_sub_cancel_right] at e
    exact (congrArg (step 1 (turns h)) (hz.reconstruct hh hs j (hsign _) (hi _)).symm).trans
      ((hz.2 j).trans e)
  choose m hm using ew
  let p := fun j ↦ (s j, m j)
  have hp : Legal p := fun j ↦ edge_of_bounds (hsign j) (hsign (j + 1))
    (angle_bounds hh hs (hz.1 j) (hz.1 (j - 1)))
    (angle_bounds hh hs (hz.1 j) (hz.1 (j + 1))) (turn_bounds (hz.1 j)) (hm j)
  have hr : Reads h p z := fun j ↦ ⟨hi j, hm j⟩
  exact ⟨p, ⟨hp, hr⟩, fun _ hq ↦ hq.2.eq hq.1 hp hr⟩

end

end TDCSG.Smoothing.Horseshoe.Rim
