/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimTopology

/-!
# Constant-sign paths and the original four-symbol survivor
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h s : ℝ} {p : Path} {z : ℤ → ℂ} {b : ℤ → Bool} {n : ℕ}

/-- Read the integer winding of a same-sign edge from its strip. -/
def winding (s : ℝ) (i : Bool) : ℤ := if s = 1 then (if i then 2 else 1) else (if i then 1 else 0)

/-- The strip itinerary with prescribed sign. -/
def stripPath (s : ℝ) (b : ℤ → Bool) : Path := fun j ↦ (s, winding s (b j))

theorem legal_stripPath (hsig : |s| = 1) (b : ℤ → Bool) : Legal (stripPath s b) := by
  intro j
  rcases (abs_eq (by norm_num)).mp hsig with rfl | rfl <;>
    cases he : b j <;> norm_num [Edge, stripPath, winding, he]

private theorem edge_band {a c s t : ℝ} {m : ℤ} (he : Edge s t m)
    (ha : 1 / 8 < a ∧ a < 5 / 24) (hc : 1 / 8 < c ∧ c < 5 / 24) (i : Bool) :
    m - (s * a + t * c) ∈ band i ↔ t = s ∧ m = winding s i := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hc, hc'⟩ := hc
  rcases he with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    cases i <;> norm_num [band, lower, winding] <;>
    first | constructor <;> linarith | intro h; linarith

/-- A strip reading rules out a change of sign and determines the winding. -/
theorem band_iff (hh : 0 < h) (hs : h ≤ 1 / 100) (hz : Orbit h z) (hp : Legal p)
    (hr : Reads h p z) (j : ℤ) (i : Bool) :
    turns h ‖z j‖ ∈ band i ↔ (p (j + 1)).1 = (p j).1 ∧ (p j).2 = winding (p j).1 i := by
  change turn (coord h (z j)) ∈ band i ↔ _
  rw [(hr j).2]
  exact edge_band (hp j) (angle_bounds hh hs (hz.1 j) (hz.1 (j - 1)))
    (angle_bounds hh hs (hz.1 j) (hz.1 (j + 1))) i

/-- Only the sign at time zero needs to be specified. -/
theorem reads_stripPath_iff (hh : 0 < h) (hs : h ≤ 1 / 100) (hsig : |s| = 1)
    (hz : Orbit h z) :
    Reads h (stripPath s b) z ↔ 0 < s * (z 0).im ∧ ∀ j, turns h ‖z j‖ ∈ band (b j) := by
  constructor
  · intro hr
    exact ⟨(hr 0).1, fun j ↦ (band_iff hh hs hz (legal_stripPath hsig b) hr j _).mpr ⟨rfl, rfl⟩⟩
  rintro ⟨hi, hb⟩
  obtain ⟨p, ⟨hp, hr⟩, _⟩ := unique_path hh hs hz
  have he (j : ℤ) := (band_iff hh hs hz hp hr j _).mp (hb j)
  have hsign (j : ℤ) : (p j).1 = s := by
    induction j using Int.induction_on with
    | zero =>
      have hi' := (hr 0).1
      rcases (abs_eq (by norm_num)).mp (hp 0).abs_sign with e | e <;>
        rcases (abs_eq (by norm_num)).mp hsig with rfl | rfl <;> rw [e] at hi' <;> linarith
    | succ k ih => exact (he _).1.trans ih
    | pred k ih =>
      have hk := (he (-(k : ℤ) - 1)).1
      rw [sub_add_cancel] at hk
      exact hk.symm.trans ih
  have e : p = stripPath s b := by
    funext j
    exact Prod.ext (hsign j) ((he j).2.trans (by rw [hsign j]; rfl))
  rwa [← e]

/-- For every two-sided strip itinerary there are exactly two physical orbits,
distinguished by their initial signs. -/
theorem unique_strip_orbit (hh : 0 < h) (hs : h ≤ 1 / 100) (hsig : |s| = 1)
    (b : ℤ → Bool) :
    ∃! z, Orbit h z ∧ 0 < s * (z 0).im ∧ ∀ j, turns h ‖z j‖ ∈ band (b j) := by
  obtain ⟨z, ⟨hz, hr⟩, hu⟩ := unique_orbit hh hs (legal_stripPath hsig b)
  refine ⟨z, ⟨hz, (reads_stripPath_iff hh hs hsig hz).mp hr⟩, ?_⟩
  exact fun w hw ↦ hu w ⟨hw.1, (reads_stripPath_iff hh hs hsig hw.1).mpr hw.2⟩

theorem orbit_periodic (hh : 0 < h) (hs : h ≤ 1 / 100) (hz : Orbit h z) (hp : Legal p)
    (hr : Reads h p z) {k : ℤ} (hk : Function.Periodic p k) : Function.Periodic z k := by
  have he : (fun j ↦ p (k + j)) = p := funext fun j ↦ by rw [add_comm, hk j]
  have hr' := hr.translate k
  rw [he] at hr'
  have ez := (unique_orbit hh hs hp).unique ⟨hz.translate k, hr'⟩ ⟨hz, hr⟩
  intro i
  rw [add_comm]
  exact congrFun ez i

theorem Orbit.iterate (hz : Orbit h z) (k : ℕ) : (step 1 (turns h))^[k] (z 0) = z k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hz.2, Nat.cast_succ]

theorem cycle_iterate (h : ℝ) (k : ℕ) :
    (cycle 1 (turns h))^[k] = (step 1 (turns h))^[2 * k] := by
  rw [Function.iterate_mul]
  rfl

/-- Group adjacent half-step strips to read one letter per actual word. -/
def letters (b : ℤ → Bool) (k : ℕ) : Letter := (b (2 * k), b (2 * k + 1))

theorem strip_survivor (hh : 0 < h) (hs : h ≤ 1 / 100) (hz : Orbit h z)
    (hb : ∀ j, turns h ‖z j‖ ∈ band (b j)) :
    z 0 ∈ survivor 1 (turns h) ∧ code 1 (turns h) (z 0) = letters b := by
  have ht (k : ℕ) : (cycle 1 (turns h))^[k] (z 0) ∈ tile 1 (turns h) (letters b k) := by
    rw [cycle_iterate, hz.iterate, Nat.cast_mul, Nat.cast_ofNat]
    refine ⟨hz.patch hh hs _, ?_, ?_⟩
    · rw [mem_preimage, hz.2]
      exact hz.patch hh hs _
    · simp only [mem_preimage, readings, hz.2]
      exact ⟨hb _, hb _⟩
  refine ⟨mem_survivor.mpr ⟨⟨b (0 - 1), ?_⟩, fun k ↦ ⟨_, ht k⟩⟩,
    funext fun k ↦ label_of_mem (ht k)⟩
  rw [norm_sub_rev, hz.prev]
  exact hb _

end

end TDCSG.Smoothing.Horseshoe.Rim
