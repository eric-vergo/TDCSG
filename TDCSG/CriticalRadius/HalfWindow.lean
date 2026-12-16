/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.HalfWindowGeometry
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A finite half-turn window for mixed orders

The two nearest powers of the right turn give the regular returns to the half-turn disk.
A change of direction across a half turn would translate farther than the disk diameter.
Every other power that fits in the window lands at its tangency point. The tangencies and
the initial right cycle supply a finite set of starting points for the regular strings.
-/

public section

open Complex Function Metric Set
open scoped Real

namespace TDCSG.CriticalRadius.HalfWindow

variable {n : ℕ} {h : ℝ} {p u : ℂ}

private noncomputable def direction (n : ℕ) (b : Bool) : ℂ :=
  if b then (factor n)⁻¹ else factor n

private theorem direction_mul_not (n : ℕ) (b : Bool) :
    direction n b * direction n (!b) = 1 := by
  cases b <;> simp [direction, factor_ne_zero]

private theorem norm_direction (n : ℕ) (b : Bool) : ‖direction n b‖ = 1 := by
  cases b <;> simp [direction, norm_factor]

private theorem direction_pow_order (hn : n ≠ 0) (b : Bool) : direction n b ^ n = 1 := by
  cases b <;> simp [direction, inv_pow, factor_pow hn]

private theorem direction_ne_neg_one (hn : 5 ≤ n) (b : Bool) : direction n b ≠ -1 := by
  cases b
  · simpa [direction] using factor_ne_neg_one hn
  · change (factor n)⁻¹ ≠ -1
    intro h
    apply factor_ne_neg_one hn
    simpa using congrArg Inv.inv h

private theorem norm_one_sub_direction (n : ℕ) (b : Bool) :
    ‖1 - direction n b‖ = ‖1 - factor n‖ := by
  cases b <;> simp [direction, norm_one_sub_inv (norm_factor n)]

private theorem norm_one_sub_direction_sq (n : ℕ) (b : Bool) :
    ‖1 - direction n b ^ 2‖ = ‖1 - factor n ^ 2‖ := by
  cases b
  · rfl
  · rw [direction, ite_eq_left rfl, inv_pow]
    exact norm_one_sub_inv (by rw [norm_pow, norm_factor, one_pow])

private theorem factor_pow_mod (hn : n ≠ 0) (k : ℕ) :
    factor n ^ (k % n) = factor n ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, factor_pow hn, one_pow, mul_one]

private theorem factor_pow_pred (hn : n ≠ 0) : factor n ^ (n - 1) = (factor n)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, show n - 1 + 1 = n by omega, factor_pow hn]

private theorem direction_sq_residue (hn : 5 ≤ n) (b : Bool) :
    ∃ i : Fin n, direction n b ^ 2 = factor n ^ i.val := by
  cases b
  · exact ⟨⟨2, by omega⟩, rfl⟩
  · refine ⟨⟨(2 * (n - 1)) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
    change ((factor n)⁻¹) ^ 2 = _
    rw [← factor_pow_pred (by omega), ← pow_mul, mul_comm (n - 1) 2, factor_pow_mod (by omega)]

private def signed (b : Bool) (u : ℂ) : ℂ := if b then -u else u

private noncomputable def anchor (n : ℕ) (p : ℂ) (i : Bool × Bool × Fin n) : ℂ :=
  signed i.1 (if i.2.1 then 1 - factor n ^ i.2.2.val else spin (factor n ^ i.2.2.val) p)

private theorem anchor_flip (i : Bool × Bool × Fin n) :
    anchor n p (!i.1, i.2) = -anchor n p i := by
  rcases i with ⟨b, t⟩
  cases b <;> simp [anchor, signed]

private def Visits (n : ℕ) (h : ℝ) (p u : ℂ) : Prop :=
  ∃ (i : Bool × Bool × Fin n) (b : Bool) (t : ℕ),
    (∀ j ≤ t, ‖(halfReturn (direction n b))^[j] (anchor n p i)‖ ≤ h) ∧
    (u = (halfReturn (direction n b))^[t] (anchor n p i) ∨
      u = -(halfReturn (direction n b))^[t] (anchor n p i))

private theorem Visits.norm_le (hu : Visits n h p u) : ‖u‖ ≤ h := by
  obtain ⟨i, b, t, hw, rfl | rfl⟩ := hu
  · exact hw t le_rfl
  · simpa using hw t le_rfl

private theorem Visits.neg (hu : Visits n h p u) : Visits n h p (-u) := by
  obtain ⟨i, b, t, hw, rfl | rfl⟩ := hu
  · exact ⟨i, b, t, hw, Or.inr rfl⟩
  · exact ⟨i, b, t, hw, Or.inl (neg_neg _)⟩

private theorem anchor_visits {i : Bool × Bool × Fin n} (hi : ‖anchor n p i‖ ≤ h) :
    Visits n h p (anchor n p i) := by
  refine ⟨i, false, 0, fun j hj ↦ ?_, Or.inl rfl⟩
  have : j = 0 := by omega
  simpa [this] using hi

private theorem spin_visits_anchor {i : Bool × Bool × Fin n} {b : Bool}
    (hi : ‖anchor n p i‖ ≤ h) (hs : ‖spin (direction n b) (anchor n p i)‖ ≤ h) :
    Visits n h p (spin (direction n b) (anchor n p i)) := by
  have he : halfReturn (direction n b) (anchor n p (!i.1, i.2)) =
      spin (direction n b) (anchor n p i) := by rw [anchor_flip, halfReturn, neg_neg]
  refine ⟨(!i.1, i.2), b, 1, fun j hj ↦ ?_, Or.inl (by simpa using he.symm)⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simpa [anchor_flip] using hi
  · simpa only [iterate_one, he] using hs

private theorem contact_visits {i : Fin n} (hh : h ≤ ‖1 - factor n ^ i.val‖)
    (hu : ‖u‖ ≤ h) (hv : ‖spin (factor n ^ i.val) u‖ ≤ h) :
    Visits n h p (spin (factor n ^ i.val) u) := by
  have he := eq_contact_of_spin (by simp [norm_pow, norm_factor]) hh hu hv
  have ha : anchor n p (false, true, i) = spin (factor n ^ i.val) u := by
    simpa [anchor, signed] using he.symm
  rw [← ha] at hv ⊢
  exact anchor_visits hv

private theorem Visits.spin_direction (hu : Visits n h p u) {d : Bool}
    (hn : 5 ≤ n) (h₂ : h ≤ ‖1 - factor n ^ 2‖) (hd : h < 2 * ‖1 - factor n‖)
    (hv : ‖spin (direction n d) u‖ ≤ h) : Visits n h p (spin (direction n d) u) := by
  obtain ⟨i, b, t, hw, he⟩ := hu
  rcases t with _ | t
  · change u = anchor n p i ∨ u = -anchor n p i at he
    rcases he with rfl | rfl
    · exact spin_visits_anchor (hw 0 le_rfl) hv
    · rw [← anchor_flip] at hv ⊢
      exact spin_visits_anchor (by simpa [anchor_flip] using hw 0 le_rfl) hv
  let x := (halfReturn (direction n b))^[t] (anchor n p i)
  have hx : ‖x‖ ≤ h := hw t (by omega)
  rw [iterate_succ_apply'] at he
  change u = halfReturn (direction n b) x ∨ u = -halfReturn (direction n b) x at he
  have hrel : d = b ∨ d = !b := by cases d <;> cases b <;> decide
  rcases he with rfl | rfl <;> rcases hrel with rfl | rfl
  · rw [halfReturn, spin_mul, ← pow_two] at hv ⊢
    obtain ⟨j, hj⟩ := direction_sq_residue hn d
    rw [hj] at hv ⊢
    apply contact_visits _ (by simpa using hx) hv
    rw [← hj, norm_one_sub_direction_sq]
    exact h₂
  · rw [halfReturn, spin_mul, mul_comm, direction_mul_not, spin_one]
    exact ⟨i, b, t, fun j hj ↦ hw j (by omega), Or.inr rfl⟩
  · refine ⟨i, d, t + 2, fun j hj ↦ ?_, Or.inl ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hj
      · simpa only [show t + 2 = (t + 1) + 1 by omega, iterate_succ_apply', halfReturn, x] using hv
      · exact hw j (by omega)
    · simp only [show t + 2 = (t + 1) + 1 by omega, iterate_succ_apply', halfReturn, x]
  · exact (no_opposite_return (direction_mul_not n b)
      (by rwa [norm_one_sub_direction]) hx hv).elim

private theorem Visits.spin_power (hu : Visits n h p u) (hn : 5 ≤ n)
    (hd : h < 2 * ‖1 - factor n‖)
    (hc : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ n - 1 →
      h ≤ ‖1 - factor n ^ i.val‖)
    {i : Fin n} (hv : ‖spin (factor n ^ i.val) u‖ ≤ h) :
    Visits n h p (spin (factor n ^ i.val) u) := by
  have h₂ := hc ⟨2, by omega⟩ (by simp) (by simp) (by change 2 ≠ n - 1; omega)
  by_cases h₀ : i.val = 0
  · simpa [h₀] using hu
  by_cases h₁ : i.val = 1
  · simpa [h₁, direction] using
      hu.spin_direction (d := false) hn h₂ hd (by simpa [h₁, direction] using hv)
  by_cases hlast : i.val = n - 1
  · simpa [hlast, factor_pow_pred (by omega : n ≠ 0), direction] using
      hu.spin_direction (d := true) hn h₂ hd
        (by simpa [hlast, factor_pow_pred (by omega : n ≠ 0), direction] using hv)
  exact contact_visits (hc i h₀ h₁ hlast) hu.norm_le hv

private theorem rotation_half (z : ℂ) : rotation 2 leftCenter z = -2 - z := by
  rw [rotation, show -(2 * (π : ℂ) * I / ((2 : ℕ) : ℂ)) = -((π : ℂ) * I) by
    push_cast; ring, exp_neg, exp_pi_mul_I]
  simp [leftCenter]
  ring

private def Coverage (n : ℕ) (h : ℝ) (p u : ℂ) : Prop :=
  ∃ (v : ℂ) (i : Fin n), (v = p ∨ Visits n h p v) ∧ u = spin (factor n ^ i.val) v

private theorem Coverage.spin_right (hu : Coverage n h p u) (hn : n ≠ 0) :
    Coverage n h p (spin (factor n) u) := by
  obtain ⟨v, i, hv, rfl⟩ := hu
  refine ⟨v, ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, hv, ?_⟩
  rw [spin_mul, factor_pow_mod hn, pow_succ, mul_comm]

private theorem Coverage.visits (hu : Coverage n h p u) (hn : 5 ≤ n)
    (hd : h < 2 * ‖1 - factor n‖)
    (hc : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ n - 1 →
      h ≤ ‖1 - factor n ^ i.val‖) (hv : ‖u‖ ≤ h) : Visits n h p u := by
  obtain ⟨v, i, rfl | hv', rfl⟩ := hu
  · exact anchor_visits (i := (false, false, i)) hv
  · exact hv'.spin_power hn hd hc hv

private theorem Coverage.half (hu : Coverage n h p u) (hn : 5 ≤ n)
    (hd : h < 2 * ‖1 - factor n‖)
    (hc : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ n - 1 →
      h ≤ ‖1 - factor n ^ i.val‖) (hv : ‖u‖ ≤ h) :
    Coverage n h p (-u) :=
  ⟨-u, ⟨0, by omega⟩, Or.inr ((hu.visits hn hd hc hv).neg), by simp⟩

private abbrev EndpointIndex (n : ℕ) :=
  Fin n × (Unit ⊕ ((Bool × Bool × Fin n) × Bool × Fin (2 * n) × Bool))

private noncomputable def endpoint (n : ℕ) (p : ℂ) (q : EndpointIndex n) : ℂ :=
  spin (factor n ^ q.1.val) (q.2.elim (fun _ ↦ p) (fun t ↦
    signed t.2.2.2 ((halfReturn (direction n t.2.1))^[t.2.2.1.val] (anchor n p t.1)))) - 1

private theorem Coverage.mem_range (hn : 5 ≤ n) (hu : Coverage n h p u) :
    u - 1 ∈ range (endpoint n p) := by
  obtain ⟨v, j, rfl | hv, rfl⟩ := hu
  · exact ⟨(j, .inl ()), rfl⟩
  · obtain ⟨i, b, t, -, h | h⟩ := hv
    · refine ⟨(j, .inr (i, b, ⟨t % (2 * n), Nat.mod_lt _ (by omega)⟩, false)), ?_⟩
      rw [h]
      simp only [endpoint, Sum.elim_inr, signed, Bool.false_eq_true, ite_false]
      rw [(halfReturn_period (direction_ne_neg_one hn b)
        (direction_pow_order (by omega) b) (anchor n p i)).iterate_mod_apply]
    · refine ⟨(j, .inr (i, b, ⟨t % (2 * n), Nat.mod_lt _ (by omega)⟩, true)), ?_⟩
      rw [h]
      simp only [endpoint, Sum.elim_inr, signed, ite_true]
      rw [(halfReturn_period (direction_ne_neg_one hn b)
        (direction_pow_order (by omega) b) (anchor n p i)).iterate_mod_apply]

/-- If only the two nearest powers have chord strictly below the half-turn radius and
opposite regular returns cannot fit, the orbit size is bounded independently of both radii. -/
theorem encard_orbit_le_of_chords (hn : 5 ≤ n) (hd : h < 2 * ‖1 - factor n‖)
    (hc : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ n - 1 →
      h ≤ ‖1 - factor n ^ i.val‖) (r : ℝ) (p : ℂ) :
    (orbit 2 n h r p).encard ≤ (n * (1 + 32 * n ^ 2) : ℕ) := by
  classical
  let S : Set ℂ := {z | Coverage n h (p + 1) (z + 1)}
  have hp : p ∈ S := ⟨p + 1, ⟨0, by omega⟩, Or.inl rfl, by simp⟩
  have ha : permA 2 h ∈ preserving S := by
    apply mem_preserving_of_mapsTo (n := 2) (by decide) (iterate_genA_self (by decide) h)
    intro z hz
    change Coverage n h (p + 1) (z + 1) at hz
    by_cases hw : z ∈ leftDisk h
    · rw [permA_apply, genA, diskRotation_of_mem hw, rotation_half]
      change Coverage n h (p + 1) (-2 - z + 1)
      rw [show -2 - z + 1 = -(z + 1) by ring]
      apply hz.half hn hd hc
      simpa [leftDisk, leftCenter, dist_eq_norm] using hw
    · rw [permA_apply, genA, diskRotation_of_notMem hw]
      exact hz
  have hb : permB n r ∈ preserving S := by
    apply mem_preserving_of_mapsTo (by omega : n ≠ 0) (iterate_genB_self (by omega) r)
    intro z hz
    change Coverage n h (p + 1) (z + 1) at hz
    by_cases hw : z ∈ rightDisk r
    · rw [permB_apply, genB, diskRotation_of_mem hw]
      change Coverage n h (p + 1) (rotation n rightCenter z + 1)
      rw [show rotation n rightCenter z + 1 = spin (factor n) (z + 1) by
        rw [rotation, rightCenter, spin, factor]
        ring]
      exact hz.spin_right (by omega)
    · rw [permB_apply, genB, diskRotation_of_notMem hw]
      exact hz
  have hbound : orbit 2 n h r p ⊆ range (endpoint n (p + 1)) := by
    intro z hz
    have hz' : Coverage n h (p + 1) (z + 1) := orbit_subset hp ha hb hz
    simpa using Coverage.mem_range hn hz'
  refine (encard_le_encard hbound).trans ?_
  rw [← image_univ]
  refine (encard_image_le _ _).trans_eq ?_
  rw [encard_univ, ENat.card_eq_coe_fintype_card]
  congr 1
  simp only [EndpointIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_bool, Fintype.card_fin]
  ring

/-- A half-turn window is finite when only the two nearest powers have chord
strictly below the half-turn radius, and opposite regular returns cannot fit. -/
theorem finite_of_chords (hn : 5 ≤ n) (hd : h < 2 * ‖1 - factor n‖)
    (hc : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ n - 1 →
      h ≤ ‖1 - factor n ^ i.val‖) (r : ℝ) :
    Finite (GG 2 n h r) :=
  finite_of_encard_orbit_le _ (encard_orbit_le_of_chords hn hd hc r)

/-- Uniform orbit-size bound through the closed second-chord window. -/
theorem encard_orbit_le (hn : 5 ≤ n) (hh : h ≤ 2 * Real.sin (2 * π / n)) (r : ℝ) (p : ℂ) :
    (orbit 2 n h r p).encard ≤ (n * (1 + 32 * n ^ 2) : ℕ) :=
  encard_orbit_le_of_chords hn (hh.trans_lt (second_chord_lt_twice_first hn))
    (fun i h₀ h₁ hlast ↦ hh.trans (second_chord_le hn (by omega) (by omega))) r p

/-- The mixed group is finite through the closed second-chord window, at every other radius. -/
theorem finite (hn : 5 ≤ n) (hh : h ≤ 2 * Real.sin (2 * π / n)) (r : ℝ) :
    Finite (GG 2 n h r) :=
  finite_of_encard_orbit_le _ (encard_orbit_le hn hh r)

end TDCSG.CriticalRadius.HalfWindow
