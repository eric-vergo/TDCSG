/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimStrips

/-!
# Periodic lifts of the four-symbol code for the actual two-block word
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h s : ℝ} {b : ℤ → Bool} {m n : ℕ} {a : ℂ} {w : ℕ → Letter}

private theorem mod_eq {α : Type*} {f : ℕ → α} (hf : Function.Periodic f m) (i : ℕ) :
    f (i % m) = f i := by
  have he := hf.nat_mul (i / m) (i % m)
  rw [Nat.cast_id, mul_comm, Nat.mod_add_div] at he
  exact he.symm

/-- Periodic extension across time zero. -/
theorem extend_periodic {α : Type*} {f : ℕ → α} (hp : Function.Periodic f m) :
    ∃ g : ℤ → α, Function.Periodic g m ∧ ∀ i : ℕ, g i = f i := by
  refine ⟨fun j ↦ f ((j % (m : ℤ)).toNat), fun j ↦ by simp only [Int.add_emod_right], fun i ↦ ?_⟩
  simp only [← Int.natCast_emod, Int.toNat_natCast]
  exact mod_eq hp i

private theorem advance (hm : 0 < m) (j : ℤ) : ∃ k i : ℕ, j + k * (m : ℤ) = i := by
  have he : (j.natAbs : ℤ) ≤ j.natAbs * (m : ℤ) :=
    le_mul_of_one_le_right (by omega) (by omega)
  exact ⟨j.natAbs, (j + j.natAbs * (m : ℤ)).toNat, by omega⟩

def bit (w : ℕ → Letter) (i : ℕ) :=
  if i % 2 = 0 then (w (i / 2)).1 else (w (i / 2)).2

private theorem bits_periodic (hw : Function.Periodic w m) :
    Function.Periodic (bit w) (2 * m) := by
  intro i
  unfold bit
  rw [show (i + 2 * m) / 2 = i / 2 + m by omega, hw,
    show (i + 2 * m) % 2 = i % 2 by omega]

private theorem bit_eq_letters (hb : ∀ i : ℕ, b i = bit w i) : letters b = w := by
  funext k
  unfold letters
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, ← Nat.cast_succ, hb, hb]
  simp only [bit, show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k) / 2 = k by omega, show (2 * k + 1) / 2 = k by omega]
  simp

private theorem at_strip (ha : a ∈ survivor 1 (turns h)) (hw : code 1 (turns h) a = w)
    (i : ℕ) : turns h ‖(step 1 (turns h))^[i] a‖ ∈ band (bit w i) := by
  obtain ⟨l, hl⟩ := (mem_survivor.mp ha).2 (i / 2)
  have he : w (i / 2) = l := by rw [← hw]; exact label_of_mem hl
  have h₁ : turns h ‖(cycle 1 (turns h))^[i / 2] a‖ ∈ band l.1 := hl.2.2.1
  have h₂ : turns h ‖step 1 (turns h) ((cycle 1 (turns h))^[i / 2] a)‖ ∈ band l.2 := hl.2.2.2
  rw [cycle_iterate] at h₁ h₂
  unfold bit
  rw [he]
  split
  · rwa [show 2 * (i / 2) = i by omega] at h₁
  · rwa [← Function.iterate_succ_apply' (step 1 (turns h)),
      show (2 * (i / 2)).succ = i by omega] at h₂

/-- Periodic points in the original forward survivor give full two-sided
orbits in the box with all the prescribed strips, including negative times. -/
theorem extend_survivor (hm : 0 < m) (ha : a ∈ survivor 1 (turns h))
    (hw : code 1 (turns h) a = w) (he : (cycle 1 (turns h))^[m] a = a)
    (hp : Function.Periodic b ((2 * m : ℕ) : ℤ)) (hb : ∀ i : ℕ, b i = bit w i) :
    ∃ z, Orbit h z ∧ z 0 = a ∧ ∀ j, turns h ‖z j‖ ∈ band (b j) := by
  rw [cycle_iterate] at he
  have hp' : Function.Periodic (fun i ↦ (step 1 (turns h))^[i] a) (2 * m) := by
    intro i
    simp only [Function.iterate_add_apply, he]
  obtain ⟨z, hz, hz'⟩ := extend_periodic hp'
  have hpos : 0 < 2 * m := by omega
  have hband (j : ℤ) : turns h ‖z j‖ ∈ band (b j) := by
    obtain ⟨k, i, e⟩ := advance hpos j
    rw [← hz.nat_mul k j, ← hp.nat_mul k j, e, hz', hb]
    exact at_strip ha hw _
  refine ⟨z, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, by simpa using hz' 0, hband⟩
  · have hi : turn (coord h (z j)) ∈ band (b j) := hband j
    have ht : turn (coord h (z j)) ∈ Icc (1 / 4 : ℝ) (7 / 4) := by
      cases e : b j <;> rw [e] at hi <;> norm_num [band, lower] at hi ⊢ <;> constructor <;> linarith
    simpa only [inverse_turn, Function.comp_apply] using inverse_mem ht
  · obtain ⟨k, i, e⟩ := advance hpos j
    rw [← hz.nat_mul k j, ← hz.nat_mul k (j + 1), add_right_comm j, e, hz', ← Nat.cast_succ,
      hz', Function.iterate_succ_apply']

/-- Every periodic sequence of original four-symbol readings lifts once per
initial sign, with the prescribed return time as a period. -/
theorem unique_periodic_lift (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0)
    (hm : 0 < m) (hsig : |s| = 1) (hw : Function.Periodic w m) :
    ∃! a, a ∈ survivor 1 (turns h) ∧ 0 < s * a.im ∧ code 1 (turns h) a = w ∧
      (word 1 n h)^[m] a = a := by
  rw [word_eq_cycle hn]
  obtain ⟨b, hp, hb⟩ := extend_periodic (bits_periodic hw)
  obtain ⟨z, ⟨hz, hi, ht⟩, hu⟩ := unique_strip_orbit hh hs hsig b
  have hr := (reads_stripPath_iff hh hs hsig hz).mpr ⟨hi, ht⟩
  have hper := orbit_periodic hh hs hz (legal_stripPath hsig b) hr
    (show Function.Periodic (stripPath s b) ((2 * m : ℕ) : ℤ) from
      fun j ↦ by simp only [stripPath, hp j])
  obtain ⟨hmem, hcode⟩ := strip_survivor hh hs hz ht
  refine ⟨z 0, ⟨hmem, hi, hcode.trans (bit_eq_letters hb), ?_⟩, ?_⟩
  · rw [cycle_iterate, hz.iterate]
    simpa only [zero_add] using hper 0
  · rintro a ⟨ha, hi', hw', he⟩
    obtain ⟨y, hy, rfl, ht'⟩ := extend_survivor hm ha hw' he hp hb
    exact congrFun (hu y ⟨hy, hi', ht'⟩) 0

/-- Allow any positive return time for the lift. Two different positive periods
would also give a common period by multiplication. -/
theorem unique_periodic_seed (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0)
    (hm : 0 < m) (hsig : |s| = 1) (hw : Function.Periodic w m) :
    ∃! a, a ∈ survivor 1 (turns h) ∧ 0 < s * a.im ∧ code 1 (turns h) a = w ∧
      ∃ k : ℕ, 0 < k ∧ (word 1 n h)^[k] a = a := by
  obtain ⟨a, ⟨ha, hi, hc, he⟩, _⟩ := unique_periodic_lift hh hs hn hm hsig hw
  refine ⟨a, ⟨ha, hi, hc, m, hm, he⟩, ?_⟩
  rintro b ⟨hb, hi', hc', k, hk, he'⟩
  have hw' : Function.Periodic w (k * m) := hw.nat_mul k
  exact (unique_periodic_lift hh hs hn (mul_pos hk hm) hsig hw').unique
    ⟨hb, hi', hc', Function.IsPeriodicPt.mul_const (f := word 1 n h) (m := k) he' m⟩
    ⟨ha, hi, hc, Function.IsPeriodicPt.const_mul (f := word 1 n h) (m := m) he k⟩

/-- Number of points fixed by the iterate on the original strip survivor.
This includes every shorter period dividing `m`. -/
theorem card_strip_fixed (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) (hm : 0 < m) :
    Nat.card {a : ℂ // a ∈ survivor 1 (turns h) ∧ (word 1 n h)^[m] a = a} = 2 * 4 ^ m := by
  let X := {a : ℂ // a ∈ survivor 1 (turns h) ∧ (word 1 n h)^[m] a = a}
  let f : X → Bool × (Fin m → Letter) := fun a ↦
    (decide (0 < a.val.im), fun i ↦ code 1 (turns h) a.val i)
  have hp (a : X) : Function.Periodic (code 1 (turns h) a.val) m := by
    have he := a.property.2
    rw (occs := .pos [1]) [word_eq_cycle hn] at he
    intro i
    rw [code, Function.iterate_add_apply, he]
    rfl
  have hi (a : X) : 7 / 10 < |a.val.im| :=
    im_gap (survivor_subset _ _ a.property.1)
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have he : code 1 (turns h) b.val = code 1 (turns h) a.val := by
        funext i
        rw [← mod_eq (hp a) i, ← mod_eq (hp b) i]
        exact congrFun (congrArg Prod.snd e.symm) ⟨i % m, Nat.mod_lt i hm⟩
      have hm' : 0 < a.val.im ↔ 0 < b.val.im := by
        simpa [f] using congrArg Prod.fst e
      have hsign : ∃ s : ℝ, |s| = 1 ∧ 0 < s * a.val.im ∧ 0 < s * b.val.im := by
        by_cases ha : 0 < a.val.im
        · exact ⟨1, by norm_num, by simpa, by simpa using hm'.mp ha⟩
        have hb := mt hm'.mpr ha
        have ia := hi a
        have ib := hi b
        rw [abs_of_nonpos (le_of_not_gt ha)] at ia
        rw [abs_of_nonpos (le_of_not_gt hb)] at ib
        exact ⟨-1, by norm_num, by linarith, by linarith⟩
      obtain ⟨s, hsig, ha, hb⟩ := hsign
      exact Subtype.ext ((unique_periodic_lift hh hs hn hm hsig (hp a)).unique
        ⟨a.property.1, ha, rfl, a.property.2⟩ ⟨b.property.1, hb, he, b.property.2⟩)
    · rintro ⟨i, v⟩
      let w : ℕ → Letter := fun k ↦ v ⟨k % m, Nat.mod_lt k hm⟩
      have hw : Function.Periodic w m := fun k ↦ by simp [w]
      obtain ⟨a, ⟨ha, hi, hc, he⟩, _⟩ := unique_periodic_lift hh hs hn hm
        (show |(if i then (1 : ℝ) else -1)| = 1 by cases i <;> norm_num) hw
      refine ⟨⟨a, ha, he⟩, Prod.ext ?_ ?_⟩
      · change decide (0 < a.im) = i
        cases i <;> norm_num at hi ⊢ <;> linarith
      · funext k
        change code 1 (turns h) a k = v k
        simp [hc, w, Nat.mod_eq_of_lt k.isLt]
  refine (Nat.card_congr (Equiv.ofBijective f hf)).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  norm_num [Nat.card_eq_fintype_card, Letter]

end

end TDCSG.Smoothing.Horseshoe.Rim
