/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianPlacement
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.BoundaryContact
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Suspension.ItineraryValidity

/-!
# Strict steps on mechanical tracks

The two possible phases of a rim test are consecutive under rotation.
Changing the phase to the slope avoids both. At a minimum the word costs
still have the full radius as their supremum on every tail.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Continuation IntervalWalk

variable {n : ℕ} {a x r : ℝ} {w : Bool → List Letter} {z : ℕ → ℂ}

theorem Tracks.pos {b : ℕ → Bool} (H : Tracks n r w b z) : 0 < r := by
  apply pos_of_infinite (n₁ := n) (n₂ := n) (p := z 0)
  apply H.2.2.mono
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => exact mem_orbit_self _ _ _ _ _
  | succ i ih =>
    rw [H.2.1]
    exact applyWord_mem_orbit _ ih

private theorem join_valid {u : List Letter} {p q : ℂ}
    (h₁ : WordValid n r u p p) (h₂ : WordValid n r u q q) : WordValid n r u p q := by
  induction u generalizing p q with
  | nil => trivial
  | cons l u ih => exact ⟨h₁.1, h₂.1, ih h₁.2.2 h₂.2.2⟩

private theorem interior_cost (hr : 0 < r) {c h : ℂ} (hh : h ≠ 0) {l t u : ℝ}
    (ht : t ∈ Ioo l u) {v : List Letter} (hl : wordCost n v (c + l • h) ≤ r)
    (hu : wordCost n v (c + u • h) ≤ r) : wordCost n v (c + t • h) < r := by
  have hlu := ht.1.trans ht.2
  apply Suspension.cost_lt_of_openSegment hr
    (join_valid ((wordCost_le_iff hr.le).mp hl) ((wordCost_le_iff hr.le).mp hu))
  · exact fun e ↦ (smul_left_injective ℝ hh).ne hlu.ne (add_left_cancel e)
  · let f : ℝ →ᵃ[ℝ] ℂ :=
      AffineMap.const ℝ ℝ c + (LinearMap.toSpanSingleton ℝ ℂ h).toAffineMap
    have hm := mem_image_of_mem f ht
    rw [← openSegment_eq_Ioo hlu, image_openSegment] at hm
    exact hm

/-- The selected word can use a rim only at the left endpoint of its branch. -/
theorem Tracks.contact_phase (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) (i : ℕ) (hi : wordCost n (w (bit a x i)) (z i) = r) :
    Int.fract (x + i * a) = 0 ∨ Int.fract (x + i * a) = 1 - a := by
  obtain ⟨c, h, hh, _, hc, he⟩ := (tracks_iff_selectedCost hn ha hp ho H.pos.le w z).mp H
  simp only [selectedCost, max_le_iff] at hc
  rw [he, site] at hi
  cases e : bit a x i with
  | false =>
    left
    by_contra hne
    have ht : Int.fract (x + i * a) ∈ Ioo 0 (1 - a) :=
      ⟨(Int.fract_nonneg _).lt_of_ne (Ne.symm hne), lt_of_not_ge fun h ↦ by
        rw [(bit_eq_true hp ho x i).mpr h] at e
        contradiction⟩
    rw [e] at hi
    exact (interior_cost H.pos hh ht (v := w false) (by simpa using hc.1.1) hc.1.2).ne hi
  | true =>
    right
    by_contra hne
    have ht : Int.fract (x + i * a) ∈ Ioo (1 - a) 1 :=
      ⟨((bit_eq_true hp ho x i).mp e).lt_of_ne (Ne.symm hne), Int.fract_lt_one _⟩
    rw [e] at hi
    exact (interior_cost H.pos hh ht hc.2.1 (by simpa using hc.2.2)).ne hi

private theorem contact_zero (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) (i : ℕ) (hi : wordCost n (w (bit a x i)) (z i) = r) :
    Int.fract (x + i * a) = 0 ∨ Int.fract (x + ↑(i + 1 : ℕ) * a) = 0 := by
  refine (H.contact_phase hn ha hp ho i hi).imp_right fun e ↦ ?_
  rw [show x + ↑(i + 1 : ℕ) * a = x + i * a + a by push_cast; ring,
    ← Int.fract_fract_add, e, sub_add_cancel, Int.fract_one]

/-- At most two word indices can use a rim. If both do, they are consecutive. -/
theorem Tracks.contacts (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) :
    ∃ j : ℕ, ∀ i : ℕ, wordCost n (w (bit a x i)) (z i) = r → i = j ∨ i + 1 = j := by
  by_cases hz : ∃ j : ℕ, Int.fract (x + j * a) = 0
  · obtain ⟨j, hj⟩ := hz
    have unique (i : ℕ) (hi : Int.fract (x + i * a) = 0) : i = j :=
      site_injective (one_ne_zero : (1 : ℂ) ≠ 0) ha x (by simp only [site, hi, hj])
    exact ⟨j, fun i hi ↦ (contact_zero hn ha hp ho H i hi).imp (unique i) (unique (i + 1))⟩
  · refine ⟨0, fun i hi ↦ ?_⟩
    exact (hz ((contact_zero hn ha hp ho H i hi).elim
      (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨i + 1, h⟩))).elim

/-- Starting at the slope skips all future visits to the two possible contacts. -/
theorem Tracks.strict_at_slope (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a a) z) (i : ℕ) : wordCost n (w (bit a a i)) (z i) < r := by
  have ne (j : ℕ) (hj : Int.fract (a + j * a) = 0) : False := by
    have he : site 1 a 0 (j + 1) = site 1 a 0 0 := by
      rw [site, site, show 0 + ↑(j + 1 : ℕ) * a = a + j * a by push_cast; ring, hj]
      simp
    exact Nat.succ_ne_zero j (site_injective one_ne_zero ha 0 he)
  exact ((wordCost_le_iff H.pos.le).mpr (H.1 i)).lt_of_ne fun e ↦
    (contact_zero hn ha hp ho H i e).elim (ne i) (ne (i + 1))

theorem Tracks.mem_strictOrbit {b : ℕ → Bool} (H : Tracks n r w b z)
    (hs : ∀ i, wordCost n (w (b i)) (z i) < r) (i : ℕ) : z i ∈ strictOrbit n r (z 0) := by
  induction i with
  | zero => exact mem_strictOrbit_self _ _ _
  | succ i ih =>
    rw [← strictOrbit_eq_of_mem ih, H.2.1, applyWord_eq_globalWord_of_valid (H.1 i)]
    have hv := (wordCost_le_iff (wordCost_nonneg n (w (b i)) (z i))).mp le_rfl
    refine ⟨_, hs i, ?_⟩
    rw [← applyWord_eq_globalWord_of_valid hv]
    exact applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _)

/-- The same radius and spellings admit an infinite strict orbit, with a strict
test at every selected letter and all return sites in that orbit. -/
theorem Tracks.rephase_strict (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) :
    ∃ u : ℕ → ℂ, Tracks n r w (bit a a) u ∧
      (∀ i, wordCost n (w (bit a a i)) (u i) < r) ∧ (strictOrbit n r (u 0)).Infinite := by
  obtain ⟨u, hu⟩ := H.rephase hn ha hp ho H.pos.le a
  have h := hu.strict_at_slope hn ha hp ho
  exact ⟨u, hu, h, hu.2.2.mono (range_subset_iff.mpr (hu.mem_strictOrbit h))⟩

/-- A uniform bound on any tail already suffices to run the entire original
trajectory. The missing initial tests follow by density at the shifted phase. -/
theorem Tracks.of_tail_bound (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) (N : ℕ) (s : ℝ)
    (hs : ∀ i ≥ N, wordCost n (w (bit a x i)) (z i) ≤ s) :
    Tracks n s w (bit a x) z := by
  have hs₀ := (wordCost_nonneg _ _ _).trans (hs N le_rfl)
  obtain ⟨c, h, hh, hw, _, he⟩ := (tracks_iff_selectedCost hn ha hp ho H.pos.le w z).mp H
  refine (tracks_iff_selectedCost hn ha hp ho hs₀ w z).mpr ⟨c, h, hh, hw, ?_, he⟩
  apply (selectedCost_le_iff ha hp ho hs₀ (x + N * a) w c h).mpr
  intro i
  have hi := hs (N + i) (Nat.le_add_right _ _)
  rw [he] at hi
  apply (wordCost_le_iff hs₀).mp
  simpa only [bit, site, Nat.cast_add, Nat.cast_one, add_mul, add_assoc] using hi

/-- At a minimum, even after discarding finitely many returns, the supremum
of the selected costs is the full radius. -/
theorem Tracks.tail_isLUB (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) (hmin : ∀ s, Tracks n s w (bit a x) z → r ≤ s) (N : ℕ) :
    IsLUB ((fun i ↦ wordCost n (w (bit a x i)) (z i)) '' Ici N) r := by
  constructor
  · rintro _ ⟨i, _, rfl⟩
    exact (wordCost_le_iff H.pos.le).mpr (H.1 i)
  · exact fun s hs ↦ hmin s (H.of_tail_bound hn ha hp ho N s fun i hi ↦ hs ⟨i, hi, rfl⟩)

theorem Tracks.no_clearance (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (H : Tracks n r w (bit a x) z) (hmin : ∀ s, Tracks n s w (bit a x) z → r ≤ s)
    (N : ℕ) {s : ℝ} (hs : s < r) : ∃ i ≥ N, s < wordCost n (w (bit a x i)) (z i) := by
  by_contra! h
  exact hs.not_ge (hmin s (H.of_tail_bound hn ha hp ho N s h))

end TDCSG.CriticalRadius.Sturmian
