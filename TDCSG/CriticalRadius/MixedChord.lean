/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MixedChordBasic
public import TDCSG.Family.FaceDescent
public import TDCSG.Supercritical.FirstRadius
import Mathlib.Data.Set.Finite.List
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.Family.SplitChord

/-!
# Descent and algebraicity for finite mixed-word menus

Expand the menu at the common order with every disk test retained. The two
closed branches descend under the same derivation and reassemble at a common
base. Each descended word is replayed on the original two disks.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian.MixedChord

open Set Metric Filter Family Supercritical Physics.SpinMask Walls.MixedSpelling
open scoped Topology

variable {m n : ℕ} {r a x : ℝ} {W : Finset Word} {c h : ℂ}

private theorem cubeFace_eq_phase_image {l u : ℝ} (hlu : l < u) :
    cubeFace (c + l • h) ((u - l) • h) 0 = (fun t : ℝ ↦ c + t • h) '' Icc l u := by
  ext z
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    have he : 0 < u - l := sub_pos.mpr hlu
    refine ⟨l + s * (u - l), ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
    simp only [add_smul, smul_smul, smul_zero, add_zero, add_assoc]
  · rintro ⟨t, ht, rfl⟩
    have he : 0 < u - l := sub_pos.mpr hlu
    refine ⟨(t - l) / (u - l), 0, ⟨div_nonneg (sub_nonneg.mpr ht.1) he.le, ?_⟩, by simp, ?_⟩
    · exact (div_le_one he).mpr (sub_le_sub_right ht.2 l)
    · rw [zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ he.ne', add_assoc,
        ← add_smul, add_sub_cancel]

private theorem expanded_face_iff {E : Word → List Letter}
    (he : ∀ w z, globalWord (m.lcm n) (E w) z = point m n w z)
    (hv : ∀ w s z, WordValid (m.lcm n) s (E w) z z ↔ Active m n s w z) {S : Set ℂ} {d : ℂ} :
    (∀ z ∈ S, ∃ w ∈ W, (∀ p, point m n w p = p + d) ∧ Active m n r w z) ↔
    ∀ z ∈ S, ∃ u ∈ W.image E, (∀ p, globalWord (m.lcm n) u p = p + d) ∧
      WordValid (m.lcm n) r u z z := by
  classical
  constructor
  · intro H z hz
    obtain ⟨w, hw, hglob, hact⟩ := H z hz
    exact ⟨E w, Finset.mem_image_of_mem _ hw, fun p ↦ (he w p).trans (hglob p),
      (hv w r z).mpr hact⟩
  · intro H z hz
    obtain ⟨u, hu, hglob, hact⟩ := H z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨w, hw, fun p ↦ (he w p).symm.trans (hglob p), (hv w r z).mp hact⟩

private theorem faces_iff (hp : 0 < a) (ho : a < 1) :
    Covers m n r W a c h ↔
    (∀ z ∈ cubeFace c ((1 - a) • h) 0,
      ∃ w ∈ W, (∀ p, point m n w p = p + a • h) ∧ Active m n r w z) ∧
    (∀ z ∈ cubeFace (c + (1 - a) • h) (a • h) 0,
      ∃ w ∈ W, (∀ p, point m n w p = p + (a - 1) • h) ∧ Active m n r w z) := by
  have hl := cubeFace_eq_phase_image (c := c) (h := h) (show (0 : ℝ) < 1 - a by linarith)
  have hu := cubeFace_eq_phase_image (c := c) (h := h) (show 1 - a < (1 : ℝ) by linarith)
  rw [zero_smul, add_zero, sub_zero] at hl
  rw [show (1 : ℝ) - (1 - a) = a by ring] at hu
  rw [hl, hu]
  simp only [Covers, forall_mem_image]

/-- A single translated base works for both branches. Descent reuses the same
finite menu of original signed words, including every zero-exponent block. -/
theorem Covers.eventually_descent (H : Covers m n r W a c h) (hN : m.lcm n ≠ 0)
    (hp : 0 < a) (ho : a < 1) (hr : 0 < r) (D : Derivation ℚ ℝ ℝ) (hD : D r = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Covers m n (r - t / 2) W a (c - t • complexDeriv D c) h := by
  classical
  choose E he hv using fun w ↦ expand_mixed hN w
  obtain ⟨hleft, hright⟩ := (faces_iff hp ho).mp H
  have L := (expanded_face_iff he hv).mp hleft
  have R := (expanded_face_iff he hv).mp hright
  have halgL : IsAlgebraic ℚ (a • h) :=
    HasWordCover.isAlgebraic ⟨W.image E, le_rfl, L⟩ ⟨_, self_mem_cubeFace _ _ _⟩
  have halgR : IsAlgebraic ℚ ((1 - a) • h) := by
    have hs : IsAlgebraic ℚ ((a - 1) • h) :=
      HasWordCover.isAlgebraic ⟨W.image E, le_rfl, R⟩ ⟨_, self_mem_cubeFace _ _ _⟩
    simpa only [← neg_smul, neg_sub] using hs.neg
  have hfix : complexDeriv D (c + (1 - a) • h) = complexDeriv D c := by
    apply Complex.ext
    · change D (c + (1 - a) • h).re = D c.re
      rw [Complex.add_re, map_add, real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_re halgR),
        add_zero]
    · change D (c + (1 - a) • h).im = D c.im
      rw [Complex.add_im, map_add, real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_im halgR),
        add_zero]
  have hd := eventually_cubeFace_cover _ L (Nat.pos_of_ne_zero hN) hr halgR isAlgebraic_zero D hD
  have he' := eventually_cubeFace_cover _ R (Nat.pos_of_ne_zero hN) hr halgL isAlgebraic_zero D hD
  filter_upwards [hd, he'] with t htL htR
  rw [hfix, add_sub_right_comm] at htR
  exact (faces_iff hp ho).mpr
    ⟨(expanded_face_iff he hv).mpr htL, (expanded_face_iff he hv).mpr htR⟩

private theorem exists_root_pow (hN : m.lcm n ≠ 0) (b : Bool) (k : ℤ) :
    ∃ j < m.lcm n, root (order m n b) ^ j = root (order m n b) ^ k := by
  have hd : order m n b ∣ m.lcm n := by
    cases b
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  have hn := ne_zero_of_dvd_ne_zero hN hd
  let : NeZero (order m n b) := ⟨hn⟩
  have he : root (order m n b) ^ order m n b = 1 := (isPrimitiveRoot_factor hn).pow_eq_one
  have hk : (root (order m n b) ^ k) ^ order m n b = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]
  obtain ⟨j, hj, heq⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hk
  exact ⟨j, hj.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd), heq⟩

private theorem point_mem_orbit (hN : m.lcm n ≠ 0) {p : ℂ} {u : Word}
    (hu : Active m n r u p) : point m n u p ∈ orbit m n r r p := by
  induction u with
  | nil => exact mem_orbit_self _ _ _ _ _
  | cons block u ih =>
    obtain ⟨b, k⟩ := block
    obtain ⟨j, _, hj⟩ := exists_root_pow (m := m) (n := n) hN b k
    let q := Physics.SpinMask.center b
    have hg : diskPerm (order m n b) q r ∈ GG m n r r := by
      cases b
      · exact permA_mem_GG _ _ _ _
      · exact permB_mem_GG _ _ _ _
    have hm := apply_mem_orbit (pow_mem hg j) (ih hu.1)
    have hp : point m n u p ∈ closedBall q r := mem_closedBall.mpr hu.2
    rw [Equiv.Perm.coe_pow, show ⇑(diskPerm (order m n b) q r) =
      diskRotation (order m n b) q r from rfl, iterate_diskRotation_of_mem hp,
      iterate_rotation] at hm
    rw [point, rot, ← hj]
    exact hm

/-- The actual mixed generators reach the infinitely many distinct sites of the record. -/
theorem Record.infinite_orbit (H : Record m n r W a x c h) (hN : m.lcm n ≠ 0)
    (ha : Irrational a) (hh : h ≠ 0) : (orbit m n r r (c + site h a x 0)).Infinite := by
  have hreach (i : ℕ) : c + site h a x i ∈ orbit m n r r (c + site h a x 0) := by
    induction i with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ i ih =>
      obtain ⟨u, _, hu, he⟩ := H i
      rw [← orbit_eq_of_mem ih, ← he]
      exact point_mem_orbit hN hu
  have hinj : Function.Injective (fun i ↦ c + site h a x i) :=
    fun _ _ e ↦ site_injective hh ha x (add_left_cancel e)
  exact (infinite_range_of_injective hinj).mono (range_subset_iff.mpr hreach)

/-- An irrational mechanical chord using a finite mixed menu at the first radius
forces algebraicity of that radius. Words may vary at every visit. -/
theorem Record.isAlgebraic_firstRadius (H : Record m n (firstRadius m n) W a x c h)
    (had : Admissible m n) (ha : Irrational a) (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0) :
    IsAlgebraic ℚ (firstRadius m n) := by
  have hN : m.lcm n ≠ 0 := by have := had.lcm; omega
  by_contra ht
  obtain ⟨D, hD⟩ := exists_real_derivation ht
  have hd := (H.covers ha hp ho hh).eventually_descent hN hp ho
    (zero_lt_one.trans (one_lt_firstRadius had)) D hD
  obtain ⟨t, ht, hc⟩ := (eventually_mem_nhdsWithin.and hd).exists
  have hs := (hasInfinite_iff_firstRadius_le had).mp
    (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit
      ((hc.record hp ho x).infinite_orbit hN ha hh)))
  exact (sub_lt_self _ (half_pos (show 0 < t from ht))).not_ge hs

private def residueWord {N : ℕ} (v : List (Bool × Fin N)) : Word :=
  v.map fun (b, j) ↦ (b, (j.val : ℤ))

private theorem exists_residueWord (hN : m.lcm n ≠ 0) (w : Word) :
    ∃ v : List (Bool × Fin (m.lcm n)), v.length = w.length ∧
      (∀ z, point m n (residueWord v) z = point m n w z) ∧
      ∀ s z, Active m n s (residueWord v) z ↔ Active m n s w z := by
  induction w with
  | nil => exact ⟨[], rfl, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  | cons block w ih =>
    obtain ⟨b, k⟩ := block
    obtain ⟨v, hlen, hpoint, hact⟩ := ih
    obtain ⟨j, hj, he⟩ := exists_root_pow (m := m) (n := n) hN b k
    refine ⟨(b, ⟨j, hj⟩) :: v, by simp [hlen], ?_, ?_⟩
    · intro z
      change rot m n b (j : ℤ) (point m n (residueWord v) z) =
        rot m n b k (point m n w z)
      rw [hpoint, rot, rot, zpow_natCast, he]
    · intro s z
      change (Active m n s (residueWord v) z ∧
        dist (point m n (residueWord v) z) (Physics.SpinMask.center b) ≤ s) ↔
        (Active m n s w z ∧ dist (point m n w z) (Physics.SpinMask.center b) ≤ s)
      rw [hact, hpoint]

/-- A bound on the number of signed blocks gives a finite menu for the same record.
Representatives retain every block, even if its residue vanishes. -/
theorem exists_record_of_length_bound (hN : m.lcm n ≠ 0) (L : ℕ)
    (H : ∀ i : ℕ, ∃ w : Word, w.length ≤ L ∧ Active m n r w (c + site h a x i) ∧
      point m n w (c + site h a x i) = c + site h a x (i + 1)) :
    ∃ W : Finset Word, Record m n r W a x c h := by
  classical
  let V := (List.finite_length_le (Bool × Fin (m.lcm n)) L).toFinset
  refine ⟨V.image residueWord, fun i ↦ ?_⟩
  obtain ⟨w, hlen, hact, he⟩ := H i
  obtain ⟨v, hv, hpoint, hactive⟩ := exists_residueWord hN w
  have hV : v ∈ V := by simpa [V] using hv.trans_le hlen
  exact ⟨residueWord v, Finset.mem_image_of_mem _ hV, (hactive _ _).mpr hact,
    (hpoint _).trans he⟩

/-- At a transcendental first radius, for every block budget some visit of every
irrational mechanical chord cannot be realized within that budget. -/
theorem exists_visit_of_transcendental_firstRadius (had : Admissible m n)
    (ht : ¬ IsAlgebraic ℚ (firstRadius m n)) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hh : h ≠ 0) (L : ℕ) :
    ∃ i : ℕ, ∀ w : Word, Active m n (firstRadius m n) w (c + site h a x i) →
      point m n w (c + site h a x i) = c + site h a x (i + 1) → L < w.length := by
  have hN : m.lcm n ≠ 0 := by have := had.lcm; omega
  by_contra! hf
  obtain ⟨W, hW⟩ := exists_record_of_length_bound hN L fun i ↦ by
    obtain ⟨w, hw, he, hlen⟩ := hf i
    exact ⟨w, hlen, hw, he⟩
  exact ht (hW.isAlgebraic_firstRadius had ha hp ho hh)

theorem exists_visit_of_transcendental_criticalRadius_seven
    (ht : ¬ IsAlgebraic ℚ (criticalRadius 7)) (ha : Irrational a)
    (hp : 0 < a) (ho : a < 1) (hh : h ≠ 0) (L : ℕ) :
    ∃ i : ℕ, ∀ w : Word, Active 7 7 (criticalRadius 7) w (c + site h a x i) →
      point 7 7 w (c + site h a x i) = c + site h a x (i + 1) → L < w.length := by
  rw [← firstRadius_eq_criticalRadius] at ht ⊢
  exact exists_visit_of_transcendental_firstRadius (admissible_of_seven_le le_rfl le_rfl)
    ht ha hp ho hh L

end TDCSG.CriticalRadius.Sturmian.MixedChord
