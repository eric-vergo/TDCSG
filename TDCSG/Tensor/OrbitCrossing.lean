/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.LaminarCrossing
public import TDCSG.Tensor.OrbitDisk
import TDCSG.SmallRadii
import TDCSG.Supercritical.Obstructions
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Crossing projection cuts of a disk-orbit tensor
-/

@[expose] public section

open Metric Real

namespace TDCSG.Tensor.OrbitCrossing

open Laminar
open scoped BigOperators

noncomputable section

/-- The angle in the first quadrant of the first mark. -/
def baseAngle (n : ℕ) : ℝ := π * (n / 2 : ℕ) / n - π / 4

/-- The signed angles of the four sites about the left center. -/
def angle (n : ℕ) (x : Bool × Bool) : ℝ :=
  let t := baseAngle n
  if x.1 then (if x.2 then t + π / 2 else -t) else
    if x.2 then -(t + π / 2) else t

/-- A four-site sample with two independently chosen radii from the left center. -/
def sample (n : ℕ) (a b : ℝ) (x : Bool × Bool) : ℂ :=
  leftCenter + ((if x.1 then b else a : ℝ) : ℂ) * Complex.exp ((angle n x : ℂ) * Complex.I)

/-- The axes of the two cuts through the left center. -/
def axis (c : Bool) : ℝ := if c then π / 2 else 0

private theorem baseAngle_mem {n : ℕ} (hn : 2 ≤ n) :
    0 < baseAngle n ∧ baseAngle n < π / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : (n : ℝ) < 4 * (n / 2 : ℕ) := by exact_mod_cast (show n < 4 * (n / 2) by omega)
  have hu : 4 * (n / 2 : ℕ) < 3 * (n : ℝ) := by
    exact_mod_cast (show 4 * (n / 2) < 3 * n by omega)
  unfold baseAngle
  constructor
  · rw [sub_pos, lt_div_iff₀ hn']
    nlinarith [mul_lt_mul_of_pos_left hl Real.pi_pos]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
    nlinarith [mul_lt_mul_of_pos_left hu Real.pi_pos]

theorem sample_dist_left (n : ℕ) (a b : ℝ) (x : Bool × Bool) :
    dist (sample n a b x) leftCenter = |if x.1 then b else a| := by
  simp [sample, dist_eq_norm]

private theorem sample_turn (n : ℕ) (a b : ℝ) (j : Bool) :
    (rotation n leftCenter)^[n / 2] (sample n a b (j, j)) = sample n a b (j, !j) := by
  rcases eq_or_ne n 0 with rfl | hn
  · cases j <;> simp [sample, angle, baseAngle] <;> ring_nf <;> simp
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [iterate_rotation, ← Complex.exp_nat_mul]
  simp only [sample, add_sub_cancel_left]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  cases j <;> simp [angle, baseAngle] <;> field_simp <;> ring_nf

private theorem right_dist_of_left {z : ℂ} : 2 - dist z leftCenter ≤ dist z rightCenter := by
  have he : dist leftCenter rightCenter = 2 := by
    norm_num [dist_eq_norm, leftCenter, rightCenter, show (-1 : ℂ) - 1 = -2 by ring]
  linarith [dist_triangle_left leftCenter rightCenter z]

private theorem rotOrbit_subset_orbit {n : ℕ} {r : ℝ} {z : ℂ} (h : dist z leftCenter ≤ r) :
    rotOrbit n leftCenter z ⊆ orbit n n r r z := by
  rintro y ⟨j, rfl⟩
  have hm : Set.MapsTo (diskRotation n leftCenter r) (orbit n n r r z) (orbit n n r r z) :=
    fun _ hx ↦ apply_mem_orbit (permA_mem_GG n n r r) hx
  change (rotation n leftCenter)^[j] z ∈ orbit n n r r z
  rw [← iterate_diskRotation_of_mem (mem_closedBall.mpr h)]
  exact hm.iterate j (mem_orbit_self n n r r z)

private theorem orbit_eq_rotOrbit {n : ℕ} {r : ℝ} {z : ℂ}
    (hL : dist z leftCenter ≤ r) (hR : r + dist z leftCenter < 2) :
    orbit n n r r z = rotOrbit n leftCenter z := by
  let S := rotOrbit n leftCenter z
  have hS : S.Finite := finite_rotOrbit n leftCenter z
  refine (orbit_subset (mem_rotOrbit_self n leftCenter z)
    (diskPerm_mem_preserving_of_finite hS (fun _ hx _ ↦ rotation_mem_rotOrbit hx))
    (diskPerm_mem_preserving_of_finite hS ?_)).antisymm (rotOrbit_subset_orbit hL)
  · intro y hy hyR
    have hd := dist_of_mem_rotOrbit hy
    have hr := mem_closedBall.mp hyR
    linarith [right_dist_of_left (z := y)]

private theorem strictOrbit_eq_rotOrbit {n : ℕ} {r : ℝ} {z : ℂ}
    (hL : dist z leftCenter < r) (hR : r + dist z leftCenter < 2) :
    CriticalRadius.strictOrbit n r z = rotOrbit n leftCenter z := by
  refine ((CriticalRadius.strictOrbit_subset_orbit n r z).trans
    (orbit_eq_rotOrbit hL.le hR).subset).antisymm ?_
  intro y hy
  refine ⟨dist z leftCenter, hL, ?_⟩
  rw [orbit_eq_rotOrbit le_rfl (by linarith)]
  exact hy

private theorem classes_of_rotOrbit {R : Setoid ℂ} {n : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hR : ∀ x y, R.r (sample n a b x) (sample n a b y) ↔
      sample n a b y ∈ rotOrbit n leftCenter (sample n a b x)) :
    ∀ x y, R.r (sample n a b x) (sample n a b y) ↔ x.1 = y.1 := by
  intro x y
  constructor
  · intro h
    have he := dist_of_mem_rotOrbit ((hR x y).mp h)
    rw [sample_dist_left, sample_dist_left] at he
    rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp_all [abs_of_nonneg]
  · rintro (h : x.1 = y.1)
    rcases x with ⟨i, j⟩
    rcases y with ⟨_, k⟩
    change i = _ at h
    subst h
    have hrow : R.r (sample n a b (i, i)) (sample n a b (i, !i)) :=
      (hR _ _).mpr ⟨n / 2, sample_turn n a b i⟩
    cases i <;> cases j <;> cases k <;> first | exact R.refl _ | exact hrow | exact R.symm hrow

theorem closed_classes {n : ℕ} {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hLa : a ≤ r) (hLb : b ≤ r) (hRa : r + a < 2) (hRb : r + b < 2) :
    ∀ x y, (closed n r).r (sample n a b x) (sample n a b y) ↔ x.1 = y.1 := by
  apply classes_of_rotOrbit ha hb hab
  intro x y
  change _ ∈ orbit n n r r _ ↔ _
  rw [orbit_eq_rotOrbit]
  · rcases x with ⟨_ | _, _⟩ <;> simpa [sample_dist_left, abs_of_nonneg, ha, hb]
  · rcases x with ⟨_ | _, _⟩ <;> simpa [sample_dist_left, abs_of_nonneg, ha, hb]

theorem strict_classes {n : ℕ} {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    (hLa : a < r) (hLb : b < r) (hRa : r + a < 2) (hRb : r + b < 2) :
    ∀ x y, (strict n r).r (sample n a b x) (sample n a b y) ↔ x.1 = y.1 := by
  apply classes_of_rotOrbit ha hb hab
  intro x y
  change _ ∈ CriticalRadius.strictOrbit n r _ ↔ _
  rw [strictOrbit_eq_rotOrbit]
  · rcases x with ⟨_ | _, _⟩ <;> simpa [sample_dist_left, abs_of_nonneg, ha, hb]
  · rcases x with ⟨_ | _, _⟩ <;> simpa [sample_dist_left, abs_of_nonneg, ha, hb]

/-- The offset of the cut through the left center. -/
def offset (c : Bool) : ℝ := proj (axis c) leftCenter

/-- The common projection clearance of all four sites on both axes. -/
def margin (n : ℕ) (a b : ℝ) : ℝ := min a b * min (sin (baseAngle n)) (cos (baseAngle n))

theorem margin_pos {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) :
    0 < margin n a b := by
  obtain ⟨ht, ht'⟩ := baseAngle_mem hn
  exact mul_pos (lt_min ha hb) (lt_min (sin_pos_of_pos_of_lt_pi ht (by linarith))
    (cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht'⟩))

open Classical in
theorem projection_margin {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (c : Bool) (x : Bool × Bool) :
    margin n a b ≤ if x ∈ CrossingExample.cut c then
      proj (axis c) (sample n a b x) - offset c else offset c - proj (axis c) (sample n a b x) := by
  have hsin : 0 ≤ sin (baseAngle n) := (sin_pos_of_pos_of_lt_pi (baseAngle_mem hn).1
    (by linarith [Real.pi_pos, (baseAngle_mem hn).2])).le
  have hcos : 0 ≤ cos (baseAngle n) := (cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, (baseAngle_mem hn).1], (baseAngle_mem hn).2⟩).le
  have h (s t : ℝ) (hs : min a b ≤ s) (ht : min (sin (baseAngle n)) (cos (baseAngle n)) ≤ t)
      (hs₀ : 0 ≤ s) : margin n a b ≤ s * t :=
    mul_le_mul hs ht (le_min hsin hcos) hs₀
  have h₁ := h a _ (min_le_left a b) (min_le_left _ _) ha.le
  have h₂ := h a _ (min_le_left a b) (min_le_right _ _) ha.le
  have h₃ := h b _ (min_le_right a b) (min_le_left _ _) hb.le
  have h₄ := h b _ (min_le_right a b) (min_le_right _ _) hb.le
  have he : -(π / 2) + -baseAngle n = -(baseAngle n + π / 2) := by ring
  have hre : cos (-(π / 2) + -baseAngle n) = -sin (baseAngle n) := by
    rw [he, cos_neg, cos_add_pi_div_two]
  have him : sin (-(π / 2) + -baseAngle n) = -cos (baseAngle n) := by
    rw [he, sin_neg, sin_add_pi_div_two]
  rcases x with ⟨_ | _, _ | _⟩ <;> cases c <;>
    simp only [offset, proj, sample, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
    simp [CrossingExample.cut, angle, axis, leftCenter, sin_add_pi_div_two, cos_add_pi_div_two,
      hre, him] <;>
    linarith

/-- The same cuts persist under any smaller change in the signed projected distances. -/
theorem cuts_of_perturbation {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b)
    {z : Bool × Bool → ℂ} {t h : Bool → ℝ}
    (H : ∀ c x, |proj (t c) (z x) - h c - (proj (axis c) (sample n a b x) - offset c)| <
      margin n a b) : ∀ c, above z (t c) (h c) = CrossingExample.cut c := by
  classical
  intro c
  ext x
  have hm := projection_margin hn ha hb c x
  have hp := abs_lt.mp (H c x)
  change h c < proj (t c) (z x) ↔ _
  by_cases hx : x ∈ CrossingExample.cut c
  · rw [ite_eq_left hx] at hm
    exact iff_of_true (by linarith) hx
  · rw [ite_eq_right hx] at hm
    exact iff_of_false (by linarith) hx

theorem cuts_sample {n : ℕ} {a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (c : Bool) :
    above (sample n a b) (axis c) (offset c) = CrossingExample.cut c :=
  cuts_of_perturbation hn ha hb (fun _ _ ↦ by simpa using margin_pos hn ha hb) c

/-- Orbit classes are the rows and the geometric cuts are the column and the diagonal. -/
structure Realization (R : Setoid ℂ) (z : Bool × Bool → ℂ) (t h : Bool → ℝ) : Prop where
  classes : ∀ x y, R.r (z x) (z y) ↔ x.1 = y.1
  cuts : ∀ c, above z (t c) (h c) = CrossingExample.cut c

theorem Realization.injective {R : Setoid ℂ} {z : Bool × Bool → ℂ} {t h : Bool → ℝ}
    (H : Realization R z t h) : Function.Injective z := by
  intro x y e
  apply Prod.ext
  · exact (H.classes x y).mp (e ▸ R.refl _)
  · have hh : x ∈ above z (t false) (h false) ↔ y ∈ above z (t false) (h false) := by
      change h false < proj (t false) (z x) ↔ h false < proj (t false) (z y)
      rw [e]
    rw [H.cuts] at hh
    simpa [CrossingExample.cut] using hh

theorem Realization.tensor_eq {R : Setoid ℂ} {z : Bool × Bool → ℂ} {t h : Bool → ℝ}
    (H : Realization R z t h) : bits R z = CrossingExample.target :=
  orbitTensor_eq_shared _ _ Prod.fst (fun x y ↦ (H.classes x y).symm)

theorem Realization.failure {R : Setoid ℂ} {z : Bool × Bool → ℂ} {t h : Bool → ℝ}
    (H : Realization R z t h) :
    bits R z = ∑ c, CrossingExample.term c ∧
      (∀ c, CrossingExample.reading (bits R z) (above z (t c) (h c)) = 4 ∧
        CrossingExample.reading (CrossingExample.term c) (above z (t c) (h c)) ≤ 1) ∧
      ¬ Recovery (bits R z) CrossingExample.term (fun c ↦ above z (t c) (h c)) 1 := by
  simp_rw [H.tensor_eq, H.cuts]
  exact ⟨CrossingExample.exact_sum,
    fun c ↦ ⟨CrossingExample.target_rank c, CrossingExample.term_rank c⟩,
    CrossingExample.failure.2⟩

/-- With room on both circles, the example works in the strict and closed disk systems. -/
theorem realization_of_clearance {n : ℕ} {r a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hLa : a < r) (hLb : b < r) (hRa : r + a < 2) (hRb : r + b < 2) :
    Realization (strict n r) (sample n a b) axis offset ∧
      Realization (closed n r) (sample n a b) axis offset :=
  ⟨⟨strict_classes ha.le hb.le hab hLa hLb hRa hRb, cuts_sample hn ha hb⟩,
    ⟨closed_classes ha.le hb.le hab hLa.le hLb.le hRa hRb, cuts_sample hn ha hb⟩⟩

private theorem classes_of_rows {R : Setoid ℂ} {z : Bool × Bool → ℂ}
    (hrow : ∀ j : Bool, R.r (z (j, j)) (z (j, !j)))
    (hsep : ¬ R.r (z (false, false)) (z (true, true))) :
    ∀ x y, R.r (z x) (z y) ↔ x.1 = y.1 := by
  have hr (x : Bool × Bool) : R.r (z (x.1, x.1)) (z x) := by
    rcases x with ⟨_ | _, _ | _⟩ <;> first | exact R.refl _ | exact hrow _
  have hn {x y : Bool × Bool} (hx : x.1 = false) (hy : y.1 = true) (h : R.r (z x) (z y)) : False :=
    hsep (by simpa only [hx, hy] using R.trans (hr x) (R.trans h (R.symm (hr y))))
  intro x y
  constructor
  · intro h
    cases hx : x.1 <;> cases hy : y.1
    · rfl
    · exact (hn hx hy h).elim
    · exact (hn hy hx (R.symm h)).elim
    · rfl
  · intro h
    exact R.trans (R.symm (hr x)) (by simpa only [h] using hr y)

/-- An excluded connection between the two seeds is enough, even in overlapping disks. -/
theorem realization_of_separate {n : ℕ} {r a b : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hLa : a < r) (hLb : b < r)
    (hsep : sample n a b (true, true) ∉ orbit n n r r (sample n a b (false, false))) :
    Realization (strict n r) (sample n a b) axis offset ∧
      Realization (closed n r) (sample n a b) axis offset := by
  have hrow (j : Bool) : (strict n r).r (sample n a b (j, j)) (sample n a b (j, !j)) := by
    let d := dist (sample n a b (j, j)) leftCenter
    have hd : d < r := by cases j <;> simpa [d, sample_dist_left, abs_of_pos, ha, hb]
    exact ⟨d, hd, rotOrbit_subset_orbit le_rfl ⟨n / 2, sample_turn n a b j⟩⟩
  have hincl {x y : ℂ} : (strict n r).r x y → (closed n r).r x y :=
    fun h ↦ CriticalRadius.strictOrbit_subset_orbit n r x h
  exact ⟨⟨classes_of_rows hrow (mt hincl hsep), cuts_sample hn ha hb⟩,
    ⟨classes_of_rows (fun j ↦ hincl (hrow j)) hsep, cuts_sample hn ha hb⟩⟩

/-- For a fixed first radius, the second radius may be chosen in any nonempty interior interval. -/
theorem exists_realization {n : ℕ} {r a l u : ℝ} (hn : 2 ≤ n) (ha : 0 < a) (hLa : a < r)
    (hl : 0 ≤ l) (hu : u ≤ r) (hlu : l < u) :
    ∃ b ∈ Set.Ioo l u, Realization (strict n r) (sample n a b) axis offset ∧
      Realization (closed n r) (sample n a b) axis offset := by
  let f (b : ℝ) := sample n a b (true, true)
  let O := orbit n n r r (sample n a 0 (false, false))
  have hcount : (f ⁻¹' O).Countable := (Supercritical.orbit_countable ..).preimage (by
    intro b c e
    change sample n a b (true, true) = sample n a c (true, true) at e
    have h := add_left_cancel e
    simp only [ite_true] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h))
  have hdense := Set.Countable.dense_compl ℝ hcount
  obtain ⟨b, hb, hmiss⟩ := hdense.inter_open_nonempty _ isOpen_Ioo
    (Set.nonempty_Ioo.mpr hlu)
  refine ⟨b, hb, realization_of_separate hn ha (hl.trans_lt hb.1) hLa (hb.2.trans_le hu) ?_⟩
  simpa [f, O, sample] using hmiss

end

end TDCSG.Tensor.OrbitCrossing
