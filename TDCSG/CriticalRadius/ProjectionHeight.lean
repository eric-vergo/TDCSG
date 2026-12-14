/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightThreshold

/-!
# Calibrated strip gaps for finite witnesses and physical orbit points

A single slope separates all the test centers in the mixed-order frame theorem.
Signed words use the two actual disk permutations, including inactive steps.
At order ten the result specializes to an explicit location and spacing theorem
for visible marks in the earlier core.
-/

@[expose] public section

open Complex Equiv Metric Set TDCSG.Tensor.StripRecovery
open TDCSG.Supercritical TDCSG.Supercritical.GoldenIsotropy

namespace TDCSG.CriticalRadius.ProjectionHeight

variable {m n p L : ℕ} {r s H : ℝ} {z : ℂ}

/-- Calibrated separation on one minimum support. The physical diameter can
be bounded uniformly in depth by twice the first radius. -/
theorem separated_support (h : Admissible m n)
    (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField (m.lcm n)) (k : ℕ) :
    let N := m.lcm n
    ∃ A : Finset ℂ, A.card ≤ k + 1 ∧ ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard ∧
      IsLeast {r : ℝ | ∃ x : ℂ, (A : Set ℂ) ⊆ closedBall x r} (threshold m n k) ∧
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        1 ≤ |coord (slope N p) a - coord (slope N p) b| *
          scale N p (4 * k + 2) (2 * firstRadius m n) := by
  intro N
  obtain ⟨F, A, hF, hA, hs, hp', hl⟩ := threshold_support h k
  obtain ⟨x, hx⟩ := hl.1
  have hsub : (F : Set (ℂ × ℂ)) ⊆ frames m n A := by
    intro f hf
    obtain ⟨i, _, hi⟩ := hp' f hf
    exact ⟨i, hi⟩
  refine ⟨A, hA, by simpa only [encard_coe_eq_coe_finsetCard, hF] using
    encard_le_encard hsub, hl, fun a ha b hb hne ↦ ?_⟩
  have ht := (isLeast_threshold h k).2 (firstRadius_mem h k)
  have hd : dist a b ≤ 2 * firstRadius m n := by
    rw [two_mul]
    exact (dist_triangle_right a b x).trans (add_le_add ((mem_closedBall.mp (hx ha)).trans ht)
      ((mem_closedBall.mp (hx hb)).trans ht))
  rw [show 4 * (k : ℝ) + 2 = 2 * (2 * k + 1) by ring]
  exact separation (three_le_lcm h) hp (hs a ha) (hs b hb) hd hne

/-- Select the parameter of the disk named by a signed letter. -/
def side {α : Type*} (a b : α) : Letter → α
  | .a | .aInv => a
  | .b | .bInv => b

/-- A signed physical word, read from left to right with independently chosen
orders and radii. Inactive letters count toward the length. -/
noncomputable def word (m n : ℕ) (r s : ℝ) : List Letter → ℂ → ℂ
  | [], z => z
  | l :: w, z => word m n r s w (l.perm (side m n l) (side r s l) z)

theorem word_eq_applyWord (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    word n n r r w z = applyWord n r w z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => cases l <;> exact ih _

theorem word_mem_orbit (m n : ℕ) (r s : ℝ) (w : List Letter) (z : ℂ) :
    word m n r s w z ∈ orbit m n r s z := by
  suffices ∀ x ∈ orbit m n r s z, word m n r s w x ∈ orbit m n r s z from
    this z (mem_orbit_self _ _ _ _ _)
  induction w with
  | nil => exact fun _ hx ↦ hx
  | cons l w ih =>
    intro x hx
    apply ih
    apply apply_mem_orbit _ hx
    cases l
    · exact permA_mem_GG _ _ _ _
    · exact Subgroup.inv_mem _ (permA_mem_GG _ _ _ _)
    · exact permB_mem_GG _ _ _ _
    · exact Subgroup.inv_mem _ (permB_mem_GG _ _ _ _)

private theorem center_size (n : ℕ) (l : Letter) : CyclotomicSize n 1 l.center := by
  cases l
  · exact (CyclotomicSize.one n).neg
  · exact (CyclotomicSize.one n).neg
  · exact .one n
  · exact .one n

private theorem glob_size {j : ℕ} (hn : n ≠ 0) (hj : j ∣ n)
    (hz : CyclotomicSize n H z) (l : Letter) :
    CyclotomicSize n (H + 2) (l.glob j z) := by
  have h : Letter.factor j .a ^ n = 1 :=
    ((isPrimitiveRoot_factor (ne_zero_of_dvd_ne_zero hn hj)).pow_eq_one_iff_dvd _).mpr hj
  have hi : exp (2 * Real.pi * I / j) ^ n = 1 := by
    simpa only [Letter.factor, ← inv_pow, ← exp_neg, neg_neg, inv_one] using congrArg Inv.inv h
  have hf : l.factor j ^ n = 1 := by cases l <;> first | exact h | exact hi
  have hc := center_size n l
  exact (hc.add ((CyclotomicSize.of_pow_eq_one hn hf).mul (hz.sub hc))).mono (by linarith)

private theorem inactive {l : Letter} (n : ℕ) (h : z ∉ closedBall l.center r) :
    l.perm n r z = z := by
  have hf : diskPerm n l.center r z = z := diskRotation_of_notMem h
  cases l <;> first | exact hf | exact Perm.inv_eq_iff_eq.mpr hf.symm

/-- Simultaneous height and physical bounds. The seed need not belong to either disk. -/
theorem word_bounds (hN : m.lcm n ≠ 0) (w : List Letter)
    (hz : CyclotomicSize (m.lcm n) H z) (hr : ‖z‖ ≤ max r s + 1) :
    CyclotomicSize (m.lcm n) (H + 2 * w.length) (word m n r s w z) ∧
    ‖word m n r s w z‖ ≤ max r s + 1 := by
  induction w generalizing z H with
  | nil => simpa [word] using And.intro hz hr
  | cons l w ih =>
    have hd : side m n l ∣ m.lcm n := by
      cases l <;> first | exact Nat.dvd_lcm_left _ _ | exact Nat.dvd_lcm_right _ _
    have hs : side r s l ≤ max r s := by
      cases l <;> first | exact le_max_left _ _ | exact le_max_right _ _
    rw [word, List.length_cons, Nat.cast_add, Nat.cast_one,
      show H + 2 * ((w.length : ℝ) + 1) = H + 2 + 2 * w.length by ring]
    apply ih
    · by_cases h : z ∈ closedBall l.center (side r s l)
      · rw [Letter.perm_apply_of_mem h]
        exact glob_size hN hd hz l
      · rw [inactive _ h]
        exact hz.mono (by linarith)
    · by_cases h : z ∈ closedBall l.center (side r s l)
      · rw [Letter.perm_apply_of_mem h, ← dist_zero_right]
        refine (dist_triangle _ l.center _).trans (add_le_add ?_ ?_)
        · rw [Letter.dist_glob]
          exact (mem_closedBall.mp h).trans hs
        · rw [dist_zero_right]
          exact (center_size 1 l).norm_le
      · rw [inactive _ h]
        exact hr

theorem zero_word_bounds (hN : m.lcm n ≠ 0) (hr : 0 ≤ max r s + 1)
    {w : List Letter} (hw : w.length ≤ L) :
    CyclotomicSize (m.lcm n) (2 * L) (word m n r s w 0) ∧
    ‖word m n r s w 0‖ ≤ max r s + 1 := by
  obtain ⟨ha, hb⟩ := word_bounds hN w (.zero _) (norm_zero.trans_le hr)
  exact ⟨ha.mono (by rw [zero_add]; gcongr), hb⟩

/-- For a bounded physical orbit the scale is proportional to
`L ^ (2 * (φ(N) / 2 - 1))`, where `N` is the least common multiple. -/
theorem word_separation (hN : 3 ≤ m.lcm n)
    (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField (m.lcm n)) (hr : 0 ≤ max r s + 1)
    {u v : List Letter} (hu : u.length ≤ L) (hv : v.length ≤ L)
    (hne : word m n r s u 0 ≠ word m n r s v 0) :
    let N := m.lcm n
    1 ≤ |coord (slope N p) (word m n r s u 0) - coord (slope N p) (word m n r s v 0)| *
      scale N p (4 * L) (2 * (max r s + 1)) := by
  intro N
  have hN' : m.lcm n ≠ 0 := by omega
  obtain ⟨ha, h₁⟩ := zero_word_bounds hN' hr hu
  obtain ⟨hb, h₂⟩ := zero_word_bounds hN' hr hv
  rw [show 4 * (L : ℝ) = 2 * (2 * L) by ring]
  apply separation hN hp ha hb _ hne
  rw [dist_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

theorem affine_injOn (hn : 3 ≤ n) (hp : (↑(Real.sqrt p) : ℂ) ∉ cyclotomicField n) :
    InjOn (coord (slope n p)) (affineSites n 0) := by
  apply (injOn_coord hn hp).mono
  rintro _ ⟨w, rfl⟩
  suffices ∀ (x : ℂ) (H : ℝ), CyclotomicSize n H x → globalWord n w x ∈ cyclotomicField n from
    this 0 0 (.zero n)
  induction w with
  | nil => exact fun _ _ hx ↦ hx.mem_field
  | cons l w ih => exact fun x _ hx ↦ ih _ _ (glob_size (by omega) (dvd_refl _) hx l)

theorem scale_five_ten (hn : n = 5 ∨ n = 10) (L : ℕ) (R : ℝ) :
    scale n 2 (4 * L) (2 * R) = 4608 * (1 + 2 * Real.sqrt 2) * R * L ^ 2 := by
  have he : n.totient / 2 - 1 = 1 := by rcases hn with rfl | rfl <;> decide
  rw [scale, he, pow_one]
  push_cast
  ring

theorem word_separation_five_ten (hn : m.lcm n = 5 ∨ m.lcm n = 10)
    (hr : 0 ≤ max r s + 1) {u v : List Letter} (hu : u.length ≤ L) (hv : v.length ≤ L)
    (hne : word m n r s u 0 ≠ word m n r s v 0) :
    let t := slope (m.lcm n) 2
    1 ≤ |coord t (word m n r s u 0) - coord t (word m n r s v 0)| *
      (4608 * (1 + 2 * Real.sqrt 2) * (max r s + 1) * L ^ 2) := by
  rw [← scale_five_ten hn]
  have hd : m.lcm n ∣ 20 := by rcases hn with h | h <;> rw [h] <;> decide
  exact word_separation (by omega) (p := 2) (by simpa using sqrt_two_notMem hd) hr hu hv hne

variable {F : Type*} [Fintype F] {x : F → ℂ}

/-- One fixed calibrated strip direction locates the visible marks at all word depths. -/
theorem locate_ten (hx : ∀ i, x i ∈ earlierCore r) (hi : Function.Injective x)
    (hu : range x ⊆ affineSites 10 0) :
    locate (affineSites 10 0) (slope 10 2) (scan r x 10 (coord (slope 10 2) ∘ x)) =
      x '' {i | Visible r x i} :=
  locate_eq hx (affine_injOn (by decide) (by
    simpa using sqrt_two_notMem (n := 10) (by decide))) hu hi

/-- Coordinate spacing for detections in the rank scan. This presumes exact ranks. -/
theorem scan_gap_ten (hr : 0 ≤ r) (hx : ∀ i, x i ∈ earlierCore r) (hi : Function.Injective x)
    (hw : ∀ i, ∃ w : List Letter, w.length ≤ L ∧ applyWord 10 r w 0 = x i) :
    Gap (scan r x 10 (coord (slope 10 2) ∘ x))
      (1 / (4608 * (1 + 2 * Real.sqrt 2) * (r + 1) * L ^ 2)) := by
  let t := slope 10 2
  let C := 4608 * (1 + 2 * Real.sqrt 2) * (r + 1) * L ^ 2
  have hsep (i j : F) (h : x i ≠ x j) : 1 ≤ |coord t (x i) - coord t (x j)| * C := by
    obtain ⟨u, hu, he⟩ := hw i
    obtain ⟨v, hv, hf⟩ := hw j
    rw [← word_eq_applyWord] at he hf
    have hp := word_separation_five_ten (m := 10) (n := 10) (r := r) (s := r)
      (.inr (by decide)) (by rw [max_self]; positivity) hu hv (by rwa [he, hf])
    simpa only [t, C, Nat.lcm_self, max_self, he, hf] using hp
  have hix : Function.Injective (coord t ∘ x) := by
    intro i j he
    apply hi
    by_contra h
    change coord t (x i) = coord t (x j) at he
    have := hsep i j h
    simp only [he, sub_self, abs_zero, zero_mul] at this
    exact one_pos.not_ge this
  intro a ha b hb hab
  obtain ⟨i, rfl, _⟩ := (mem_sites hx hix _).mp ha
  obtain ⟨j, rfl, _⟩ := (mem_sites hx hix _).mp hb
  change coord t (x i) < coord t (x j) at hab
  have h := hsep j i (fun he ↦ hab.ne' (congrArg (coord t) he))
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  have hC : 0 < C := pos_of_mul_pos_right (zero_lt_one.trans_le h) (sub_pos.mpr hab).le
  exact (div_le_iff₀ hC).mpr h

end TDCSG.CriticalRadius.ProjectionHeight

end
