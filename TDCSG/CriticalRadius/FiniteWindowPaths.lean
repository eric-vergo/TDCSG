/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightPaths
import Mathlib.Algebra.Polynomial.Roots

/-!
# Paths with a free right rotation

Only the left turn requires a pulled-back disk test. The right radius can be
chosen once, uniformly for all paths from any seed able to use a left turn.
-/

@[expose] public section

open Complex Metric Polynomial Set
open TDCSG.CriticalRadius.ProjectionHeight (Turn)

namespace TDCSG.CriticalRadius.FiniteWindow

/-- An affine path storing only tests on the left. -/
inductive Path (m n : ℕ) (A : Set ℂ) : ℕ → ℂ × ℂ → Prop
  | one : Path m n A 0 (1, 0)
  | step {i j : ℕ} {u b c : ℂ} (h : Path m n A i (u, b)) (ht : Turn m n j c)
      (ha : c = rightCenter ∨ (c - b) / u ∈ A) :
      Path m n A (i + 1) (Letter.factor j .a * u, c + Letter.factor j .a * (b - c))

/-- All accessible frames with left tests in `A`. -/
def frames (m n : ℕ) (A : Set ℂ) : Set (ℂ × ℂ) := {f | ∃ i, Path m n A i f}

/-- Sites obtained with the given left tests and the free right turn. -/
def sites (m n : ℕ) (A : Set ℂ) (x : ℂ) : Set ℂ :=
  (fun f : ℂ × ℂ ↦ f.1 * x + f.2) '' frames m n A

variable {m n i j k : ℕ} {x c : ℂ} {h r : ℝ} {A B : Set ℂ} {f : ℂ × ℂ}

theorem Path.mono (hp : Path m n A i f) (hab : A ⊆ B) : Path m n B i f := by
  induction hp with
  | one => exact .one
  | step _ ht ha ih => exact .step ih ht (ha.imp_right (@hab _))

theorem frames_mono (hab : A ⊆ B) : frames m n A ⊆ frames m n B := by
  rintro f ⟨i, hi⟩
  exact ⟨i, hi.mono hab⟩

theorem Path.unrestricted (hp : Path m n A i f) :
    ProjectionHeight.Path m n univ i f := by
  induction hp with
  | one => exact .one
  | step _ ht _ ih => exact .step ih ht (mem_univ _)

theorem Path.unit (hp : Path m n A i f) (hN : m.lcm n ≠ 0) : ‖f.1‖ = 1 :=
  norm_eq_one_of_pow_eq_one (hp.unrestricted.bounds hN).1 hN

theorem Path.active {u b : ℂ} (hp : Path m n A i (u, b)) (hN : m.lcm n ≠ 0)
    (ha : A ⊆ closedBall x h) (ht : (leftCenter - b) / u ∈ A) :
    u * x + b ∈ leftDisk h := by
  rw [leftDisk, mem_closedBall, dist_affine_eq_dist_pullback (hp.unit hN), dist_comm]
  exact mem_closedBall.mp (ha ht)

theorem self_mem_sites (m n : ℕ) (A : Set ℂ) (x : ℂ) : x ∈ sites m n A x :=
  ⟨(1, 0), ⟨0, .one⟩, by simp⟩

theorem rotation_mem_sites (hN : m.lcm n ≠ 0) {z : ℂ} (hz : z ∈ sites m n A x)
    (ht : Turn m n j c) (ha : c = rightCenter ∨ sphere x (dist z c) ⊆ A) :
    rotation j c z ∈ sites m n A x := by
  obtain ⟨⟨u, b⟩, ⟨i, hp⟩, rfl⟩ := hz
  have hg : c = rightCenter ∨ (c - b) / u ∈ A := by
    refine ha.imp_right fun hs ↦ hs ?_
    rw [mem_sphere, dist_comm, dist_affine_eq_dist_pullback (hp.unit hN)]
  refine ⟨_, ⟨_, hp.step ht hg⟩, ?_⟩
  simp only [rotation, Letter.factor]
  ring

/-- Bounding the right disk can only remove edges. -/
theorem orbit_subset_sites (hN : m.lcm n ≠ 0) (x : ℂ) (h r : ℝ) :
    orbit m n h r x ⊆ sites m n (closedBall x h) x := by
  have hm := ne_zero_of_dvd_ne_zero hN (Nat.dvd_lcm_left _ _)
  have hn := ne_zero_of_dvd_ne_zero hN (Nat.dvd_lcm_right _ _)
  refine orbit_subset (self_mem_sites ..)
    (mem_preserving_of_mapsTo hm (iterate_genA_self hm h) ?_)
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) ?_)
  · intro z hz
    rw [permA_apply, genA]
    by_cases hw : z ∈ leftDisk h
    · rw [diskRotation_of_mem hw]
      exact rotation_mem_sites hN hz (.inl ⟨rfl, rfl⟩)
        (.inr (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall (mem_closedBall.mp hw))))
    · rwa [diskRotation_of_notMem hw]
  · intro z hz
    rw [permB_apply, genB]
    by_cases hw : z ∈ rightDisk r
    · rw [diskRotation_of_mem hw]
      exact rotation_mem_sites hN hz (.inr ⟨rfl, rfl⟩) (.inl rfl)
    · rwa [diskRotation_of_notMem hw]

theorem left_subset_right (h : ℝ) : leftDisk h ⊆ rightDisk (h + 2) := by
  apply closedBall_subset_closedBall'
  rw [leftCenter, rightCenter, dist_eq_norm, show (-1 : ℂ) - 1 = -2 by norm_num, norm_neg,
    Complex.norm_two]

theorem Path.eval (hp : Path m n (closedBall x h) i f) (hN : m.lcm n ≠ 0)
    (hx : x ∈ rightDisk (h + 2)) :
    f.1 * x + f.2 ∈ orbit m n h (h + 2) x ∩ rightDisk (h + 2) := by
  induction hp with
  | one => simpa using And.intro (mem_orbit_self m n h (h + 2) x) hx
  | @step i j u b c hp ht ha ih =>
    have he : (Letter.factor j .a * u) * x + (c + Letter.factor j .a * (b - c)) =
        rotation j c (u * x + b) := by simp only [rotation, Letter.factor]; ring
    dsimp only
    rw [he]
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha' := hp.active hN Subset.rfl (ha.resolve_left (by norm_num [leftCenter, rightCenter]))
      have hmem := apply_mem_orbit (permA_mem_GG _ _ _ _) ih.1
      rw [permA_apply, genA, diskRotation_of_mem ha'] at hmem
      refine ⟨hmem, left_subset_right h ?_⟩
      rw [leftDisk, mem_closedBall, dist_rotation]
      exact ha'
    · have hmem := apply_mem_orbit (permB_mem_GG _ _ _ _) ih.1
      rw [permB_apply, genB, diskRotation_of_mem ih.2] at hmem
      exact ⟨hmem, mem_closedBall.mpr (by rw [dist_rotation]; exact ih.2)⟩

theorem sites_eq_orbit (hN : m.lcm n ≠ 0) (hx : x ∈ rightDisk (h + 2)) :
    sites m n (closedBall x h) x = orbit m n h (h + 2) x := by
  refine Subset.antisymm ?_ (orbit_subset_sites hN ..)
  rintro _ ⟨f, ⟨i, hp⟩, rfl⟩
  exact (hp.eval hN hx).1

private theorem Path.fixes (hp : Path m n A i f) (hN : m.lcm n ≠ 0)
    (ha : A ⊆ closedBall x h) (hx : x ∉ rightDisk (h + 2)) :
    f.1 * rightCenter + f.2 = rightCenter := by
  induction hp with
  | one => simp
  | @step i j u b c hp ht hg ih =>
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hleft := hp.active hN ha (hg.resolve_left (by norm_num [leftCenter, rightCenter]))
      have he : dist (u * x + b) rightCenter = dist x rightCenter := by
        rw [dist_eq_norm, show u * x + b - rightCenter = u * (x - rightCenter) by
          dsimp only at ih
          linear_combination ih, norm_mul, hp.unit hN, one_mul, ← dist_eq_norm]
      exact (hx (mem_closedBall.mpr (he ▸ mem_closedBall.mp (left_subset_right h hleft)))).elim
    · dsimp only at *
      linear_combination Letter.factor j .a * ih

theorem encard_frames_le (hN : m.lcm n ≠ 0) (A : Set ℂ) (x : ℂ) :
    (frames m n A).encard ≤ (m.lcm n : ℕ∞) * (sites m n A x).encard := by
  let S := (nthRootsFinset (m.lcm n) (1 : ℂ) : Set ℂ) ×ˢ sites m n A x
  let e : ℂ × ℂ → ℂ × ℂ := fun f ↦ (f.1, f.1 * x + f.2)
  refine le_trans (b := S.encard) (encard_le_encard_of_injOn (f := e) ?_ ?_) ?_
  · rintro f ⟨i, hi⟩
    exact ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).2 (hi.unrestricted.bounds hN).1,
      f, ⟨i, hi⟩, rfl⟩
  · rintro ⟨u, b⟩ _ ⟨v, d⟩ _ he
    have hu : u = v := congrArg Prod.fst he
    have hb : u * x + b = v * x + d := congrArg Prod.snd he
    subst v
    exact Prod.ext rfl (add_left_cancel hb)
  · rw [encard_prod, encard_coe_eq_coe_finsetCard, (isPrimitiveRoot_factor hN).card_nthRootsFinset]

theorem encard_frames_outside (hN : m.lcm n ≠ 0) (ha : A ⊆ closedBall x h)
    (hx : x ∉ rightDisk (h + 2)) : (frames m n A).encard ≤ m.lcm n := by
  have hs : sites m n A rightCenter ⊆ {rightCenter} := by
    rintro _ ⟨f, ⟨i, hp⟩, rfl⟩
    exact hp.fixes hN ha hx
  refine (encard_frames_le hN A rightCenter).trans ?_
  simpa using mul_le_mul_right (encard_le_encard hs) (m.lcm n : ℕ∞)

/-- Optimizing over right radii at an individual seed is equivalent to using
one containing radius, including when the seed is outside that disk. -/
theorem infinite_orbit_iff (hN : m.lcm n ≠ 0) (x : ℂ) (h : ℝ) :
    (∃ r, (orbit m n h r x).Infinite) ↔ (orbit m n h (h + 2) x).Infinite := by
  refine ⟨?_, fun hi ↦ ⟨_, hi⟩⟩
  rintro ⟨r, hr⟩
  have hi := hr.mono (orbit_subset_sites hN x h r)
  have hx : x ∈ rightDisk (h + 2) := by
    by_contra hn
    exact (Set.Infinite.of_image _ hi) (finite_of_encard_le_coe
      (encard_frames_outside hN Subset.rfl hn))
  rwa [← sites_eq_orbit hN hx]

end TDCSG.CriticalRadius.FiniteWindow

end
