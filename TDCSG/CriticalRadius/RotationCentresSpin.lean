/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RotationCentresSeven
import TDCSG.CriticalRadius.FrameCollision
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Supercritical.SevenOrigin

/-!
# Spin phases at the origin of a scaled model

At the physical radius every compatible phase occurs in arbitrarily close
returns to the origin. At odd orders the only phases that return exactly
to the origin are the two signs whenever the disks cover the origin.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.RotationCentres

open Set Filter Metric Equiv Family Supercritical

variable {n : ℕ} {g : Perm ℂ} {u z C : ℂ} {r R s : ℝ}

/-- At the origin a collision would make half the order an algebraic integer. -/
theorem no_collision_zero (hn : Odd n) : ¬ HasFrameCollision n r 0 := by
  intro h
  have hn₀ : n ≠ 0 := fun he ↦ hn.not_two_dvd_nat (he ▸ dvd_zero _)
  have hi : IsIntegral ℤ ((n : ℂ) / 2) := by simpa using h.isIntegral_half hn₀
  obtain ⟨k, hk⟩ := hi.mem_range_ratCast_iff.mp ⟨(n : ℚ) / 2, by push_cast; rfl⟩
  have he : k * 2 = (n : ℤ) := by
    exact_mod_cast (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hk
  rcases hn with ⟨m, hm⟩
  omega

/-- Exact return phases at zero for odd orders, including at the first contact radius. -/
theorem exact_spin_zero_iff (hn : Odd n) (hr : 1 ≤ r) :
    (∃ G ∈ spinLiftGroup n r, G.1 0 = 0 ∧ spinLiftPhase G 0 = z) ↔ z = 1 ∨ z = -1 := by
  have hn₀ : n ≠ 0 := fun he ↦ hn.not_two_dvd_nat (he ▸ dvd_zero _)
  have hr₀ := zero_lt_one.trans_le hr
  constructor
  · rintro ⟨G, hG, hfix, rfl⟩
    apply sq_eq_one_iff.mp
    by_contra hphase
    exact no_collision_zero hn ((hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one
      hn₀ hr₀).mpr ⟨G, hG, hfix, hphase⟩)
  · rintro (rfl | rfl)
    · exact ⟨1, (spinLiftGroup n _).one_mem, rfl, spinLiftPhase_one _⟩
    · have hp : (0 : ℂ) ∈ diskUnion r r :=
        .inr (by simpa [rightDisk, mem_closedBall, rightCenter] using hr)
      obtain ⟨G, hG, hfix, hphase⟩ := exists_fixed_spinLiftPhase_eq_neg_one hn₀ hr₀ hp
      exact ⟨G, hG, by rw [hfix, Perm.one_apply], hphase⟩

private theorem one_lt_radius (hn : 1 < n) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ w ∈ rightDisk R, g (C * w) = C * permB n R w) :
    1 < r := by
  have hi := infinite_GG_of_infinite_orbit (scaled_origin hn hr hlt hC hg h)
  exact (one_lt_criticalRadius ⟨r, hi⟩).trans_le (criticalRadius_le hi)

/-- Every model turn about the right centre gives a sequence of reachable
endpoints starting from zero with the same linear factor at every scale. -/
theorem scaled_rotations (hn : 1 < n) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ w ∈ rightDisk R, g (C * w) = C * permB n R w)
    (hu : u ^ n = 1) (k : ℕ) : C ^ k * (1 - u) ∈ frameEndpoints n r 0 u := by
  have hn₀ : n ≠ 0 := by omega
  induction k with
  | zero =>
    have hp : (0 : ℂ) ∈ closedBall rightCenter r := by
      simpa [mem_closedBall, rightCenter] using (one_lt_radius hn hr hlt hC hg h).le
    let : NeZero n := ⟨hn₀⟩
    obtain ⟨m, -, hm⟩ := (isPrimitiveRoot_factor hn₀).eq_pow_of_pow_eq_one hu
    rw [mem_frameEndpoints_iff_reachableFrame hn₀]
    simpa [rightCenter, hm] using reachableFrame_rotation_pow (n := n) (by simp) hp m
  | succ k ih =>
    simpa only [pow_succ', mul_assoc, mul_zero] using scaled_endpoint hn₀ hr hlt hC hg h ih

/-- A scaled model supplies every compatible approximate spin phase at
the physical radius and at every larger radius. -/
theorem scaled_spin_iff (hn : 1 < n) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ w ∈ rightDisk R, g (C * w) = C * permB n R w)
    (hs : r ≤ s) : HasApproximateSpinReturn n s 0 z ↔ z ^ (2 * n) = 1 := by
  have hn₀ : n ≠ 0 := by omega
  have hs' := (one_lt_radius hn hr hlt hC hg h).trans_le hs
  have hs₀ := zero_lt_one.trans hs'
  constructor
  · intro hz
    obtain ⟨G, hG, -, hphase⟩ := hz 1 one_pos
    rw [← hphase]
    exact spinLiftPhase_pow hn₀ hs₀ hG _
  intro hz
  have hp : (0 : ℂ) ∈ diskUnion s s :=
    .inr (by simpa [rightDisk, mem_closedBall, rightCenter] using hs'.le)
  apply hasApproximateSpinReturn_of_mem_closure_frameEndpoints hn₀ hs₀ hp _ rfl
  have hc := SevenOrigin.norm_lt_one hn (hr.trans_lt hlt) hlt hC hg h
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (1 - z ^ 2)
  rw [zero_mul] at ht
  rw [pow_mul] at hz
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨v, hv, he⟩ := scaled_rotations hn hr hlt hC hg h hz k
  exact ⟨v, hv.mono hs, he⟩

/-- The sevenfold certificate realizes all fourteen phases in approximate
returns at zero. The exact phases there are just the two signs. -/
theorem seven_spin_iff (hs : 1.623576155884372 ≤ s) :
    (HasApproximateSpinReturn 7 s 0 z ↔ z ^ 14 = 1) ∧
      ((∃ G ∈ spinLiftGroup 7 s, G.1 0 = 0 ∧ spinLiftPhase G 0 = z) ↔ z = 1 ∨ z = -1) := by
  obtain ⟨C, g, hC, -, hg, h⟩ := seven_copy
  exact ⟨scaled_spin_iff (by decide) (by norm_num) (by norm_num) hC hg h hs,
    exact_spin_zero_iff (by decide) (by linarith)⟩

end TDCSG.CriticalRadius.RotationCentres
