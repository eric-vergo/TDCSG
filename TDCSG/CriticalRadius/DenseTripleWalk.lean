/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetRay
public import TDCSG.CriticalRadius.DenseTriple
import TDCSG.CriticalRadius.DenseHeight
import TDCSG.CriticalRadius.SexticChord
import TDCSG.Family.FrameReturnTube

/-!
# Independent small shifts and dense coset rays

A normalized ray with a dense coset cover and a proper height forces independent
small frame shifts at its seed. In rotation field degree not divisible by four, the
converse holds at all enlarged radii with a single choice of subgroup.
-/

@[expose] public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)

variable {n : ℕ} {r : ℝ} {p c₀ : ℂ} {H : AddSubgroup ℂ}

/-- A dense coset ray with proper height forces arbitrarily small independent shifts.
A collinear tile would give two subgroup elements differing by an irrational factor. -/
theorem HasCosetSwitchRay.hasSmallFrameBasis (hray : HasCosetSwitchRay n r p c₀ H)
    {h : H →+ ℤ} (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    HasSmallFrameBasis n r p := by
  have hn := (hray.hasDenseCosetWalk hdense hproper).order_ne_zero
  intro ε hε
  obtain ⟨v, w, d, ht, hv, hw, hvH, hwH, hdH, -⟩ :=
    exists_frameTile_of_small_frameShift_mem hn (hray.exists_small_frameShift_mem hn) (half_pos hε)
  refine ⟨v, w, ht.shift_v, ht.shift_w, by linarith only [hv, hw], fun he ↦ ?_⟩
  obtain ⟨x, α, hx, hx₀, hα, hd⟩ := ht.exists_irrational_smul_of_determinant_eq_zero he
  have hxH : x ∈ H := pair_subset_iff.mpr ⟨hvH, hwH⟩ hx
  exact ne_irrational_smul_of_ne_zero hdense hproper (x := ⟨d, hdH⟩) (y := ⟨x, hxH⟩)
    (fun hzero ↦ hx₀ (congrArg Subtype.val hzero)) hα hd

/-- When the degree is not divisible by four, independent shifts at a fixed seed at all
larger radii are equivalent to rays there under a single dense subgroup with a proper
height. The orbit is already infinite at the original radius. -/
theorem forall_gt_hasSmallFrameBasis_iff_exists_dense_coset_switch_ray (hn : 3 ≤ n)
    (hφ : ¬ 4 ∣ n.totient) :
    (∀ s > r, HasSmallFrameBasis n s p) ↔
      ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ), Dense (H : Set ℂ) ∧
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        (orbit n n r r p).Infinite ∧
        ∀ s > r, ∀ c : DiskCenter, dist p (c : ℂ) ≤ s → HasCosetSwitchRay n s p c H := by
  have hn₀ : n ≠ 0 := by omega
  constructor
  · intro hb
    obtain ⟨t, ht, hconst⟩ := exists_stableShiftSpace_eq_right hn₀ r p
    obtain ⟨v, hv, w, hw, d, hd, H, h, hdense, hproper, hvH, hwH, hdH⟩ :=
      exists_dense_triple_of_hasSmallFrameBasis hn hφ (hb t ht)
    have hle : AddSubgroup.closure ({v, w, d} : Set ℂ) ≤ H := by
      apply (AddSubgroup.closure_le _).mpr
      exact insert_subset_iff.mpr ⟨hvH, pair_subset_iff.mpr ⟨hwH, hdH⟩⟩
    refine ⟨H, h, hdense.mono hle, hproper, ?_, fun s hs c hc ↦ ?_⟩
    · intro hfinite
      obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hfinite
      have hf := finite_of_encard_le_coe (hN p (mem_ball_self hε) (r + ε) le_rfl)
      have hball := closedBall_subset_closure_orbit_of_forall_gt_hasSmallFrameBasis hn₀ hb
        (fun _ _ ↦ subset_closure (mem_orbit_self _ _ _ _ _)) (lt_add_of_pos_right r hε)
      rw [add_sub_cancel_left, hf.isClosed.closure_eq] at hball
      exact infinite_of_mem_nhds p (closedBall_mem_nhds p hε) (hf.subset hball)
    · obtain ⟨u, hru, hus⟩ := exists_between (lt_min ht hs)
      have hstable := hconst u ⟨hru, (lt_min_iff.mp hus).1.le⟩
      exact hasCosetSwitchRay_of_dense_of_mem_stableShiftSpace hn₀ (lt_min_iff.mp hus).2 hc
        (hstable.ge hv) (hstable.ge hw) (hstable.ge hd) hvH hwH hdH hdense
  · rintro ⟨H, h, hdense, hproper, hp, hrays⟩ s hs
    obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit hp
    exact (hrays s hs c (hc.trans hs.le)).hasSmallFrameBasis hdense hproper

end TDCSG.CriticalRadius

end
