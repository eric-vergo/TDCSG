/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.RingTheory.Algebraic.Integral
public import TDCSG.CriticalRadius.Attainment
public import TDCSG.CriticalRadius.LensTurns

/-!
# A lower bound from branching in the lens

An infinite orbit requires a lens point with both forward turns or both backward turns
available in the lens. The sum of the squared distances to the opposite centres at the
two destinations bounds the norm of such a point and gives a lower bound for the radius.
-/

@[expose] public section

open Complex Equiv Function Metric Set
open scoped ComplexConjugate Real

namespace TDCSG

private theorem finite_range_iterate_of_eq {α : Type*} {f : α → α} {z : α} {i j : ℕ}
    (hij : i < j) (heq : f^[i] z = f^[j] z) : (range fun k ↦ f^[k] z).Finite := by
  have hp : IsPeriodicPt f (j - i) (f^[i] z) := by
    change f^[j - i] (f^[i] z) = f^[i] z
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, heq]
  refine (finite_Iio j |>.image (fun k ↦ f^[k] z)).subset ?_
  rintro _ ⟨m, rfl⟩
  by_cases hm : m < i
  · exact ⟨m, hm.trans hij, rfl⟩
  refine ⟨(m - i) % (j - i) + i, ?_, ?_⟩
  · have := Nat.mod_lt (m - i) (Nat.sub_pos_of_lt hij)
    change (m - i) % (j - i) + i < j
    omega
  · dsimp only
    rw [iterate_add_apply, hp.iterate_mod_apply, ← iterate_add_apply,
      Nat.sub_add_cancel (le_of_not_gt hm)]

private theorem finite_range_iterate_of_affine {K D E : Set ℂ} {f : ℂ → ℂ} {q a b z : ℂ}
    {n : ℕ} (hn : n ≠ 0) (hq : q ^ n = 1) (hqnorm : ‖q‖ = 1)
    (hK : IsCompact K) (hD : IsCompact D) (hE : IsClosed E) (hdisj : Disjoint D E)
    (hf : MapsTo f K K) (hz : z ∈ K)
    (hDaffine : EqOn f (fun w ↦ q * w + a) D)
    (hEaffine : EqOn f (fun w ↦ q * w + b) E)
    (hfixed : EqOn f id (D ∪ E)ᶜ) : (range fun k ↦ f^[k] z).Finite := by
  by_contra hinf
  have hnorepeat : Injective (fun k ↦ f^[k] z) := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hinf (finite_range_iterate_of_eq h he)).elim
    · exact h
    · exact (hinf (finite_range_iterate_of_eq h he.symm)).elim
  have hin (m : ℕ) : f^[m] z ∈ D ∪ E := by
    by_contra hm
    have heq : f^[m + 1] z = f^[m] z := by
      rw [iterate_succ_apply', hfixed hm]
      rfl
    have := hnorepeat heq
    omega
  obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist hD hE hdisj
  have hsepd {x y : ℂ} (hx : x ∈ D) (hy : y ∈ E) : (δ : ℝ) < dist x y := by
    have hdist : 0 < dist x y :=
      dist_pos.2 fun hxy ↦ (disjoint_left.1 hdisj hx (hxy ▸ hy)).elim
    apply (ENNReal.ofReal_lt_ofReal_iff hdist).1
    simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using hsep x hx y hy
  obtain ⟨p, _, φ, hφ, hp⟩ := hK.isSeqCompact (fun k ↦ hf.iterate (n * k) hz)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp ((δ : ℝ) / 2) (by positivity)
  let i := φ N
  let j := φ (N + 1)
  have hij : i < j := hφ (Nat.lt_succ_self N)
  let x := f^[n * i] z
  let y := f^[n * j] z
  have hnear : dist y x < δ := by
    have hx := hN N le_rfl
    have hy := hN (N + 1) (Nat.le_succ N)
    change dist x p < (δ : ℝ) / 2 at hx
    change dist y p < (δ : ℝ) / 2 at hy
    linarith [dist_triangle y p x, dist_comm p x]
  -- A distance below the separation of the two domains forces the same affine branch
  -- at each subsequent step.
  have hdiff (k : ℕ) : f^[k] y - f^[k] x = q ^ k * (y - x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hclose : dist (f^[k] y) (f^[k] x) < δ := by
        rw [dist_eq_norm, ih, norm_mul, norm_pow, hqnorm, one_pow, one_mul, ← dist_eq_norm]
        exact hnear
      have hx : f^[k] x ∈ D ∪ E := by simpa [x, ← iterate_add_apply] using hin (k + n * i)
      have hy : f^[k] y ∈ D ∪ E := by simpa [y, ← iterate_add_apply] using hin (k + n * j)
      rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc, ← ih]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hDaffine hx, hDaffine hy]
        ring
      · exact (hclose.not_gt (dist_comm (f^[k] x) (f^[k] y) ▸ hsepd hx hy)).elim
      · exact (hclose.not_gt (hsepd hy hx)).elim
      · rw [hEaffine hx, hEaffine hy]
        ring
  let d := n * (j - i)
  have hdy : f^[d] x = y := by
    rw [show y = f^[n * j] z from rfl, show x = f^[n * i] z from rfl,
      ← iterate_add_apply, show d = n * (j - i) from rfl, ← Nat.mul_add, Nat.sub_add_cancel hij.le]
  -- The two starting indices differ by a multiple of the order. At this stride, the
  -- displacement stays constant, giving an arithmetic progression in the compact set.
  have htranslation (k : ℕ) : f^[d * k + d] x - f^[d * k] x = y - x := by
    have hp : q ^ (d * k) = 1 := by
      rw [show d * k = n * ((j - i) * k) from Nat.mul_assoc _ _ _, pow_mul, hq, one_pow]
    simpa only [hp, one_mul, ← hdy, ← iterate_add_apply] using hdiff (d * k)
  have hprogression (k : ℕ) : f^[d * k] x - x = k • (y - x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, succ_nsmul, ← ih, ← htranslation k]
      abel
  have hxy : 0 < ‖y - x‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h ↦ hij.ne (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (hnorepeat h.symm))
  obtain ⟨M, hM⟩ := (isBounded_iff_subset_ball (0 : ℂ)).1 hK.isBounded
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M / ‖y - x‖)
  have hnorm : ‖f^[d * m] x - x‖ < 2 * M := by
    have hx := hf.iterate (n * i) hz
    have h1 := mem_ball.1 (hM (hf.iterate (d * m) hx))
    have h2 := mem_ball.1 (hM hx)
    rw [dist_zero_right] at h1 h2
    linarith [norm_sub_le (f^[d * m] x) x]
  rw [hprogression, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hnorm
  linarith [(div_lt_iff₀ hxy).1 hm]

private theorem infinite_orbit_of_mem_orbit {n : ℕ} {r : ℝ} {z w : ℂ}
    (hz : (orbit n n r r z).Infinite) (hw : w ∈ orbit n n r r z) :
    (orbit n n r r w).Infinite := by
  rw [← mulAction_orbit_eq] at hw ⊢
  rw [MulAction.orbit_eq_iff.2 hw, mulAction_orbit_eq]
  exact hz

private theorem finite_range_iterate_rotation {n : ℕ} (hn : n ≠ 0) (c z : ℂ) :
    (range fun k ↦ (rotation n c)^[k] z).Finite :=
  finite_range_iterate_of_eq (Nat.pos_of_ne_zero hn) (by rw [iterate_rotation_self hn]; rfl)

private theorem mapsTo_diskRotation_rotationCycle (n : ℕ) (c : ℂ) (r : ℝ) (z : ℂ) :
    MapsTo (diskRotation n c r)
      (range fun k ↦ (rotation n c)^[k] z) (range fun k ↦ (rotation n c)^[k] z) := by
  rintro y ⟨k, rfl⟩
  by_cases hy : (rotation n c)^[k] z ∈ closedBall c r
  · refine ⟨k + 1, ?_⟩
    dsimp only
    rw [iterate_succ_apply', diskRotation_of_mem hy]
  · rw [diskRotation_of_notMem hy]
    exact ⟨k, rfl⟩

private theorem rotationCycle_subset_closedBall (n : ℕ) {c z : ℂ} {r : ℝ}
    (hz : z ∈ closedBall c r) :
    (range fun k ↦ (rotation n c)^[k] z) ⊆ closedBall c r := by
  rintro y ⟨k, rfl⟩
  dsimp only
  rw [← iterate_diskRotation_of_mem hz]
  exact (mapsTo_diskRotation n c r).iterate k hz

private theorem finite_orbit_of_disjoint_lens {n : ℕ} (hn : n ≠ 0) {r : ℝ} {z : ℂ}
    (h : Disjoint (orbit n n r r z) (leftDisk r ∩ rightDisk r)) :
    (orbit n n r r z).Finite := by
  have hfixed {c : ℂ} (hz : z ∉ closedBall c r) :
      MapsTo (diskRotation n c r) {z} {z} := by
    rintro _ (rfl : _ = z)
    rw [diskRotation_of_notMem hz]
    exact mem_singleton _
  have hcycle {c d : ℂ} (hz : z ∈ closedBall c r)
      (hc : diskPerm n c r ∈ GG n n r r)
      (hd : closedBall c r ∩ closedBall d r ⊆ leftDisk r ∩ rightDisk r) :
      MapsTo (diskRotation n d r)
        (range fun k ↦ (rotation n c)^[k] z) (range fun k ↦ (rotation n c)^[k] z) := by
    rintro _ ⟨k, rfl⟩
    have hsub : MapsTo (diskRotation n c r) (orbit n n r r z) (orbit n n r r z) :=
      fun _ hy ↦ apply_mem_orbit hc hy
    have hmem : (rotation n c)^[k] z ∈ orbit n n r r z := by
      rw [← iterate_diskRotation_of_mem hz]
      exact hsub.iterate k (mem_orbit_self _ _ _ _ _)
    have hout : (rotation n c)^[k] z ∉ closedBall d r := fun hw ↦
      disjoint_left.1 h hmem (hd ⟨rotationCycle_subset_closedBall n hz ⟨k, rfl⟩, hw⟩)
    rw [diskRotation_of_notMem hout]
    exact mem_range_self k
  have hcycle_preserving {c : ℂ} :
      diskPerm n c r ∈ preserving (range fun k ↦ (rotation n c)^[k] z) :=
    mem_preserving_of_mapsTo hn (iterate_diskRotation_self hn c r)
      (mapsTo_diskRotation_rotationCycle n c r z)
  by_cases hl : z ∈ leftDisk r
  · refine (finite_range_iterate_rotation hn leftCenter z).subset
      (orbit_subset (mem_range_self 0) hcycle_preserving ?_)
    exact mem_preserving_of_mapsTo hn (iterate_genB_self hn r)
      (hcycle hl (permA_mem_GG n n r r) Subset.rfl)
  by_cases hr : z ∈ rightDisk r
  · refine (finite_range_iterate_rotation hn rightCenter z).subset
      (orbit_subset (mem_range_self 0) ?_ hcycle_preserving)
    exact mem_preserving_of_mapsTo hn (iterate_genA_self hn r)
      (hcycle hr (permB_mem_GG n n r r) (inter_comm _ _).subset)
  exact (finite_singleton z).subset (orbit_subset rfl
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hfixed hl))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hfixed hr)))

/-- A point in a finite subset of the lens closed under the adjacent forward and inverse
turns within the lens has finite physical orbit. -/
theorem finite_orbit_of_finite_lens_steps {n : ℕ} (hn : n ≠ 0) {r : ℝ} {S : Set ℂ}
    (hSfin : S.Finite) (hS : S ⊆ leftDisk r ∩ rightDisk r)
    (hnext : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ z ∈ S,
      rotation n c z ∈ leftDisk r ∩ rightDisk r → rotation n c z ∈ S)
    (hprev : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ z ∈ S,
      ∀ w ∈ leftDisk r ∩ rightDisk r, rotation n c w = z → w ∈ S)
    {z : ℂ} (hz : z ∈ S) : (orbit n n r r z).Finite := by
  let T (c : ℂ) : Set ℂ := ⋃ y ∈ S, range fun k ↦ (rotation n c)^[k] y
  have hTfin (c : ℂ) : (T c).Finite :=
    hSfin.biUnion fun y _ ↦ finite_range_iterate_rotation hn c y
  have hST (c : ℂ) : S ⊆ T c :=
    fun y hy ↦ mem_iUnion₂.2 ⟨y, hy, mem_range_self 0⟩
  have hinv {c d : ℂ} (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hSd : S ⊆ closedBall d r)
      (hcd : closedBall c r ∩ closedBall d r ⊆ leftDisk r ∩ rightDisk r) :
      MapsTo (diskRotation n c r) (T c ∪ T d) (T c ∪ T d) := by
    intro y hy
    rcases hy with hy | hy
    · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 hy
      exact .inl (mem_iUnion₂.2 ⟨v, hv, mapsTo_diskRotation_rotationCycle n c r v hyv⟩)
    · by_cases hyc : y ∈ closedBall c r
      · obtain ⟨v, hv, ⟨k, rfl⟩⟩ := mem_iUnion₂.1 hy
        have hylens := hcd ⟨hyc, rotationCycle_subset_closedBall n (hSd hv) (mem_range_self k)⟩
        have hyS := iterate_rotation_mem_of_lens_steps hn (by simpa using hd) hS
          (hnext d hd) (hprev d hd) hv k hylens
        exact .inl (mem_iUnion₂.2 ⟨_, hyS,
          mapsTo_diskRotation_rotationCycle n c r _ (mem_range_self 0)⟩)
      · rw [diskRotation_of_notMem hyc]
        exact .inr hy
  have hA : permA n r ∈ preserving (T leftCenter ∪ T rightCenter) :=
    mem_preserving_of_mapsTo hn (iterate_genA_self hn r)
      (hinv (by simp) (hS.trans inter_subset_right) Subset.rfl)
  have hB : permB n r ∈ preserving (T leftCenter ∪ T rightCenter) := by
    rw [union_comm]
    exact mem_preserving_of_mapsTo hn (iterate_genB_self hn r)
      (hinv (by simp) (hS.trans inter_subset_left) (inter_comm _ _).subset)
  exact ((hTfin _).union (hTfin _)).subset (orbit_subset (.inl (hST _ hz)) hA hB)

private noncomputable def signedRotation (n : ℕ) (reverse : Bool) (c : ℂ) : ℂ ≃ᵢ ℂ :=
  if reverse then (rotationIsometry n c).symm else rotationIsometry n c

private noncomputable def signedFactor (n : ℕ) (reverse : Bool) : ℂ :=
  if reverse then exp (2 * π * I / n) else exp (-(2 * π * I / n))

private theorem signedRotation_apply (n : ℕ) (reverse : Bool) (c z : ℂ) :
    signedRotation n reverse c z = c + signedFactor n reverse * (z - c) := by
  cases reverse <;> rfl

private theorem signedRotation_cancel (n : ℕ) (reverse : Bool) (c z : ℂ) :
    signedRotation n (!reverse) c (signedRotation n reverse c z) = z := by
  cases reverse
  · exact (rotationIsometry n c).symm_apply_apply z
  · exact (rotationIsometry n c).apply_symm_apply z

private theorem norm_signedFactor (n : ℕ) (reverse : Bool) : ‖signedFactor n reverse‖ = 1 := by
  cases reverse
  · exact norm_exp_rotationAngle n
  · exact norm_exp_two_pi_I_div n

private theorem signedFactor_pow {n : ℕ} (hn : n ≠ 0) (reverse : Bool) :
    signedFactor n reverse ^ n = 1 := by
  cases reverse
  · exact exp_rotationAngle_pow_self hn
  · change exp (2 * π * I / n) ^ n = 1
    rw [← inv_inj, inv_one, ← inv_pow, ← exp_neg]
    exact exp_rotationAngle_pow_self hn

private theorem signedRotation_mem_orbit {n : ℕ} {r : ℝ} {p z c : ℂ} (reverse : Bool)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hz : z ∈ closedBall c r)
    (ho : z ∈ orbit n n r r p) : signedRotation n reverse c z ∈ orbit n n r r p := by
  have hletter (l : Letter) (hl : z ∈ closedBall l.center r) : l.glob n z ∈ orbit n n r r p := by
    rw [← Letter.perm_apply_of_mem hl]
    exact apply_mem_orbit (l.perm_mem_GG n r) ho
  rcases hc with rfl | rfl
  · cases reverse
    · exact hletter .a hz
    · exact hletter .aInv hz
  · cases reverse
    · exact hletter .b hz
    · exact hletter .bInv hz

private theorem ne_zero_of_infinite_GG {n : ℕ} {r : ℝ} (h : Infinite (GG n n r r)) : n ≠ 0 := by
  rintro rfl
  have he := GG_eq_bot_of_eq_one (diskPerm_zero leftCenter r) (diskPerm_zero rightCenter r)
  rw [he] at h
  exact not_finite_iff_infinite.2 h (inferInstance : Finite (⊥ : Subgroup (Perm ℂ)))

local notation "lens(" r ")" => Set.inter (leftDisk r) (rightDisk r)

/-- An infinite equal-order and equal-radius group has an infinite-orbit point in the lens
from which either both forward turns or both inverse turns stay in the lens. -/
theorem exists_infinite_orbit_mem_lens_with_two_turns {n : ℕ} {r : ℝ}
    (h : Infinite (GG n n r r)) :
    ∃ z ∈ lens(r), (orbit n n r r z).Infinite ∧
      ((rotation n leftCenter z ∈ lens(r) ∧ rotation n rightCenter z ∈ lens(r)) ∨
        ((rotationIsometry n leftCenter).symm z ∈ lens(r) ∧
          (rotationIsometry n rightCenter).symm z ∈ lens(r))) := by
  classical
  have hn := ne_zero_of_infinite_GG h
  let K := lens(r) ∩ {z : ℂ | (orbit n n r r z).Infinite}
  have hLens : IsClosed (lens(r)) := isClosed_closedBall.inter isClosed_closedBall
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right
    isClosed_closedBall).inter_right (isClosed_setOf_infinite_orbit n r)
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 h
  have hmeet : ¬Disjoint (orbit n n r r p) (lens(r)) :=
    fun hd ↦ hp (finite_orbit_of_disjoint_lens hn hd)
  obtain ⟨z, hzorb, hzlens⟩ := not_disjoint_iff.1 hmeet
  have hz : z ∈ K := ⟨hzlens, infinite_orbit_of_mem_orbit hp hzorb⟩
  by_contra hbranch
  let D (reverse : Bool) (c : ℂ) := K ∩ (signedRotation n reverse c) ⁻¹' lens(r)
  have hDc (reverse : Bool) (c : ℂ) : IsCompact (D reverse c) :=
    hK.inter_right (hLens.preimage (signedRotation n reverse c).continuous)
  have hDj (reverse : Bool) : Disjoint (D reverse leftCenter) (D reverse rightCenter) := by
    refine disjoint_left.2 fun y hyl hyr ↦ hbranch ⟨y, hyl.1.1, hyl.1.2, ?_⟩
    cases reverse
    · exact .inl ⟨hyl.2, hyr.2⟩
    · exact .inr ⟨hyl.2, hyr.2⟩
  let f (reverse : Bool) (y : ℂ) :=
    if y ∈ D reverse leftCenter then signedRotation n reverse leftCenter y
    else if y ∈ D reverse rightCenter then signedRotation n reverse rightCenter y else y
  have hfstep {reverse : Bool} {c y : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hy : y ∈ D reverse c) : f reverse y = signedRotation n reverse c y := by
    rcases hc with rfl | rfl
    · exact ite_eq_left hy
    · have hnL : y ∉ D reverse leftCenter := fun hyL ↦ disjoint_left.1 (hDj reverse) hyL hy
      simp [f, hnL, hy]
  have hfK (reverse : Bool) : MapsTo (f reverse) K K := by
    have hstep {c y : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hy : y ∈ D reverse c) :
        signedRotation n reverse c y ∈ K := by
      have hyc : y ∈ closedBall c r := by
        rcases hc with rfl | rfl
        · exact hy.1.1.1
        · exact hy.1.1.2
      exact ⟨hy.2, infinite_orbit_of_mem_orbit hy.1.2
        (signedRotation_mem_orbit reverse hc hyc (mem_orbit_self _ _ _ _ _))⟩
    intro y hy
    by_cases hl : y ∈ D reverse leftCenter
    · rw [hfstep (by simp) hl]
      exact hstep (by simp) hl
    by_cases hr : y ∈ D reverse rightCenter
    · rw [hfstep (by simp) hr]
      exact hstep (by simp) hr
    simpa [f, hl, hr] using hy
  have hfinite (reverse : Bool) : (range fun k ↦ (f reverse)^[k] z).Finite := by
    refine finite_range_iterate_of_affine
      (a := leftCenter - signedFactor n reverse * leftCenter)
      (b := rightCenter - signedFactor n reverse * rightCenter)
      hn (signedFactor_pow hn reverse) (norm_signedFactor n reverse) hK (hDc _ _)
      (hDc _ _).isClosed (hDj reverse) (hfK reverse) hz ?_ ?_ ?_
    · intro y hy
      rw [hfstep (by simp) hy, signedRotation_apply]
      ring
    · intro y hy
      rw [hfstep (by simp) hy, signedRotation_apply]
      ring
    · intro y hy
      rw [mem_compl_iff, mem_union, not_or] at hy
      simp [f, hy.1, hy.2]
  -- The forward and backward trajectories together contain every point reached by
  -- consecutive turns. An available turn in the opposite direction retraces a step.
  let S := (range fun k ↦ (f false)^[k] z) ∪ range fun k ↦ (f true)^[k] z
  have hzS : z ∈ S := .inl (mem_range_self 0)
  have hFS (reverse : Bool) (k : ℕ) : (f reverse)^[k] z ∈ S := by
    cases reverse
    · exact .inl (mem_range_self k)
    · exact .inr (mem_range_self k)
  have hSK : S ⊆ K := by
    rintro y (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [(hfK false).iterate k hz, (hfK true).iterate k hz]
  have hfback (reverse : Bool) {y : ℂ} (hy : y ∈ K) :
      f reverse (f (!reverse) y) = y ∨ f (!reverse) y = y := by
    have hback {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
        (hyc : y ∈ D (!reverse) c) : f reverse (f (!reverse) y) = y := by
      have he := hfstep hc hyc
      have hrev : f (!reverse) y ∈ D reverse c := by
        refine ⟨hfK _ hy, ?_⟩
        change signedRotation n reverse c (f (!reverse) y) ∈ lens(r)
        have hcancel := signedRotation_cancel n (!reverse) c y
        rw [Bool.not_not] at hcancel
        rw [he, hcancel]
        exact hy.1
      rw [hfstep hc hrev, he]
      simpa only [Bool.not_not] using signedRotation_cancel n (!reverse) c y
    by_cases hl : y ∈ D (!reverse) leftCenter
    · exact Or.inl (hback (by simp) hl)
    by_cases hr : y ∈ D (!reverse) rightCenter
    · exact Or.inl (hback (by simp) hr)
    exact Or.inr (by simp [f, hl, hr])
  have hfS (reverse : Bool) : MapsTo (f reverse) S S := by
    have hind (k : ℕ) : f reverse ((f (!reverse))^[k] z) ∈ S := by
      induction k with
      | zero => exact hFS reverse 1
      | succ k ih =>
        rw [iterate_succ_apply']
        rcases hfback reverse ((hfK (!reverse)).iterate k hz) with he | he
        · rw [he]
          exact hFS (!reverse) k
        · rwa [he]
    intro y hy
    cases reverse
    · rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · simpa only [iterate_succ_apply'] using hFS false (k + 1)
      · exact hind k
    · rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact hind k
      · simpa only [iterate_succ_apply'] using hFS true (k + 1)
  have hforward (c) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (y) (hy : y ∈ S)
      (hrot : rotation n c y ∈ lens(r)) : rotation n c y ∈ S := by
    have hD : y ∈ D false c := ⟨hSK hy, hrot⟩
    have hm := hfS false hy
    rwa [hfstep hc hD] at hm
  have hbackward (c) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (y) (hy : y ∈ S)
      (w) (hw : w ∈ lens(r)) (he : rotation n c w = y) : w ∈ S := by
    have hrot : signedRotation n true c y = w := by
      rw [← he]
      exact (rotationIsometry n c).symm_apply_apply w
    have hD : y ∈ D true c := ⟨hSK hy, by change signedRotation n true c y ∈ lens(r); rwa [hrot]⟩
    have hm := hfS true hy
    rwa [hfstep hc hD, hrot] at hm
  exact hz.2 (finite_orbit_of_finite_lens_steps hn
    ((hfinite false).union (hfinite true)) (fun _ hy ↦ (hSK hy).1) hforward hbackward hzS)

local notation "g(" n ")" => ‖(2 : ℂ) - exp (-(2 * π * I / (n : ℂ)))‖

private theorem norm_two_sub_signedFactor (n : ℕ) (reverse : Bool) :
    ‖(2 : ℂ) - signedFactor n reverse‖ = g(n) := by
  cases reverse
  · rfl
  · change ‖(2 : ℂ) - exp (2 * π * I / n)‖ = g(n)
    rw [← norm_conj ((2 : ℂ) - exp (-(2 * π * I / (n : ℂ)))), map_sub, map_ofNat, ← exp_conj]
    congr 2
    simp [map_ofNat, neg_div]

private theorem dist_signedRotation_sq_add (n : ℕ) (reverse : Bool) (z : ℂ) :
    dist (signedRotation n reverse leftCenter z) rightCenter ^ 2 +
      dist (signedRotation n reverse rightCenter z) leftCenter ^ 2 =
      2 * (‖z‖ ^ 2 + g(n) ^ 2) := by
  let u := signedFactor n reverse
  have ha : signedRotation n reverse leftCenter z - rightCenter = u * z - (2 - u) := by
    rw [signedRotation_apply, leftCenter, rightCenter]
    change -1 + u * (z - -1) - 1 = _
    ring
  have hb : signedRotation n reverse rightCenter z - leftCenter = u * z + (2 - u) := by
    rw [signedRotation_apply, leftCenter, rightCenter]
    change 1 + u * (z - 1) - -1 = _
    ring
  rw [dist_eq_norm, dist_eq_norm, ha, hb]
  calc
    _ = 2 * (‖u * z‖ ^ 2 + ‖(2 : ℂ) - u‖ ^ 2) := by
      generalize u * z = x
      generalize (2 : ℂ) - u = y
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im]
      ring
    _ = _ := by
      rw [norm_mul, norm_signedFactor n reverse, one_mul, norm_two_sub_signedFactor n reverse]

/-- At the branching bound, a finite symmetric subset of the lens with a successor and a
predecessor in the subset at every point consists of finite-orbit points. -/
theorem finite_orbit_of_finite_symmetric_lens_steps {n : ℕ} (hn : n ≠ 0) {S : Set ℂ}
    (hfin : S.Finite) (hS : S ⊆ lens(g(n))) (hneg : MapsTo Neg.neg S S)
    (hnext : ∀ z ∈ S, rotation n leftCenter z ∈ S ∨ rotation n rightCenter z ∈ S)
    (hprev : ∀ z ∈ S, ∃ w ∈ S, rotation n leftCenter w = z ∨ rotation n rightCenter w = z)
    {z : ℂ} (hz : z ∈ S) : (orbit n n g(n) g(n) z).Finite := by
  have hzero (reverse : Bool) :
      signedRotation n reverse rightCenter 0 = -signedRotation n reverse leftCenter 0 := by
    simp only [signedRotation_apply, leftCenter, rightCenter]
    ring
  have hboth (reverse : Bool) {w : ℂ}
      (ha : signedRotation n reverse leftCenter w ∈ lens(g(n)))
      (hb : signedRotation n reverse rightCenter w ∈ lens(g(n))) : w = 0 := by
    have hsa := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 ha.2) 2
    have hsb := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hb.1) 2
    by_contra hne
    nlinarith only [dist_signedRotation_sq_add n reverse w, hsa, hsb,
      pow_pos (norm_pos_iff.2 hne) 2]
  have hstep (reverse : Bool) {w : ℂ} (hw : w ∈ S) :
      signedRotation n reverse leftCenter w ∈ S ∨ signedRotation n reverse rightCenter w ∈ S := by
    cases reverse
    · exact hnext w hw
    · obtain ⟨v, hv, he | he⟩ := hprev w hw
      · exact .inl (by
          rw [← he, show rotation n leftCenter v = signedRotation n false leftCenter v from rfl]
          exact (signedRotation_cancel n false leftCenter v).symm ▸ hv)
      · exact .inr (by
          rw [← he, show rotation n rightCenter v = signedRotation n false rightCenter v from rfl]
          exact (signedRotation_cancel n false rightCenter v).symm ▸ hv)
  have hclosed (reverse : Bool) (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (w : ℂ)
      (hw : w ∈ S) (hrot : signedRotation n reverse c w ∈ lens(g(n))) :
      signedRotation n reverse c w ∈ S := by
    rcases hc with rfl | rfl
    · rcases hstep reverse hw with ha | hb
      · exact ha
      · obtain rfl := hboth reverse hrot (hS hb)
        have h := hneg hb
        simpa only [hzero, neg_neg] using h
    · rcases hstep reverse hw with ha | hb
      · obtain rfl := hboth reverse (hS ha) hrot
        rw [hzero]
        exact hneg ha
      · exact hb
  refine finite_orbit_of_finite_lens_steps hn hfin hS (hclosed false) ?_ hz
  intro c hc w hw v hv he
  have hi : signedRotation n true c w = v := by
    rw [← he]
    exact signedRotation_cancel n false c v
  rw [← hi]
  exact hclosed true c hc w hw (hi.symm ▸ hv)

/-- An infinite equal-order and equal-radius group has an infinite-orbit point in the lens
with squared norm at most `r² - ‖2 - exp (-2πi / n)‖²`. -/
theorem exists_infinite_orbit_mem_lens_and_norm_sq_le_of_infinite_GG {n : ℕ} {r : ℝ}
    (h : Infinite (GG n n r r)) :
    ∃ z ∈ lens(r), (orbit n n r r z).Infinite ∧ ‖z‖ ^ 2 ≤ r ^ 2 - g(n) ^ 2 := by
  obtain ⟨z, hz, hinf, hturn⟩ := exists_infinite_orbit_mem_lens_with_two_turns h
  refine ⟨z, hz, hinf, ?_⟩
  have hnorm (reverse : Bool) (ha : signedRotation n reverse leftCenter z ∈ lens(r))
      (hb : signedRotation n reverse rightCenter z ∈ lens(r)) :
      ‖z‖ ^ 2 ≤ r ^ 2 - g(n) ^ 2 := by
    have hsa := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 ha.2) 2
    have hsb := pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hb.1) 2
    linarith only [dist_signedRotation_sq_add n reverse z, hsa, hsb]
  rcases hturn with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hnorm false ha hb
  · exact hnorm true ha hb

/-- Every radius with an infinite group is at least `‖2 - exp (-2πi / n)‖`. -/
theorem norm_two_sub_exp_le_of_infinite_GG {n : ℕ} {r : ℝ}
    (h : Infinite (GG n n r r)) : g(n) ≤ r := by
  obtain ⟨z, hz, _, hbound⟩ := exists_infinite_orbit_mem_lens_and_norm_sq_le_of_infinite_GG h
  have hr := dist_nonneg.trans (mem_closedBall.1 hz.1)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero]
  linarith only [hbound, sq_nonneg ‖z‖]

/-- The critical radius is at least `‖2 - exp (-2πi / n)‖` whenever the group is infinite
at some radius. -/
theorem norm_two_sub_exp_le_criticalRadius {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    g(n) ≤ criticalRadius n :=
  norm_two_sub_exp_le_of_infinite_GG (criticalRadius_mem_infiniteRadii hn)

/-- The lower bound is attained exactly when the orbit of the origin is infinite
at the radius `‖2 - exp (-2πi / n)‖`. -/
theorem criticalRadius_eq_norm_two_sub_exp_iff {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = g(n) ↔ (orbit n n g(n) g(n) 0).Infinite := by
  refine ⟨fun he ↦ ?_, fun h ↦ le_antisymm
    (criticalRadius_le (infinite_GG_of_infinite_orbit h)) (norm_two_sub_exp_le_criticalRadius hn)⟩
  have hinf : Infinite (GG n n g(n) g(n)) := he ▸ criticalRadius_mem_infiniteRadii hn
  obtain ⟨z, _, h, hz⟩ := exists_infinite_orbit_mem_lens_and_norm_sq_le_of_infinite_GG hinf
  rw [sub_self] at hz
  have hz0 : z = 0 := by
    by_contra hne
    exact hz.not_gt (pow_pos (norm_pos_iff.2 hne) 2)
  rwa [hz0] at h

/-- A finite orbit of the origin at the branching bound makes it a strict lower bound. -/
theorem norm_two_sub_exp_lt_criticalRadius_of_finite_origin_orbit {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) (hfin : (orbit n n g(n) g(n) 0).Finite) :
    g(n) < criticalRadius n :=
  (norm_two_sub_exp_le_criticalRadius hn).lt_of_ne
    fun he ↦ ((criticalRadius_eq_norm_two_sub_exp_iff hn).1 he.symm) hfin

/-- The lower bound `‖2 - exp (-2πi / n)‖` is algebraic over the rationals. -/
theorem isAlgebraic_norm_two_sub_exp (n : ℕ) : IsAlgebraic ℚ g(n) := by
  let q : ℂ := exp (-(2 * π * I / n))
  have hq : IsAlgebraic ℚ q := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [q] using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ))
    · exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
        (exp_rotationAngle_pow_self hn ▸ isAlgebraic_one)
  have htwo : IsAlgebraic ℚ (2 : ℂ) := isAlgebraic_natCast (R := ℚ) (A := ℂ) 2
  have hu : IsAlgebraic ℚ (2 - q) := htwo.sub hq
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).1
  change IsAlgebraic ℚ (((‖(2 : ℂ) - q‖ ^ 2 : ℝ) : ℂ))
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  exact hu.mul (hu.algHom (conjAe.restrictScalars ℚ).toAlgHom)

/-- An infinite orbit of the origin at the lower bound gives an algebraic critical radius. -/
theorem isAlgebraic_criticalRadius_of_infinite_origin_orbit_at_norm_two_sub_exp {n : ℕ}
    (h : (orbit n n g(n) g(n) 0).Infinite) : IsAlgebraic ℚ (criticalRadius n) := by
  have hne : (infiniteRadii n).Nonempty := ⟨_, infinite_GG_of_infinite_orbit h⟩
  rw [(criticalRadius_eq_norm_two_sub_exp_iff hne).2 h]
  exact isAlgebraic_norm_two_sub_exp n

end TDCSG

end
