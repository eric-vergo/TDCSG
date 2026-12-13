/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetThreshold
public import TDCSG.CriticalRadius.FrameTile
public import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Small frame shifts of infinite order modulo a subgroup

When a critical orbit has no bounded coset certificate, arbitrarily small frame
shifts survive modulo the torsion of the quotient by any subgroup with a proper
integer height.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- All powers of a rotation about an active center are reachable frames. -/
theorem reachableFrame_rotation_pow {n : ℕ} {r : ℝ} {p c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : p ∈ closedBall c r) (k : ℕ) :
    ReachableFrame n r p (Letter.factor n .a ^ k, c - Letter.factor n .a ^ k * c) := by
  let w := Letter.factor n .a
  induction k with
  | zero => simpa only [pow_zero, one_mul, sub_self] using
      (ReachableFrame.one (n := n) (r := r) (p := p))
  | succ k ih =>
    have hmem : w ^ k * p + (c - w ^ k * c) ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm,
        show w ^ k * p + (c - w ^ k * c) - c = w ^ k * (p - c) by ring,
        norm_mul, norm_pow, Letter.norm_factor, one_pow, one_mul, ← dist_eq_norm]
      exact mem_closedBall.mp hp
    convert ih.step hc hmem using 1
    apply Prod.ext
    · exact pow_succ' _ _
    · change c - w ^ (k + 1) * c = c + w * (c - w ^ k * c - c)
      rw [pow_succ']
      ring

/-- Following a normalized switch preserves the linear part of a translation frame. -/
theorem ReachableFrame.switch {n : ℕ} {r : ℝ} {p a b c d : ℂ}
    (hf : ReachableFrame n r p (1, c - a)) (hn : n ≠ 0)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (ha : dist p a ≤ r) (hb : dist p b ≤ r)
    (hstep : ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    ReachableFrame n r p (1, d - b) := by
  let w := Letter.factor n .a
  obtain ⟨k, hk⟩ := hstep
  change w ^ k * (b - a) = d - c at hk
  have hsrc : 1 * p + (c - a) ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, show 1 * p + (c - a) - c = p - a by ring, ← dist_eq_norm]
    exact ha
  have hg : ReachableFrame n r p (w ^ k, d - w ^ k * b) := by
    have he : d - w ^ k * b = w ^ k * (c - a) + (c - w ^ k * c) := by linear_combination -hk
    rw [he]
    simpa only [Prod.fst, Prod.snd, mul_one] using hf.comp (reachableFrame_rotation_pow hc hsrc k)
  have htgt : w ^ k * p + (d - w ^ k * b) ∈ closedBall d r := by
    rw [mem_closedBall, dist_eq_norm, show w ^ k * p + (d - w ^ k * b) - d = w ^ k * (p - b)
      by ring, norm_mul, norm_pow, Letter.norm_factor, one_pow, one_mul, ← dist_eq_norm]
    exact hb
  let m := k * n - k
  have hw : w ^ n = 1 := exp_rotationAngle_pow_self hn
  have hpower : w ^ m * w ^ k = 1 := by
    rw [← pow_add, show m + k = k * n from Nat.sub_add_cancel (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (Nat.pos_of_ne_zero hn)),
      Nat.mul_comm k n, pow_mul, hw, one_pow]
  have hcomp := hg.comp (reachableFrame_rotation_pow hd htgt m)
  change ReachableFrame n r p (w ^ m * w ^ k,
    w ^ m * (d - w ^ k * b) + (d - w ^ m * d)) at hcomp
  rwa [show w ^ m * (d - w ^ k * b) + (d - w ^ m * d) = d - (w ^ m * w ^ k) * b by ring,
    hpower, one_mul] at hcomp

/-- Every vertex of a normalized switch walk yields a reachable translation frame. -/
theorem reachableFrame_of_normalized_switch_walk {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} (hzero : a 0 = c 0)
    (hc : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (i : ℕ) : ReachableFrame n r p (1, c i - a i) := by
  induction i with
  | zero => rw [hzero, sub_self]; exact .one
  | succ i ih => exact ih.switch hn (hc i) (hc (i + 1)) (hactive i) (hactive (i + 1)) (hstep i)

/-- A sequence with infinitely many terms and finitely many successive differences still
has infinite range in the quotient by torsion. -/
theorem infinite_range_mod_torsion_of_finite_steps {A : Type*} [AddCommGroup A]
    {z : ℕ → A} (hinf : (range z).Infinite) (hstep : (range fun i ↦ z (i + 1) - z i).Finite) :
    (range fun i ↦ (z i : A ⧸ AddCommGroup.torsion A)).Infinite := by
  let D := insert (z 0) (range fun i ↦ z (i + 1) - z i)
  let G := AddSubgroup.closure D
  have hz (i : ℕ) : z i ∈ G := by
    induction i with
    | zero => exact AddSubgroup.subset_closure (mem_insert _ _)
    | succ i ih =>
      have hd : z (i + 1) - z i ∈ G :=
        AddSubgroup.subset_closure (mem_insert_of_mem _ (mem_range_self i))
      simpa only [sub_add_cancel] using G.add_mem hd ih
  let : AddGroup.FG G := (AddGroup.fg_iff_addSubgroup_fg G).mpr
    ((AddSubgroup.fg_iff G).mpr ⟨D, rfl, hstep.insert _⟩)
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T := Submodule.torsion ℤ G
  let : Finite T := Module.finite_of_fg_torsion T (Submodule.torsion_isTorsion ..)
  let q := QuotientAddGroup.mk' (AddCommGroup.torsion A)
  intro hfin
  apply hinf (Set.Finite.of_finite_fibers q ?_ ?_)
  · rwa [← range_comp]
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := ha
    let f (t : T) : A := z i + t.val.val
    apply (finite_range f).subset
    rintro b ⟨⟨j, rfl⟩, hj⟩
    change q (z j) ∈ ({q (z i)} : Set (A ⧸ AddCommGroup.torsion A)) at hj
    have htor : z j - z i ∈ AddCommGroup.torsion A :=
      QuotientAddGroup.eq_iff_sub_mem.mp (mem_singleton_iff.mp hj)
    let d : G := ⟨z j - z i, G.sub_mem (hz j) (hz i)⟩
    have hd : d ∈ T := by
      change d ∈ (Submodule.torsion ℤ G).toAddSubgroup
      rw [Submodule.torsion_int, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
      rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at htor
      obtain ⟨m, hm, hzero⟩ := htor
      exact ⟨m, hm, Subtype.ext hzero⟩
    refine ⟨⟨d, hd⟩, ?_⟩
    change z i + (z j - z i) = z j
    exact add_sub_cancel _ _

/-- If the critical radius has no bounded coset certificate, any infinite critical
orbit gives arbitrarily small frame shifts of infinite order modulo each subgroup
with a proper integer height. -/
theorem exists_small_frameShift_not_torsion_mod_of_not_mem_boundedCosetRadii
    {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (ht : criticalRadius n ∉ boundedCosetRadii n) {p : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    {H : AddSubgroup ℂ} {h : H →+ ℤ}
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℂ, FrameShift n (criticalRadius n) p e ∧ ‖e‖ < ε ∧
      ∀ m : ℕ, 0 < m → m • e ∉ H := by
  classical
  have hn₀ := order_ne_zero_of_nonempty hn
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn₀ hp
  have hqa : (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
    apply (infinite_coset_range_iff_not_finite_cover H a).mpr
    rintro ⟨A, hA⟩
    obtain ⟨b, d, hinj, hsub, hstep'⟩ :=
      exists_injective_switch_walk_in_range hn₀ ha hc hactive hstep
    have hj (i : ℕ) : ∃ j, a j = b i ∧ c j = d i := by
      obtain ⟨j, he⟩ := hsub (mem_range_self i)
      exact ⟨j, congrArg Prod.fst he, congrArg Prod.snd he⟩
    choose j hbj hdj using hj
    apply ht (mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover A H h
      hproper hinj (fun i ↦ hdj i ▸ hc (j i)) (fun i ↦ hbj i ▸ hactive (j i)) hstep' ?_)
    intro i
    obtain ⟨q, hq, z, hz⟩ := hA (j i)
    exact ⟨q, hq, by
      rw [← hbj i, hz, add_sub_cancel_left]
      exact z.2⟩
  let Q := ℂ ⧸ H
  let T := AddCommGroup.torsion Q
  let q (i : ℕ) : Q := a i
  let qa (i : ℕ) : Q ⧸ T := q i
  have hf : (range fun i ↦ q (i + 1) - q i).Finite := by
    refine ((finite_range_switch_displacement hn₀ hc hstep).image
      (QuotientAddGroup.mk' H)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, mem_range_self i, map_sub (QuotientAddGroup.mk' H) _ _⟩
  have hqa' : (range qa).Infinite := infinite_range_mod_torsion_of_finite_steps hqa hf
  obtain ⟨B, -, hB, hcover⟩ :=
    (isCompact_closedBall p (criticalRadius n)).finite_cover_balls (half_pos hε)
  have hball (i : ℕ) : ∃ x ∈ B, a i ∈ ball x (ε / 2) := by
    have hi : a i ∈ closedBall p (criticalRadius n) :=
      mem_closedBall.mpr ((dist_comm _ _).trans_le (hactive i))
    obtain ⟨x, hx, hmem⟩ := mem_iUnion₂.mp (hcover hi)
    exact ⟨x, hx, hmem⟩
  choose x hx hxa using hball
  let : Finite B := hB.to_subtype
  let C : Set ℂ := {leftCenter, rightCenter}
  let : Finite C := ((finite_singleton rightCenter).insert leftCenter).to_subtype
  let label (i : ℕ) : B × C := (⟨x i, hx i⟩, ⟨c i, hc i⟩)
  let v (i : ℕ) : (Q ⧸ T) × (B × C) := (qa i, label i)
  have hv : (range v).Infinite := by
    intro hfin
    apply hqa' ((hfin.image Prod.fst).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, mem_range_self i, rfl⟩
  obtain ⟨u, ⟨i, rfl⟩, w, ⟨j, rfl⟩, hij, hlab⟩ :=
    hv.exists_ne_map_eq_of_mapsTo (f := Prod.snd) (mapsTo_univ _ _) finite_univ
  have hcx : x i = x j := congrArg (fun t : B × C ↦ (t.1 : ℂ)) hlab
  have hcc : c i = c j := congrArg (fun t : B × C ↦ (t.2 : ℂ)) hlab
  have hd : dist (a i) (a j) < ε := calc
    dist (a i) (a j) ≤ dist (a i) (x i) + dist (x i) (a j) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (mem_ball.mp (hxa i))
      (by rw [hcx, dist_comm]; exact mem_ball.mp (hxa j))
    _ = ε := add_halves _
  refine ⟨a i - a j, ?_, by simpa only [dist_eq_norm] using hd, ?_⟩
  · refine ⟨1, c i - a i, reachableFrame_of_normalized_switch_walk hn₀ hzero hc hactive hstep i, ?_⟩
    have he : c i - a i + 1 * (a i - a j) = c j - a j := by rw [← hcc]; ring
    rw [he]
    exact reachableFrame_of_normalized_switch_walk hn₀ hzero hc hactive hstep j
  · intro m hm hmem
    have hz : m • (q i - q j) = 0 := by
      change m • (QuotientAddGroup.mk' H (a i) - QuotientAddGroup.mk' H (a j)) = 0
      rw [← map_sub (QuotientAddGroup.mk' H), ← map_nsmul (QuotientAddGroup.mk' H)]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hmem
    have htor : q i - q j ∈ T :=
      (AddCommGroup.mem_torsion _).mpr
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, hz⟩)
    exact hij (Prod.ext (QuotientAddGroup.eq_iff_sub_mem.mpr htor) hlab)

/-- At a nonalgebraic critical radius, every infinite critical orbit gives arbitrarily
small frame shifts of infinite order modulo each subgroup with a proper integer height. -/
theorem exists_small_frameShift_not_torsion_mod_of_not_isAlgebraic
    {n : ℕ} (hn : (infiniteRadii n).Nonempty)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n)) {p : ℂ}
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    {H : AddSubgroup ℂ} {h : H →+ ℤ}
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℂ, FrameShift n (criticalRadius n) p e ∧ ‖e‖ < ε ∧
      ∀ m : ℕ, 0 < m → m • e ∉ H := by
  exact exists_small_frameShift_not_torsion_mod_of_not_mem_boundedCosetRadii hn
    (fun hmem ↦ ht (isAlgebraic_criticalRadius_of_mem_boundedCosetRadii hmem)) hp hproper hε

end TDCSG.CriticalRadius
