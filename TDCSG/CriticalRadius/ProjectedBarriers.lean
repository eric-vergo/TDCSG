/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Attainment
public import TDCSG.CriticalRadius.Five.Levels

/-!
# Finiteness from projected barriers

A normalized position records the displacement from the current disk centre in a rotating
frame. Changing centres adds or subtracts a root of unity. The imaginary coordinate of such a
walk is confined when the changes in its corrected coordinate are integer combinations of
two incommensurable lengths and crossings of one of the counters avoid the ends of the
interval of phases modulo the other length.
-/

@[expose] public section

open Complex Metric Polynomial Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- An edge in the radius-R disk with displacement given by a signed nth root of unity. -/
def NormalizedStep (n : ℕ) (R : ℝ) (z w : ℂ) : Prop :=
  ‖z‖ ≤ R ∧ ‖w‖ ≤ R ∧ ∃ u : ℂ, u ^ n = 1 ∧ (w = z + u ∨ w = z - u)

/-- The endpoints of walks from a seed along normalized steps. -/
def normalizedWalk (n : ℕ) (R : ℝ) (p : ℂ) : Set ℂ :=
  {z | ReflTransGen (NormalizedStep n R) p z}

/-- The imaginary coordinates reachable from a seed in the disk are finite when every move
either preserves the corrected level or crosses a level between two unmarked points whose
imaginary midpoint lies strictly inside the central interval of length B - 2ε. -/
theorem finite_im_image_normalizedWalk {n : ℕ} {R A B ε : ℝ} {mark : ℂ → ℤ} {p : ℂ}
    (hp : ‖p‖ ≤ R) (hB : 0 < B) (hε : 0 < ε) (hirr : Irrational (A / B))
    (hmark : ∀ z : ℂ, ‖z‖ ≤ R → |mark z| ≤ 1)
    (hstep : ∀ {z w}, NormalizedStep n R z w →
      (∃ k : ℤ, w.im - z.im = A * ((mark w : ℝ) - mark z) + B * k) ∨
      (mark z = 0 ∧ mark w = 0 ∧ (w.im - z.im = A ∨ w.im - z.im = -A) ∧
        |(z.im + w.im) / 2| < B / 2 - ε)) :
    (im '' normalizedWalk n R p).Finite := by
  let b := p.im - A * mark p
  obtain ⟨K, hK⟩ := Five.exists_abs_le_forall_lt_abs_add_mul hB hε hirr
  obtain ⟨i, hi, hlo⟩ := hK (b + A / 2) (-(K : ℤ) - 1)
  obtain ⟨j, hj, hhi⟩ := hK (b + A / 2) K
  set L : ℤ := -(K : ℤ) - 1 + i
  set U : ℤ := (K : ℤ) + j
  have hL : L < 0 := by
    have := (abs_le.1 hi).2
    dsimp [L]
    omega
  have hU : 0 ≤ U := by
    have := (abs_le.1 hj).1
    dsimp [U]
    omega
  have hlabel {z : ℂ} (hz : z ∈ normalizedWalk n R p) :
      ∃ h k : ℤ, h ∈ Ioc L U ∧ z.im - A * mark z = b + A * h + B * k := by
    change ReflTransGen (NormalizedStep n R) p z at hz
    induction hz with
    | refl =>
      exact ⟨0, 0, ⟨hL, hU⟩, by simp [b]⟩
    | @tail z w _ hzw ih =>
      obtain ⟨h, k, hh, he⟩ := ih
      rcases hstep hzw with ⟨k', hd⟩ | ⟨hz, hw, hd, hm⟩
      · refine ⟨h, k + k', hh, ?_⟩
        push_cast
        linarith
      · simp only [hz, Int.cast_zero, mul_zero, sub_zero] at he
        rcases hd with hd | hd
        · have hlt : h < U := by
            by_contra! hle
            have hhU : h = U := le_antisymm hh.2 hle
            have hmid : (z.im + w.im) / 2 = A * (U : ℝ) + (b + A / 2) + B * k := by
              rw [← hhU]
              linarith
            rw [hmid] at hm
            exact (not_lt_of_gt (hhi k)) (by simpa only [U, Int.cast_add] using hm)
          have hhL := hh.1
          refine ⟨h + 1, k, ⟨by omega, by omega⟩, ?_⟩
          simp only [hw, Int.cast_zero, mul_zero, sub_zero, Int.cast_add, Int.cast_one]
          linarith
        · have hlt : L + 1 < h := by
            by_contra! hle
            have hhlo := hh.1
            have hhL : h = L + 1 := by omega
            have hc : (h : ℝ) = (L : ℝ) + 1 := by exact_mod_cast hhL
            have hmid : (z.im + w.im) / 2 = A * (L : ℝ) + (b + A / 2) + B * k := by
              rw [hc] at he
              linarith
            rw [hmid] at hm
            exact (not_lt_of_gt (hlo k)) (by simpa only [L, Int.cast_add] using hm)
          have hhU := hh.2
          refine ⟨h - 1, k, ⟨by omega, by omega⟩, ?_⟩
          simp only [hw, Int.cast_zero, mul_zero, sub_zero, Int.cast_sub, Int.cast_one]
          linarith
  let M := R + |A| + |b| + |A| * (|(L : ℝ)| + |(U : ℝ)|)
  obtain ⟨N, hN⟩ := exists_int_gt (M / B)
  let T := Ioc L U ×ˢ (Icc (-N) N ×ˢ Icc (-1 : ℤ) 1)
  have hT : T.Finite := (finite_Ioc L U).prod ((finite_Icc _ _).prod (finite_Icc _ _))
  refine (hT.image (fun t ↦ b + A * t.1 + B * t.2.1 + A * t.2.2)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h, k, hh, he⟩ := hlabel hz
  have hzR : ‖z‖ ≤ R := by
    rcases (show ReflTransGen (NormalizedStep n R) p z from hz).cases_tail with rfl | ⟨_, _, hs⟩
    · exact hp
    · exact hs.2.1
  have hm := hmark z hzR
  have hm' : |(mark z : ℝ)| ≤ 1 := by exact_mod_cast hm
  have hLh : (L : ℝ) ≤ h := by exact_mod_cast hh.1.le
  have hhU : (h : ℝ) ≤ U := by exact_mod_cast hh.2
  have hh' : |(h : ℝ)| ≤ |(L : ℝ)| + |(U : ℝ)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (L : ℝ), abs_nonneg (U : ℝ)]
    · linarith [le_abs_self (U : ℝ), abs_nonneg (L : ℝ)]
  have hk : |(k : ℝ)| < N := by
    have he' : B * (k : ℝ) = z.im - A * mark z - b - A * h := by linarith
    have hk' : B * |(k : ℝ)| ≤ M := calc
      B * |(k : ℝ)| = |B * k| := by rw [abs_mul, abs_of_pos hB]
      _ = |z.im - A * mark z - b - A * h| := by rw [he']
      _ ≤ |z.im| + |A| * |(mark z : ℝ)| + |b| + |A| * |(h : ℝ)| := by
        linarith [abs_sub (z.im - A * mark z - b) (A * h),
          abs_sub (z.im - A * mark z) b, abs_sub z.im (A * mark z),
          abs_mul A (h : ℝ), abs_mul A (mark z : ℝ)]
      _ ≤ M := by
        dsimp [M]
        gcongr
        · exact (abs_im_le_norm z).trans hzR
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hm' (abs_nonneg A)
    exact (le_div_iff₀ hB).2 (by simpa [mul_comm] using hk') |>.trans_lt hN
  have hk'' : |k| ≤ N := by exact_mod_cast hk.le
  exact ⟨(h, k, mark z), ⟨hh, abs_le.1 hk'', abs_le.1 hm⟩, by linarith⟩


/-- Finiteness of all imaginary projections implies finiteness of normalized walks if the
step directions include a nonreal root of unity. -/
theorem finite_normalizedWalk_of_finite_im_image {n : ℕ} {R : ℝ} {ζ : ℂ}
    (hn : n ≠ 0) (hζ : ζ ^ n = 1) (hζim : ζ.im ≠ 0)
    (hfin : ∀ p : ℂ, ‖p‖ ≤ R → (im '' normalizedWalk n R p).Finite)
    {p : ℂ} (hp : ‖p‖ ≤ R) : (normalizedWalk n R p).Finite := by
  have hnorm (z : ℂ) : ‖z * ζ‖ = ‖z‖ := by
    rw [norm_mul, norm_eq_one_of_pow_eq_one hζ hn, mul_one]
  have hmul : MapsTo (· * ζ) (normalizedWalk n R p) (normalizedWalk n R (p * ζ)) := by
    intro w hw
    change ReflTransGen (NormalizedStep n R) p w at hw
    refine hw.lift (· * ζ) ?_
    rintro z w ⟨hz, hw, u, hu, rfl | rfl⟩
    · exact ⟨by simpa only [hnorm] using hz, by simpa only [hnorm] using hw, u * ζ,
        by rw [mul_pow, hu, hζ, mul_one], .inl (add_mul z u ζ)⟩
    · exact ⟨by simpa only [hnorm] using hz, by simpa only [hnorm] using hw, u * ζ,
        by rw [mul_pow, hu, hζ, mul_one], .inr (sub_mul z u ζ)⟩
  refine ((hfin p hp).prod (hfin (p * ζ) (by simpa only [hnorm] using hp))).of_injOn
    (f := fun z ↦ (z.im, (z * ζ).im)) ?_ ?_
  · exact fun z hz ↦ ⟨mem_image_of_mem _ hz, mem_image_of_mem _ (hmul hz)⟩
  · intro z _ w _ h
    obtain ⟨him, hrot⟩ := Prod.mk.inj h
    rw [mul_im, mul_im, him] at hrot
    exact Complex.ext (mul_right_cancel₀ hζim (add_right_cancel hrot)) him

/-- Finite normalized walks imply finiteness of the compound symmetry group at matching
orders and radii. -/
theorem finite_GG_of_finite_normalizedWalk {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    (hfin : ∀ p : ℂ, ‖p‖ ≤ r / 2 → (normalizedWalk n (r / 2) p).Finite) :
    Finite (GG n n r r) := by
  classical
  by_contra! hinf
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 hinf
  by_cases hpD : p ∈ diskUnion r r
  swap
  · refine hp ((finite_singleton p).subset ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact mem_singleton_iff.2 (apply_eq_of_notMem_diskUnion hg hpD)
  let C : Set ℂ := {leftCenter, rightCenter}
  obtain ⟨c, hc, hpc⟩ : ∃ c ∈ C, p ∈ closedBall c r := by
    rcases hpD with h | h
    · exact ⟨leftCenter, by simp [C], h⟩
    · exact ⟨rightCenter, by simp [C], h⟩
  let q := (p - c) / 2
  have hq : ‖q‖ ≤ r / 2 := by
    simpa only [q, norm_div, norm_ofNat, ← dist_eq_norm, div_le_div_iff_of_pos_right (by norm_num :
      (0 : ℝ) < 2)] using mem_closedBall.1 hpc
  let U : Set ℂ := {u | u ^ n = 1}
  have hU : U.Finite := by
    have hEq : U = (nthRootsFinset n (1 : ℂ) : Set ℂ) := by
      ext u
      exact (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).symm
    rw [hEq]
    exact Finset.finite_toSet _
  let W := normalizedWalk n (r / 2) q
  have hWnorm {v : ℂ} (hv : v ∈ W) : ‖v‖ ≤ r / 2 := by
    rcases (show ReflTransGen (NormalizedStep n (r / 2)) q v from hv).cases_tail with
      rfl | ⟨_, _, hv⟩
    · exact hq
    · exact hv.2.1
  let f : ℂ × ℂ × ℂ → ℂ := fun t ↦ t.1 + 2 * t.2.1 * t.2.2
  let S := f '' (C ×ˢ U ×ˢ W)
  have hS : S.Finite :=
    (((finite_singleton rightCenter).insert leftCenter).prod (hU.prod (hfin q hq))).image f
  have hpS : p ∈ S := by
    refine ⟨(c, 1, q), ⟨hc, one_pow n, ReflTransGen.refl⟩, ?_⟩
    dsimp [f, q]
    ring
  have hactive {d u v : ℂ} (hu : u ∈ U) (h : d + 2 * u * v ∈ closedBall d r) :
      ‖v‖ ≤ r / 2 := by
    have huNorm := norm_eq_one_of_pow_eq_one hu hn
    have hd := mem_closedBall.1 h
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul, norm_ofNat, huNorm, mul_one] at hd
    linarith
  have hmaps {d : ℂ} (hd : d ∈ C) : MapsTo (diskPerm n d r) S S := by
    rintro z ⟨⟨c, u, v⟩, ⟨hc, hu, hv⟩, rfl⟩
    by_cases hz : f (c, u, v) ∈ closedBall d r
    swap
    · rw [diskPerm_apply, diskRotation_of_notMem hz]
      exact ⟨(c, u, v), ⟨hc, hu, hv⟩, rfl⟩
    have hswitch : ∃ w ∈ W, f (c, u, v) = d + 2 * u * w := by
      by_cases hcd : c = d
      · exact ⟨v, hv, by simp [f, hcd]⟩
      have hdiff : c - d = 2 ∨ c - d = -2 := by
        change c ∈ C at hc
        simp only [C, mem_insert_iff, mem_singleton_iff] at hc hd
        rcases hc with hc | hc <;> rcases hd with hd | hd
        · exact (hcd (hc.trans hd.symm)).elim
        · right
          norm_num [hc, hd, leftCenter, rightCenter]
        · left
          norm_num [hc, hd, leftCenter, rightCenter]
        · exact (hcd (hc.trans hd.symm)).elim
      have hupow : u ^ n = 1 := hu
      have hu0 : u ≠ 0 := by
        intro h
        simp [h, zero_pow hn] at hupow
      have hui : (u⁻¹) ^ n = 1 := by rw [inv_pow, hupow, inv_one]
      have huInv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
      rcases hdiff with hdiff | hdiff
      · have he : f (c, u, v) = d + 2 * u * (v + u⁻¹) := by
          dsimp [f]
          linear_combination hdiff - 2 * huInv
        refine ⟨v + u⁻¹, ?_, he⟩
        rw [he] at hz
        exact ReflTransGen.tail hv ⟨hWnorm hv, hactive hu hz, u⁻¹, hui, .inl rfl⟩
      · have he : f (c, u, v) = d + 2 * u * (v - u⁻¹) := by
          dsimp [f]
          linear_combination hdiff + 2 * huInv
        refine ⟨v - u⁻¹, ?_, he⟩
        rw [he] at hz
        exact ReflTransGen.tail hv ⟨hWnorm hv, hactive hu hz, u⁻¹, hui, .inr rfl⟩
    obtain ⟨w, hw, he⟩ := hswitch
    let t : ℂ := exp (-(2 * π * I / n))
    have ht : (t * u) ^ n = 1 := by
      rw [mul_pow, exp_rotationAngle_pow_self hn, show u ^ n = 1 from hu, one_mul]
    refine ⟨(d, t * u, w), ⟨hd, ht, hw⟩, ?_⟩
    rw [diskPerm_apply, diskRotation_of_mem hz, he]
    dsimp [f, rotation, t]
    ring
  exact hp (hS.subset (orbit_subset hpS
    (mem_preserving_of_mapsTo hn (iterate_genA_self hn r) (hmaps (by simp [C])))
    (mem_preserving_of_mapsTo hn (iterate_genB_self hn r) (hmaps (by simp [C])))))

end TDCSG.CriticalRadius

end
