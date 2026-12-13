/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.TripodLimit
import TDCSG.CriticalRadius.DisjointLimits
import TDCSG.CriticalRadius.RayFork
import TDCSG.CriticalRadius.SevenBoundaryBranches
import TDCSG.CriticalRadius.SyncReach

/-!
# Three switch rays from a tripod root

Reversing the past gives the third direction as a switch ray. At prime-power orders,
the outgoing rays have disjoint positive tails even when only the pulled-back centres
are observed. At order seven the tripod root belongs to the open active disk.
-/

public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

/-- The two directions of the limiting path and the departing ray give three switch rays
from the same root whose positive tails are pairwise disjoint. -/
theorem HasSwitchTripod.exists_three_rays (ht : HasSwitchTripod a c) (h : IsSwitchRay n r p a c) :
    ∃ (u v w : ℕ → ℂ × ℂ),
      IsSwitchRay n r p (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∧
      IsSwitchRay n r p (fun i ↦ (v i).1) (fun i ↦ (v i).2) ∧
      IsSwitchRay n r p (fun i ↦ (w i).1) (fun i ↦ (w i).2) ∧
      IsSwitchRayLimit a c (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∧
      u 0 = v 0 ∧ u 0 = w 0 ∧
      ∀ i j : ℕ, 0 < i → 0 < j → u i ≠ v j ∧ u i ≠ w j ∧ v i ≠ w j := by
  obtain ⟨x, e, f, hx, he, hroot, havoid⟩ := ht
  have hn := h.order_ne_zero
  have hxinj : Function.Injective x := by
    intro t u htu
    let s := min t u
    have hst : s ≤ t := min_le_left _ _
    have hsu : s ≤ u := min_le_right _ _
    have hit : s + ((t - s).toNat : ℤ) = t := by omega
    have hiu : s + ((u - s).toNat : ℤ) = u := by omega
    have heq : (t - s).toNat = (u - s).toNat :=
      ((hx s).isSwitchRay hn h).injective (by simpa only [hit, hiu] using htu)
    omega
  have hback : IsSwitchRay n r p (fun i ↦ (x (-(i : ℤ))).1) (fun i ↦ (x (-(i : ℤ))).2) := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have heq : -(i : ℤ) = -(j : ℤ) := hxinj hij
      omega
    · simpa only [Nat.cast_zero, add_zero] using
        ((hx (-(i : ℤ))).isSwitchRay hn h).center 0
    · simpa only [Nat.cast_zero, add_zero] using
        ((hx (-(i : ℤ))).isSwitchRay hn h).active 0
    · obtain ⟨k, hk⟩ := ((hx (-((i + 1 : ℕ) : ℤ))).isSwitchRay hn h).step 0
      have hincr : -((i + 1 : ℕ) : ℤ) + (1 : ℕ) = -(i : ℤ) := by omega
      simp only [Nat.zero_add, Nat.cast_zero, add_zero, hincr] at hk
      exact ⟨k, by linear_combination -hk⟩
  have hforward : IsSwitchRayLimit a c (fun i ↦ (x i).1) (fun i ↦ (x i).2) := by
    simpa only [zero_add] using hx 0
  refine ⟨fun i ↦ x i, fun i ↦ x (-(i : ℤ)), fun i ↦ (e i, f i),
    hforward.isSwitchRay hn h, hback, he.isSwitchRay hn h,
    hforward, ?_, ?_, ?_⟩
  · simp only [Nat.cast_zero, neg_zero]
  · simpa only [Nat.cast_zero] using hroot
  · intro i j hi hj
    refine ⟨fun heq ↦ ?_, havoid i j hj, havoid (-(i : ℤ)) j hj⟩
    have heq' : (i : ℤ) = -(j : ℤ) := hxinj heq
    omega

/-- At prime-power order the three positive tails have pairwise disjoint pulled-back centres. -/
theorem HasSwitchTripod.exists_three_rays_disjoint_centers (ht : HasSwitchTripod a c)
    (h : IsSwitchRay n r p a c) (hn : IsPrimePow n) :
    ∃ (u v w : ℕ → ℂ × ℂ),
      IsSwitchRay n r p (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∧
      IsSwitchRay n r p (fun i ↦ (v i).1) (fun i ↦ (v i).2) ∧
      IsSwitchRay n r p (fun i ↦ (w i).1) (fun i ↦ (w i).2) ∧
      IsSwitchRayLimit a c (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∧
      u 0 = v 0 ∧ u 0 = w 0 ∧
      ∀ i j : ℕ, 0 < i → 0 < j → (u i).1 ≠ (v j).1 ∧ (u i).1 ≠ (w j).1 ∧ (v i).1 ≠ (w j).1 := by
  obtain ⟨u, v, w, hu, hv, hw, hlim, huv, huw, hdisj⟩ := ht.exists_three_rays h
  refine ⟨u, v, w, hu, hv, hw, hlim, huv, huw, fun i j hi hj ↦ ?_⟩
  obtain ⟨huv', huw', hvw'⟩ := hdisj i j hi hj
  exact ⟨fun he ↦ huv' (Prod.ext he (hu.label_eq_of_isPrimePow hn hv huv he)),
    fun he ↦ huw' (Prod.ext he (hu.label_eq_of_isPrimePow hn hw huw he)),
    fun he ↦ hvw' (Prod.ext he (hv.label_eq_of_isPrimePow hn hw (huv.symm.trans huw) he))⟩

/-- At the critical radius for order seven, a tripod gives three rays with disjoint
positive tails of centres and a common root in the open active disk. -/
theorem HasSwitchTripod.exists_three_rays_interior_root_seven (ht : HasSwitchTripod a c)
    (h : IsSwitchRay 7 (criticalRadius 7) p a c) :
    ∃ (u v w : ℕ → ℂ × ℂ),
      IsSwitchRay 7 (criticalRadius 7) p (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∧
      IsSwitchRay 7 (criticalRadius 7) p (fun i ↦ (v i).1) (fun i ↦ (v i).2) ∧
      IsSwitchRay 7 (criticalRadius 7) p (fun i ↦ (w i).1) (fun i ↦ (w i).2) ∧
      IsSwitchRayLimit a c (fun i ↦ (u i).1) (fun i ↦ (u i).2) ∧
      u 0 = v 0 ∧ u 0 = w 0 ∧ dist p (u 0).1 < criticalRadius 7 ∧
      ∀ i j : ℕ, 0 < i → 0 < j → (u i).1 ≠ (v j).1 ∧ (u i).1 ≠ (w j).1 ∧ (v i).1 ≠ (w j).1 := by
  obtain ⟨u, v, w, hu, hv, hw, hlim, huv, huw, hdisj⟩ :=
    ht.exists_three_rays_disjoint_centers h Nat.prime_seven.isPrimePow
  refine ⟨u, v, w, hu, hv, hw, hlim, huv, huw, lt_of_le_of_ne (hu.active 0) ?_, hdisj⟩
  intro heq
  let S : Set ℂ := {z | dist p z ≤ criticalRadius 7 ∧ ∃ q : ℂ,
    q ^ 7 = 1 ∧ q * (z - (p - (p - (u 0).1))) = -(u 0).2 - (u 0).2}
  have hroot : (p - (u 0).1, (u 0).2) ∈ closure (range fun i ↦ (p - a i, c i)) :=
    closure_mono (image_subset_range _ _)
      (hlim.states_subset p 0 (subset_closure (mem_range_self 0)))
  have hbound : S.encard ≤ 2 :=
    Seven.encard_boundary_neighbors_le_two h (by rwa [← dist_eq_norm]) (hu.center 0) hroot
  have hneighbor {z : ℕ → ℂ × ℂ}
      (hz : IsSwitchRay 7 (criticalRadius 7) p (fun i ↦ (z i).1) (fun i ↦ (z i).2))
      (hz₀ : z 0 = u 0) : (z 1).1 ∈ S := by
    obtain ⟨k, hk⟩ := hz.step 0
    have hlabel := hz.center_succ 0
    refine ⟨hz.active 1, exp (-(2 * π * I / (7 : ℕ))) ^ k, ?_, ?_⟩
    · rw [← pow_mul, Nat.mul_comm k 7, pow_mul, exp_rotationAngle_pow_self (by decide : 7 ≠ 0),
        one_pow]
    · simp only [Nat.zero_add, hlabel, hz₀] at hk
      simpa only [sub_sub_cancel] using hk
  obtain ⟨huv', huw', hvw'⟩ := hdisj 1 1 Nat.one_pos Nat.one_pos
  have hthree : ({(u 1).1, (v 1).1, (w 1).1} : Set ℂ).encard = 3 :=
    encard_eq_three.mpr ⟨_, _, _, huv', huw', hvw', rfl⟩
  have hsubset : ({(u 1).1, (v 1).1, (w 1).1} : Set ℂ) ⊆ S :=
    insert_subset (hneighbor hu rfl) (insert_subset (hneighbor hv huv.symm)
      (singleton_subset_iff.mpr (hneighbor hw huw.symm)))
  have hle := (encard_le_encard hsubset).trans hbound
  rw [hthree] at hle
  exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle

end TDCSG.CriticalRadius
