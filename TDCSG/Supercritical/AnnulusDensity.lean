/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.AnnulusGeometry
public import TDCSG.Supercritical.ActiveCore
import TDCSG.Supercritical.Domains
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Density on the active core using the two annuli

The frontier misses the open overlap because at least one distance
to the centres is at least one. A point on either rim reaches that
open overlap by two powers, even at a double contact.
-/

public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Supercritical.Annulus

variable {m n k l : ℕ} {s a K : ℝ} {p x c b : ℂ} {C : Set ℂ}

theorem centres_dist : ‖rightCenter - leftCenter‖ = 2 := by
  norm_num [leftCenter, rightCenter, ← two_mul]

private theorem Stable.patches (h : Stable m n s C) (had : Admissible m n)
    (hu : overlapSuperRadius m n < s) (B : Bounds k s a K) (hbc : ‖b - c‖ = 2)
    (hg : ∀ t, diskPerm k c t ∈ GG m n t t)
    (hc : ∀ r, closedBall c r ⊆ closedUnion r)
    (hcb : ∀ r, closedBall c r ∩ closedBall b r = overlap r) :
    Patches (frontier C) k s a c := by
  refine ⟨isClosed_frontier, interior_frontier h.closed, h.rotate hg, ?_⟩
  intro x hlo hhi
  obtain ⟨j, hj⟩ := B.enter hbc hlo hhi
  let y := c + Letter.factor k .a ^ j * (x - c)
  obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hu (max_lt hhi hj))
  obtain ⟨hr₁, hr₂⟩ := max_lt_iff.mp hr
  obtain ⟨hr₃, hr₄⟩ := max_lt_iff.mp hr₂
  have hx : x ∈ closedBall c r := mem_closedBall.mpr (by rw [dist_eq_norm]; exact hr₃.le)
  have hy : y ∈ overlap r := by
    rw [← hcb]
    constructor
    · rw [mem_closedBall, dist_eq_norm, show y = _ from rfl, add_sub_cancel_left, norm_mul,
        norm_pow, Letter.norm_factor, one_pow, one_mul]
      exact hr₃.le
    · exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hr₄.le)
  apply h.patch (by linarith [had.left_le]) (by linarith [had.right_le]) hrs (hc r hx)
  have he : y ∈ orbit m n r r x := turn_mem hg hx j
  rw [← orbit_eq_of_mem he]
  exact ((allInfinite_overlap_iff had).mpr hr₁.le).2 y hy

private theorem Stable.open_overlap (h : Stable m n s C) (had : Admissible m n)
    (hu : overlapSuperRadius m n < s) (B : Bounds m s a K) (D : Bounds n s a K)
    (hx : x ∈ ball leftCenter s ∩ ball rightCenter s) (hx' : x ∈ C) :
    ball leftCenter s ∩ ball rightCenter s ⊆ C := by
  have hl := h.patches had hu B centres_dist (fun t ↦ permA_mem_GG m n t t)
    (fun _ ↦ subset_union_left) (fun _ ↦ rfl)
  have hdist : ‖leftCenter - rightCenter‖ = 2 := by rw [norm_sub_rev, centres_dist]
  have hr := h.patches had hu D hdist (fun t ↦ permB_mem_GG m n t t)
    (fun _ ↦ subset_union_right) (fun _ ↦ inter_comm ..)
  have hi (y : ℂ) (hy : y ∈ ball leftCenter s ∩ ball rightCenter s) (hy' : y ∈ C) :
      y ∈ interior C := by
    by_contra hnot
    have hf : y ∈ frontier C := ⟨subset_closure hy', hnot⟩
    rcases lt_or_ge a ‖y - leftCenter‖ with h₁ | h₁
    · exact hl.exclude hr B D centres_dist h₁ (by rw [← dist_eq_norm]; exact hy.1) hf
    have h₂ : a < ‖y - rightCenter‖ := by
      have ht := dist_triangle_right rightCenter leftCenter y
      rw [dist_eq_norm, centres_dist, dist_comm rightCenter, dist_comm leftCenter,
        dist_eq_norm, dist_eq_norm] at ht
      linarith [B.ha1]
    exact hr.exclude hl D B hdist h₂ (by rw [← dist_eq_norm]; exact hy.2) hf
  have hconn := ((convex_ball leftCenter s).inter (convex_ball rightCenter s)).isPreconnected
  refine Subset.trans (hconn.subset_of_closure_inter_subset isOpen_interior
    ⟨x, hx, hi x hx hx'⟩ ?_) interior_subset
  rintro y ⟨hy, hy'⟩
  exact hi y hy' (closure_minimal interior_subset h.closed hy)

/-- Any stable closed set meeting the open overlap contains the full active core. -/
theorem Stable.core (h : Stable m n s C) (had : Admissible m n)
    (hu : overlapSuperRadius m n < s) (B : Bounds m s a K) (D : Bounds n s a K)
    (hx : x ∈ ball leftCenter s ∩ ball rightCenter s) (hx' : x ∈ C) :
    activeCore m n s ⊆ C := by
  have hop := h.open_overlap had hu B D hx hx'
  have hpow {c : ℂ} {k : ℕ} (hg : ∀ t, diskPerm k c t ∈ GG m n t t)
      (hc : ball leftCenter s ∩ ball rightCenter s ⊆ ball c s)
      {z y : ℂ} (hz : z ∈ overlap s) (hy : y ∈ rotOrbit k c z) : y ∈ C := by
    obtain ⟨i, rfl⟩ := hy
    have hcont := (rotationIsometry k c).continuous
    have hsub : overlap s ⊆ (rotation k c)^[i] ⁻¹' C := by
      rw [← closure_open_overlap (B.hK.trans B.hKs)]
      refine closure_minimal ?_ (h.closed.preimage (hcont.iterate i))
      intro w hw
      rw [mem_preimage, iterate_rotation]
      exact h.sub (mem_ball.mp (hc hw)) (hop hw) (turn_mem hg (mem_closedBall.mpr le_rfl) i)
    exact hsub hz
  rintro y ⟨z, hz, hy | hy⟩
  · exact hpow (fun t ↦ permA_mem_GG m n t t) inter_subset_left hz hy
  · exact hpow (fun t ↦ permB_mem_GG m n t t) inter_subset_right hz hy

/-- A rim point can first reach the opposite annulus, then the open overlap. -/
private theorem rim (B : Bounds k s a K) (D : Bounds l s a K)
    (hbc : ‖b - c‖ = 2) (hg : ∀ t, diskPerm k c t ∈ GG m n t t)
    (hf : ∀ t, diskPerm l b t ∈ GG m n t t) (hx : dist x c = s) :
    ∃ z ∈ orbit m n s s x, z ∈ ball c s ∩ ball b s := by
  rw [dist_eq_norm] at hx
  obtain ⟨j, hy, hy'⟩ := B.outer hbc (B.hKs.trans_eq hx.symm) hx.le
  let y := c + Letter.factor k .a ^ j * (x - c)
  have hym : y ∈ orbit m n s s x :=
    turn_mem hg (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.le)) j
  have hyb : ‖y - b‖ < s := hy'.trans_lt D.hKs
  obtain ⟨i, hi⟩ := D.enter (b := c) (by rwa [norm_sub_rev]) hy hyb
  rw [← orbit_eq_of_mem hym]
  refine ⟨_, turn_mem hf (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hyb.le)) i,
    mem_ball.mpr (by rw [dist_eq_norm]; exact hi), ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, Letter.norm_factor,
    one_pow, one_mul]
  exact hyb

theorem closure_eq (had : Admissible m n) (hu : overlapSuperRadius m n < s)
    (B : Bounds m s a K) (D : Bounds n s a K) (hp : p ∈ activeCore m n s) :
    closure (orbit m n s s p) = activeCore m n s := by
  refine Subset.antisymm (closure_minimal (orbit_subset_activeCore hp)
    (isCompact_activeCore _ _ _).isClosed) ?_
  obtain ⟨x, hx, hl, hr⟩ := mem_activeCore_iff.mp hp
  rw [← orbit_eq_of_mem hx]
  have h : Stable m n s (closure (orbit m n s s x)) :=
    closed_orbit (by linarith [had.left_le]) (by linarith [had.right_le]) x
  rcases (mem_closedBall.mp hl).eq_or_lt with he | h₁
  · obtain ⟨y, hy, hy'⟩ := rim B D centres_dist (fun t ↦ permA_mem_GG m n t t)
      (fun t ↦ permB_mem_GG m n t t) he
    exact h.core had hu B D hy' (subset_closure hy)
  rcases (mem_closedBall.mp hr).eq_or_lt with he | h₂
  · obtain ⟨y, hy, hyl, hyr⟩ := rim D B (b := leftCenter) (by rw [norm_sub_rev, centres_dist])
      (fun t ↦ permB_mem_GG m n t t) (fun t ↦ permA_mem_GG m n t t) he
    exact h.core had hu B D ⟨hyr, hyl⟩ (subset_closure hy)
  exact h.core had hu B D (x := x) ⟨h₁, h₂⟩ (subset_closure (mem_orbit_self ..))

end TDCSG.Supercritical.Annulus

namespace TDCSG.Supercritical

open Annulus

variable {m n : ℕ} {s : ℝ} {p : ℂ}

/-- Every active orbit is dense in the order-eight core strictly above
the overlap threshold up through radius two. -/
theorem closure_orbit_eq_activeCore_eight (h : overlapSuperRadius 8 8 < s)
    (h2 : s ≤ 2) (hp : p ∈ activeCore 8 8 s) :
    closure (orbit 8 8 s s p) = activeCore 8 8 s :=
  Annulus.closure_eq (admissible_of_seven_le (by decide) (by decide)) h
    (bounds_eight h h2) (bounds_eight h h2) hp

/-- The corresponding core theorem at order twelve. -/
theorem closure_orbit_eq_activeCore_twelve (h : overlapSuperRadius 12 12 < s)
    (h2 : s ≤ 2) (hp : p ∈ activeCore 12 12 s) :
    closure (orbit 12 12 s s p) = activeCore 12 12 s :=
  Annulus.closure_eq (admissible_of_seven_le (by decide) (by decide)) h
    (bounds_twelve h h2) (bounds_twelve h h2) hp

theorem seven_le_of_overlapSuperRadius_lt_two (h : Admissible m n)
    (hu : overlapSuperRadius m n < 2) : 7 ≤ m ∧ 7 ≤ n := by
  rw [← le_min_iff]
  by_contra! hsmall
  rw [overlapSuperRadius_eq_superRadius_of_min_le_six h (by omega)] at hu
  exact hu.not_ge (two_le_superRadius h)

/-- The mixed-order endpoint is attained whenever the overlap threshold
is strictly less than two. -/
theorem allDense_two_of_overlapSuperRadius_lt (h : Admissible m n)
    (hu : overlapSuperRadius m n < 2) : AllDense m n 2 (closedUnion 2) := by
  obtain ⟨hm, hn⟩ := seven_le_of_overlapSuperRadius_lt_two h hu
  obtain ⟨a, B, D⟩ := exists_bounds_two hm hn
  have he := activeCore_eq_closedUnion h.left_le h.right_le (le_refl (2 : ℝ))
  refine ⟨⟨leftCenter, .inl (mem_closedBall_self (by norm_num))⟩, fun p hp ↦ ?_⟩
  rw [← he] at hp
  rw [DenseOrbit, Annulus.closure_eq h hu B D hp, he]

/-- Both density properties of the closed union have the exact closed
ray of radii beginning at two. -/
theorem density_iff_of_overlapSuperRadius_lt_two (h : Admissible m n)
    (hu : overlapSuperRadius m n < 2) (hs : 0 < s) :
    (HasDense m n s (closedUnion s) ↔ 2 ≤ s) ∧ (AllDense m n s (closedUnion s) ↔ 2 ≤ s) := by
  have hd (he : 2 ≤ s) := (allDense_two_of_overlapSuperRadius_lt h hu).mono_radius
    h.left_le h.right_le h.orders le_rfl he
  refine ⟨⟨fun ha ↦ two_le_of_allInfinite (ha.allInfinite hs), fun he ↦ ?_⟩,
    ⟨fun ha ↦ two_le_of_allInfinite (ha.allInfinite hs), hd⟩⟩
  obtain ⟨x, hx⟩ := (hd he).1
  exact ⟨x, hx, (hd he).2 x hx⟩

theorem overlapSuperRadius_eight_lt_two : overlapSuperRadius 8 8 < 2 := by
  rw [overlapSuperRadius_eight]
  have h : 1.4 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)

theorem allDense_two_eight : AllDense 8 8 2 (closedUnion 2) :=
  allDense_two_of_overlapSuperRadius_lt (admissible_of_seven_le (by decide) (by decide))
    overlapSuperRadius_eight_lt_two

theorem overlapSuperRadius_twelve_lt_two : overlapSuperRadius 12 12 < 2 := by
  rw [overlapSuperRadius_twelve]
  have h : 1.7 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  exact (Real.sqrt_lt' (by norm_num)).mpr (by linarith)

theorem allDense_two_twelve : AllDense 12 12 2 (closedUnion 2) :=
  allDense_two_of_overlapSuperRadius_lt (admissible_of_seven_le (by decide) (by decide))
    overlapSuperRadius_twelve_lt_two

end TDCSG.Supercritical
