/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutUpper
public import TDCSG.Continuation.AttainmentTen
import TDCSG.Supercritical.AnnulusStrict
import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.Supercritical.OverlapMono

/-!
# A jump in the optimal tenfold budget

Between the overlap threshold and two, the strict orbit of a first contact can
be an entire regular polygon. At two the only finite strict orbits are singletons.
-/

public section

open Set Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Supercritical
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

variable {n N : ℕ} {r : ℝ} {x y : ℂ}

/-- A finite strict orbit entering an infinite closed orbit can be forced as the
least barrier. Choose the target in an infinite strict component of the same orbit. -/
theorem size_le_of_contact (hn : n ≠ 0) (hr : 0 < r) (h : Certified n r N)
    (hx : x ∈ diskBoundary r) (hi : (orbit n n r r x).Infinite)
    (hf : (strictOrbit n r x).Finite) : (strictOrbit n r x).ncard ≤ N := by
  obtain ⟨y, ⟨hy, _⟩, hi'⟩ := exists_infinite_strictOrbit_of_infinite_orbit hn hx hi
  have he := endpoint_eq_of_mem hn hr hy fun hm ↦ hi' ((strictOrbit_eq_of_mem hm).symm ▸ hf)
  rcases (h x y he).2 with hx' | hy'
  · exact ((within_iff hn hr).mp hx').2
  · exact (hi' (((fence_iff hn hr).mp ((within_iff hn hr).mp hy').1).1)).elim

/-- A radial first contact forces the whole polygon, even at the overlap threshold. -/
theorem order_le_of_certified (h : Admissible n n) (hu : overlapSuperRadius n n ≤ r)
    (hr : r < 2) (hc : Certified n r N) : n ≤ N := by
  have hn : n ≠ 0 := by linarith [h.left_le]
  have hr' := (one_lt_firstRadius h).trans_le ((firstRadius_le_overlapSuperRadius h).trans hu)
  let p : ℂ := 1 - r
  have hl : dist p leftCenter = 2 - r := by
    rw [dist_eq_norm, leftCenter, show p - -1 = ((2 - r : ℝ) : ℂ) by unfold p; push_cast; ring,
      Complex.norm_of_nonneg (by linarith)]
  have hd : dist p rightCenter = r := by
    rw [dist_eq_norm, rightCenter, show p - 1 = -(r : ℂ) by unfold p; ring,
      norm_neg, Complex.norm_of_nonneg (by linarith)]
  have hp : p ∈ overlap r :=
    ⟨mem_closedBall.mpr (by linarith), mem_closedBall.mpr hd.le⟩
  have hi := ((allInfinite_overlap_iff h).mpr hu).2 p hp
  have hf : (strictOrbit n r p).Finite := by
    apply (finite_rotOrbit n leftCenter p).subset
    refine strictOrbit_subset_of_rotation hn ?_ (mem_rotOrbit_self _ _ _)
    rintro z hz _ (rfl | rfl) hm
    · exact rotation_mem_rotOrbit hz
    · have hdist : dist leftCenter rightCenter = 2 := by
        norm_num [dist_eq_norm, leftCenter, rightCenter, show (-1 : ℂ) - 1 = -2 by norm_num]
      have he := (dist_of_mem_rotOrbit hz).trans hl
      linarith [dist_triangle_left leftCenter rightCenter z, mem_ball.mp hm]
  have hb := size_le_of_contact hn (by linarith) hc (Or.inr (mem_sphere.mpr hd)) hi hf
  apply le_trans _ hb
  apply le_ncard_of_inj_on_range (fun i ↦ (rotation n leftCenter)^[i] p) _ _ hf
  · intro i hi
    induction i with
    | zero => exact mem_strictOrbit_self _ _ _
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← strictOrbit_eq_of_mem (ih (by omega))]
      apply rotation_mem_strictOrbit_of_mem_ball (by simp)
      have he := dist_of_mem_rotOrbit (show (rotation n leftCenter)^[i] p ∈
        rotOrbit n leftCenter p from ⟨i, rfl⟩)
      exact mem_ball.mpr (by linarith)
  · intro i hi j hj he
    have hp' : p ≠ leftCenter := dist_pos.mp (by linarith)
    rw [iterate_rotation, iterate_rotation] at he
    exact (isPrimitiveRoot_factor hn).pow_inj hi hj
      (mul_right_cancel₀ (sub_ne_zero.mpr hp') (add_left_cancel he))

/-- Above the overlap threshold every finite strict orbit lies on a single polygon. -/
theorem ncard_le_order (h : Admissible n n) (hu : overlapSuperRadius n n < r)
    (hf : (strictOrbit n r x).Finite) : (strictOrbit n r x).ncard ≤ n := by
  have hn : n ≠ 0 := by linarith [h.left_le]
  have ha (s : ℝ) (hs : s < r) : x ∉ activeCore n n s :=
    fun hx ↦ (Annulus.infinite_smaller_iff h hu).mpr ⟨s, hs, hx⟩ hf
  have ho : ∃ c, strictOrbit n r x ⊆ rotOrbit n c x := by
    by_cases hl : dist x leftCenter < r
    · refine ⟨leftCenter, ?_⟩
      rintro z ⟨s, hs, hz⟩
      rw [orbit_eq_of_notMem_activeCore (ha s hs)] at hz
      rcases hz with ((rfl | ⟨_, hz⟩) | ⟨hR, _⟩)
      · exact mem_rotOrbit_self ..
      · exact hz
      · exact (ha _ (max_lt hl hs) (overlap_subset_activeCore _ _ _
          ⟨mem_closedBall.mpr (le_max_left _ _),
            closedBall_subset_closedBall (le_max_right _ _) hR⟩)).elim
    · refine ⟨rightCenter, ?_⟩
      rintro z ⟨s, hs, hz⟩
      rw [orbit_eq_of_notMem_activeCore (ha s hs)] at hz
      rcases hz with ((rfl | ⟨hL, _⟩) | ⟨_, hz⟩)
      · exact mem_rotOrbit_self ..
      · exact (hl ((mem_closedBall.mp hL).trans_lt hs)).elim
      · exact hz
  obtain ⟨c, hc⟩ := ho
  let f (i : ℕ) := (rotation n c)^[i] x
  have hsub : rotOrbit n c x ⊆ f '' (↑(Finset.range n) : Set ℕ) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨j % n, Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)), ?_⟩
    change (rotation n c)^[j % n] x = (rotation n c)^[j] x
    conv_rhs => rw [← Nat.mod_add_div j n]
    rw [Function.iterate_add_apply, Function.iterate_mul, iterate_rotation_self hn,
      Function.iterate_id]
    rfl
  refine (ncard_le_ncard (hc.trans hsub)).trans ((ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [ncard_coe_finset, Finset.card_range]

private theorem core_mono {s : ℝ} (hs : s ≤ r) : activeCore n n s ⊆ activeCore n n r := by
  rintro z ⟨a, ⟨ha, hb⟩, hz⟩
  exact ⟨a, ⟨closedBall_subset_closedBall hs ha, closedBall_subset_closedBall hs hb⟩, hz⟩

local notation "U" => overlapSuperRadius 10 10

private theorem ten : Admissible 10 10 := admissible_of_seven_le (by decide) (by decide)

private theorem ten_finite (hu : U < r) (he : (disks 10).endpoint x y = ENNReal.ofReal r) :
    (strictOrbit 10 r x).Finite ∨ (strictOrbit 10 r y).Finite := by
  have hr : 0 < r := by linarith [one_lt_firstRadius ten, firstRadius_le_overlapSuperRadius ten]
  obtain ⟨w, rfl⟩ := exists_globalWord he
  by_contra! h
  obtain ⟨t, ht, hx⟩ := (Annulus.infinite_smaller_iff ten hu).mp h.1
  obtain ⟨s, hs, hy⟩ := (Annulus.infinite_smaller_iff ten hu).mp h.2
  have ha := active_of_activeCore_ten (le_max_left U (max t s)) ⟨w, rfl⟩
    (core_mono (le_max_of_le_right (le_max_left _ _)) hx)
    (core_mono (le_max_of_le_right (le_max_right _ _)) hy)
  exact he.not_lt ((mem_strictOrbit_iff_endpoint_lt (by decide) hr).mp
    ⟨_, max_lt hu (max_lt ht hs), ha.mem_orbit⟩)

private theorem ten_size (hu : U < r) (hf : (strictOrbit 10 r x).Finite) :
    (strictOrbit 10 r x).ncard ≤ if r < 2 then 10 else 1 := by
  split_ifs with h
  · exact ncard_le_order ten hu hf
  have he : strictOrbit 10 r x = {x} := by
    rcases (le_of_not_gt h).eq_or_lt with h' | h'
    · subst r
      apply Annulus.smaller_two_singleton
      by_contra! hx
      have hd := closure_strictOrbit_two_of_overlapSuperRadius_lt ten hu hx.1 hx.2.1 hx.2.2
      exact not_closedUnion_subset_orbit (by norm_num : (0 : ℝ) < 2) 10 10 x
        (hd.ge.trans (hf.isClosed.closure_subset.trans (strictOrbit_subset_orbit _ _ _)))
    · apply strictOrbit_outside_openUnion (by decide)
      intro hx
      have hsmall : ∃ s < r, x ∈ closedUnion s := by
        rcases hx with hl | hr
        · exact ⟨_, mem_ball.mp hl, Or.inl (mem_closedBall.mpr le_rfl)⟩
        · exact ⟨_, mem_ball.mp hr, Or.inr (mem_closedBall.mpr le_rfl)⟩
      obtain ⟨s, hs, hx⟩ := hsmall
      apply (Annulus.infinite_smaller_iff ten hu).mpr _ hf
      refine ⟨_, max_lt h' hs, ?_⟩
      rw [activeCore_eq_closedUnion (by decide) (by decide) (le_max_left _ _)]
      exact hx.imp (fun hb ↦ closedBall_subset_closedBall (le_max_right _ _) hb)
        (fun hb ↦ closedBall_subset_closedBall (le_max_right _ _) hb)
  simp [he]

theorem word_ten (hu : U ≤ r) (he : (disks 10).endpoint x y = ENNReal.ofReal r) :
    ∃ w, (disks 10).run w x = y ∧ (disks 10).price w x = r := by
  have hr : 0 < r := by linarith [one_lt_firstRadius ten, firstRadius_le_overlapSuperRadius ten]
  apply word_of_infinite_transport (by decide) hr he
  obtain ⟨w, rfl⟩ := exists_globalWord he
  intro hx hy
  exact (active_of_activeCore_ten hu ⟨w, rfl⟩
    (by_contra fun h ↦ hx (finite_orbit_of_notMem_activeCore h))
    (by_contra fun h ↦ hy (finite_orbit_of_notMem_activeCore h))).mem_orbit

theorem certified_ten (hu : U < r) : Certified 10 r (if r < 2 then 10 else 1) := by
  have hr : 0 < r := by linarith [one_lt_firstRadius ten, firstRadius_le_overlapSuperRadius ten]
  intro x y he
  exact ⟨word_ten hu.le he, (ten_finite hu he).imp
    (fun hf ↦ within_of_small (by decide) hr he hf (ten_size hu hf))
    (fun hf ↦ within_of_small (by decide) hr (((disks 10).endpoint_comm _ _).trans he)
      hf (ten_size hu hf))⟩

theorem one_le_of_certified (h : Admissible n n) (hs : superRadius n n ≤ r)
    (hc : Certified n r N) : 1 ≤ N := by
  have hr : 0 < r := by linarith [two_le_superRadius h]
  have hn : n ≠ 0 := by linarith [h.left_le]
  let p := leftCenter - (r : ℂ)
  have hl : dist p leftCenter = r := by
    simp [p, hr.le]
  have hx : p ∉ openUnion r := by
    rintro (hL | hR)
    · exact (mem_ball.mp hL).ne hl
    · have hd : dist p rightCenter = r + 2 := by
        rw [dist_eq_norm, show p - rightCenter = -((r + 2 : ℝ) : ℂ) by
          unfold p leftCenter rightCenter; push_cast; ring, norm_neg,
          Complex.norm_of_nonneg (by linarith)]
      linarith [mem_ball.mp hR]
  have hi := ((allInfinite_closedUnion_iff h).mpr hs).2 p (Or.inl (mem_closedBall.mpr hl.le))
  have he := strictOrbit_outside_openUnion hn hx
  have hb := size_le_of_contact hn hr hc (Or.inl (mem_sphere.mpr hl)) hi
    (by rw [he]; exact finite_singleton _)
  simpa [he] using hb

/-- The sharp tenfold budget drops from ten sites to one at radius two. -/
theorem certified_ten_iff (hu : U < r) :
    Certified 10 r N ↔ (if r < 2 then 10 else 1) ≤ N := by
  refine ⟨fun h ↦ ?_, (certified_ten hu).mono⟩
  split_ifs with hr
  · exact order_le_of_certified ten hu.le hr h
  · exact one_le_of_certified ten (by
      rw [superRadius_eq_max_two_overlapSuperRadius ten]
      exact max_le (le_of_not_gt hr) hu.le) h

end TDCSG.Walls.FiniteCut
