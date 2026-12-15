/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.FiniteCutZero
public import TDCSG.Supercritical.FiveEndpoint
public import TDCSG.Physics.SingleSeed
import TDCSG.CriticalRadius.FrameBall
import TDCSG.Family.FiveFrameReturn

/-! # Descent in the enlarged fivefold strict orbit closures -/

@[expose] public section

open Metric Set TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

variable {r s : ℝ} {x y : ℂ}

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

/-- Points approximated by strict fivefold moves after every positive enlargement. -/
noncomputable def enlargedOrbitClosure (r : ℝ) (x : ℂ) : Set ℂ :=
  ⋂ s > r, closure (strictOrbit 5 s x)

theorem mem_enlargedOrbitClosure :
    y ∈ enlargedOrbitClosure r x ↔ ∀ s > r, y ∈ closure (strictOrbit 5 s x) := by
  simp [enlargedOrbitClosure]

theorem mem_enlargedOrbitClosure_self (r : ℝ) (x : ℂ) :
    x ∈ enlargedOrbitClosure r x :=
  mem_enlargedOrbitClosure.mpr fun _ _ ↦ subset_closure (mem_strictOrbit_self ..)

theorem isClosed_enlargedOrbitClosure (r : ℝ) (x : ℂ) :
    IsClosed (enlargedOrbitClosure r x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

theorem enlargedOrbitClosure_mono (h : r ≤ s) :
    enlargedOrbitClosure r x ⊆ enlargedOrbitClosure s x :=
  fun _ hy ↦ mem_enlargedOrbitClosure.mpr fun _ ht ↦
    mem_enlargedOrbitClosure.mp hy _ (h.trans_lt ht)

theorem orbit_subset_enlargedOrbitClosure :
    orbit 5 5 r r x ⊆ enlargedOrbitClosure r x :=
  fun _ h ↦ mem_enlargedOrbitClosure.mpr fun _ hs ↦ subset_closure ⟨r, hs, h⟩

theorem isCompact_enlargedOrbitClosure (hx : T x ≤ r) :
    IsCompact (enlargedOrbitClosure r x) := by
  have hx' : x ∈ closedUnion (r + 1) :=
    setOf_infinite_orbit_subset_diskUnion 5 _
      ((infinite_orbit_iff_seedThreshold_le five_radii).2
        (hx.trans (le_add_of_nonneg_right zero_le_one)))
  exact ((isCompact_closedBall _ _).union (isCompact_closedBall _ _) :
    IsCompact (closedUnion (r + 1))).of_isClosed_subset
      (isClosed_enlargedOrbitClosure r x) fun _ hy ↦
        closure_orbit_subset_closedUnion hx' (closure_mono (strictOrbit_subset_orbit ..)
          (mem_enlargedOrbitClosure.mp hy _ (lt_add_one r)))

theorem seedThreshold_le_of_mem_enlargedOrbitClosure (hx : T x ≤ r)
    (hy : y ∈ enlargedOrbitClosure r x) : T y ≤ r := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  apply closure_minimal (s := strictOrbit 5 s x) (t := {z | T z ≤ s}) _ _
    (mem_enlargedOrbitClosure.mp hy s hs)
  · intro z hz
    change T z ≤ s
    rw [← infinite_orbit_iff_seedThreshold_le five_radii,
      orbit_eq_of_mem (strictOrbit_subset_orbit _ _ _ hz)]
    exact (infinite_orbit_iff_seedThreshold_le five_radii).mpr (hx.trans hs.le)
  · exact isClosed_le (lipschitzWith_seedThreshold five_radii).continuous continuous_const

/-- Points of one enlarged closure share all the strict orbit closures at larger radii. -/
theorem closure_strictOrbit_eq_of_mem_enlargedOrbitClosure
    (hy : y ∈ enlargedOrbitClosure r x) (hs : r < s) :
    closure (strictOrbit 5 s y) = closure (strictOrbit 5 s x) := by
  obtain ⟨t, hrt, hts⟩ := exists_between hs
  exact closure_strictOrbit_eq_of_mem_closure_orbit (by decide) hts
    (closure_mono (strictOrbit_subset_orbit ..) (mem_enlargedOrbitClosure.mp hy t hrt))

theorem enlargedOrbitClosure_eq_of_mem (hy : y ∈ enlargedOrbitClosure r x) :
    enlargedOrbitClosure r y = enlargedOrbitClosure r x := by
  ext z
  simp only [mem_enlargedOrbitClosure]
  exact forall_congr' fun s ↦ forall_congr' fun hs ↦ by
    rw [closure_strictOrbit_eq_of_mem_enlargedOrbitClosure hy hs]

theorem enlargedOrbitClosure_seed_subset_of_mem (hx : T x ≤ r)
    (hy : y ∈ enlargedOrbitClosure r x) :
    enlargedOrbitClosure (T y) y ⊆ enlargedOrbitClosure r x :=
  (enlargedOrbitClosure_mono (seedThreshold_le_of_mem_enlargedOrbitClosure hx hy)).trans
    (enlargedOrbitClosure_eq_of_mem hy).subset

theorem exists_min_norm_enlargedOrbitClosure (hx : T x ≤ r) :
    ∃ y ∈ enlargedOrbitClosure r x, ∀ z ∈ enlargedOrbitClosure r x, ‖y‖ ≤ ‖z‖ :=
  (isCompact_enlargedOrbitClosure hx).exists_isMinOn
    ⟨x, mem_enlargedOrbitClosure_self r x⟩ continuous_norm.continuousOn

/-- The finite-cut question is equivalent to finding one strict decrease of norm at
every nonzero seed, using limits of paths under arbitrarily small enlargements. -/
theorem exact_five_iff_descent :
    Exact 5 ↔ ∀ x : ℂ, x ≠ 0 →
      ∃ y ∈ enlargedOrbitClosure (T x) x, ‖y‖ < ‖x‖ := by
  rw [exact_five_iff]
  constructor
  · intro h z hz
    exact ⟨0, mem_enlargedOrbitClosure.mpr fun s hs ↦
      h z _ s hs (infinite_orbit_seedThreshold five_radii z), by simpa using norm_pos_iff.mpr hz⟩
  · intro h z r s hrs hinf
    have ht := (infinite_orbit_iff_seedThreshold_le five_radii).mp hinf
    obtain ⟨y, hy, hmin⟩ := exists_min_norm_enlargedOrbitClosure ht
    have he : y = 0 := by
      by_contra hne
      obtain ⟨a, ha, hlt⟩ := h y hne
      exact hlt.not_ge (hmin a (enlargedOrbitClosure_seed_subset_of_mem ht hy ha))
    exact mem_enlargedOrbitClosure.mp (he ▸ hy) s hrs

/-- A uniform bound on the norm of an endpoint at every enlarged radius survives the
intersection of the strict orbit closures. -/
theorem exists_mem_enlargedOrbitClosure_of_forall_exists_norm_le {η : ℝ}
    (h : ∀ s > r, ∃ y ∈ strictOrbit 5 s x, ‖y‖ ≤ η) :
    ∃ y ∈ enlargedOrbitClosure r x, ‖y‖ ≤ η := by
  let A (s : Ioi r) := closedBall (0 : ℂ) η ∩ closure (strictOrbit 5 s x)
  let : Nonempty (Ioi r) := ⟨⟨r + 1, lt_add_one r⟩⟩
  have hA (a b : Ioi r) (hab : a.val ≤ b.val) : A a ⊆ A b := by
    apply inter_subset_inter_right
    exact closure_mono (fun _ ⟨t, ht, hy⟩ ↦ ⟨t, ht.trans_le hab, hy⟩)
  have hd : Directed (· ⊇ ·) A := by
    intro a b
    let c : Ioi r := ⟨min a.val b.val, lt_min a.property b.property⟩
    exact ⟨c, hA c a (min_le_left ..), hA c b (min_le_right ..)⟩
  have hn (s : Ioi r) : (A s).Nonempty := by
    obtain ⟨y, hy, hnorm⟩ := h s s.property
    exact ⟨y, by simpa [mem_closedBall] using hnorm, subset_closure hy⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    A hd hn (fun _ ↦ (isCompact_closedBall _ _).inter_right isClosed_closure)
      (fun _ ↦ isClosed_closedBall.inter isClosed_closure)
  have hyA (s : Ioi r) := mem_iInter.mp hy s
  exact ⟨y, mem_enlargedOrbitClosure.mpr fun s hs ↦ (hyA ⟨s, hs⟩).2,
    by simpa [mem_closedBall] using (hyA ⟨r + 1, lt_add_one r⟩).1⟩

/-- A single decrease in the enlarged closure is equivalent to a radius-independent,
positive decrease by strict words at all enlarged radii. -/
theorem exact_five_iff_uniform_descent :
    Exact 5 ↔ ∀ x : ℂ, x ≠ 0 → ∃ η < ‖x‖,
      ∀ s > T x, ∃ y ∈ strictOrbit 5 s x, ‖y‖ ≤ η := by
  rw [exact_five_iff_descent]
  constructor
  · intro h x hx
    obtain ⟨y, hy, hlt⟩ := h x hx
    obtain ⟨η, hyη, hηx⟩ := exists_between hlt
    refine ⟨η, hηx, fun s hs ↦ ?_⟩
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp
      (mem_enlargedOrbitClosure.mp hy s hs) (η - ‖y‖) (sub_pos.mpr hyη)
    have ht := dist_triangle z y 0
    rw [dist_zero_right, dist_zero_right, dist_comm z y] at ht
    exact ⟨z, hz, by linarith⟩
  · intro h x hx
    obtain ⟨η, hη, hw⟩ := h x hx
    obtain ⟨y, hy, hn⟩ := exists_mem_enlargedOrbitClosure_of_forall_exists_norm_le hw
    exact ⟨y, hy, hn.trans_lt hη⟩

/-- An obstruction may be taken at the least infinite radius of its own seed. -/
theorem not_exact_five_iff_min_norm :
    ¬ Exact 5 ↔ ∃ x : ℂ, x ≠ 0 ∧
      ∀ y ∈ enlargedOrbitClosure (T x) x, ‖x‖ ≤ ‖y‖ := by
  rw [exact_five_iff_descent]
  push Not
  rfl

private theorem criticalRadius_le_seedThreshold (x : ℂ) : R ≤ T x :=
  (isLeast_seedThreshold five_radii).2 (mem_range_self x)

local notation "E" => Five.Cyc.embed Five.pointE

/-- Every seed in the increment tube around the critical chord shares the strict orbit
closure of zero. -/
theorem closure_strictOrbit_eq_zero_of_dist_chord_lt {p : ℂ}
    (hp : p ∈ segment ℝ (-E) E) (hx : dist x p < r - R) :
    closure (strictOrbit 5 r x) = closure (strictOrbit 5 r 0) := by
  have hbase : ∀ t > R, HasSmallFrameBasis 5 t (-E) :=
    fun _ ht ↦ five_neg_pointE_hasSmallFrameBasis.mono ht.le
  have hchord {z : ℂ} (hz : z ∈ segment ℝ (-E) E) (t : ℝ) (ht : R < t) :
      z ∈ closure (orbit 5 5 t t (-E)) :=
    closure_mono ((frameEndpoints_subset_orbit (by decide : 5 ≠ 0)).trans
      (orbit_mono 5 5 ht.le ht.le _)) (five_chord_subset_closure_frameEndpoints (.inl rfl) hz)
  have hzero : (0 : ℂ) ∈ segment ℝ (-E) E :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  have hr : R < r := by linarith [dist_nonneg (x := x) (y := p)]
  rw [closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis (by decide) hbase (hchord hp) hx]
  exact (closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis (by decide) hbase (hchord hzero)
    (by simpa using sub_pos.mpr hr)).symm

/-- The increment tube can be based at any point of the enlarged critical closure of zero. -/
theorem closure_strictOrbit_eq_zero_of_dist_enlargedOrbitClosure_lt {p : ℂ}
    (hp : p ∈ enlargedOrbitClosure R 0) (hx : dist x p < r - R) :
    closure (strictOrbit 5 r x) = closure (strictOrbit 5 r 0) := by
  have hE : -E ∈ enlargedOrbitClosure R 0 := by
    apply (closure_minimal orbit_subset_enlargedOrbitClosure (isClosed_enlargedOrbitClosure R 0))
    exact closure_mono (frameEndpoints_subset_orbit (by decide : 5 ≠ 0))
      Five.neg_pointE_mem_closure_frameEndpoints_zero
  have hbase : ∀ t > R, HasSmallFrameBasis 5 t (-E) :=
    fun _ ht ↦ five_neg_pointE_hasSmallFrameBasis.mono ht.le
  have hmem (t : ℝ) (ht : R < t) : p ∈ closure (orbit 5 5 t t (-E)) := by
    apply closure_mono (strictOrbit_subset_orbit ..)
    rw [closure_strictOrbit_eq_of_mem_enlargedOrbitClosure hE ht]
    exact mem_enlargedOrbitClosure.mp hp t ht
  have hr : R < r := by linarith [dist_nonneg (x := x) (y := p)]
  rw [closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis (by decide) hbase hmem hx,
    closure_strictOrbit_eq_of_mem_enlargedOrbitClosure hE hr]

/-- Two enlarged closures that meet within the radius increment share the zero closure. -/
theorem zero_mem_enlargedOrbitClosure_of_dist_le {p : ℂ}
    (hp : p ∈ enlargedOrbitClosure R 0) (hy : y ∈ enlargedOrbitClosure r x)
    (h : dist y p ≤ r - R) : 0 ∈ enlargedOrbitClosure r x := by
  apply mem_enlargedOrbitClosure.mpr
  intro s hs
  rw [← closure_strictOrbit_eq_of_mem_enlargedOrbitClosure hy hs,
    closure_strictOrbit_eq_zero_of_dist_enlargedOrbitClosure_lt hp
      (show dist y p < s - R by linarith)]
  exact subset_closure (mem_strictOrbit_self ..)

/-- A strict path into the increment tube around the critical chord suffices for
the strict orbit to approximate zero. -/
theorem zero_mem_closure_of_mem_strictOrbit_near_chord {p : ℂ}
    (hp : p ∈ segment ℝ (-E) E) (hy : y ∈ strictOrbit 5 r x) (hd : dist y p < r - R) :
    0 ∈ closure (strictOrbit 5 r x) := by
  rw [← strictOrbit_eq_of_mem hy, closure_strictOrbit_eq_zero_of_dist_chord_lt hp hd]
  exact subset_closure (mem_strictOrbit_self ..)

theorem zero_mem_enlargedOrbitClosure_of_norm_le (hy : y ∈ enlargedOrbitClosure r x)
    (h : ‖y‖ ≤ r - R) : 0 ∈ enlargedOrbitClosure r x :=
  zero_mem_enlargedOrbitClosure_of_dist_le (mem_enlargedOrbitClosure_self R 0) hy
    (by simpa using h)

private theorem seedThreshold_le_radius_add_norm (x : ℂ) : T x ≤ R + ‖x‖ :=
  (infinite_orbit_iff_seedThreshold_le five_radii).mp (by
    simpa using infinite_orbit_add_dist five_critical_coexistence.1 x)

private theorem globalWord_mem_strictOrbit {w : List Letter} (hw : (disks 5).price w x < r) :
    globalWord 5 w x ∈ strictOrbit 5 r x := by
  have hr := ((disks 5).price_nonneg w x).trans_lt hw
  apply (mem_strictOrbit_iff_endpoint_lt (by decide) hr).mpr
  exact (disks 5).endpoint_lt_iff.mpr ⟨w, congrFun (run_disks 5 w) x,
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr hw⟩

/-- The price of entering the central increment ball always bounds the threshold
from above, even before proving that every infinite orbit enters it. -/
theorem seedThreshold_le_max_price_radius_norm (w : List Letter) :
    T x ≤ max ((disks 5).price w x) (R + ‖globalWord 5 w x‖) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro s hs
  obtain ⟨hprice, hnorm⟩ := max_lt_iff.mp hs
  have hy := globalWord_mem_strictOrbit hprice
  rw [← infinite_orbit_iff_seedThreshold_le five_radii,
    ← orbit_eq_of_mem (strictOrbit_subset_orbit _ _ _ hy),
    infinite_orbit_iff_seedThreshold_le five_radii]
  exact (seedThreshold_le_radius_add_norm _).trans hnorm.le

/-- The threshold formula at one seed is equivalent to approach to zero at every
strict enlargement of that seed's threshold. -/
theorem seedThreshold_eq_iInf_iff :
    T x = (⨅ w : List Letter, max ((disks 5).price w x) (R + ‖globalWord 5 w x‖)) ↔
      0 ∈ enlargedOrbitClosure (T x) x := by
  have hbelow : BddBelow (range fun w : List Letter ↦
      max ((disks 5).price w x) (R + ‖globalWord 5 w x‖)) :=
    ⟨T x, by rintro _ ⟨w, rfl⟩; exact seedThreshold_le_max_price_radius_norm w⟩
  have hzero : (0 : ℂ) ∈ segment ℝ (-E) E :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
  constructor
  · intro he
    refine mem_enlargedOrbitClosure.mpr fun s hs ↦ ?_
    obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (he ▸ hs)
    obtain ⟨hprice, hnorm⟩ := max_lt_iff.mp hw
    exact zero_mem_closure_of_mem_strictOrbit_near_chord hzero (globalWord_mem_strictOrbit hprice)
      (by rw [dist_zero_right]; linarith)
  · intro h
    refine (le_ciInf fun w ↦ seedThreshold_le_max_price_radius_norm w).antisymm ?_
    apply le_of_forall_gt_imp_ge_of_dense
    intro s hs
    have hRs := (criticalRadius_le_seedThreshold x).trans_lt hs
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp
      (mem_enlargedOrbitClosure.mp h s hs) (s - R) (sub_pos.mpr hRs)
    have hsp : 0 < s := (zero_le_one.trans (one_le_criticalRadius five_radii)).trans_lt hRs
    obtain ⟨w, he, hw⟩ := (disks 5).endpoint_lt_iff.mp
      ((mem_strictOrbit_iff_endpoint_lt (by decide) hsp).mp hy)
    rw [run_disks] at he
    rw [dist_zero_left, ← he] at hdist
    exact (ciInf_le hbelow w).trans ((max_lt
      ((ENNReal.ofReal_lt_ofReal_iff hsp).mp hw) (by linarith)).le)

/-- Exactness is equivalent to the seed formula at all seeds. -/
theorem exact_five_iff_seedThreshold_eq_iInf :
    Exact 5 ↔ ∀ x : ℂ,
      T x = ⨅ w : List Letter, max ((disks 5).price w x) (R + ‖globalWord 5 w x‖) := by
  simp only [seedThreshold_eq_iInf_iff, exact_five_iff, mem_enlargedOrbitClosure]
  constructor
  · exact fun h x s hs ↦ h x _ s hs (infinite_orbit_seedThreshold five_radii x)
  · exact fun h x r s hrs hr ↦
      h x s (((infinite_orbit_iff_seedThreshold_le five_radii).mp hr).trans_lt hrs)

/-- At and above the necklace radius every infinite orbit reaches the zero closure. -/
theorem zero_mem_enlargedOrbitClosure_of_necklace_le (hx : T x ≤ r)
    (hr : necklaceRadius 5 ≤ r) : 0 ∈ enlargedOrbitClosure r x := by
  refine mem_enlargedOrbitClosure.mpr fun s hs ↦ ?_
  have hx' : x ∈ closedUnion r :=
    setOf_infinite_orbit_subset_diskUnion 5 _
      ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hx)
  have hz : (0 : ℂ) ∈ closedUnion r := by
    left
    simpa [leftDisk, leftCenter] using
      (by linarith [two_lt_necklaceRadius_five] : 1 ≤ r)
  have hd := (allDense_necklaceRadius_five.mono_radius five_admissible.left_le
    five_admissible.right_le five_admissible.orders two_lt_necklaceRadius_five.le hr).2 x hx' hz
  have hsub : orbit 5 5 r r x ⊆ strictOrbit 5 s x := fun _ hy ↦ ⟨r, hs, hy⟩
  exact closure_mono hsub hd

end TDCSG.Walls.FiniteCut
