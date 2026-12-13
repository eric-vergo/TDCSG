/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameChain
import TDCSG.CriticalRadius.CountClasses
import TDCSG.CriticalRadius.FrameBall
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Clopen separation of critical orbits

Fix a radius strictly above the critical one. Membership in the orbit closure at every
larger radius is a closed equivalence relation. On the compact set of critical seeds with
infinite orbit, the quotient is countable and Hausdorff. Clopen sets in this quotient
pull back to invariant pieces of the critical locus.
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- A closed relation on a compact Hausdorff space has a Hausdorff quotient. The quotient
map is proper, so its square maps the closed relation to a closed diagonal. -/
theorem t2Space_quotient_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2}) :
    T2Space (Quotient r) := by
  let q := Quotient.mk r
  have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
  have hclosed : IsClosedMap q := by
    intro A hA
    rw [← hq.isClosed_preimage]
    have he : q ⁻¹' (q '' A) = Prod.snd '' (Prod.fst ⁻¹' A ∩ {p : X × X | r p.1 p.2}) := by
      ext y
      constructor
      · rintro ⟨x, hx, he⟩
        exact ⟨(x, y), ⟨hx, Quotient.exact he⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
        exact ⟨x, hx, Quotient.sound hxy⟩
    rw [he]
    exact (((hA.preimage continuous_fst).inter hr).isCompact.image continuous_snd).isClosed
  have hp : IsProperMap q := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, hclosed, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [← image_singleton]
    exact ((hclosed _ isClosed_singleton).preimage hq.continuous).isCompact
  rw [t2_iff_isClosed_diagonal,
    ← image_preimage_eq (diagonal (Quotient r)) (hq.surjective.prodMap hq.surjective)]
  apply (hp.prodMap hp).isClosedMap
  change IsClosed {p : X × X | Quotient.mk r p.1 = Quotient.mk r p.2}
  simpa only [Quotient.eq] using hr

/-- In a limit of frames at decreasing radii, fixing the initial point gives the same
endpoints as allowing both points to vary. Increasing the radius by the displacement
of the initial point suffices to transport the whole frame. -/
theorem forall_gt_mem_closure_frameEndpoints_iff_mem_closure_graph {n : ℕ} (hn : n ≠ 0)
    {S : ℝ} {x y α : ℂ} :
    (∀ t > S, y ∈ closure (frameEndpoints n t x α)) ↔
      ∀ t > S, (x, y) ∈ closure {p : ℂ × ℂ | p.2 ∈ frameEndpoints n t p.1 α} := by
  constructor
  · intro h t ht
    exact (show MapsTo (Prod.mk x) (frameEndpoints n t x α)
      {p : ℂ × ℂ | p.2 ∈ frameEndpoints n t p.1 α} from fun _ ha ↦ ha).closure
        (continuous_const.prodMk continuous_id) (h t ht)
  intro h t ht
  obtain ⟨u, hu, hut⟩ := exists_between ht
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨⟨a, b⟩, hb, hd⟩ := Metric.mem_closure_iff.mp (h u hu) _
    (lt_min (sub_pos.mpr hut) (half_pos hε))
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hd
  change b ∈ frameEndpoints n u a α at hb
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hb
  refine ⟨α * x + (b - α * a), (mem_frameEndpoints_iff_reachableFrame hn).mpr ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact hf.of_dist_le hd.1.1.le
  apply (dist_triangle y b _).trans_lt
  rw [dist_comm b, dist_eq_norm (α * x + _) b, ← add_sub_assoc, sub_right_comm,
    add_sub_cancel_right,
    ← mul_sub, norm_mul, norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_frameEndpoints hn hb) hn,
    one_mul, ← dist_eq_norm]
  exact (add_lt_add hd.2.2 hd.1.2).trans_eq (add_halves _)

/-- With a prescribed linear factor, the relation of being an orbit limit at every
larger radius is closed. -/
theorem isClosed_larger_frameEndpoints {n : ℕ} (hn : n ≠ 0) (S : ℝ) (α : ℂ) :
    IsClosed {p : ℂ × ℂ | ∀ t > S, p.2 ∈ closure (frameEndpoints n t p.1 α)} := by
  simp_rw [forall_gt_mem_closure_frameEndpoints_iff_mem_closure_graph hn, Prod.mk.eta,
    ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- There are only finitely many possible linear factors. -/
theorem finite_setOf_pow_eq_one {n : ℕ} (hn : n ≠ 0) : {α : ℂ | α ^ n = 1}.Finite := by
  classical
  refine (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun α hα ↦ ?_
  exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr hα

private theorem isClosed_larger_orbit_closures {n : ℕ} (hn : n ≠ 0) (S : ℝ) :
    IsClosed {p : ℂ × ℂ | ∀ t > S, p.2 ∈ closure (orbit n n t t p.1)} := by
  let U := {α : ℂ | α ^ n = 1}
  let A (α : ℂ) := {p : ℂ × ℂ | ∀ t > S, p.2 ∈ closure (frameEndpoints n t p.1 α)}
  have he : {p : ℂ × ℂ | ∀ t > S, p.2 ∈ closure (orbit n n t t p.1)} = ⋃ α ∈ U, A α := by
    ext p
    constructor
    · intro hp
      obtain ⟨α, hα, hmem⟩ := exists_factor_of_forall_gt_mem_closure_orbit hn hp
      exact mem_iUnion₂.mpr ⟨α, hα, hmem⟩
    · intro hp
      obtain ⟨α, _, hα⟩ := mem_iUnion₂.mp hp
      exact fun t ht ↦ closure_mono (frameEndpoints_subset_orbit hn) (hα t ht)
  rw [he]
  exact (finite_setOf_pow_eq_one hn).isClosed_biUnion fun α _ ↦
    isClosed_larger_frameEndpoints hn S α

/-- Orbit limits at every radius above a fixed cutoff define an equivalence relation. -/
private theorem equivalence_larger_orbit_closures {n : ℕ} (hn : n ≠ 0) (S : ℝ) :
    Equivalence (fun x y : ℂ ↦ ∀ t > S, y ∈ closure (orbit n n t t x)) := by
  refine ⟨fun _ _ _ ↦ subset_closure (mem_orbit_self _ _ _ _ _), ?_, ?_⟩
  · intro x y h t ht
    obtain ⟨u, hu, hut⟩ := exists_between ht
    exact mem_closure_orbit_symm_of_lt hn hut (h u hu)
  · intro x y z hxy hyz t ht
    obtain ⟨u, hu, hut⟩ := exists_between ht
    apply closure_mono (strictOrbit_subset_orbit n t x)
    rw [← closure_strictOrbit_eq_of_mem_closure_orbit hn hut (hxy u hu)]
    exact closure_mono (show orbit n n u u y ⊆ strictOrbit n t y from
      fun _ hw ↦ ⟨u, hut, hw⟩) (hyz u hu)

/-- If a larger-radius orbit closure misses a second critical seed with infinite orbit,
a relatively clopen invariant subset of the critical infinite-orbit locus separates them. -/
theorem exists_clopen_separator_of_not_mem_closure_orbit {n : ℕ} {s : ℝ} {x y : ℂ}
    (hs : criticalRadius n < s) (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hy : (orbit n n (criticalRadius n) (criticalRadius n) y).Infinite)
    (h : y ∉ closure (orbit n n s s x)) :
    ∃ U : Set ℂ, IsCompact U ∧
      IsCompact ({z : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite} \ U) ∧
      x ∈ U ∧ y ∉ U ∧ ∀ z ∈ U, orbit n n (criticalRadius n) (criticalRadius n) z ⊆ U := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨S, hS, hSs⟩ := exists_between hs
  let X := {z : ℂ | (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite}
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_setOf_infinite_orbit n _)
  let r : Setoid X :=
    ⟨fun a b ↦ ∀ t > S, b.val ∈ closure (orbit n n t t a.val),
      (equivalence_larger_orbit_closures hn S).comap Subtype.val⟩
  have : T2Space (Quotient r) := t2Space_quotient_of_isClosed r <|
    (isClosed_larger_orbit_closures hn S).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have : Countable (Quotient r) := by
    have hc := countable_image_of_constant_on_larger_orbit_closures hS (Quotient.mk r)
      (fun _ _ hxy ↦ Quotient.sound hxy)
    rwa [range_quotient_mk, countable_univ_iff] at hc
  have hne : Quotient.mk r ⟨x, hx⟩ ≠ Quotient.mk r ⟨y, hy⟩ :=
    fun he ↦ h (Quotient.exact he s hSs)
  obtain ⟨V, hV, hxV, hyV⟩ := exists_isClopen_of_totally_separated hne
  let U := Quotient.mk r ⁻¹' V
  have hU : IsClopen U := hV.preimage continuous_quotient_mk'
  refine ⟨Subtype.val '' U, hU.isClosed.isCompact.image continuous_subtype_val, ?_,
    ⟨⟨x, hx⟩, hxV, rfl⟩, ?_, ?_⟩
  · rw [← image_val_compl]
    exact hU.compl.isClosed.isCompact.image continuous_subtype_val
  · intro hyU
    exact hyV (show (⟨y, hy⟩ : X) ∈ U from Subtype.val_injective.mem_set_image.mp hyU)
  · rintro _ ⟨z, hz, rfl⟩ w hw
    have hwX : w ∈ X := by
      change (orbit n n (criticalRadius n) (criticalRadius n) w).Infinite
      rw [orbit_eq_of_mem hw]
      exact z.property
    have he : Quotient.mk r z = Quotient.mk r ⟨w, hwX⟩ :=
      Quotient.sound fun t ht ↦ subset_closure
        (orbit_mono n n (hS.trans ht).le (hS.trans ht).le _ hw)
    exact ⟨⟨w, hwX⟩, (show Quotient.mk r ⟨w, hwX⟩ ∈ V from he ▸ hz), rfl⟩

end TDCSG.CriticalRadius

end
