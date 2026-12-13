/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameChain
import TDCSG.CriticalRadius.FrameBall
import TDCSG.CriticalRadius.OrbitQuotient
import TDCSG.CriticalRadius.CountClasses
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Chains with a fixed factor at the critical radius

Pair each critical seed with an `n`th root of unity. Frames multiply this coordinate,
and jumps leave it fixed. The quotient by frame limits above a fixed larger radius is
compact Hausdorff and countable. Its clopen sets detect all pairs that cannot be joined
by arbitrarily fine chains with the prescribed factor.
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {S t δ : ℝ} {x y α : ℂ}

namespace FrameQuotient

private abbrev Seed (n : ℕ) :=
  {z : ℂ // (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite}

private abbrev Phase (n : ℕ) := {a : ℂ // a ^ n = 1}

private abbrev Lift (n : ℕ) := Seed n × Phase n

/-- Reversing every word swaps the coordinates of the graph and inverts the factor. -/
private theorem reverse (hn : n ≠ 0) (h : ∀ t > S, y ∈ closure (frameEndpoints n t x α)) :
    ∀ t > S, x ∈ closure (frameEndpoints n t y α⁻¹) := by
  rw [forall_gt_mem_closure_frameEndpoints_iff_mem_closure_graph hn] at h ⊢
  intro t ht
  have hm : MapsTo Prod.swap {p : ℂ × ℂ | p.2 ∈ frameEndpoints n t p.1 α}
      {p : ℂ × ℂ | p.2 ∈ frameEndpoints n t p.1 α⁻¹} :=
    fun _ hp ↦ mem_frameEndpoints_symm hn hp
  exact hm.closure continuous_swap (h t ht)

/-- The lifted relation records the change of phase from the initial to the final seed. -/
private def rel (hn : n ≠ 0) (S : ℝ) : Setoid (Lift n) where
  r p q := ∃ a : Phase n, q.2.val = a.val * p.2.val ∧
    ∀ t > S, q.1.val ∈ closure (frameEndpoints n t p.1.val a.val)
  iseqv := by
    constructor
    · exact fun p ↦ ⟨⟨1, one_pow _⟩, (one_mul _).symm,
        fun _ _ ↦ subset_closure (mem_frameEndpoints_self _ _ _)⟩
    · rintro p q ⟨a, ha, h⟩
      have hne := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one a.2 hn).trans_ne one_ne_zero)
      refine ⟨⟨a.val⁻¹, by rw [inv_pow, a.2, inv_one]⟩, ?_, reverse hn h⟩
      rw [ha, inv_mul_cancel_left₀ hne]
    · rintro p q r ⟨a, ha, h⟩ ⟨b, hb, h'⟩
      refine ⟨⟨b.val * a.val, by rw [mul_pow, a.2, b.2, one_mul]⟩, ?_, fun t ht ↦ ?_⟩
      · rw [hb, ha, mul_assoc]
      obtain ⟨u, hu, hut⟩ := exists_between ht
      exact mem_closure_frameEndpoints_trans (h t ht) (h' u hu) hut

private theorem closed (hn : n ≠ 0) (S : ℝ) :
    IsClosed {z : Lift n × Lift n | rel hn S z.1 z.2} := by
  have : Finite (Phase n) := (finite_setOf_pow_eq_one hn).to_subtype
  let A (a : Phase n) := {z : Lift n × Lift n | z.2.2.val = a.val * z.1.2.val} ∩
    {z : Lift n × Lift n | ∀ t > S, z.2.1.val ∈ closure (frameEndpoints n t z.1.1.val a.val)}
  have he : {z : Lift n × Lift n | rel hn S z.1 z.2} = ⋃ a, A a := by
    ext z
    rw [mem_iUnion]
    rfl
  rw [he]
  apply isClosed_iUnion_of_finite
  intro a
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ?_
  exact (isClosed_larger_frameEndpoints hn S a.val).preimage
    (f := fun z : Lift n × Lift n ↦ (z.1.1.val, z.2.1.val)) (by fun_prop)

/-- Equivalent unlabelled seeds give the same finite set of lifted classes. -/
private theorem countable (hn : n ≠ 0) (hS : criticalRadius n < S) :
    Countable (Quotient (rel hn S)) := by
  have : Finite (Phase n) := (finite_setOf_pow_eq_one hn).to_subtype
  let f (p : Seed n) := Set.range fun a : Phase n ↦ Quotient.mk (rel hn S) (p, a)
  have hsub (p q : Seed n) (h : ∀ t > S, q.val ∈ closure (orbit n n t t p.val)) :
      f p ⊆ f q := by
    obtain ⟨a, ha, hframe⟩ := exists_factor_of_forall_gt_mem_closure_orbit hn h
    refine range_subset_iff.mpr fun b ↦ ?_
    exact ⟨⟨a * b.val, by rw [mul_pow, ha, b.2, one_mul]⟩,
      Eq.symm (Quotient.sound (s := rel hn S) ⟨⟨a, ha⟩, rfl, hframe⟩)⟩
  have hcount : (Set.range f).Countable := by
    refine countable_image_of_constant_on_larger_orbit_closures hS f fun p q h ↦
      (hsub p q h).antisymm (hsub q p fun t ht ↦ ?_)
    obtain ⟨u, hu, hut⟩ := exists_between ht
    exact mem_closure_orbit_symm_of_lt hn hut (h u hu)
  have hu := hcount.sUnion (by rintro _ ⟨p, rfl⟩; exact countable_range _)
  apply countable_univ_iff.mp
  refine hu.mono fun c _ ↦ ?_
  obtain ⟨⟨p, a⟩, rfl⟩ := Quotient.mk_surjective c
  exact mem_sUnion.mpr ⟨f p, mem_range_self p, a, rfl⟩

private def advance (h : FrameChain n (criticalRadius n) δ x y α) (a : Phase n) : Phase n :=
  ⟨α * a.val, by rw [mul_pow, h.pow_eq_one, a.2, one_mul]⟩

/-- Each sufficiently short jump stays on the same side of a clopen separator in the
lifted space. For actual frames, this follows from saturation. -/
private theorem mem_of_frameChain (hn : n ≠ 0) (hS : criticalRadius n < S) {U : Set (Lift n)}
    (hsat : ∀ p q, rel hn S p q → p ∈ U → q ∈ U)
    (hjump : ∀ p q : Lift n, dist p q < δ → p ∈ U → q ∈ U)
    (h : FrameChain n (criticalRadius n) δ x y α) (a : Phase n)
    (hp : (⟨x, h.infinite_left⟩, a) ∈ U) : (⟨y, h.infinite_right⟩, advance h a) ∈ U := by
  induction h generalizing a with
  | refl hx => simpa only [advance, one_mul] using hp
  | @frame x y b hx hy =>
    apply hsat _ _ _ hp
    refine ⟨⟨b, pow_eq_one_of_mem_frameEndpoints hn hy⟩, rfl, ?_⟩
    obtain ⟨w, hw, hg⟩ := hy
    exact fun t ht ↦ subset_closure ⟨w, hw.mono (hS.trans ht).le, hg⟩
  | @jump x y hx hy hd =>
    have hdist : dist ((⟨x, hx⟩, a) : Lift n) (⟨y, hy⟩, a) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hd
    simpa only [advance, one_mul] using hjump _ _ hdist hp
  | trans h h' ih ih' =>
    simpa only [advance, mul_assoc] using ih' _ (ih _ hp)

end FrameQuotient

open FrameQuotient in
/-- Arbitrarily fine chains with a prescribed factor at the critical radius can be
approximated by words with that same factor at every larger radius. -/
theorem mem_closure_frameEndpoints_of_forall_pos_frameChain
    (h : ∀ ε > 0, FrameChain n (criticalRadius n) ε x y α) (ht : criticalRadius n < t) :
    y ∈ closure (frameEndpoints n t x α) := by
  have h₁ := h 1 one_pos
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit h₁.infinite_left⟩
  obtain ⟨S, hS, hSt⟩ := exists_between ht
  have : CompactSpace (Seed n) := isCompact_iff_compactSpace.mp (isCompact_setOf_infinite_orbit n _)
  have : Finite (Phase n) := (finite_setOf_pow_eq_one hn).to_subtype
  have : T2Space (Quotient (rel hn S)) := t2Space_quotient_of_isClosed _ (closed hn S)
  have : Countable (Quotient (rel hn S)) := FrameQuotient.countable hn hS
  let p : Lift n := (⟨x, h₁.infinite_left⟩, ⟨1, one_pow _⟩)
  let q : Lift n := (⟨y, h₁.infinite_right⟩, ⟨α, h₁.pow_eq_one⟩)
  let π := Quotient.mk (rel hn S)
  suffices he : π p = π q by
    obtain ⟨a, ha, hframe⟩ := Quotient.exact he
    change α = a.val * 1 at ha
    rw [ha, mul_one]
    exact hframe t hSt
  by_contra hne
  obtain ⟨V, hV, hp, hq⟩ := exists_isClopen_of_totally_separated hne
  let U := π ⁻¹' V
  have hU : IsClopen U := hV.preimage continuous_quotient_mk'
  obtain ⟨δ, hδ, hdis⟩ := disjoint_compl_right.exists_thickenings
    hU.isClosed.isCompact hU.compl.isClosed
  have hjump (a b : Lift n) (hd : dist a b < δ) (ha : a ∈ U) : b ∈ U := by
    by_contra hb
    exact disjoint_left.mp hdis (self_subset_thickening hδ _ ha)
      (mem_thickening_iff.mpr ⟨_, hb, hd⟩)
  have hsat (a b : Lift n) (hab : rel hn S a b) (ha : a ∈ U) : b ∈ U := by
    change π b ∈ V
    rwa [show π b = π a from (Quotient.sound hab).symm]
  apply hq
  have hm := mem_of_frameChain hn hS hsat hjump (h δ hδ) p.2 hp
  change q ∈ U
  simpa only [advance, p, q, mul_one] using hm

end TDCSG.CriticalRadius

end
