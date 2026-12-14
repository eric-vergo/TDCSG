/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.PlanarRankLinear
public import TDCSG.CriticalRadius.PlanarRankSheets
public import TDCSG.CriticalRadius.OrbitDimensionRay
import Mathlib.Topology.GDelta.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# A rank gap for lifted disk returns

Use homeomorphisms for the sheet charts to allow both slope normalization
and subtraction of the spanning-tree offsets. We separate the recurrence
hypotheses from the bounded-return data. The latter consist of one infinite
walk and a dense set joined to a fixed starting point by the recorded steps.
-/

@[expose] public section

open Set Metric Relation Submodule Polynomial TDCSG.Supercritical
open TDCSG.CriticalRadius.FixedLens

namespace TDCSG.CriticalRadius.PlanarRank

variable {ι : Type*} {K : ι → Set ℂ} {e : ι → ℂ ≃ₜ ℂ}
  {Z D : Set ℂ} {m n N : ℕ} {R : ℝ} {σ : ℕ → ℂ → ι → ι}

/-- Merge the sheet sections after changing coordinates on each sheet. -/
def sections (K : ι → Set ℂ) (e : ι → ℂ ≃ₜ ℂ) := ⋃ i, e i '' K i

theorem compact_sections [Finite ι] (hc : ∀ i, IsCompact (K i)) :
    IsCompact (sections K e) :=
  isCompact_iUnion fun i ↦ (hc i).image (e i).continuous

theorem empty_sections [Finite ι] (hc : ∀ i, IsCompact (K i))
    (hi : ∀ i, interior (K i) = ∅) : interior (sections K e) = ∅ := by
  apply (compact_sections hc).isClosed.isNowhereDense_iff.mp
  apply IsNowhereDense.iUnion
  intro i
  rw [((hc i).image (e i).continuous).isClosed.isNowhereDense_iff, ← (e i).image_interior,
    hi, image_empty]

/-- Failure of containment in finitely many parallel affine lines.
Allowing any proper subspace includes the zero-dimensional case. -/
def Nonlinear (Z : Set ℂ) : Prop :=
  ∀ W : Submodule ℝ ℂ, W ≠ ⊤ → ∀ T : Set ℂ, T.Finite →
    ¬ Z ⊆ ⋃ t ∈ T, {z | z - t ∈ W}

/-- A finite list of adjusted return increments, a geodesic ray sampled
at core visits and finite paths retaining the terminal sheet. -/
structure Returns (Z D : Set ℂ) : Prop where
  finite : D.Finite
  ray : ∃ x : ℕ → ℂ, range x ⊆ Z ∧ (range x).Infinite ∧ ∀ i, x (i + 1) - x i ∈ D
  paths : ∃ a : ℂ, Z ⊆ closure {z ∈ Z | ReflTransGen (fun x y ↦ y - x ∈ D) a z}

/-- The finite paths, as opposed to the ray alone, justify using the
whole compact set to rule out a nondense group. -/
theorem Returns.dense (h : Returns Z D) (hc : IsCompact Z) (hl : Nonlinear Z) :
    Dense (AddSubgroup.closure D : Set ℂ) := by
  by_contra hd
  let G := AddSubgroup.closure D
  obtain ⟨a, ha⟩ := h.paths
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall a
  obtain ⟨W, T, hw, ht⟩ := parallel_of_not_dense hd r
  apply hl W hw _ (T.finite_toSet.image (fun t : G ↦ (t : ℂ) + a))
  refine ha.trans (closure_minimal ?_ (Set.Finite.isClosed_biUnion (T.finite_toSet.image _)
    (fun t _ ↦ W.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))))
  rintro z ⟨hz, hp⟩
  have hmem : z - a ∈ G := by
    clear hz
    induction hp with
    | refl => simp
    | tail _ he ih => simpa using G.add_mem (AddSubgroup.subset_closure he) ih
  obtain ⟨t, ht', hsub⟩ := ht ⟨_, hmem⟩ (by simpa [dist_eq_norm] using hr hz)
  exact mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ ht', by
    change z - ((t : ℂ) + a) ∈ W
    rw [add_comm, ← sub_sub]
    exact hsub⟩

/-- A dense cycle group of rank at most three would give a uniform
size bound contradicting the infinite walk. -/
theorem Returns.rank_of_empty (h : Returns Z D) (hc : IsCompact Z)
    (hl : Nonlinear Z) (hi : interior Z = ∅) : 4 ≤ D.finrank ℚ := by
  by_contra! hr
  obtain ⟨_, hb⟩ := uniform_of_rank hc hi h.finite (h.dense hc hl) (by omega)
  obtain ⟨x, hx, hinf, hs⟩ := h.ray
  exact hinf (hb x hx hs).1

/-- A nonzero family whose rational span is preserved by a primitive
rotation has at least the full cyclotomic dimension. -/
theorem totient_le_rank (hf : D.Finite) (hn : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (hrot : ∀ d ∈ D, d * ζ ∈ span ℚ D) {v : ℂ} (hv : v ∈ D) (hv' : v ≠ 0) :
    N.totient ≤ D.finrank ℚ := by
  let P := span ℚ D
  have hle : P ≤ P.comap (LinearMap.mulRight ℚ ζ) :=
    span_le.mpr fun _ hd ↦ hrot _ hd
  have hp (i : ℕ) : v * ζ ^ i ∈ P := by
    induction i with
    | zero => simpa using (subset_span hv : v ∈ span ℚ D)
    | succ i ih => rw [pow_succ, ← mul_assoc]; exact hle ih
  have hdeg : (minpoly ℚ ζ).natDegree = N.totient := by
    rw [← cyclotomic_eq_minpoly_rat hζ hn, natDegree_cyclotomic]
  have hli : LinearIndependent ℚ (fun i : Fin N.totient ↦ ζ ^ (i : ℕ)) := by
    rw [← hdeg]
    exact linearIndependent_pow ζ
  have hlin : LinearIndependent ℚ (fun i : Fin N.totient ↦ v * ζ ^ (i : ℕ)) :=
    hli.map_injOn (LinearMap.mulLeft ℚ v) (mul_right_injective₀ hv').injOn
  let : FiniteDimensional ℚ (span ℚ D) := FiniteDimensional.span_of_finite _ hf
  rw [← Fintype.card_fin N.totient, ← finrank_span_eq_card hlin]
  exact Submodule.finrank_mono (span_le.mpr (range_subset_iff.mpr fun _ ↦ hp _))

theorem Recurrent.compact (h : Recurrent m n (overlapSuperRadius m n) R σ K) (i : ι) :
    IsCompact (K i) :=
  (isCompact_overlap R).of_isClosed_subset (h.closed i) (h.inside i)

variable [Finite ι]

/-- The rank obstruction at every strict first-to-universal gap requires
no connectivity hypothesis for the outer collar. -/
theorem rank_of_gap (ha : Admissible m n) (h : Recurrent m n (overlapSuperRadius m n) R σ K)
    (hr : radius m n < R) (hm : ∀ i, ∀ p ∈ K i, value m n p = overlapSuperRadius m n)
    (hg : firstRadius m n < overlapSuperRadius m n)
    (ht : Returns (sections K e) D) (hl : Nonlinear (sections K e)) :
    4 ≤ D.finrank ℚ :=
  ht.rank_of_empty (compact_sections h.compact) hl
    (empty_sections h.compact (empty_of_gap ha h hr hm hg))

/-- Without a strict gap, use core access, connectivity of the sheets and
the rotation of the cycle span under simultaneous sheet relabelling. -/
theorem rank_of_relabelling (ha : Admissible m n)
    (h : Recurrent m n (overlapSuperRadius m n) R σ K) (hR : 1 < R)
    (hr : R ≤ overlapSuperRadius m n)
    (haccess : ∀ i, ∀ p ∈ core (overlapSuperRadius m n), ∃ j, ∃ q ∈ core R,
      Reach m n (overlapSuperRadius m n) σ (i, p) (j, q))
    (hlink : ∀ i j, EqvGen (Link m n (overlapSuperRadius m n) σ) i j)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m.lcm n))
    (hrot : (∀ i, K i = overlap R) → ∀ d ∈ D, d * ζ ∈ span ℚ D)
    (ht : Returns (sections K e) D) (hl : Nonlinear (sections K e)) :
    4 ≤ D.finrank ℚ := by
  by_cases hi : ∀ i, interior (K i) = ∅
  · exact ht.rank_of_empty (compact_sections h.compact) hl (empty_sections h.compact hi)
  push Not at hi
  obtain ⟨i, hi⟩ := hi
  have hfull := h.full hR hr haccess hlink hi
  have hn : 0 < m.lcm n := Nat.lcm_pos (by linarith [ha.left_le])
    (by linarith [ha.right_le])
  obtain ⟨p, -, hp⟩ := hasInfinite_firstRadius ha
  have hd := (OrbitDimension.degree hn.ne' hp).2
  obtain ⟨x, -, hinf, hs⟩ := ht.ray
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ D, v ≠ 0 := by
    by_contra! he
    apply hinf
    refine (finite_singleton (x 0)).subset ?_
    rintro _ ⟨i, rfl⟩
    induction i with
    | zero => rfl
    | succ i ih => rwa [sub_eq_zero.mp (he _ (hs i))]
  exact le_trans (by omega) (totient_le_rank ht.finite hn hζ (hrot hfull) hv hv')

/-- When the real degree is two, rank four means that the rational span
equals the entire rotation field. -/
theorem span_eq_of_quartic (hn : N ≠ 0) (hq : N.totient = 4)
    (hs : D ⊆ cyclotomicField N) (hr : 4 ≤ D.finrank ℚ) :
    span ℚ D = (cyclotomicField N).toSubmodule := by
  let : FiniteDimensional ℚ (cyclotomicField N).toSubmodule := Module.finite_of_finrank_pos
    (show 0 < Module.finrank ℚ (cyclotomicField N) by
      rw [finrank_cyclotomicField_of_ne_zero hn, hq]; decide)
  apply Submodule.eq_of_le_of_finrank_le (span_le.mpr hs)
  change Module.finrank ℚ (cyclotomicField N) ≤ _
  rw [finrank_cyclotomicField_of_ne_zero hn, hq]
  exact hr

end TDCSG.CriticalRadius.PlanarRank

end
