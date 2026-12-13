/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Attainment
public import TDCSG.CriticalRadius.OrbitCrossings
public import TDCSG.ForMathlib.PermutationWires

/-!
# Finite wire tensors on an orbit

Give each point of a finite window two binary ports and connect the outgoing port at each
point to the incoming port at its image under the left generator. Flatten across the vertical
line through the left center. Arbitrarily large ranks on the finite windows characterize the
infinitude of the orbit. Products of local coordinate projections extract arbitrarily large
identities in this case.
-/

@[expose] public section

open Complex Set
open scoped Matrix

namespace TDCSG.CriticalRadius

/-- The part of a finite window in the closed left half-plane through the left center. -/
noncomputable def orbitWindowLeft (s : Finset ℂ) : Finset ℂ :=
  s.filter fun z ↦ z.re ≤ -1

/-- The part of a finite window in the open right half-plane through the left center. -/
noncomputable def orbitWindowRight (s : Finset ℂ) : Finset ℂ :=
  s.filter fun z ↦ -1 < z.re

/-- The flattening of the left generator's wire tensor across the vertical line through the
left center. The tensor fixes to zero the ports whose partners lie outside the window. -/
noncomputable def orbitCutTensor (n : ℕ) (r : ℝ) (s : Finset ℂ) :
    Matrix (PermutationWires.Configuration (orbitWindowLeft s))
      (PermutationWires.Configuration (orbitWindowRight s)) ℂ :=
  PermutationWires.tensor (permA n r) (orbitWindowLeft s) (orbitWindowRight s)

/-- The ranks of the cut matrices over all finite windows of the orbit of one fixed seed
exceed every natural number. -/
def HasUnboundedOrbitCutRanks (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∀ M : ℕ, ∃ s : Finset ℂ, ↑s ⊆ orbit n n r r p ∧ M < (orbitCutTensor n r s).rank

private theorem orbitWindowLeft_disjoint_right (s : Finset ℂ) :
    Disjoint (orbitWindowLeft s) (orbitWindowRight s) := by
  rw [Finset.disjoint_left]
  intro z hl hr
  exact (Finset.mem_filter.1 hr).2.not_ge (Finset.mem_filter.1 hl).2

open scoped Classical in
/-- The cut rank is two to the power of the number of internal directed edges crossing
between the two half-planes in either direction. -/
theorem rank_orbitCutTensor_eq (n : ℕ) (r : ℝ) (s : Finset ℂ) :
    (orbitCutTensor n r s).rank =
      2 ^ ((PermutationWires.crossingSources (permA n r) (orbitWindowLeft s)
        (orbitWindowRight s)).card +
        (PermutationWires.crossingSources (permA n r) (orbitWindowRight s)
          (orbitWindowLeft s)).card) :=
  PermutationWires.rank_tensor_eq (permA n r) (orbitWindowLeft_disjoint_right s)

/-- Any window containing both endpoints of each selected left-to-right edge admits a
product of local coordinate projections onto the identity indexed by their bit assignments. -/
theorem orbitCutTensor_extraction_eq_one {n k : ℕ} {r : ℝ} {p : ℂ} {s : Finset ℂ}
    (a : Fin k ↪ ℂ) (ha : ∀ i, a i ∈ leftToRight n r p)
    (hs : ∀ i, a i ∈ s ∧ permA n r (a i) ∈ s) :
    PermutationWires.rowExtraction (orbitWindowLeft s) a * orbitCutTensor n r s *
      (PermutationWires.colExtraction (orbitWindowRight s)
        (a.trans (permA n r).toEmbedding))ᵀ = (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  exact PermutationWires.extraction_eq_one (permA n r) (orbitWindowLeft_disjoint_right s) a
    (fun i ↦ Finset.mem_filter.2 ⟨(hs i).1, (ha i).2.1⟩)
    (fun i ↦ Finset.mem_filter.2 ⟨(hs i).2, (ha i).2.2⟩)

/-- Arbitrary complex linear maps on the two sides of a cut cannot increase its rank. -/
theorem rank_orbitCutTensor_restriction_le {ι κ : Type*} [Fintype κ]
    (n : ℕ) (r : ℝ) {s : Finset ℂ}
    (L : Matrix ι (PermutationWires.Configuration (orbitWindowLeft s)) ℂ)
    (R : Matrix (PermutationWires.Configuration (orbitWindowRight s)) κ ℂ) :
    (L * orbitCutTensor n r s * R).rank ≤ (orbitCutTensor n r s).rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private theorem two_pow_le_rank_of_restriction_eq_one {n k : ℕ} {r : ℝ} {s : Finset ℂ}
    {L : Matrix (Fin k → Bool) (PermutationWires.Configuration (orbitWindowLeft s)) ℂ}
    {R : Matrix (PermutationWires.Configuration (orbitWindowRight s)) (Fin k → Bool) ℂ}
    (h : L * orbitCutTensor n r s * R = 1) :
    2 ^ k ≤ (orbitCutTensor n r s).rank := by
  classical
  have hle := rank_orbitCutTensor_restriction_le n r L R
  rwa [h, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle

/-- Each selected left-to-right edge gives one independent bit in the cut rank lower bound. -/
theorem two_pow_le_rank_orbitCutTensor {n k : ℕ} {r : ℝ} {p : ℂ} {s : Finset ℂ}
    (a : Fin k ↪ ℂ) (ha : ∀ i, a i ∈ leftToRight n r p)
    (hs : ∀ i, a i ∈ s ∧ permA n r (a i) ∈ s) :
    2 ^ k ≤ (orbitCutTensor n r s).rank :=
  two_pow_le_rank_of_restriction_eq_one (orbitCutTensor_extraction_eq_one a ha hs)

private theorem exists_crossing_window {n : ℕ} {r : ℝ} {p : ℂ}
    (h : (orbit n n r r p).Infinite) (k : ℕ) :
    ∃ s : Finset ℂ, ↑s ⊆ orbit n n r r p ∧ ∃ a : Fin k ↪ ℂ,
      (∀ i, a i ∈ leftToRight n r p) ∧ (∀ i, a i ∈ s ∧ permA n r (a i) ∈ s) := by
  classical
  have hinf := (infinite_orbit_iff_infinite_leftToRight n r p).1 h
  let e : Fin k ↪ leftToRight n r p := Fin.valEmbedding.trans (hinf.natEmbedding _)
  let a : Fin k ↪ ℂ := e.trans (Function.Embedding.subtype _)
  have ha (i : Fin k) : a i ∈ leftToRight n r p := (e i).property
  let s := Finset.univ.image a ∪ Finset.univ.image (fun i ↦ permA n r (a i))
  refine ⟨s, ?_, a, ha, fun i ↦ ⟨?_, ?_⟩⟩
  · intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (ha i).1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact apply_mem_orbit (permA_mem_GG n n r r) (ha i).1
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- A single orbit is infinite exactly when its finite-window cut ranks are unbounded. -/
theorem infinite_orbit_iff_hasUnboundedOrbitCutRanks (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ HasUnboundedOrbitCutRanks n r p := by
  classical
  refine ⟨fun h M ↦ ?_, fun h hfin ↦ ?_⟩
  · obtain ⟨s, hs, a, ha, hend⟩ := exists_crossing_window h M
    exact ⟨s, hs, Nat.lt_two_pow_self.trans_le (two_pow_le_rank_orbitCutTensor a ha hend)⟩
  · obtain ⟨s, hs, hlt⟩ := h (4 ^ hfin.toFinset.card)
    have hcard : (orbitWindowRight s).card ≤ hfin.toFinset.card :=
      Finset.card_le_card fun z hz ↦ hfin.mem_toFinset.2 (hs (Finset.mem_filter.1 hz).1)
    apply hlt.not_ge
    calc
      (orbitCutTensor n r s).rank ≤ Fintype.card (PermutationWires.Configuration
        (orbitWindowRight s)) := Matrix.rank_le_card_width _
      _ = 4 ^ (orbitWindowRight s).card := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
      _ ≤ 4 ^ hfin.toFinset.card := Nat.pow_le_pow_right (by decide) hcard

/-- A single orbit is infinite exactly when, for every number of bits, one finite window
admits a product of local projections extracting the identity on those bits. -/
theorem infinite_orbit_iff_exists_orbitCutTensor_extraction (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ ∀ k : ℕ, ∃ s : Finset ℂ, ↑s ⊆ orbit n n r r p ∧
      ∃ a : Fin k ↪ ℂ, (∀ i, a i ∈ leftToRight n r p) ∧
        (∀ i, a i ∈ s ∧ permA n r (a i) ∈ s) ∧
        PermutationWires.rowExtraction (orbitWindowLeft s) a * orbitCutTensor n r s *
          (PermutationWires.colExtraction (orbitWindowRight s)
            (a.trans (permA n r).toEmbedding))ᵀ =
          (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ (infinite_orbit_iff_hasUnboundedOrbitCutRanks n r p).2 ?_⟩
  · obtain ⟨s, hs, a, ha, hend⟩ := exists_crossing_window h k
    exact ⟨s, hs, a, ha, hend, orbitCutTensor_extraction_eq_one a ha hend⟩
  · intro M
    obtain ⟨s, hs, a, -, -, heq⟩ := h M
    exact ⟨s, hs, Nat.lt_two_pow_self.trans_le (two_pow_le_rank_of_restriction_eq_one heq)⟩

/-- A single orbit is infinite exactly when its finite-window cut matrices factor identities
of every bit length by complex linear maps on the two sides. -/
theorem infinite_orbit_iff_orbitCutTensor_factors_identity (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ ∀ k : ℕ, ∃ s : Finset ℂ, ↑s ⊆ orbit n n r r p ∧
      ∃ (L : Matrix (Fin k → Bool) (PermutationWires.Configuration (orbitWindowLeft s)) ℂ)
        (R : Matrix (PermutationWires.Configuration (orbitWindowRight s)) (Fin k → Bool) ℂ),
        L * orbitCutTensor n r s * R = (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ (infinite_orbit_iff_hasUnboundedOrbitCutRanks n r p).2 ?_⟩
  · obtain ⟨s, hs, a, -, -, heq⟩ :=
      (infinite_orbit_iff_exists_orbitCutTensor_extraction n r p).1 h k
    exact ⟨s, hs, _, _, heq⟩
  · intro M
    obtain ⟨s, hs, L, R, heq⟩ := h M
    exact ⟨s, hs, Nat.lt_two_pow_self.trans_le (two_pow_le_rank_of_restriction_eq_one heq)⟩

/-- The equal-radius group is infinite exactly when one orbit has unbounded cut ranks. -/
theorem infinite_GG_iff_exists_hasUnboundedOrbitCutRanks (n : ℕ) (r : ℝ) :
    Infinite (GG n n r r) ↔ ∃ p : ℂ, HasUnboundedOrbitCutRanks n r p := by
  rw [infinite_GG_iff_exists_infinite_orbit]
  exact exists_congr (infinite_orbit_iff_hasUnboundedOrbitCutRanks n r)

/-- At orders admitting infinite groups, a single orbit has unbounded cut ranks exactly for
radii at or above the critical radius. -/
theorem criticalRadius_le_iff_exists_hasUnboundedOrbitCutRanks {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) (r : ℝ) :
    criticalRadius n ≤ r ↔ ∃ p : ℂ, HasUnboundedOrbitCutRanks n r p := by
  rw [← infinite_GG_iff_exists_hasUnboundedOrbitCutRanks, ← mem_infiniteRadii,
    infiniteRadii_eq_Ici hn, Set.mem_Ici]

/-- At the critical radius, when infinite groups exist for this order, one fixed orbit has
unbounded cut ranks. -/
theorem exists_hasUnboundedOrbitCutRanks_criticalRadius {n : ℕ}
    (hn : (infiniteRadii n).Nonempty) :
    ∃ p : ℂ, HasUnboundedOrbitCutRanks n (criticalRadius n) p :=
  (criticalRadius_le_iff_exists_hasUnboundedOrbitCutRanks hn _).1 le_rfl

end TDCSG.CriticalRadius
