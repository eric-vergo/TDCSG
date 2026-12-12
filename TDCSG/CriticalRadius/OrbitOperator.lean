/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis
public import TDCSG.CriticalRadius.OrbitCrossings

/-!
# Linear transfer across the orbit cut

Give each point of an orbit a complex line and take their direct sum. The left generator acts
by relabeling these lines. Projecting before and after this action gives the transfer across the
vertical line through the left center, from the closed left half-plane to the open right
half-plane. Its range is infinite-dimensional exactly when the orbit is infinite.
-/

@[expose] public section

open Complex Function Metric Set
open scoped BigOperators

namespace TDCSG.CriticalRadius

/-- The direct sum of a complex line at each point of an orbit. -/
abbrev OrbitSpace (n : ℕ) (r : ℝ) (p : ℂ) := ↥(orbit n n r r p) →₀ ℂ

/-- The left generator restricted to the orbit of `p`. -/
noncomputable def orbitPermA (n : ℕ) (r : ℝ) (p : ℂ) :
    Equiv.Perm (orbit n n r r p) where
  toFun z := ⟨permA n r z, apply_mem_orbit (permA_mem_GG n n r r) z.property⟩
  invFun z := ⟨(permA n r).symm z,
    apply_mem_orbit ((GG n n r r).inv_mem (permA_mem_GG n n r r)) z.property⟩
  left_inv z := Subtype.ext ((permA n r).symm_apply_apply z)
  right_inv z := Subtype.ext ((permA n r).apply_symm_apply z)

/-- The linear endomorphism induced by the left generator on the orbit space. -/
noncomputable def orbitLeftGenerator (n : ℕ) (r : ℝ) (p : ℂ) :
    OrbitSpace n r p →ₗ[ℂ] OrbitSpace n r p :=
  Finsupp.lmapDomain ℂ ℂ (orbitPermA n r p)

/-- The coordinate projection to a subset of the orbit. -/
noncomputable def orbitProjection {n : ℕ} {r : ℝ} {p : ℂ}
    (s : Set (orbit n n r r p)) : OrbitSpace n r p →ₗ[ℂ] OrbitSpace n r p := by
  classical
  exact (Finsupp.supported ℂ ℂ s).subtype ∘ₗ Finsupp.restrictDom ℂ ℂ s

/-- The coordinate projection to orbit points in the closed left half-plane. -/
noncomputable def orbitLeftProjection (n : ℕ) (r : ℝ) (p : ℂ) :
    OrbitSpace n r p →ₗ[ℂ] OrbitSpace n r p :=
  orbitProjection {z | (z : ℂ).re ≤ -1}

/-- The coordinate projection to orbit points in the open right half-plane. -/
noncomputable def orbitRightProjection (n : ℕ) (r : ℝ) (p : ℂ) :
    OrbitSpace n r p →ₗ[ℂ] OrbitSpace n r p :=
  orbitProjection {z | -1 < (z : ℂ).re}

/-- One step of the left generator from the closed left half-plane to the open right
half-plane. -/
noncomputable def orbitCutTransfer (n : ℕ) (r : ℝ) (p : ℂ) :
    OrbitSpace n r p →ₗ[ℂ] OrbitSpace n r p :=
  orbitRightProjection n r p ∘ₗ orbitLeftGenerator n r p ∘ₗ orbitLeftProjection n r p

/-- The inclusion of the left-to-right crossing sources into the orbit. -/
def leftToRightSource (n : ℕ) (r : ℝ) (p : ℂ) :
    leftToRight n r p ↪ orbit n n r r p where
  toFun z := ⟨z, z.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : orbit n n r r p ↦ (z : ℂ)) h)

/-- Insert the coordinates of a finite selection of crossing sources into the orbit space. -/
noncomputable def orbitCrossingInsertion {n : ℕ} {r : ℝ} {p : ℂ} {k : ℕ}
    (e : Fin k ↪ leftToRight n r p) : (Fin k → ℂ) →ₗ[ℂ] OrbitSpace n r p :=
  Finsupp.lmapDomain ℂ ℂ (leftToRightSource n r p ∘ e) ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin k)).symm.toLinearMap

/-- Read out the coordinates at the targets corresponding to a finite selection of crossing
sources. -/
noncomputable def orbitCrossingExtraction {n : ℕ} {r : ℝ} {p : ℂ} {k : ℕ}
    (e : Fin k ↪ leftToRight n r p) : OrbitSpace n r p →ₗ[ℂ] Fin k → ℂ :=
  LinearMap.pi fun i ↦ Finsupp.lapply (orbitPermA n r p (leftToRightSource n r p (e i)))

open Classical in
/-- The projection keeps the coordinate at a point exactly when it belongs to the subset. -/
theorem orbitProjection_single {n : ℕ} {r : ℝ} {p : ℂ}
    (s : Set (orbit n n r r p)) (z : orbit n n r r p) (a : ℂ) :
    orbitProjection s (Finsupp.single z a) = if z ∈ s then Finsupp.single z a else 0 := by
  simp only [orbitProjection, LinearMap.comp_apply, Submodule.subtype_apply,
    Finsupp.restrictDom_apply]
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

@[simp]
theorem orbitLeftGenerator_single {n : ℕ} {r : ℝ} {p : ℂ}
    (z : orbit n n r r p) (a : ℂ) :
    orbitLeftGenerator n r p (Finsupp.single z a) = Finsupp.single (orbitPermA n r p z) a :=
  Finsupp.mapDomain_single

open Classical in
/-- The transfer moves the vector at a crossing source to its target, and kills the vector
at any other point. -/
theorem orbitCutTransfer_single {n : ℕ} {r : ℝ} {p : ℂ} (z : orbit n n r r p) (a : ℂ) :
    orbitCutTransfer n r p (Finsupp.single z a) =
      if (z : ℂ) ∈ leftToRight n r p then Finsupp.single (orbitPermA n r p z) a else 0 := by
  classical
  simp only [orbitCutTransfer, LinearMap.comp_apply, orbitLeftProjection,
    orbitProjection_single, mem_ofPred_eq]
  have hz : (z : ℂ) ∈ leftToRight n r p ↔
      (z : ℂ).re ≤ -1 ∧ -1 < (permA n r z).re :=
    and_iff_right z.property
  have hA : (orbitPermA n r p z : ℂ) = permA n r z := rfl
  by_cases hl : (z : ℂ).re ≤ -1
  · simp only [hl, ite_true, orbitLeftGenerator_single, orbitRightProjection,
      orbitProjection_single, mem_ofPred_eq, hA, hz, true_and]
  · simp [hl, hz]

/-- Every crossing source is sent to the corresponding target by the cut transfer. -/
theorem orbitCutTransfer_single_leftToRight {n : ℕ} {r : ℝ} {p : ℂ}
    (z : leftToRight n r p) (a : ℂ) :
    orbitCutTransfer n r p (Finsupp.single (leftToRightSource n r p z) a) =
      Finsupp.single (orbitPermA n r p (leftToRightSource n r p z)) a := by
  rw [orbitCutTransfer_single]
  exact ite_eq_left (show (leftToRightSource n r p z : ℂ) ∈ leftToRight n r p from z.property)

/-- The crossing sources give a linearly independent family in the range of the cut
transfer, so it is infinite-dimensional exactly when the orbit is infinite. -/
theorem infinite_orbit_iff_infiniteDimensional_orbitCutTransfer (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ ¬FiniteDimensional ℂ (orbitCutTransfer n r p).range := by
  refine ⟨fun h hfin ↦ ?_, fun h ↦ ?_⟩
  · have : Infinite (leftToRight n r p) :=
      ((infinite_orbit_iff_infinite_leftToRight n r p).1 h).to_subtype
    let T := orbitCutTransfer n r p
    let v (z : leftToRight n r p) : T.range :=
      T.rangeRestrict (Finsupp.single (leftToRightSource n r p z) 1)
    have hv : LinearIndependent ℂ v := by
      apply LinearIndependent.of_comp T.range.subtype
      change LinearIndependent ℂ (fun z : leftToRight n r p ↦
        orbitCutTransfer n r p (Finsupp.single (leftToRightSource n r p z) 1))
      simp only [orbitCutTransfer_single_leftToRight]
      exact (Finsupp.linearIndependent_single_one (ι := ↥(orbit n n r r p)) (R := ℂ)).comp
        (orbitPermA n r p ∘ leftToRightSource n r p)
        ((orbitPermA n r p).injective.comp (leftToRightSource n r p).injective)
    exact (Module.Finite.not_linearIndependent_of_infinite v) hv
  · by_contra! hfin
    have : Finite (orbit n n r r p) := hfin
    exact h inferInstance

/-- Insertion at distinct crossing sources followed by the transfer and extraction at their
targets is the identity on the selected coordinates. -/
theorem orbitCrossingExtraction_comp_cutTransfer_comp_insertion
    {n : ℕ} {r : ℝ} {p : ℂ} {k : ℕ} (e : Fin k ↪ leftToRight n r p) :
    orbitCrossingExtraction e ∘ₗ orbitCutTransfer n r p ∘ₗ orbitCrossingInsertion e =
      LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin k)).ext
  intro i
  funext j
  have htarget : Injective (orbitPermA n r p ∘ leftToRightSource n r p ∘ e) :=
    (orbitPermA n r p).injective.comp ((leftToRightSource n r p).injective.comp e.injective)
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, orbitCrossingInsertion, LinearEquiv.coe_coe,
    Finsupp.linearEquivFunOnFinite_symm_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Function.comp_apply, orbitCutTransfer_single_leftToRight,
    orbitCrossingExtraction, LinearMap.pi_apply, Finsupp.lapply_apply, LinearMap.id_apply,
    Finsupp.single_apply, Pi.single_apply]
  have heq : orbitPermA n r p (leftToRightSource n r p (e i)) =
      orbitPermA n r p (leftToRightSource n r p (e j)) ↔ i = j := htarget.eq_iff
  simp only [heq, eq_comm]

/-- The orbit is infinite exactly when the cut transfer factors the identity of every
finite-dimensional coordinate space. -/
theorem infinite_orbit_iff_cutTransfer_factors_identity (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔
      ∀ k : ℕ, ∃ (i : (Fin k → ℂ) →ₗ[ℂ] OrbitSpace n r p)
        (e : OrbitSpace n r p →ₗ[ℂ] Fin k → ℂ),
        e ∘ₗ orbitCutTransfer n r p ∘ₗ i = LinearMap.id := by
  rw [infinite_orbit_iff_infinite_leftToRight]
  refine ⟨fun hinf k ↦ ?_, fun h ↦ ?_⟩
  · let e : Fin k ↪ leftToRight n r p :=
      Fin.valEmbedding.trans (hinf.natEmbedding _)
    exact ⟨orbitCrossingInsertion e, orbitCrossingExtraction e,
      orbitCrossingExtraction_comp_cutTransfer_comp_insertion e⟩
  · rw [← infinite_orbit_iff_infinite_leftToRight,
      infinite_orbit_iff_infiniteDimensional_orbitCutTransfer]
    let T := orbitCutTransfer n r p
    intro hfin
    let k := Module.finrank ℂ T.range + 1
    obtain ⟨i, e, hcomp⟩ := h k
    have hinj : Injective (T.rangeRestrict ∘ₗ i) := by
      intro x y hxy
      have h₁ := LinearMap.congr_fun hcomp x
      have h₂ := LinearMap.congr_fun hcomp y
      change e (T (i x)) = x at h₁
      change e (T (i y)) = y at h₂
      rw [← h₁, ← h₂]
      exact congrArg (fun z : T.range ↦ e z) hxy
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    exact Nat.not_succ_le_self _ hle

/-- The total length of finite selections of left-to-right crossing edges is unbounded
exactly when the orbit is infinite. -/
theorem infinite_orbit_iff_unbounded_sum_leftToRight_dist (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔
      ∀ M : ℝ, ∃ s : Finset ℂ, ↑s ⊆ leftToRight n r p ∧
        M < ∑ z ∈ s, dist (permA n r z) z := by
  classical
  refine ⟨fun hinf M ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨δ, hδ, hthreshold⟩ := exists_pos_infinite_orbit_iff_infinite_leftToRight_of_le_dist n
    obtain ⟨k, hk⟩ := exists_nat_gt (M / δ)
    obtain ⟨s, hs, hcard⟩ := ((hthreshold r p).1 hinf).exists_subset_card_eq k
    refine ⟨s, fun z hz ↦ (hs hz).1, ?_⟩
    calc
      M < (k : ℝ) * δ := (div_lt_iff₀ hδ).1 hk
      _ = ∑ _z ∈ s, δ := by simp [hcard]
      _ ≤ ∑ z ∈ s, dist (permA n r z) z := Finset.sum_le_sum fun _ hz ↦ (hs hz).2
  · rw [infinite_orbit_iff_infinite_leftToRight]
    intro hfin
    let t := hfin.toFinset
    obtain ⟨s, hs, hlt⟩ := h (∑ z ∈ t, dist (permA n r z) z)
    have hst : s ⊆ t := fun z hz ↦ hfin.mem_toFinset.2 (hs hz)
    exact hlt.not_ge (Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ dist_nonneg)

end TDCSG.CriticalRadius
