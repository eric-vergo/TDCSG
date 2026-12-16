/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPhase

/-!
# Relative conjugacy of Mahler phases
-/

@[expose] public section

open Polynomial

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative

variable (K : Type*) [Field K] [Algebra K ℂ] {a h i : ℕ} {M : Finset (ℕ × ℕ)}

/-- The distinct minimal polynomials of the observed roots over the coefficient field. -/
def factors (a h : ℕ) (M : Finset (ℕ × ℕ)) : Finset K[X] := by
  classical
  exact (indices h M).image fun i ↦ minpoly K (root a h i)

/-- All phase indices conjugate over the given field to an observed phase. -/
def orbitSet (a h : ℕ) (M : Finset (ℕ × ℕ)) : Finset ℕ := by
  classical
  exact (Finset.range h).filter fun i ↦ minpoly K (root a h i) ∈ factors K a h M

/-- Each factor occurs once, even for overlapping rows or different conjugate phases. -/
def annihilator (a h : ℕ) (M : Finset (ℕ × ℕ)) : K[X] :=
  ∏ f ∈ factors K a h M, f

theorem mem_orbitSet :
    i ∈ orbitSet K a h M ↔ i < h ∧ ∃ j ∈ indices h M,
      minpoly K (root a h j) = minpoly K (root a h i) := by
  classical
  simp [orbitSet, factors]

theorem subset_orbitSet (a : ℕ) (hh : 0 < h) (M : Finset (ℕ × ℕ)) :
    indices h M ⊆ orbitSet K a h M :=
  fun i hi ↦ (mem_orbitSet K).mpr ⟨indices_lt hh hi, i, hi, rfl⟩

theorem root_pow (ha : 2 ≤ a) (hh : 0 < h) (i : ℕ) : root a h i ^ h = 1 := by
  rw [root, ← term_pow, term_mode (power_base ha hh)]

theorem integral_root (ha : 2 ≤ a) (hh : 0 < h) (i : ℕ) : IsIntegral K (root a h i) :=
  IsIntegral.of_pow hh ((root_pow ha hh i).symm ▸ isIntegral_one)

private theorem vanishing_dvd (ha : 2 ≤ a) (hh : 0 < h) {S : Finset ℕ}
    (hs : S ⊆ Finset.range h) {p : ℂ[X]} (hp : ∀ i ∈ S, p.eval (root a h i) = 0) :
    vanishing a h S ∣ p := by
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact (sub_ne_zero_of_ne fun he ↦ hij (root_injOn ha hh (Finset.mem_range.mp (hs hi))
      (Finset.mem_range.mp (hs hj)) he)).isUnit
  · exact fun i hi ↦ dvd_iff_isRoot.mpr (hp i hi)

private theorem full_product (ha : 2 ≤ a) (hh : 0 < h) :
    X ^ h - C (1 : ℂ) = vanishing a h (Finset.range h) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (vanishing_monic _ _ _) (monic_X_pow_sub_C _ hh.ne')
  · exact vanishing_dvd ha hh (Finset.Subset.refl _) fun i _ ↦ by simp [root_pow ha hh]
  · rw [degree_vanishing, Finset.card_range, natDegree_X_pow_sub_C]

/-- A single minimal polynomial splits into the factors indexed by its fibre. -/
private theorem map_factor [DecidableEq K[X]] (ha : 2 ≤ a) (hh : 0 < h) (i : ℕ) :
    (minpoly K (root a h i)).map (algebraMap K ℂ) =
      vanishing a h ((Finset.range h).filter fun j ↦
        minpoly K (root a h j) = minpoly K (root a h i)) := by
  let f := minpoly K (root a h i)
  let P := fun j ↦ minpoly K (root a h j) = f
  have hf := integral_root K ha hh i
  have he (j : ℕ) : (f.map (algebraMap K ℂ)).eval (root a h j) = 0 ↔ P j := by
    rw [eval_map, ← aeval_def]
    constructor
    · exact fun hz ↦ (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hf) hz
        (minpoly.monic hf)).symm
    · intro hj
      rw [← show minpoly K (root a h j) = f from hj]
      exact minpoly.aeval _ _
  apply eq_of_monic_of_dvd_of_natDegree_le (vanishing_monic _ _ _)
    ((minpoly.monic hf).map _)
  · exact vanishing_dvd ha hh (Finset.filter_subset _ _) fun j hj ↦
      (he j).mpr (Finset.mem_filter.mp hj).2
  apply natDegree_le_of_dvd _ (vanishing_monic _ _ _).ne_zero
  have hc : IsCoprime (f.map (algebraMap K ℂ))
      (vanishing a h ((Finset.range h).filter fun j ↦ ¬ P j)) := by
    apply IsCoprime.prod_right
    intro j hj
    apply IsCoprime.symm
    rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def, he]
    exact (Finset.mem_filter.mp hj).2
  apply hc.dvd_of_dvd_mul_right
  rw [vanishing, vanishing, Finset.prod_filter_mul_prod_filter_not, ← vanishing,
    ← full_product ha hh]
  have hd : f ∣ X ^ h - C (1 : K) := minpoly.dvd K _ (by simp [root_pow ha hh])
  simpa using Polynomial.map_dvd (algebraMap K ℂ) hd

/-- The relative annihilator descends the squarefree product over the phase closure. -/
theorem map_annihilator (ha : 2 ≤ a) (hh : 0 < h) (M : Finset (ℕ × ℕ)) :
    (annihilator K a h M).map (algebraMap K ℂ) = vanishing a h (orbitSet K a h M) := by
  classical
  have hm : ∀ i ∈ orbitSet K a h M, minpoly K (root a h i) ∈ factors K a h M :=
    fun i hi ↦ (Finset.mem_filter.mp hi).2
  rw [annihilator, Polynomial.map_prod, vanishing, ← Finset.prod_fiberwise_of_maps_to hm]
  apply Finset.prod_congr rfl
  intro f hf
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
  rw [map_factor K ha hh, vanishing]
  congr 1
  ext j
  simp only [Finset.mem_filter, orbitSet, Finset.mem_range]
  exact ⟨fun e ↦ ⟨⟨e.1, e.2.symm ▸ Finset.mem_image_of_mem _ hi⟩, e.2⟩, fun e ↦ ⟨e.1.1, e.2⟩⟩

theorem degree_annihilator (ha : 2 ≤ a) (hh : 0 < h) (M : Finset (ℕ × ℕ)) :
    (annihilator K a h M).natDegree = (orbitSet K a h M).card := by
  rw [← natDegree_map_eq_of_injective (algebraMap K ℂ).injective,
    map_annihilator K ha hh, degree_vanishing]

open IntermediateField

/-- A single observed phase contributes precisely the degree of the field it generates. -/
theorem card_singleton (ha : 2 ≤ a) (hh : 0 < h) (hi : indices h M = {i}) :
    (orbitSet K a h M).card = Module.finrank K K⟮root a h i⟯ := by
  classical
  rw [← degree_annihilator K ha hh, adjoin.finrank (integral_root K ha hh i)]
  simp [annihilator, factors, hi]

/-- For a subfield of the observed cyclotomic field, divide the rational count by the
degree of the subfield. -/
theorem card_mul_degree (ha : 2 ≤ a) (hh : 0 < h) (hi : indices h M = {i})
    {E : IntermediateField ℚ ℂ} (he : E ≤ ℚ⟮root a h i⟯) :
    (orbitSet E a h M).card * Module.finrank ℚ E = (h / h.gcd i).totient := by
  rw [card_singleton E ha hh hi, mul_comm, Module.finrank_mul_finrank]
  change Module.finrank ℚ (E⟮root a h i⟯.restrictScalars ℚ) = _
  rw [restrictScalars_adjoin_eq_sup, sup_eq_right.mpr he, adjoin.finrank (integral_root ℚ ha hh i),
    root, ← phase_minpoly ha hh, natDegree_cyclotomic]

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative
