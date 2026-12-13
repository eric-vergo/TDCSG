/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Perimeter
public import TDCSG.Tensor.OrbitDisk

/-!
# Supremum of actual binary tensor measurements on a single orbit
-/

@[expose] public section

namespace TDCSG.Tensor

noncomputable section

/-- Measure a finite sample using independent labels on its ambient orbits. -/
def sampleValue (r : Setoid ℂ) (s : Finset ℂ) : ℝ :=
  cutValue (Subtype.val : s → ℂ) (bits r Subtype.val)

theorem sampleValue_eq_delta {r : Setoid ℂ} {s : Finset ℂ} {x : ℂ}
    (h : (s : Set ℂ) ⊆ {y | r.r x y}) : sampleValue r s = delta s := by
  unfold sampleValue
  rw [cutValue_bits_of_related _ _ (fun i j ↦ r.trans (r.symm (h i.2)) (h j.2))]
  congr 1
  ext z
  simp

theorem orbitWeight_eq_sup_samples (r : Setoid ℂ) (x : ℂ) :
    orbitWeight {y | r.r x y} =
      sSup {w | ∃ s : Finset ℂ, (s : Set ℂ) ⊆ {y | r.r x y} ∧ sampleValue r s = w} := by
  unfold orbitWeight
  congr 1
  ext w
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s, hs, sampleValue_eq_delta hs⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s, hs, (sampleValue_eq_delta hs).symm⟩

end

end TDCSG.Tensor
