/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinSelector
import TDCSG.DiskUnion

/-!
# What unreferenced spin transport retains

A doublet at a single site retains the square of the phase. A transported
disk sign is invisible there, while a coherent superposition of two sites
can compare their signs using one unconditional disk word.
-/

public noncomputable section

open Complex Matrix Metric Set
open scoped InnerProductSpace ComplexConjugate
open TDCSG.Family TDCSG.Physics TDCSG.Physics.Holography
  TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.SpinSelector

variable {n : ℕ} {r : ℝ}

/-- The actual spinor after a word, expressed at its own destination in the moving frame. -/
def movingOutput (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) (v : SpinFiber) : SpinFiber :=
  affineFrame (-(applyWord n r w z)) *ᵥ (liftedWord n r w z *ᵥ (affineFrame z *ᵥ v))

theorem movingOutput_eq (hn : n ≠ 0) (hr : 0 < r) (w : List Letter) (z : ℂ) (v : SpinFiber) :
    movingOutput n r w z v = rotor (pathPhase n r w z) *ᵥ v := by
  rw [movingOutput, word_apply_frame hn hr, mulVec_mulVec, affineFrame_mul, neg_add_cancel,
    affineFrame_zero, one_mulVec]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotor, spinPhaseMatrix]

/-- The pure-state density in moving-frame coordinates for a unit spinor. -/
@[expose] def fiberDensity (v : SpinFiber) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ v i * conj (v j)

@[simp]
theorem fiberDensity_neg (v : SpinFiber) : fiberDensity (-v) = fiberDensity v := by
  ext i j
  simp [fiberDensity]

/-- With no comparison arm at a single site, equality of the output densities
for all doublet inputs is exactly equality of squared phases. The equal
superposition of the two polarizations suffices for the forward implication. -/
theorem unreferenced_doublet_iff (hn : n ≠ 0) (hr : 0 < r) (u w : List Letter) (z : ℂ) :
    (∀ v, fiberDensity (movingOutput n r u z v) = fiberDensity (movingOutput n r w z v)) ↔
      pathPhase n r u z ^ 2 = pathPhase n r w z ^ 2 := by
  constructor
  · intro h
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (h ![1, 1])
    simpa [movingOutput_eq hn hr, fiberDensity, rotor, spinPhaseMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_two] using h'
  · intro h v
    rw [movingOutput_eq hn hr, movingOutput_eq hn hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hs | hs
    · rw [hs]
    · rw [hs]
      simp [rotor, spinPhaseMatrix_neg, neg_mulVec]

/-- A transported full turn has the identity density action on a doublet at
each individually prepared site, despite its potentially negative phase. -/
theorem unreferenced_probe (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (z : ℂ) (v : SpinFiber) :
    fiberDensity (movingOutput n r (probeWord hn hr t) z v) = fiberDensity v := by
  have h := (unreferenced_doublet_iff hn hr (probeWord hn hr t) [] z).mpr ?_
  · simpa [movingOutput, liftedWord, applyWord, mulVec_mulVec, affineFrame_mul] using h v
  · rw [pathPhase_probe, show pathPhase n r [] z = 1 from rfl]
    split <;> norm_num

/-- An input supported at one site on the first line also keeps exactly its
rank-one density under a transported full turn. -/
theorem unreferenced_probe_ket (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) (z : ℂ) :
    SimplexDetector.ray (transport hn hr (probeWord hn hr t) (ket z)) =
      SimplexDetector.ray (ket z) := by
  rw [transport_ket, applyWord_probe, pathPhase_probe]
  split
  · rw [neg_one_smul]
    apply LinearMap.ext
    intro x
    change ⟪-ket z, x⟫_ℂ • -ket z = ⟪ket z, x⟫_ℂ • ket z
    simp
  · rw [one_smul]

/-- Squared return probability on the equal superposition of two distinct sites.
The formula uses the unnormalized sum, with the factor four accounting for
the normalization of both input and analyzer. -/
theorem spatial_probe (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r) {p q : ℂ} (hpq : p ≠ q) :
    ‖⟪ket p + ket q, transport hn hr (probeWord hn hr t) (ket p + ket q)⟫_ℂ‖ ^ 2 / 4 =
      if reading t p = reading t q then 1 else 0 := by
  simp only [map_add, transport_ket, applyWord_probe, pathPhase_probe, inner_add_left,
    inner_add_right, inner_smul_right, inner_ket, hpq, hpq.symm, ite_true, ite_false, mul_one,
    zero_add, add_zero]
  cases reading t p <;> cases reading t q <;> norm_num

/-- A site outside the closed union gives a known positive sign for every
transported disk test. It can serve as a spatial reference. -/
theorem reading_eq_false_of_outside (t : Probe n r) {q : ℂ} (hq : q ∉ diskUnion r r) :
    reading t q = false := by
  have hfix := apply_eq_of_notMem_diskUnion t.1.property hq
  suffices t ∉ diskTestSignature n r q by simp [reading, this]
  intro h
  change (t.1 : Equiv.Perm ℂ) q ∈ closedBall (t.2 : ℂ) r at h
  rw [hfix] at h
  rcases t.2.property with he | he
  · rw [he] at h
    exact hq (Or.inl h)
  · rw [he] at h
    exact hq (Or.inr h)

/-- An outside site calibrates the spatial comparison. A disk hit gives
zero return probability, and a miss gives one. -/
theorem spatial_probe_with_outside (hn : n ≠ 0) (hr : 0 < r) (t : Probe n r)
    {p q : ℂ} (hpq : p ≠ q) (hq : q ∉ diskUnion r r) :
    ‖⟪ket p + ket q, transport hn hr (probeWord hn hr t) (ket p + ket q)⟫_ℂ‖ ^ 2 / 4 =
      if reading t p then 0 else 1 := by
  rw [spatial_probe hn hr t hpq, reading_eq_false_of_outside t hq]
  cases reading t p <;> rfl

end TDCSG.SpinSelector
