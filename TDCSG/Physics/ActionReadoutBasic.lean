/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coherent recovery of an action and a quantum message

After choosing one representative per action label, the translated code columns
must form an orthonormal family. The decoder is their analysis map on the occupied
span. Orthogonality also gives rank tests after taking arbitrary Fourier sums.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace TDCSG.Physics.ActionReadout

abbrev Space (X : Type*) := EuclideanSpace ℂ X

variable {X G I : Type*} [Fintype X]

/-- Joint recovery on fixed representatives. The two indices are action and message. -/
def Joint (V : G × I → Space X) : Prop := Orthonormal ℂ V

/-- Decoder amplitudes for the entire pair of registers. -/
def read (V : G × I → Space X) (y : Space X) (z : G × I) : ℂ := ⟪V z, y⟫_ℂ

variable {V : G × I → Space X}

/-- The same decoder works on superpositions of labels as well as messages. -/
theorem Joint.decode [Fintype G] [Fintype I] (h : Joint V) (a : G × I → ℂ) :
    read V (∑ z, a z • V z) = a := by
  classical
  funext z
  simp [read, inner_sum, inner_smul_right, orthonormal_iff_ite.mp h, mul_ite]

/-- Tracing out the action retains even off-diagonal logical matrix units.
Coherences between different recorded labels disappear. -/
theorem Joint.logical [Fintype G] [DecidableEq G] [DecidableEq I]
    (h : Joint V) (g g' : G) (i j k l : I) :
    ∑ t, read V (V (g, i)) (t, k) * conj (read V (V (g', j)) (t, l)) =
      if g = g' ∧ k = i ∧ l = j then 1 else 0 := by
  simp [read, orthonormal_iff_ite.mp h, ite_and, ite_mul]
  split_ifs <;> simp

/-- The complementary output is independent of the message state at fixed label. -/
theorem Joint.complement [Fintype I] [DecidableEq G] [DecidableEq I]
    (h : Joint V) (g g' t u : G) (i j : I) :
    ∑ k, read V (V (g, i)) (t, k) * conj (read V (V (g', j)) (u, k)) =
      if i = j ∧ t = g ∧ u = g' then 1 else 0 := by
  by_cases ht : t = g <;> by_cases hu : u = g' <;>
    simp [read, orthonormal_iff_ite.mp h, ht, hu]
  simp [eq_comm]

variable {S R Y : Type*} [Fintype S] [Fintype R] [Fintype Y]

/-- One nonzero linear combination per disjoint block of outputs.
If these vectors can be reconstructed linearly from Y coordinates, their
number is at most the size of Y. No uniformity in the coefficients is needed. -/
theorem block_bound (W : S × R → Space X) (hW : Orthonormal ℂ W)
    (a : S → R → ℂ) (ha : ∀ s, ∃ r, a s r ≠ 0)
    (v : S → Y → ℂ) (L : (Y → ℂ) →ₗ[ℂ] Space X)
    (hv : ∀ s, L (v s) = ∑ r, a s r • W (s, r)) :
    Fintype.card S ≤ Fintype.card Y := by
  have hi : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf s
    obtain ⟨r, hr⟩ := ha s
    have he : ∑ z : S × R, (f z.1 * a z.1 z.2) • W z = 0 := by
      simpa [Fintype.sum_prod_type, hv, Finset.smul_sum, mul_smul] using
        congrArg L hf
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hW.linearIndependent
      (fun z ↦ f z.1 * a z.1 z.2) he (s, r))).resolve_right hr
  simpa using hi.fintype_card_le_finrank

variable {P : Type*} [Fintype P] [Fintype I]

/-- Project the translates with the prescribed restricted character to one
extension. Here P indexes the planar stabilizer and R the diagonal cosets. -/
theorem sector_bound (W : (P × R) × I → Space X) (hW : Joint W)
    (a : R → ℂ) (ha : ∃ r, a r ≠ 0) (E : Finset X)
    (hs : ∀ p i x, x ∉ E → ∑ r, a r * W ((p, r), i) x = 0) :
    Fintype.card P * Fintype.card I ≤ E.card := by
  classical
  let L : (E → ℂ) →ₗ[ℂ] Space X :=
    { toFun := fun f ↦ WithLp.toLp 2 fun x ↦ if h : x ∈ E then f ⟨x, h⟩ else 0
      map_add' := by intros; ext x; by_cases hx : x ∈ E <;> simp [hx]
      map_smul' := by intros; ext x; by_cases hx : x ∈ E <;> simp [hx] }
  let reindex : (P × I) × R → (P × R) × I := fun z ↦ ((z.1.1, z.2), z.1.2)
  have hi : Function.Injective reindex := by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [reindex]; grind
  have hb := block_bound _ (Orthonormal.comp hW reindex hi) (fun _ ↦ a) (fun _ ↦ ha)
    (fun z x ↦ ∑ r, a r * W ((z.1, r), z.2) x.val) L (by
      rintro ⟨p, i⟩
      ext x
      by_cases hx : x ∈ E
      · simp [L, hx, WithLp.ofLp_sum, reindex]
      · simp [L, hx, WithLp.ofLp_sum, reindex, hs p i x hx])
  simpa using hb

end TDCSG.Physics.ActionReadout
