/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.OrbitAttainmentBasic
import Mathlib.Tactic

/-! # Encoding a single erased cell by complete orbits -/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate
open TDCSG.Physics.RouteOverlap (write)

namespace TDCSG.Physics.PairedLoss

variable {X Y I : Type*} [Fintype X] [DecidableEq X]

private def orbitSums (p : I → Finset X) : Matrix X I ℂ :=
  Matrix.of fun x i ↦ if x ∈ p i then (Real.sqrt (p i).card : ℂ)⁻¹ else 0

private theorem orbitSums_gram [DecidableEq I] (p : I → Finset X)
    (hp : ∀ i, (p i).Nonempty) (unique : ∀ i j x, x ∈ p i → x ∈ p j → i = j) :
    (orbitSums p)ᴴ * orbitSums p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    let w := (Real.sqrt (p i).card : ℂ)
    have hw : conj w * w = ((p i).card : ℂ) := by
      have hs := Real.mul_self_sqrt (show 0 ≤ ((p i).card : ℝ) by positivity)
      simp only [w, Complex.conj_ofReal, ← Complex.ofReal_mul, hs, Complex.ofReal_natCast]
    have hn : ((p i).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr (hp i)).ne'
    have ht (x : X) : (orbitSums p)ᴴ i x * orbitSums p x i =
        if x ∈ p i then ((p i).card : ℂ)⁻¹ else 0 := by
      by_cases hx : x ∈ p i
      · change conj (orbitSums p x i) * orbitSums p x i = _
        simp only [orbitSums, Matrix.of_apply, hx, ite_true, map_inv₀, ← mul_inv]
        exact congrArg Inv.inv hw
      · simp [orbitSums, hx]
    simp only [ht, eq_self, ite_true, ← Finset.sum_filter]
    simp [nsmul_eq_mul, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ p i
    · have hnx : x ∉ p j := fun hx' ↦ h (unique i j x hx hx')
      simp [orbitSums, hnx]
    · simp [orbitSums, hx]

variable [Fintype Y] [DecidableEq Y]

/-- A selected diagonal alone supports one normalized column per orbit.
Only its packed rows need to be distinct. -/
theorem attainable_of_diagonal (lost : Bool → X → Bool) (kept : Bool → X → Y)
    (R : X → X) (hR : Function.Involutive R)
    (transpose : ∀ x, lost true (R x) = lost false x)
    (reflect : ∀ x, kept true (R x) = kept false x)
    (b : Bool) (inject : Set.InjOn (kept false) {x | lost false x = b ∧ lost true x = b})
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    {k : ℕ} (hk : 0 < k) (size : k ≤ (diagonalOrbits lost R b).card) :
    attainable lost kept a k := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  have both := transpose_of_involutive hR transpose
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card (diagonalOrbits lost R b) by simpa)
  let P (x : X) := lost false x = b ∧ lost true x = b
  let C := {x // P x}
  let ι : C → X := Subtype.val
  let p (i : Fin k) := (f i).val.subtype P
  have hp (i : Fin k) : (p i).Nonempty := by
    obtain ⟨x, hx⟩ := diagonalOrbit_nonempty (f i).property
    have hl := diagonalOrbit_lost both (f i).property hx
    exact ⟨⟨x, hl false, hl true⟩, Finset.mem_subtype.mpr hx⟩
  have unique (i j : Fin k) (x : C) (hx : x ∈ p i) (hx' : x ∈ p j) : i = j := by
    apply f.injective
    apply Subtype.ext
    exact (diagonalOrbit_eq hR (f i).property (Finset.mem_subtype.mp hx)).trans
      (diagonalOrbit_eq hR (f j).property (Finset.mem_subtype.mp hx')).symm
  let T (x : C) : C :=
    ⟨R x, (both true x).trans x.property.2, (both false x).trans x.property.1⟩
  have hT : Function.Involutive T := fun x ↦ Subtype.ext (hR x)
  have hinv (x : C) (i : Fin k) (hx : x ∈ p i) : T x ∈ p i := by
    apply Finset.mem_subtype.mpr
    rw [diagonalOrbit_eq hR (f i).property (Finset.mem_subtype.mp hx)]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let A := orbitSums p
  have hA : Aᴴ * A = 1 := orbitSums_gram p hp unique
  let pack (r : Bool) := kept r ∘ ι
  have heq : write (pack true) * A = write (pack false) * A := by
    ext y i
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (⟨T, T, hT, hT⟩ : C ≃ C) _ _ fun x ↦ ?_
    have hx : T x ∈ p i ↔ x ∈ p i := ⟨fun h ↦ hT x ▸ hinv (T x) i h, hinv x i⟩
    have he : pack true (T x) = pack false x := reflect x
    change _ = write (pack true) y (T x) * A (T x) i
    simp [RouteOverlap.write_apply, A, orbitSums, he, hx]
  have hinj : Function.Injective (pack false) :=
    fun x y h ↦ Subtype.ext (inject x.property y.property h)
  obtain ⟨decode, complete, exact⟩ := RouteOverlap.exact_of_same_image pack hinj A hA heq a ha
  refine ⟨write ι * A, ?_, Unit, inferInstance, decode, complete, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (write ι)ᴴ,
      RouteOverlap.write_gram _ Subtype.val_injective, Matrix.one_mul, hA]
  · have hl (r : Bool) (x : C) : lost r (ι x) = b := by
      cases r
      · exact x.property.1
      · exact x.property.2
    exact (CrossCell.exact_on_cell_iff lost kept ι (fun _ ↦ b) hl a
      (fun _ : Unit ↦ A) decode).mpr exact

end TDCSG.Physics.PairedLoss
