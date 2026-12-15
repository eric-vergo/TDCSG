/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.CrossCell
import Mathlib.Tactic

/-!
# Recovery witnesses for the nine-row reflection cell
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.CrossCell

open RouteOverlap (write)

/-- The five reflection orbits in the nine-row cell. -/
def orbit (i : Fin 9) : Fin 5 := ⟨min i.val (8 - i.val), by omega⟩

/-- The representative nearest the first row of each reflection orbit. -/
def representative (j : Fin 5) : Fin 9 := ⟨j.val, by omega⟩

/-- The representative is one of the two reflected rows. -/
theorem orbit_representative (x : Fin 9) :
    representative (orbit x) = x ∨ representative (orbit x) = x.rev :=
  (by decide : ∀ x, representative (orbit x) = x ∨ representative (orbit x) = x.rev) x

private def symmetric (w : ℂ) : Matrix (Fin 9) (Fin 5) ℂ :=
  Matrix.of fun x j ↦ if orbit x = j then (if x = 4 then 1 else w) else 0

private theorem symmetric_gram (w : ℂ) (hw : star w * w = (1 / 2 : ℂ)) :
    (symmetric w)ᴴ * symmetric w = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 4
    · subst i
      rw [Finset.sum_eq_single (4 : Fin 9)]
      · simp [symmetric, show orbit 4 = 4 by decide]
      · intro x _ hx
        have h := (by decide : ∀ x : Fin 9, orbit x = 4 → x = 4) x
        simp [symmetric, mt h hx]
      · simp
    · let u := representative i
      let v := u.rev
      have hva : v ≠ u := (by decide : ∀ i : Fin 5, i ≠ 4 →
        (representative i).rev ≠ representative i) i hi
      have hu : orbit u = i := (by decide : ∀ i : Fin 5, orbit (representative i) = i) i
      have hv : orbit v = i := (by decide : ∀ i : Fin 5,
        orbit (representative i).rev = i) i
      have hu₄ : u ≠ 4 := fun h ↦ hi (hu.symm.trans (h ▸ (by decide : orbit 4 = 4)))
      have hv₄ : v ≠ 4 := fun h ↦ hi (hv.symm.trans (h ▸ (by decide : orbit 4 = 4)))
      have hsupport (x : Fin 9) (hx : orbit x = i) : x = u ∨ x = v := by
        exact (by decide : ∀ i : Fin 5, ∀ x : Fin 9, orbit x = i →
          x = representative i ∨ x = (representative i).rev) i x hx
      rw [← Finset.sum_subset (Finset.subset_univ ({v, u} : Finset (Fin 9)))]
      · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hva), Finset.sum_singleton]
        simp only [symmetric, Matrix.of_apply, hu, hv, hu₄, hv₄, ite_true, ite_false, eq_self]
        change star w * w + star w * w = 1
        rw [hw]
        norm_num
      · intro x _ hx
        have hne : orbit x ≠ i := by
          intro he
          rcases hsupport x he with h | h <;> simp [h] at hx
        simp [symmetric, hne]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : orbit x = i
    · simp [symmetric, hx, hij]
    · simp [symmetric, hx]


/-- Reflection-invariant where pair amplitudes and the middle amplitude
have been normalized. -/
private theorem symmetric_rev (w : ℂ) (x : Fin 9) (j : Fin 5) :
    symmetric w x.rev j = symmetric w x j := by
  have hy := (by decide : ∀ x : Fin 9, orbit x.rev = orbit x) x
  have hm := (by decide : ∀ x : Fin 9, (x.rev = 4) = (x = 4)) x
  simp [symmetric, hy, hm]

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] [DecidableEq Y]

/-- Reversal on the nine-row common cell has a five-dimensional isometric
encoder and a trace-preserving decoder for the full hidden channel. -/
theorem exact_nine_reversal (lost : Bool → X → E) (kept : Bool → X → Y)
    (ι : Fin 9 → X) (hι : Function.Injective ι) (e : Bool → E)
    (he : ∀ r i, lost r (ι i) = e r)
    (hk : Function.Injective (kept false))
    (halign : ∀ x, kept false (ι x) = kept true (ι x.rev))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix X (Fin 5) ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Unit ⊕ Y → Matrix (Fin 5) Y ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact lost kept a (fun _ : Unit ↦ A) decode := by
  classical
  let w : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  have hw : star w * w = (1 / 2 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ))
      (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa [w] using h
  have hsym : write (kept true ∘ ι) * symmetric w =
      write (kept false ∘ ι) * symmetric w := by
    ext y j
    simp only [Matrix.mul_apply, RouteOverlap.write_apply, Function.comp_apply]
    let rev : Fin 9 ≃ Fin 9 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    exact Fintype.sum_equiv rev _ _ fun x ↦ by
      change (if kept true (ι x) = y then (1 : ℂ) else 0) * symmetric w x j =
        (if kept false (ι x.rev) = y then 1 else 0) * symmetric w x.rev j
      rw [halign, Fin.rev_rev, symmetric_rev]
  obtain ⟨decode, hd, hx⟩ := RouteOverlap.exact_of_same_image (fun r ↦ kept r ∘ ι)
    (hk.comp hι) (symmetric w) (symmetric_gram w hw) hsym a ha
  refine ⟨write ι * symmetric w, ?_, decode, hd, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (write ι)ᴴ,
      RouteOverlap.write_gram _ hι, Matrix.one_mul, symmetric_gram w hw]
  · exact (exact_on_cell_iff lost kept ι e he a _ decode).mpr hx

/-- A common cell with injective disjoint route images attains its full
dimension in the multicell channel. -/
theorem exact_of_disjoint_cell {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C → X) (hι : Function.Injective ι)
    (e : Bool → E) (he : ∀ r i, lost r (ι i) = e r) (hk : ∀ r, Function.Injective (kept r))
    (hd : Disjoint (Set.range (kept false ∘ ι)) (Set.range (kept true ∘ ι)))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Bool ⊕ Y → Matrix C Y ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact lost kept a (fun _ : Unit ↦ write ι) decode := by
  classical
  have hid : write (id : C → C) = 1 := by
    ext x y
    simp [RouteOverlap.write_apply, Matrix.one_apply, eq_comm]
  obtain ⟨decode, hcomplete, h⟩ := RouteOverlap.exact_of_disjoint_restriction
    (fun r ↦ kept r ∘ ι) (fun r ↦ (hk r).comp hι) id Function.injective_id hd a ha
  rw [hid] at h
  have hx := (exact_on_cell_iff lost kept ι e he a (fun _ : Unit ↦ 1) decode).mpr h
  exact ⟨decode, hcomplete, by simpa only [Matrix.mul_one] using hx⟩

/-- Supplying the route makes the full cell recoverable on the multicell channel. -/
theorem exact_of_supplied_route {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (lost : Bool → X → E) (kept : Bool → X → Y) (ι : C → X) (hι : Function.Injective ι)
    (e : Bool → E) (he : ∀ r i, lost r (ι i) = e r) (hk : ∀ r, Function.Injective (kept r))
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ decode : Bool ⊕ (Bool × Y) → Matrix C (Bool × Y) ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
      Exact lost (fun r x ↦ (r, kept r x)) a (fun _ : Unit ↦ write ι) decode := by
  refine exact_of_disjoint_cell lost (fun r x ↦ (r, kept r x)) ι hι e he
    (fun r _ _ h ↦ hk r (congrArg Prod.snd h)) ?_ a ha
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact Bool.false_ne_true (congrArg Prod.fst hy).symm

end TDCSG.Physics.CrossCell
