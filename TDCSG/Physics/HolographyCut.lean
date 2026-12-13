/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.HolographyDisk
public import TDCSG.Tensor.Cut

/-!
# Cuts of placed records

* If the other side distinguishes all labels, the flattening rank counts the
  distinct restrictions to the cut.
* For two distinct records, log rank is one precisely when the cut splits
  the sites of disagreement. The integrated cut value is their mean-width
  functional, equal to distance for two such positions.
-/

@[expose] public section

noncomputable section

open TDCSG.Tensor

namespace TDCSG.Physics.Holography

variable {X R E F : Type*} {D : F → Type*}

open Classical in
/-- Incidence matrix of pairs of readings. -/
def incidence (A : X → R) (B : X → E) : Matrix R E ℂ :=
  Matrix.of fun a b ↦ if ∃ x, A x = a ∧ B x = b then 1 else 0

theorem rank_incidence [DecidableEq R] [Fintype X] [Fintype E] (A : X → R) {B : X → E}
    (hb : Function.Injective B) :
    (incidence A B).rank = (Finset.univ.image A).card := by
  let S := Finset.univ.image A
  choose x hx using fun a : S ↦ Finset.mem_image.mp a.property
  have he : (incidence A B).submatrix (fun a : S ↦ a.val) (fun a : S ↦ B (x a)) = 1 := by
    ext a b
    simp [incidence, hb.eq_iff, (hx b).2, Matrix.one_apply, eq_comm]
  apply le_antisymm
  · apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro a ha
    funext b
    have hn : ¬ ∃ x, A x = a ∧ B x = b := by
      rintro ⟨x, hx, -⟩
      exact ha (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    simp [Matrix.row, incidence, hn]
  · have h := (incidence A B).rank_submatrix_le (fun a : S ↦ a.val) (fun a : S ↦ B (x a))
    rwa [he, Matrix.rank_one, Fintype.card_coe] at h

open Classical in
/-- Equal amplitudes on the image of the full register assignment. -/
def placed (f : X → ∀ i, D i) (a : ∀ i, D i) : ℂ :=
  if ∃ x, f x = a then 1 else 0

/-- Read only the registers in U. -/
def restrict (f : X → ∀ i, D i) (U : Set F) (x : X) (i : U) : D i := f x i

theorem flatten_placed (f : X → ∀ i, D i) (U : Set F) :
    flatten (placed f) U = incidence (restrict f U) (restrict f Uᶜ) := by
  ext a b
  simp only [flatten, Matrix.of_apply, placed, incidence]
  congr 1
  apply propext
  apply exists_congr
  intro x
  constructor
  · rintro h
    constructor
    · funext i
      simp [restrict, h, merge, i.property]
    · funext i
      simp [restrict, h, merge, show i.val ∉ U from i.property]
  · rintro ⟨ha, hb⟩
    funext i
    by_cases hi : i ∈ U
    · simpa only [merge, restrict, dite_eq_left hi] using congrFun ha ⟨i, hi⟩
    · simpa only [merge, restrict, dite_eq_right hi] using congrFun hb ⟨i, hi⟩

variable [Fintype F] [∀ i, Fintype (D i)]

open Classical in
theorem rank_placed [Fintype X] (f : X → ∀ i, D i) (U : Set F)
    (h : Function.Injective (restrict f Uᶜ)) :
    (flatten (placed f) U).rank = (Finset.univ.image (restrict f U)).card := by
  rw [flatten_placed, rank_incidence _ h]

open Classical in
/-- The two logical symbols disagree at this register. -/
def differs (f : Bool → ∀ i, D i) (i : F) : Bool := decide (f false i ≠ f true i)

omit [Fintype F] [∀ i, Fintype (D i)] in
theorem restrict_injective_iff (f : Bool → ∀ i, D i) (U : Set F) :
    Function.Injective (restrict f U) ↔ true ∈ differs f '' U := by
  have h : Function.Injective (restrict f U) ↔ restrict f U false ≠ restrict f U true := by
    exact ⟨fun hi ↦ hi.ne (by decide), fun hn i j he ↦ by
      cases i <;> cases j <;> first | rfl | exact (hn he).elim | exact (hn he.symm).elim⟩
  rw [h]
  simp [funext_iff, restrict, differs]

private theorem card_bool_image [DecidableEq R] (g : Bool → R) :
    (Finset.univ.image g).card = if Function.Injective g then 2 else 1 := by
  split
  next h => rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_bool]
  next h =>
    have he : g false = g true := by
      by_contra hn
      apply h
      intro i j hij
      cases i <;> cases j <;> first | rfl | exact (hn hij).elim | exact (hn hij.symm).elim
    simp [show (Finset.univ : Finset Bool) = {false, true} by decide, he]

open Classical in
theorem logRank_placed (f : Bool → ∀ i, D i) (hf : Function.Injective f) (U : Set F) :
    logRank (placed f) U = if Split (differs f) U true then 1 else 0 := by
  have hs : Split (differs f) U true ↔
      Function.Injective (restrict f U) ∧ Function.Injective (restrict f Uᶜ) := by
    simp only [restrict_injective_iff, Split]
  rw [logRank, hs]
  by_cases hb : Function.Injective (restrict f Uᶜ)
  · rw [rank_placed _ _ hb, card_bool_image]
    by_cases ha : Function.Injective (restrict f U) <;>
      simp [ha, hb]
  · have ha : Function.Injective (restrict f U) := by
      rw [restrict_injective_iff] at hb ⊢
      by_contra hn
      apply Bool.false_ne_true
      apply hf
      funext i
      by_contra h
      have hd : differs f i = true := by simp [differs, h]
      by_cases hi : i ∈ U
      · exact hn ⟨i, hi, hd⟩
      · exact hb ⟨i, hi, hd⟩
    have he : (flatten (placed f) U).transpose = incidence (restrict f Uᶜ) (restrict f U) := by
      rw [flatten_placed]
      ext
      simp [incidence, and_comm]
    rw [← Matrix.rank_transpose, he, rank_incidence _ ha, card_bool_image]
    simp [hb]

theorem cutValue_placed (z : F → ℂ) (f : Bool → ∀ i, D i) (hf : Function.Injective f) :
    cutValue z (placed f) = delta (sites z (differs f) true) := by
  have he (t : ℝ) : (∫ h, logRank (placed f) (above z t h)) =
      width (sites z (differs f) true) t := by
    simp_rw [logRank_placed f hf]
    simpa only [contribution, mul_one] using (contribution_integral z (differs f) true 1 t).2
  simp only [cutValue, he, delta]

/-- The two endpoint inputs, read at the two disk centres. -/
def endpointRecords (n : ℕ) (r : ℝ) (x i : Bool) : Bool :=
  let v := (pair n r ∘ probes r) (if x then 2 else 0)
  if i then v.2 else v.1

/-- These two labels lose coherence on either single-site erasure, but their
equal superposition has a nonzero integrated cut value. -/
theorem cutValue_endpoints (n : ℕ) {r : ℝ} (hr : 1 < r) (z : Bool → ℂ) :
    cutValue z (placed (D := fun _ ↦ Bool) (endpointRecords n r)) =
      dist (z false) (z true) := by
  have he : endpointRecords n r = fun x i ↦ decide (x = i) := by
    funext x i
    unfold endpointRecords
    rw [pair_probes n hr]
    cases x <;> cases i <;> rfl
  rw [he, cutValue_placed]
  · rw [show sites z (differs (D := fun _ ↦ Bool) (fun x i : Bool ↦ decide (x = i))) true =
        {z false, z true} by
          simp [sites, differs, show (Finset.univ : Finset Bool) = {false, true} by decide]]
    exact delta_pair _ _
  · intro x y h
    simpa [eq_comm] using (congrFun h y)

end TDCSG.Physics.Holography
