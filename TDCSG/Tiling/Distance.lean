/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.CodePatch
public import Mathlib.Logic.Equiv.Prod

/-! # Exact distance on a finite tensor register -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code

namespace TDCSG.Tiling.Distance

variable {S A L : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  [DecidableEq L]

/-- Orthonormal logical columns, in the basis of all physical words. -/
def IsCode (V : L → (S → A) → ℂ) : Prop :=
  ∀ i j, overlap (V i) (V j) = if i = j then 1 else 0

/-- Scalar multiple of the identity in the logical basis. -/
def Scalar (M : L → L → ℂ) : Prop :=
  ∃ c : ℂ, ∀ i j, M i j = if i = j then c else 0

/-- Separate the erased symbols from the symbols sent to the receiver. -/
def split (s : Finset S) : (S → A) ≃ (s → A) × ({k : S // k ∉ s} → A) :=
  Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ ↦ A)

/-- One branch of the erased code in the surviving computational basis. -/
def branch (V : L → (S → A) → ℂ) (s : Finset S) (i : L) (e : s → A)
    (r : {k : S // k ∉ s} → A) : ℂ :=
  V i ((split s).symm (e, r))

/-- Erased matrix unit compressed to the logical space. -/
def unitGram (V : L → (S → A) → ℂ) (s : Finset S) (e f : s → A) (i j : L) : ℂ :=
  overlap (branch V s i e) (branch V s j f)

/-- Scalar compression of every operator on the erased sites. -/
def Detects (V : L → (S → A) → ℂ) (s : Finset S) : Prop :=
  ∀ M : (s → A) → (s → A) → ℂ, Scalar fun i j ↦ ∑ e, ∑ f, M e f * unitGram V s e f i j

/-- Least number of sites supporting an undetected operator. -/
def distance (V : L → (S → A) → ℂ) : ℕ :=
  sInf {n | ∃ s : Finset S, s.card = n ∧ ¬ Detects V s}

/-- Compression of the projector specifying a word on a set of sites. -/
def cylinder (V : L → (S → A) → ℂ) (s : Finset S) (x : S → A) (i j : L) : ℂ :=
  ∑ y, if (∀ k ∈ s, y k = x k) then conj (V i y) * V j y else 0


variable {V : L → (S → A) → ℂ} {s : Finset S}

omit [DecidableEq A] in
/-- Testing all erased matrix units suffices, including off-diagonal units. -/
theorem detects_iff : Detects V s ↔ ∀ e f, Scalar (unitGram V s e f) := by
  classical
  constructor
  · intro h e f
    simpa [ite_mul] using h (fun a b ↦ if e = a then if f = b then 1 else 0 else 0)
  · intro h M
    unfold Scalar at h
    choose c hc using h
    exact ⟨∑ e, ∑ f, M e f * c e f, fun i j ↦ by
      by_cases hij : i = j <;> simp [hc, hij]⟩

omit [DecidableEq A] in
theorem distance_le (h : ¬ Detects V s) : distance V ≤ s.card :=
  Nat.sInf_le ⟨s, rfl, h⟩

omit [DecidableEq A] [DecidableEq L] in
theorem sum_unitGram (V : L → (S → A) → ℂ) (s : Finset S) (i j : L) :
    ∑ e, unitGram V s e e i j = overlap (V i) (V j) := by
  rw [overlap, ← (split s).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [DecidableEq L] in
/-- Cylinder projectors are among the local operators. -/
theorem cylinder_eq (V : L → (S → A) → ℂ) (s : Finset S) (x : S → A) :
    cylinder V s x = unitGram V s ((split s x).1) ((split s x).1) := by
  funext i j
  have he (y : S → A) : (∀ k ∈ s, y k = x k) ↔ (split s y).1 = (split s x).1 :=
    ⟨fun h ↦ funext fun k ↦ h k k.property, fun h k hk ↦ congrFun h ⟨k, hk⟩⟩
  unfold cylinder
  simp_rw [he]
  rw [← (split s).symm.sum_comp, Fintype.sum_prod_type]
  simp [unitGram, overlap, branch]

theorem Detects.cylinder (h : Detects V s) (x : S → A) : Scalar (cylinder V s x) := by
  rw [cylinder_eq]
  exact detects_iff.mp h _ _

omit [DecidableEq A] in
/-- Zero sites always pass the full operator test. -/
theorem IsCode.detects_empty (h : IsCode V) : Detects V ∅ := by
  classical
  apply detects_iff.mpr
  intro e f
  have hu : ∀ d : (∅ : Finset S) → A, d = e := fun d ↦
    funext fun i ↦ False.elim (Finset.notMem_empty i.val i.property)
  rw [hu f]
  refine ⟨1, fun i j ↦ ?_⟩
  have he := (sum_unitGram V ∅ i j).trans (h i j)
  rwa [Finset.sum_eq_single e
    (fun d _ hde ↦ (hde (hu d)).elim)
    (by simp only [Finset.mem_univ, not_true, false_implies])] at he

end TDCSG.Tiling.Distance
