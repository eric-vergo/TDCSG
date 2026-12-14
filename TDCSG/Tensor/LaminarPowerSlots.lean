/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerGrid
public import TDCSG.Tensor.LaminarAction
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Fintype.Perm

/-!
# Slot permutations on one side of a cut

The stabilizers of colored subsets cover all repetitions of at most
the specified number of left factors. A laminar family allows all
the resulting tests to be applied together.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open Equiv WithLp
open scoped InnerProductSpace

variable {I F C : Type*} {D : F → Type*}

/-- Permute within equal colors on the designated subset, fixing its exterior. -/
def stabilizer (s : Finset I) (w : I → ℕ) : Subgroup (Perm I) where
  carrier := {g | (∀ i, w (g i) = w i) ∧ ∀ i ∉ s, g i = i}
  one_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' := fun {g h} hg hh ↦ ⟨fun i ↦ (hg.1 _).trans (hh.1 i), fun i hi ↦ by
    rw [Perm.mul_apply, hh.2 i hi, hg.2 i hi]⟩
  inv_mem' := fun {g} hg ↦ ⟨fun i ↦ by simpa using (hg.1 (g⁻¹ i)).symm,
    fun i hi ↦ g.injective (by simp [hg.2 i hi])⟩

/-- At least `l` slots colored by at most `r` colors. -/
def colors (I : Type*) (l r : ℕ) : Family (Perm I) where
  allows H := ∃ (s : Finset I) (w : I → ℕ),
    l ≤ s.card ∧ (s.image w).card ≤ r ∧ H = stabilizer s w
  conj := by
    rintro _ ⟨s, w, hl, hr, rfl⟩ g
    let t := s.map g.toEmbedding
    refine ⟨stabilizer t (w ∘ g.symm), ⟨t, w ∘ g.symm, by simpa [t], ?_, rfl⟩,
      fun k hk ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩⟩
    · refine le_trans (card_le_card ?_) hr
      rintro _ hx
      obtain ⟨x, hx₁, rfl⟩ := mem_image.mp hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx₁
      exact mem_image.mpr ⟨i, hi, by simp⟩
    · simpa [Function.comp_def] using hk.1 (g i)
    · have hn : g i ∉ t := by simpa [t]
      simp [hk.2 _ hn]

open Classical in
/-- Rearrange only the sites belonging to `U`. -/
def shuffle (U : Set F) (g : Perm I) (x : I → ∀ i, D i) (j : I) (i : F) : D i :=
  if i ∈ U then x (g j) i else x j i

/-- The permutation action on coefficient arrays. -/
def slots (D : F → Type*) (U : Set F) :
    Representation ℂ (Perm I) ((I → ∀ i, D i) → ℂ) where
  toFun g :=
    { toFun := fun Y x ↦ Y (shuffle U g x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext Y x
    change Y (shuffle U 1 x) = Y x
    congr 1
    ext
    simp [shuffle]
  map_mul' g h := by
    ext Y x
    change Y (shuffle U (g * h) x) = Y (shuffle U h (shuffle U g x))
    congr 1
    funext i j
    by_cases hj : j ∈ U <;> simp [shuffle, hj]

/-- Identify arrays with Euclidean space for the Frobenius metric. -/
abbrev euclid (X : Type*) := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm

variable [Fintype I] [DecidableEq I] [Fintype F] [∀ i, Fintype (D i)]

open Classical in
/-- A single test with the prescribed slot and color thresholds. -/
def localTest (D : F → Type*) (U : Set F) (l r : ℕ) :
    Module.End ℂ ((I → ∀ i, D i) → ℂ) :=
  test (exists_certificate (colors I l r)).choose (slots D U)

open Classical in
theorem slots_unitary (U : Set F) :
    IsUnitary (slots (I := I) D U) (euclid _) := by
  intro g x y
  have he (k : Perm I) (a : I → ∀ i, D i) : shuffle U k⁻¹ (shuffle U k a) = a := by
    funext i j
    by_cases hj : j ∈ U <;> simp [shuffle, hj]
  let e : Perm (I → ∀ i, D i) :=
    ⟨shuffle U g, shuffle U g⁻¹, he g, fun x ↦ by simpa using he g⁻¹ x⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

open Classical in
omit [Fintype F] [∀ i, Fintype (D i)] in
private theorem local_commute {U V : Set F} (h : U ⊆ V ∨ Disjoint U V)
    (l r : ℕ) (g : Perm I) :
    Commute (slots D V g) (localTest D U l r) := by
  let c := (exists_certificate (colors I l r)).choose
  have hc : Certificate (colors I l r) c := (exists_certificate _).choose_spec
  unfold localTest test
  refine (Commute.one_right _).sub_right (Commute.smul_right ?_ _)
  change slots D V g * (∑ k, (c k⁻¹ : ℂ) • slots D U k) =
    (∑ k, (c k⁻¹ : ℂ) • slots D U k) * slots D V g
  rw [mul_sum, sum_mul]
  rcases h with h | h
  · refine Fintype.sum_equiv ((Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)) _ _ fun k ↦ ?_
    change _ = (c (g * k * g⁻¹)⁻¹ : ℂ) • slots D U (g * k * g⁻¹) * slots D V g
    have he : c (g * k * g⁻¹)⁻¹ = c k⁻¹ := by
      rw [mul_inv_rev, hc.1, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    rw [he, mul_smul_comm, smul_mul_assoc]
    congr 1
    ext Y x
    change Y (shuffle U k (shuffle V g x)) =
      Y (shuffle V g (shuffle U (g * k * g⁻¹) x))
    congr 1
    funext i j
    by_cases hj : j ∈ U
    · simp [shuffle, hj, h hj]
    · by_cases hv : j ∈ V <;> simp [shuffle, hj, hv]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    ext Y x
    change Y (shuffle U k (shuffle V g x)) = Y (shuffle V g (shuffle U k x))
    congr 1
    funext i j
    by_cases hj : j ∈ U
    · simp [shuffle, hj, Set.disjoint_left.mp h hj]
    · by_cases hv : j ∈ V <;> simp [shuffle, hj, hv]

omit [Fintype F] [∀ i, Fintype (D i)] in
private theorem local_pair {U V : Set F} (h : U ⊆ V ∨ Disjoint U V) (l r t : ℕ) :
    Commute (localTest (I := I) D U l r) (localTest D V l t) := by
  unfold localTest test
  refine (Commute.one_right _).sub_right (Commute.smul_right ?_ _)
  exact Commute.sum_right _ _ _ fun g _ ↦ (local_commute h l r g).symm.smul_right _

variable {S : C → Set F}

open Classical in
/-- Apply one local test per chosen cut in any order. -/
def joint (D : F → Type*) (hs : Compatible S) (l : ℕ) (r : C → ℕ) (s : Finset C) :
    Module.End ℂ ((I → ∀ i, D i) → ℂ) :=
  s.noncommProd (fun c ↦ localTest D (S c) l (r c)) (by
    intro a _ b _ _
    rcases hs a b with h | h | h
    · exact local_pair (Or.inl h) l _ _
    · exact (local_pair (Or.inl h) l _ _).symm
    · exact local_pair (Or.inr h) l _ _)

open Classical in
omit [Fintype F] [∀ i, Fintype (D i)] in
theorem joint_integral (hs : Compatible S) (l : ℕ) (r : C → ℕ) (s : Finset C) :
    Integral ((Fintype.card I).factorial ^ s.card) (joint (I := I) D hs l r s) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [joint, noncommProd_empty, card_empty, pow_zero]
    intro a Y hy
    simpa using hy
  | @insert c s hc ih =>
    rw [joint, noncommProd_insert_of_notMem _ _ _ _ hc, card_insert_of_notMem hc, pow_succ']
    refine Integral.comp ?_ ih
    rw [← Fintype.card_perm]
    exact integral_test _ _ fun g _ _ h x ↦ h (shuffle _ g x)

open Classical in
theorem joint_norm (hs : Compatible S) (l : ℕ) (r : C → ℕ) (s : Finset C)
    (Y : (I → ∀ i, D i) → ℂ) :
    size (joint D hs l r s Y) ≤ size Y := by
  unfold joint
  refine noncommProd_induction s (fun c ↦ localTest (I := I) D (S c) l (r c)) _
    (fun P ↦ ∀ x, size (P x) ≤ size x) (fun _ Q hp hq x ↦ (hp (Q x)).trans (hq x))
    (fun _ ↦ le_rfl) ?_ Y
  intro c _ x
  exact (exists_certificate (colors I l (r c))).choose_spec.norm_le
    (slots D (S c)) (slots_unitary (D := D) (I := I) (S c)) x

open Classical in
omit [Fintype F] [∀ i, Fintype (D i)] in
theorem joint_kill [Finite F] [∀ i, Finite (D i)] (hs : Compatible S) (l : ℕ)
    (r : C → ℕ) {s : Finset C} {c : C}
    (hc : c ∈ s) {Y : (I → ∀ i, D i) → ℂ}
    (hy : Y ∈ bad (colors I l (r c)) (slots D (S c))) : joint D hs l r s Y = 0 := by
  let := Fintype.ofFinite F
  let := fun i ↦ Fintype.ofFinite (D i)
  rw [joint, ← noncommProd_erase_mul s hc, mul_apply_eq_comp]
  have he : localTest D (S c) l (r c) Y = 0 :=
    (exists_certificate _).choose_spec.kill (slots D (S c))
      (slots_unitary (D := D) (I := I) (S c)) hy
  rw [he, map_zero]

end

end TDCSG.Tensor.Laminar.Power
