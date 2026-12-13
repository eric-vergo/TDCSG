/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.FiniteErrorsGeometry
public import TDCSG.CriticalRadius.Basic
public import Mathlib.Analysis.Complex.Cardinality

import Mathlib.Data.Set.Finite.List
import TDCSG.Family.ShiftWord

/-!
# Point codes for finite families of disk permutations

* `exists_continuum_code`: for any finite family of disk permutation errors and any nonempty
  open ball, the sites of a nonempty open subball satisfy the Knill–Laflamme equations for the
  family. The open subball has cardinality continuum.
* `exists_point_code`: arbitrarily large finite point codes exist inside any nonempty open ball
  for any finite family of errors.
* `exists_subset_wordBall`: any finite set of actual disk permutations is contained in a word
  ball for some finite budget, using both generators and their inverses.
* `exists_wordBall_point_code`: at any positive disk radius and any word-length budget, an
  arbitrarily large finite point code in the disk union satisfies these equations for all errors
  within the budget.
-/

@[expose] public section

open Equiv Metric Set

namespace TDCSG.FiniteErrors

variable {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} {ι : Type*}

open Classical in
/-- The Knill–Laflamme equations on orthogonal point states for an error family `E`. -/
def KL (E : Finset (GG n₁ n₂ r₁ r₂)) (P : ι → ℂ) : Prop :=
  ∃ α : GG n₁ n₂ r₁ r₂ → GG n₁ n₂ r₁ r₂ → ℂ,
    ∀ g ∈ E, ∀ h ∈ E, ∀ i j : ι,
      (if g.val (P i) = h.val (P j) then 1 else 0) = α g h * (if i = j then 1 else 0)

/-- A reference point records the coincidences of the errors for every logical site. -/
def CommonSyndrome (E : Finset (GG n₁ n₂ r₁ r₂)) (P : ι → ℂ) (p : ℂ) : Prop :=
  ∀ g ∈ E, ∀ h ∈ E, ∀ i j : ι,
    g.val (P i) = h.val (P j) ↔ i = j ∧ g.val p = h.val p

/-- Restricting the family of errors preserves the Knill–Laflamme equations. -/
theorem KL.mono {E F : Finset (GG n₁ n₂ r₁ r₂)} {P : ι → ℂ} (hkl : KL F P)
    (hsub : E ⊆ F) : KL E P := by
  obtain ⟨α, hα⟩ := hkl
  exact ⟨α, fun g hg h hh ↦ hα g (hsub hg) h (hsub hh)⟩

/-- If the error family contains the identity, each error fixes either all sites or none. -/
theorem KL.same_fixing {E : Finset (GG n₁ n₂ r₁ r₂)} {P : ι → ℂ} (hkl : KL E P)
    (hone : 1 ∈ E) {g : GG n₁ n₂ r₁ r₂} (hg : g ∈ E) (i j : ι) :
    g.val (P i) = P i ↔ g.val (P j) = P j := by
  obtain ⟨α, hα⟩ := hkl
  have hi := hα g hg 1 hone i i
  have hj := hα g hg 1 hone j j
  simp only [Subgroup.coe_one, Perm.one_apply, ite_true, mul_one] at hi hj
  have he := hi.trans hj.symm
  by_cases hi' : g.val (P i) = P i <;> by_cases hj' : g.val (P j) = P j <;>
    simp [hi', hj'] at he ⊢

/-- A reference site recording exactly the collisions within the family gives the
Knill–Laflamme equations. -/
theorem kl_of_common_syndrome {E : Finset (GG n₁ n₂ r₁ r₂)} {P : ι → ℂ} {p : ℂ}
    (hs : CommonSyndrome E P p) : KL E P := by
  classical
  refine ⟨fun g h ↦ if g.val p = h.val p then 1 else 0, fun g hg h hh i j ↦ ?_⟩
  by_cases hij : i = j
  · subst j
    simp [hs g hg h hh i i]
  · simp [hs g hg h hh i j, hij]

/-- A site of a point code can serve as the reference for the common syndrome. -/
theorem kl_iff_common_syndrome {E : Finset (GG n₁ n₂ r₁ r₂)} {P : ι → ℂ} (a : ι) :
    KL E P ↔ CommonSyndrome E P (P a) := by
  refine ⟨?_, kl_of_common_syndrome⟩
  rintro ⟨α, hα⟩ g hg h hh i j
  by_cases hij : i = j
  · subst j
    have hi := hα g hg h hh i i
    have ha := hα g hg h hh a a
    simp only [ite_true, mul_one] at hi ha
    have he := hi.trans ha.symm
    by_cases hi' : g.val (P i) = h.val (P i) <;>
      by_cases ha' : g.val (P a) = h.val (P a) <;> simp [hi', ha'] at he ⊢
  · have he := hα g hg h hh i j
    have hn : g.val (P i) ≠ h.val (P j) := by
      intro hc
      simp [hij, hc] at he
    simp [hij, hn]

private theorem mk_ball (q : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Cardinal.mk (ball q δ) = Cardinal.continuum := by
  let f (t : Ioo (0 : ℝ) δ) : ball q δ := ⟨q + (t : ℝ), by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos t.property.1] using t.property.2⟩
  have hf : Function.Injective f := fun _ _ he ↦
    Subtype.ext (Complex.ofReal_injective (add_left_cancel (congrArg Subtype.val he)))
  exact le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_complex)
    ((Cardinal.mk_Ioo_real hδ).symm.trans_le (Cardinal.mk_le_of_injective hf))

/-- A nonempty open subball gives continuum many orthogonal sites obeying the
Knill–Laflamme equations for a fixed finite family. -/
theorem exists_continuum_code (E : Finset (GG n₁ n₂ r₁ r₂)) {p : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℂ, ∃ δ > (0 : ℝ), ball q δ ⊆ ball p ε ∧
      Cardinal.mk (ball q δ) = Cardinal.continuum ∧ KL E (Subtype.val : ball q δ → ℂ) := by
  obtain ⟨q, δ, hδ, hsub, hs⟩ := exists_common_syndrome_subball E hε
  refine ⟨q, δ, hδ, hsub, mk_ball q hδ, kl_of_common_syndrome (p := q) ?_⟩
  intro g hg h hh x y
  simpa only [Subtype.ext_iff] using hs g hg h hh x x.property y y.property

/-- An alphabet of any finite size can be encoded within any nonempty open ball. -/
theorem exists_point_code (E : Finset (GG n₁ n₂ r₁ r₂)) {p : ℂ} {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) : ∃ P : Fin N ↪ ℂ, (∀ i, P i ∈ ball p ε) ∧ KL E P := by
  obtain ⟨q, δ, hδ, hsub, hs⟩ := exists_common_syndrome_subball E hε
  let : Infinite (ball q δ) := Cardinal.aleph0_le_mk_iff.mp
    ((mk_ball q hδ).symm ▸ Cardinal.aleph0_lt_continuum.le)
  let P : Fin N ↪ ball q δ := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  refine ⟨P.trans (Function.Embedding.subtype _), fun i ↦ hsub (P i).property,
    kl_of_common_syndrome (p := q) ?_⟩
  intro g hg h hh i j
  exact (hs g hg h hh (P i) (P i).property (P j) (P j).property).trans
    ((Subtype.coe_injective.eq_iff.trans P.injective.eq_iff).and Iff.rfl)

private noncomputable def letterPerm (n : ℕ) (r : ℝ) (l : Letter) : GG n n r r :=
  ⟨l.perm n r, l.perm_mem_GG n r⟩

/-- The actual permutation represented by a word, with the first letter applied first. -/
@[no_expose] noncomputable def wordPerm (n : ℕ) (r : ℝ) (w : List Letter) : GG n n r r :=
  (w.reverse.map (letterPerm n r)).prod

@[simp] theorem wordPerm_nil (n : ℕ) (r : ℝ) : wordPerm n r [] = 1 := by
  simp [wordPerm]

private theorem wordPerm_cons (n : ℕ) (r : ℝ) (l : Letter) (w : List Letter) :
    wordPerm n r (l :: w) = wordPerm n r w * letterPerm n r l := by
  simp [wordPerm, List.reverse_cons]

theorem wordPerm_apply (n : ℕ) (r : ℝ) (w : List Letter) (z : ℂ) :
    (wordPerm n r w).val z = applyWord n r w z := by
  induction w generalizing z with
  | nil => rw [wordPerm_nil]; rfl
  | cons l w ih =>
    rw [wordPerm_cons]
    exact ih (l.perm n r z)

private theorem wordPerm_append (n : ℕ) (r : ℝ) (u v : List Letter) :
    wordPerm n r (u ++ v) = wordPerm n r v * wordPerm n r u := by
  simp [wordPerm]

private theorem wordPerm_inverse (n : ℕ) (r : ℝ) (w : List Letter) :
    wordPerm n r (w.reverse.map Family.inverseLetter) = (wordPerm n r w)⁻¹ := by
  have hl (l : Letter) : letterPerm n r (Family.inverseLetter l) = (letterPerm n r l)⁻¹ := by
    cases l <;> apply Subtype.ext <;> simp [Family.inverseLetter, letterPerm, Letter.perm]
  simp only [wordPerm, ← List.map_reverse, List.reverse_reverse, List.map_map,
    List.prod_inv_reverse]
  congr 1
  exact List.map_congr_left (fun l _ ↦ hl l)

/-- Every element of the disk group is represented by a word in the four letters. -/
theorem exists_wordPerm_eq {n : ℕ} {r : ℝ} (g : GG n n r r) :
    ∃ w, wordPerm n r w = g := by
  suffices ∀ x ∈ GG n n r r, ∃ w, (wordPerm n r w).val = x by
    obtain ⟨w, hw⟩ := this g.val g.property
    exact ⟨w, Subtype.ext hw⟩
  intro x hg
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨[.a], by simp [wordPerm_cons, letterPerm, Letter.perm]⟩
    · exact ⟨[.b], by simp [wordPerm_cons, letterPerm, Letter.perm]⟩
  | one => exact ⟨[], by rw [wordPerm_nil]; rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨u, hu⟩ := hg
    obtain ⟨v, hv⟩ := hh
    exact ⟨v ++ u, by rw [wordPerm_append, Subgroup.coe_mul, hu, hv]⟩
  | inv g _ hg =>
    obtain ⟨w, hw⟩ := hg
    exact ⟨w.reverse.map Family.inverseLetter, by rw [wordPerm_inverse, Subgroup.coe_inv, hw]⟩

/-- The finite family of actual permutations represented by words of length at most `B`. -/
@[no_expose] noncomputable def wordBall (n : ℕ) (r : ℝ) (B : ℕ) : Finset (GG n n r r) := by
  classical
  letI : Finite Letter := Finite.of_surjective (fun i : Fin 4 ↦ ![Letter.a, .aInv, .b, .bInv] i)
    (fun l ↦ by cases l; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩])
  exact (List.finite_length_le Letter B).toFinset.image (wordPerm n r)

theorem mem_wordBall {n : ℕ} {r : ℝ} {B : ℕ} {g : GG n n r r} :
    g ∈ wordBall n r B ↔ ∃ w, w.length ≤ B ∧ wordPerm n r w = g := by
  classical
  simp only [wordBall, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq]

theorem one_mem_wordBall (n : ℕ) (r : ℝ) (B : ℕ) : (1 : GG n n r r) ∈ wordBall n r B :=
  mem_wordBall.mpr ⟨[], Nat.zero_le _, wordPerm_nil n r⟩

theorem wordBall_mono (n : ℕ) (r : ℝ) : Monotone (wordBall n r) := by
  intro B C h g hg
  obtain ⟨w, hw, rfl⟩ := mem_wordBall.mp hg
  exact mem_wordBall.mpr ⟨w, hw.trans h, rfl⟩

/-- A single word-length budget covers every element of a fixed finite family. -/
theorem exists_subset_wordBall {n : ℕ} {r : ℝ} (E : Finset (GG n n r r)) :
    ∃ B, E ⊆ wordBall n r B := by
  choose w hw using fun g : GG n n r r ↦ exists_wordPerm_eq g
  refine ⟨E.sup (fun g ↦ (w g).length), fun g hg ↦ ?_⟩
  exact mem_wordBall.mpr ⟨w g, Finset.le_sup (f := fun g ↦ (w g).length) hg, hw g⟩

/-- At every positive radius and finite word-length budget, the Knill–Laflamme equations
for the whole word ball hold on arbitrarily large finite point alphabets in the disk union. -/
theorem exists_wordBall_point_code {n : ℕ} {r : ℝ} (hr : 0 < r) (B N : ℕ) :
    ∃ P : Fin N ↪ ℂ, (∀ i, P i ∈ diskUnion r r) ∧ KL (wordBall n r B) P := by
  obtain ⟨P, hP, hkl⟩ := exists_point_code (wordBall n r B) (p := leftCenter) hr N
  exact ⟨P, fun i ↦ Or.inl (ball_subset_closedBall (hP i)), hkl⟩

end TDCSG.FiniteErrors

end
