/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerSlots
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Counting the cost of a permutation test

An orbit is determined by the untouched letters and the multiset of
color-letter pairs. This gives a finite spanning family even though the
low-rank factors being tested can be arbitrary complex vectors.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open Equiv Module

variable {I K : Type*}

/-- Permutations on the words of crossing labels. -/
def words (I K : Type*) : Representation ℂ (Perm I) ((I → K) → ℂ) where
  toFun g :=
    { toFun := fun f x ↦ f (x ∘ g)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype I] [DecidableEq I] [Fintype K] {l r : ℕ}

/-- Upper bound on the dimension removed by one local test. -/
def cost (t l r D : ℕ) : ℕ :=
  2 ^ t * (r ^ l * (D ^ (t - l) * (r * D + l - 1).choose l))

private abbrev Window (I : Type*) (l : ℕ) := {s : Finset I // s.card = l}

private abbrev Record (s : Window I l) (K : Type*) (r : ℕ) :=
  (↥(s.valᶜ) → K) × Sym (Fin r × K) l

private def record (s : Window I l) (w : ↥s.val → Fin r) (x : I → K) : Record s K r :=
  ⟨fun i ↦ x i, Sym.mk (univ.val.map (fun i : ↥s.val ↦ (w i, x i)))
    (by rw [Multiset.card_map, ← card_def, card_univ, Fintype.card_coe, s.property])⟩

omit [Fintype I] [DecidableEq I] [Fintype K] in
private theorem reindex {X A : Type*} [Fintype X] {f g : X → A}
    (h : univ.val.map f = univ.val.map g) : ∃ p : Perm X, ∀ i, g (p i) = f i := by
  classical
  have he (a : A) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    have hm := congrArg (Multiset.count a) h
    simpa only [Multiset.count_map, ← filter_val, ← card_def,
      Fintype.card_subtype, eq_comm (a := a)] using hm
  let e := fun a ↦ Fintype.equivOfCardEq (he a)
  exact ⟨ofFiberEquiv e, ofFiberEquiv_map e⟩

omit [Fintype K] in
private theorem same_record {s : Window I l} {w : ↥s.val → Fin r} {v : I → ℕ}
    {t : Finset I} (hst : s.val ⊆ t) (hw : ∀ i j, w i = w j → v i = v j)
    {x y : I → K} (he : record s w x = record s w y) :
    ∃ g ∈ stabilizer t v, y ∘ g = x := by
  obtain ⟨p, hp⟩ := reindex (congrArg (fun z ↦ z.2.val) he)
  have hm (i : ↥s.val) : w (p i) = w i ∧ y (p i) = x i := Prod.mk.inj (hp i)
  refine ⟨Perm.ofSubtype p, ⟨fun i ↦ ?_, fun i hi ↦
    Perm.ofSubtype_apply_of_not_mem p (mt (@hst i) hi)⟩, ?_⟩
  · by_cases hi : i ∈ s.val
    · rw [Perm.ofSubtype_apply_of_mem p hi]
      exact hw _ _ (hm ⟨i, hi⟩).1
    · rw [Perm.ofSubtype_apply_of_not_mem p hi]
  · funext i
    rw [Function.comp_apply]
    by_cases hi : i ∈ s.val
    · rw [Perm.ofSubtype_apply_of_mem p hi]
      exact (hm ⟨i, hi⟩).2
    · rw [Perm.ofSubtype_apply_of_not_mem p hi]
      exact congrFun (congrArg Prod.fst he.symm) (⟨i, mem_compl.mpr hi⟩ : ↥(s.valᶜ))

private abbrev Index (I K : Type*) [Fintype I] [DecidableEq I] (l r : ℕ) :=
  Σ s : Window I l, (↥s.val → Fin r) × Record s K r

open Classical in
private def indicator (z : Index I K l r) (x : I → K) : ℂ :=
  if record z.1 z.2.1 x = z.2.2 then 1 else 0

omit [Fintype K] in
private theorem span_le [Finite K] (l r : ℕ) :
    bad (colors I l r) (words I K) ≤ Submodule.span ℂ (Set.range (indicator (I := I)
      (K := K) (l := l) (r := r))) := by
  classical
  let := Fintype.ofFinite K
  apply Submodule.span_le.mpr
  rintro f ⟨_, ⟨t, v, hl, hr, rfl⟩, hf⟩
  obtain ⟨s', hs', he⟩ := exists_subset_card_eq hl
  let s : Window I l := ⟨s', he⟩
  obtain ⟨e⟩ : Nonempty (↥(t.image v) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr)
  let w : ↥s.val → Fin r := fun i ↦ e ⟨v i, mem_image.mpr ⟨_, hs' i.property, rfl⟩⟩
  have hw (i j) (h : w i = w j) : v i = v j := congrArg Subtype.val (e.injective h)
  have hconst {x y : I → K} (h : record s w x = record s w y) : f x = f y := by
    obtain ⟨g, hg, hg'⟩ := same_record hs' hw h
    rw [← hg']
    exact congrFun (hf g hg) y
  let F := fun z : Record s K r ↦ if h : ∃ x, record s w x = z then f h.choose else 0
  have hh (x) : F (record s w x) = f x := by
    have hex : ∃ y, record s w y = record s w x := ⟨x, rfl⟩
    rw [show F _ = _ from dite_eq_left hex]
    exact hconst hex.choose_spec
  have heq : f = ∑ z : Record s K r, F z • indicator (l := l) (r := r) ⟨s, w, z⟩ := by
    funext x
    simp [Finset.sum_apply, indicator, hh]
  rw [heq]
  exact Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Quantitative dimension estimate for the removed space. -/
theorem dimension (I K : Type*) [Fintype I] [Fintype K] (l r : ℕ) :
    finrank ℂ (bad (colors I l r) (words I K)) ≤ cost (Fintype.card I) l r (Fintype.card K) := by
  classical
  refine (Submodule.finrank_mono (span_le l r)).trans ((finrank_range_le_card _).trans ?_)
  unfold Index
  rw [Fintype.card_sigma]
  let D := Fintype.card K
  let n := r ^ l * (D ^ (Fintype.card I - l) * (r * D + l - 1).choose l)
  have h (s : Window I l) : Fintype.card ((↥s.val → Fin r) × Record s K r) = n := by
    simp [n, D, Record, s.property, Sym.card_sym_eq_choose]
  simp_rw [h, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right n ((Fintype.card_subtype_le _).trans_eq Fintype.card_finset)

end

end TDCSG.Tensor.Laminar.Power
