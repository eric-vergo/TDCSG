/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCode
public import TDCSG.Tiling.SwitchCodeProjection

/-! # Removing fixed columns from an erasure-correcting switch code -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

variable {n : ℕ}

/-- A singleton matrix unit on the computational basis. The update is on
the second factor of the logical overlap. -/
theorem gram_update (V : Fin k → Word m → ℂ) (t : Fin m) (a b : Bool) (i j : Fin k) :
    unitGram V {t} (fun _ ↦ a) (fun _ ↦ b) i j =
      ∑ w, if w t = a then conj (V i w) * V j (Function.update w t b) else 0 := by
  let f := fun r ↦ (Distance.split {t}).symm (fun _ ↦ a, r)
  have hf : Function.Injective f := fun _ _ he ↦ (Prod.mk.inj
    ((Distance.split {t}).symm.injective he)).2
  have hsplit (r) : Distance.split {t} (f r) = (fun _ ↦ a, r) :=
    (Distance.split {t}).apply_symm_apply _
  rw [unitGram, overlap]
  apply Fintype.sum_of_injective f hf
  · intro w hw
    have hn : w t ≠ a := by
      intro he
      apply hw
      refine ⟨(Distance.split {t} w).2, (Distance.split {t}).symm_apply_eq.mpr ?_⟩
      refine Prod.ext ?_ rfl
      funext l
      change a = w l.val
      rw [Finset.mem_singleton.mp l.property, he]
    rw [ite_eq_right hn]
  · intro r
    have ha : f r t = a := congrFun (congrArg Prod.fst (hsplit r)) ⟨t, by simp⟩
    have he : Function.update (f r) t b =
        (Distance.split {t}).symm (fun _ ↦ b, r) := by
      apply (Distance.split {t}).eq_symm_apply.mpr
      apply Prod.ext
      · funext l
        change Function.update (f r) t b l.val = b
        rw [Finset.mem_singleton.mp l.property, Function.update_self]
      · funext l
        change Function.update (f r) t b l.val = r l
        rw [Function.update_of_ne (by simpa using l.property : l.val ≠ t)]
        exact congrFun (congrArg Prod.snd (hsplit r)) l
    rw [ite_eq_left ha, he]
    rfl

/-- Inject the smaller basis by filling the other coordinates from a fixed word. -/
def pad (f : Fin n ↪ Fin m) (v : Word m) (w : Word n) : Word m := Function.extend f w v

theorem pad_apply (f : Fin n ↪ Fin m) (v : Word m) (w : Word n) (t : Fin n) :
    pad f v w (f t) = w t := f.injective.extend_apply _ _ _

theorem pad_injective (f : Fin n ↪ Fin m) (v : Word m) : Function.Injective (pad f v) := by
  intro u w h
  funext t
  rw [← pad_apply f v u t, h, pad_apply]

theorem pad_update (f : Fin n ↪ Fin m) (v : Word m) (w : Word n) (t : Fin n) (b : Bool) :
    pad f v (Function.update w t b) = Function.update (pad f v w) (f t) b := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨l, rfl⟩ := hj
    simp only [pad_apply, Function.update_apply, f.injective.eq_iff]
  · rw [Function.update_of_ne (by exact fun h ↦ hj ⟨t, h.symm⟩ : j ≠ f t)]
    exact (Function.extend_apply' _ _ _ hj).trans (Function.extend_apply' _ _ _ hj).symm

/-- Restricting the input of all columns to the padded words preserves
orthonormality and all matrix units at the retained bits. -/
theorem restrict_code (f : Fin n ↪ Fin m) (v : Word m)
    (hp : ∀ i w, V i w ≠ 0 → pad f v (w ∘ f) = w) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) [NeZero k] :
    IsCode (fun i ↦ V i ∘ pad f v) ∧ ∀ t, Recoverable (fun i ↦ V i ∘ pad f v) {t} := by
  let W := fun i ↦ V i ∘ pad f v
  have hz (i) (w) (hw : w ∉ Set.range (pad f v)) : V i w = 0 := by
    by_contra he
    exact hw ⟨_, hp i w he⟩
  have hc' : IsCode W := by
    intro i j
    rw [← hc i j, overlap, overlap]
    exact Fintype.sum_of_injective _ (pad_injective f v) _ _
      (fun w hw ↦ by simp [hz j w hw]) (fun w ↦ rfl)
  refine ⟨hc', fun t ↦ hc'.recoverable_iff.mpr (detects_iff.mpr ?_)⟩
  intro a b
  let t' : ({t} : Finset (Fin n)) := ⟨t, by simp⟩
  have hconst (u : ({t} : Finset (Fin n)) → Bool) : u = fun _ ↦ u t' :=
    funext fun l ↦ congrArg u (Subtype.ext (Finset.mem_singleton.mp l.property))
  have he : unitGram W {t} a b =
      unitGram V {f t} (fun _ ↦ a t') (fun _ ↦ b t') := by
    funext i j
    conv_lhs => rw [hconst a, hconst b]
    rw [gram_update, gram_update]
    refine Fintype.sum_of_injective _ (pad_injective f v) _ _
      (fun w hw ↦ by simp [hz i w hw]) ?_
    intro w
    simp only [W, Function.comp_apply, pad_update, pad_apply]
  rw [he]
  exact detects_iff.mp (hr _).detects _ _

private theorem positive_width (hc : IsCode V) (hk : 2 ≤ k) : 0 < m := by
  let A : Matrix (Fin k) (Word m) ℂ := Matrix.of fun i w ↦ conj (V i w)
  let B : Matrix (Word m) (Fin k) ℂ := Matrix.of fun w i ↦ V i w
  have he : A * B = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hc i j
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [he, Matrix.rank_one, Fintype.card_fin] at hr
  by_contra! hn
  have hzero : m = 0 := by omega
  simp [Word, hzero] at hr
  omega

/-- Delete all fixed sites at once. Both the table and the quantum register
are projected to the varying sites. The logical dimension is unchanged. -/
theorem reduce_active (h : Directed T e) (hs : Supported T V) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (U : Fin (2 * n) → Word n) (d : Fin n × Bool ≃ Fin (2 * n))
      (W : Fin k → Word n → ℂ),
      n ≤ m ∧ Directed U d ∧ Supported U W ∧ Active W ∧ IsCode W ∧ ∀ t, Recoverable W {t} := by
  classical
  have : NeZero k := ⟨by omega⟩
  let P := fun t b ↦ ∃ i w, V i w ≠ 0 ∧ w t = b
  let s := Finset.univ.filter fun t ↦ ∀ b, P t b
  let f : Fin s.card ↪ Fin m := (s.orderEmbOfFin rfl).toEmbedding
  let v := fun t ↦ decide (P t true)
  have hp (i w) (hw : V i w ≠ 0) : pad f v (w ∘ f) = w := by
    funext t
    by_cases ht : t ∈ Set.range f
    · obtain ⟨j, rfl⟩ := ht
      rw [pad_apply]
      rfl
    · have hn : ¬∀ b, P t b := by
        intro hall
        apply ht
        change t ∈ Set.range ⇑(s.orderEmbOfFin rfl)
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
      rw [pad, Function.extend_apply' _ _ _ ht]
      cases hwt : w t
      · have hfalse : ¬P t true := fun he ↦ hn fun b ↦ by
          cases b
          · exact ⟨i, w, hw, hwt⟩
          · exact he
        simp [v, hfalse]
      · have htrue : P t true := ⟨i, w, hw, hwt⟩
        simp [v, htrue]
  obtain ⟨hc', hr'⟩ := restrict_code f v hp hc hr
  obtain ⟨U, d, hu, hproj⟩ := project h f (positive_width hc' hk)
  refine ⟨s.card, U, d, _, by simpa using Fintype.card_le_of_injective f f.injective,
    hu, ?_, ?_, hc', hr'⟩
  · intro i w hw
    obtain ⟨x, hx⟩ := hs i _ hw
    obtain ⟨y, hy⟩ := hproj x
    refine ⟨y, ?_⟩
    rw [hy, hx]
    exact funext (pad_apply f v w)
  · intro t b
    have ht : f t ∈ s := s.orderEmbOfFin_mem rfl t
    obtain ⟨i, w, hw, he⟩ := (Finset.mem_filter.mp ht).2 b
    exact ⟨i, w ∘ f, by simpa only [Function.comp_apply, hp i w hw] using hw, he⟩

end TDCSG.Tiling.SwitchCode
