/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutPacking
public import TDCSG.Smoothing.SquareLift
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Reading the planar motion of the adjacent squares

The harmonic conjugate of a third site relative to two distinct sites
is equivariant under both generators. This proves sharpness of the
triple action. A four-register code reads that action and a six-level state.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

/-- Ordered destinations of three distinct sites. -/
abbrev Planar := Fin 3 ↪ Site

theorem card_planar : Fintype.card Planar = 120 := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- For two distinct fixed sites, the involution exchanging opposite sites
of the remaining four. For equal fixed sites take the identity. -/
private def opposite : Site → Site → Site → Site :=
  ![![![0, 1, 2, 3, 4, 5],
     ![0, 1, 5, 4, 3, 2],
     ![0, 3, 2, 1, 5, 4],
     ![0, 5, 4, 3, 2, 1],
     ![0, 2, 1, 5, 4, 3],
     ![0, 4, 3, 2, 1, 5]],
   ![![0, 1, 5, 4, 3, 2],
     ![0, 1, 2, 3, 4, 5],
     ![4, 1, 2, 5, 0, 3],
     ![2, 1, 0, 3, 5, 4],
     ![5, 1, 3, 2, 4, 0],
     ![3, 1, 4, 0, 2, 5]],
   ![![0, 3, 2, 1, 5, 4],
     ![4, 1, 2, 5, 0, 3],
     ![0, 1, 2, 3, 4, 5],
     ![5, 4, 2, 3, 1, 0],
     ![3, 5, 2, 0, 4, 1],
     ![1, 0, 2, 4, 3, 5]],
   ![![0, 5, 4, 3, 2, 1],
     ![2, 1, 0, 3, 5, 4],
     ![5, 4, 2, 3, 1, 0],
     ![0, 1, 2, 3, 4, 5],
     ![1, 0, 5, 3, 4, 2],
     ![4, 2, 1, 3, 0, 5]],
   ![![0, 2, 1, 5, 4, 3],
     ![5, 1, 3, 2, 4, 0],
     ![3, 5, 2, 0, 4, 1],
     ![1, 0, 5, 3, 4, 2],
     ![0, 1, 2, 3, 4, 5],
     ![2, 3, 0, 1, 4, 5]],
   ![![0, 4, 3, 2, 1, 5],
     ![3, 1, 4, 0, 2, 5],
     ![1, 0, 2, 4, 3, 5],
     ![4, 2, 1, 3, 0, 5],
     ![2, 3, 0, 1, 4, 5],
     ![0, 1, 2, 3, 4, 5]]]

set_option maxHeartbeats 1000000 in
-- Check the four generators on all 216 triples.
private theorem opposite_move (l : Letter) (x y z : Site) :
    move l (opposite x y z) = opposite (move l x) (move l y) (move l z) := by
  revert l x y z
  decide +kernel

private theorem opposite_perm (w : Word) (x y z : Site) :
    perm w (opposite x y z) = opposite (perm w x) (perm w y) (perm w z) := by
  change dest w _ = opposite (dest w x) (dest w y) (dest w z)
  induction w generalizing x y z with
  | nil => rfl
  | cons l w ih => simp only [dest, opposite_move, ih]

/-- Read the first three images. -/
def label (w : Word) : Planar :=
  ⟨fun i ↦ perm w (Fin.castLE (by decide : 3 ≤ 6) i),
    (perm w).injective.comp (Fin.castLE_injective (by decide : 3 ≤ 6))⟩

theorem label_surjective : Function.Surjective label := by
  intro p
  obtain ⟨w, hw⟩ := three_transitive (Fin.castLE (by decide : 3 ≤ 6)) p
    (Fin.castLE_injective (by decide : 3 ≤ 6)) p.injective
  exact ⟨w, Function.Embedding.ext hw⟩

theorem label_eq_iff (u v : Word) : label u = label v ↔ perm u = perm v := by
  constructor
  · intro e
    have h₀ : perm u 0 = perm v 0 := congrArg (fun p : Planar ↦ p 0) e
    have h₁ : perm u 1 = perm v 1 := congrArg (fun p : Planar ↦ p 1) e
    have h₂ : perm u 2 = perm v 2 := congrArg (fun p : Planar ↦ p 2) e
    ext1 i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · change perm u (opposite 0 2 1) = perm v (opposite 0 2 1)
      rw [opposite_perm, opposite_perm, h₀, h₁, h₂]
    · change perm u (opposite 1 2 0) = perm v (opposite 1 2 0)
      rw [opposite_perm, opposite_perm, h₀, h₁, h₂]
    · change perm u (opposite 0 1 2) = perm v (opposite 0 1 2)
      rw [opposite_perm, opposite_perm, h₀, h₁, h₂]
  · intro e
    ext1 i
    exact DFunLike.congr_fun e _

/-- One spelling for each planar permutation. -/
def lift (p : Planar) : Word := (label_surjective p).choose

@[simp] theorem label_lift (p : Planar) : label (lift p) = p :=
  (label_surjective p).choose_spec

/-- Distinguishable slots. -/
abbrev Slots (k : ℕ) := Fin k → Site

variable {k : ℕ}

/-- The spin amplitude of a basis string under one common word. -/
def gain (w : Word) (x : Slots k) : ℂ := ∏ i, root (ticks w (x i))

@[simp] theorem norm_gain (w : Word) (x : Slots k) : ‖gain w x‖ = 1 := by
  simp [gain, norm_prod]

/-- Linear extension of the word table on the tensor basis. -/
def act (k : ℕ) (w : Word) : Space (Slots k) →ₗ[ℂ] Space (Slots k) where
  toFun v := ∑ x, (v x * gain w x) • ket (perm w ∘ x)
  map_add' := by intros; simp [add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_assoc, mul_smul]

@[simp] theorem act_ket (w : Word) (x : Slots k) :
    act k w (ket x) = gain w x • ket (perm w ∘ x) := by
  simp [act, ket, PiLp.single_apply, ite_mul, ite_smul]

/-- Two slots do not even have room for the planar label without an ancilla. -/
theorem short_impossible (hk : k ≤ 2) (V : Planar × Unit → Space (Slots k)) : ¬Joint V := by
  intro h
  have hb := (show Orthonormal ℂ V from h).linearIndependent.fintype_card_le_finrank
  have he : 120 ≤ 6 ^ k := by
    simpa [Space, Slots, card_planar, Fintype.card_fun, Site] using hb
  interval_cases k <;> norm_num at he

/-- Every action label and logical column has its own basis output. -/
theorem planar_kets {I : Type*} (x : I → Slots k)
    (hi : Function.Injective fun z : Planar × I ↦ perm (lift z.1) ∘ x z.2) :
    Joint (fun z : Planar × I ↦ act k (lift z.1) (ket (x z.2))) := by
  classical
  have h : Orthonormal ℂ (fun z : Planar × I ↦ ket (perm (lift z.1) ∘ x z.2)) :=
    EuclideanSpace.orthonormal_single.comp _ hi
  rw [Joint, orthonormal_iff_ite]
  intro a b
  simp only [act_ket, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp h a b]
  by_cases e : a = b
  · subst b
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp [e]

/-- Three uses identify the planar action. -/
theorem planar_three :
    Joint (fun z : Planar × Unit ↦
      act 3 (lift z.1) (ket (Fin.castLE (by decide : 3 ≤ 6)))) := by
  apply planar_kets (fun _ : Unit ↦ Fin.castLE (by decide : 3 ≤ 6))
  rintro ⟨p, _⟩ ⟨q, _⟩ e
  have he : label (lift p) = label (lift q) := Function.Embedding.ext (congrFun e)
  exact Prod.ext (by simpa using he) rfl

/-- Positions of the repeated site distinguish the six messages. -/
def four : Fin 6 → Slots 4 :=
  ![![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 2, 0],
    ![1, 0, 0, 2], ![1, 0, 2, 0], ![1, 2, 0, 0]]

private theorem four_injective :
    Function.Injective fun z : Planar × Fin 6 ↦ perm (lift z.1) ∘ four z.2 := by
  rintro ⟨p, i⟩ ⟨q, j⟩ e
  have h : ∀ i j, (∀ a b, four i a = four i b ↔ four j a = four j b) → i = j := by
    decide +kernel
  have hij : i = j := h i j fun a b ↦ by
    rw [← (perm (lift p)).injective.eq_iff, ← (perm (lift q)).injective.eq_iff
      (a := four j a) (b := four j b)]
    exact iff_of_eq (congrArg₂ Eq (congrFun e a) (congrFun e b))
  subst j
  have hc : ∀ i a, ∃ b, four i b = Fin.castLE (by decide : 3 ≤ 6) a := by decide +kernel
  have he : label (lift p) = label (lift q) := by
    ext1 a
    obtain ⟨b, hb⟩ := hc i a
    change perm _ (Fin.castLE _ a) = perm _ (Fin.castLE _ a)
    rw [← hb]
    exact congrFun e b
  exact Prod.ext (by simpa using he) rfl

/-- Six logical dimensions and all 120 planar labels in four slots. -/
theorem planar_four :
    Joint (fun z : Planar × Fin 6 ↦ act 4 (lift z.1) (ket (four z.2))) :=
  planar_kets four four_injective

theorem four_gain (w : Word) (i : Fin 6) :
    gain w (four i) = root (ticks w 0) ^ 2 * root (ticks w 1) * root (ticks w 2) := by
  fin_cases i <;> simp [gain, Fin.prod_univ_succ, four, pow_two] <;> ac_rfl

/-- Any spelling with the same planar action differs by a unit scalar common
to every logical column. This also covers all unobserved diagonal returns. -/
theorem four_scalar (w : Word) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, act 4 w (ket (four i)) =
      z • act 4 (lift (label w)) (ket (four i)) := by
  let v := lift (label w)
  have he : perm w = perm v := (label_eq_iff w v).mp (label_lift _).symm
  refine ⟨gain w (four 0) / gain v (four 0), by simp, fun i ↦ ?_⟩
  have hn : gain v (four i) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [show lift (label w) = v from rfl]
  rw [act_ket, act_ket, he, smul_smul, show gain w (four 0) = gain w (four i) by
    rw [four_gain, four_gain], show gain v (four 0) = gain v (four i) by
    rw [four_gain, four_gain], div_mul_cancel₀ _ hn]

end TDCSG.Physics.ActionReadout.Square
