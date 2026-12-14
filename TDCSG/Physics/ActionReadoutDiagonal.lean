/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutQuotient
import Mathlib.GroupTheory.Perm.Sign

/-!
# All diagonal actions on the adjacent squares

The two colors of the graph constrain individual counters, and the sign
of the planar permutation fixes their sum. Pair loops realize the converse.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift
open Equiv

namespace TDCSG.Physics.ActionReadout.Square

/-- The two colors of the squares in signed counter units. -/
private def color : Site → Fin 8 := ![0, 4, 0, 4, 4, 0]

private theorem color_word (w : Word) (i : Site) :
    4 * ticks w i = color (dest w i) - color i := by
  have ht : ∀ l i, 4 * tick l i = color (move l i) - color i := by decide +kernel
  induction w generalizing i with
  | nil => simp [ticks, dest]
  | cons l w ih =>
    rw [ticks, dest, mul_add, ht, ih]
    abel

theorem sign_letter (l : Letter) : Perm.sign (perm [l]) = -1 := by
  have ha : perm [(false, true)] = swap 0 3 * swap 0 2 * swap 0 1 :=
    Equiv.ext (by decide +kernel)
  have hb : perm [(true, true)] = swap 1 5 * swap 1 4 * swap 1 0 :=
    Equiv.ext (by decide +kernel)
  have ha' : perm [(false, false)] = (perm [(false, true)])⁻¹ := Equiv.ext (by decide +kernel)
  have hb' : perm [(true, false)] = (perm [(true, true)])⁻¹ := Equiv.ext (by decide +kernel)
  rcases l with ⟨_ | _, _ | _⟩ <;> simp [ha', hb', ha, hb, Perm.sign_swap']

private theorem sum_ticks (w : Word) :
    ∑ i, ticks w i = if Perm.sign (perm w) = 1 then 0 else 4 := by
  induction w with
  | nil =>
    have he : perm [] = 1 := Equiv.ext fun _ ↦ rfl
    simp [he, ticks]
  | cons l w ih =>
    have hp : perm (l :: w) = perm w * perm [l] := Equiv.ext fun _ ↦ rfl
    have hs : ∀ l, (∑ i, tick l i) = 4 := by
      simp only [Site, Fin.sum_univ_succ]
      decide +kernel
    have he : ∑ i, ticks w (move l i) = ∑ i, ticks w i :=
      Equiv.sum_comp (perm [l]) (ticks w)
    simp only [ticks, Finset.sum_add_distrib, hs, he, ih, hp, Perm.sign_mul, sign_letter]
    rcases Int.units_eq_one_or (Perm.sign (perm w)) with h | h <;> rw [h] <;> decide +kernel

/-- Exactly the simultaneous returns, with counters measured in eighths. -/
def diagonal : AddSubgroup Exponents where
  carrier := {d | ∃ w, (∀ i, dest w i = i) ∧ ticks w = d}
  zero_mem' := ⟨[], fun _ ↦ rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, fun i ↦ by rw [dest_append, hu, hv],
      funext fun i ↦ by rw [ticks_append, hu]; rfl⟩
  neg_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨undo u, fun i ↦ by simpa only [hu] using dest_undo u i, funext fun i ↦ by
      simpa only [hu, Pi.neg_apply] using eq_neg_of_add_eq_zero_right (ticks_undo u i)⟩

theorem diagonal_conditions {d : Exponents} (hd : d ∈ diagonal) :
    (∀ i, 4 * d i = 0) ∧ ∑ i, d i = 0 := by
  obtain ⟨w, hw, rfl⟩ := hd
  have he : perm w = 1 := Equiv.ext hw
  exact ⟨fun i ↦ by rw [color_word, hw, sub_self], by rw [sum_ticks, he]; simp⟩

theorem diagonal_normal (w : Word) (d : Exponents) (hd : d ∈ diagonal) :
    d ∘ perm w ∈ diagonal := by
  obtain ⟨u, hu, rfl⟩ := hd
  refine ⟨w ++ u ++ undo w, fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [dest_append, dest_append, hu, dest_undo]
  · rw [ticks_append, ticks_append, dest_append, hu, add_right_comm, ticks_undo, zero_add]
    rfl

private theorem phase_mem (i : Fin 5) :
    (fun j : Site ↦ if j = i.castSucc then (2 : Fin 8) else if j = 5 then 6 else 0) ∈
      diagonal := by
  obtain ⟨w, hw⟩ := pair_loop i.castSucc 5 (Fin.castSucc_ne_last i)
  exact ⟨w, fun j ↦ (hw j).1, funext fun j ↦ (hw j).2⟩

private theorem even_multiple (a : Fin 8) (ha : 4 * a = 0) :
    ∃ n : Fin 4, n.val • (2 : Fin 8) = a := by
  revert a
  decide +kernel

/-- Realize any prescribed even counters on the first five sites. -/
theorem prescribe (f : Fin 5 → Fin 8) (hf : ∀ i, 4 * f i = 0) :
    ∃ d : diagonal, ∀ i : Fin 5, d.val i.castSucc = f i := by
  choose n hn using fun i ↦ even_multiple (f i) (hf i)
  let t (i : Fin 5) (j : Site) := if j = i.castSucc then (2 : Fin 8) else if j = 5 then 6 else 0
  refine ⟨⟨∑ i : Fin 5, (n i).val • t i,
    diagonal.sum_mem fun i _ ↦ diagonal.nsmul_mem (phase_mem i) _⟩, fun i ↦ ?_⟩
  have h : i.castSucc ≠ (5 : Site) := Fin.castSucc_ne_last i
  simp [Finset.sum_apply, t, h, smul_ite, hn]

theorem diagonal_ext {d e : Exponents} (hd : d ∈ diagonal) (he : e ∈ diagonal)
    (h : ∀ i : Fin 5, d i.castSucc = e i.castSucc) : d = e := by
  have hsum := (diagonal_conditions hd).2.trans (diagonal_conditions he).2.symm
  rw [Fin.sum_univ_castSucc d, Fin.sum_univ_castSucc e, Finset.sum_congr rfl
    (fun i _ ↦ h i)] at hsum
  exact funext (Fin.lastCases (add_left_cancel hsum) h)

theorem diagonal_iff (d : Exponents) :
    d ∈ diagonal ↔ (∀ i, 4 * d i = 0) ∧ ∑ i, d i = 0 := by
  refine ⟨diagonal_conditions, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := prescribe (fun i ↦ d i.castSucc) fun i ↦ h.1 _
  have hsum := (diagonal_conditions e.property).2.trans h.2.symm
  rw [Fin.sum_univ_castSucc e.val, Fin.sum_univ_castSucc d, Finset.sum_congr rfl
    (fun i _ ↦ he i)] at hsum
  have heq : e.val = d := funext (Fin.lastCases (add_left_cancel hsum) he)
  exact heq ▸ e.property

theorem card_diagonal : Nat.card diagonal = 1024 := by
  let Q := {a : Fin 8 // 4 * a = 0}
  let f : diagonal → Fin 5 → Q :=
    fun d i ↦ ⟨d.val i.castSucc, (diagonal_conditions d.property).1 _⟩
  have hi : Function.Injective f := fun a b e ↦ Subtype.ext
    (diagonal_ext a.property b.property fun i ↦ congrArg Subtype.val (congrFun e i))
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨d, hd⟩ := prescribe (fun i ↦ (g i).val) fun i ↦ (g i).property
    exact ⟨d, funext fun i ↦ Subtype.ext (hd i)⟩
  have hq : Fintype.card Q = 4 := by decide +kernel
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_fun,
    Nat.card_eq_fintype_card, hq, Nat.card_fin]
  rfl

theorem scalar_diagonal (a : Fin 8) : (fun _ ↦ a) ∈ diagonal ↔ a = 0 ∨ a = 4 := by
  rw [diagonal_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  revert a
  decide +kernel

/-- A diagonal spelling on the actual two generators. -/
def loop (d : diagonal) : Word := d.property.choose

theorem loop_dest (d : diagonal) (i : Site) : dest (loop d) i = i :=
  d.property.choose_spec.1 i

theorem loop_ticks (d : diagonal) : ticks (loop d) = d.val :=
  d.property.choose_spec.2

/-- Erasing the entire diagonal gives planar readout. -/
def planar : Erasure where
  group := diagonal
  scalar := (scalar_diagonal 4).mpr (Or.inr rfl)
  normal := diagonal_normal
  word := loop
  fixed := loop_dest
  counter := loop_ticks

/-- The scalar subgroup of the word table. -/
def scalars : AddSubgroup Exponents where
  carrier := {d | d ∈ diagonal ∧ ∀ i j, d i = d j}
  zero_mem' := ⟨diagonal.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun {_ _} ha hb ↦ ⟨diagonal.add_mem ha.1 hb.1, fun i j ↦
    congrArg₂ (· + ·) (ha.2 i j) (hb.2 i j)⟩
  neg_mem' := fun {_} ha ↦ ⟨diagonal.neg_mem ha.1, fun i j ↦ congrArg Neg.neg (ha.2 i j)⟩

/-- Erasing only a common phase gives the full projective action. -/
def projective : Erasure where
  group := scalars
  scalar := ⟨(scalar_diagonal 4).mpr (Or.inr rfl), fun _ _ ↦ rfl⟩
  normal := fun w d hd ↦ ⟨diagonal_normal w d hd.1, fun _ _ ↦ hd.2 _ _⟩
  word := fun d ↦ loop ⟨d.val, d.property.1⟩
  fixed := fun _ ↦ loop_dest _
  counter := fun _ ↦ loop_ticks _

theorem card_scalars : Nat.card scalars = 2 := by
  let f : scalars → Bool := fun d ↦ decide (d.val 0 = 4)
  have h (d : scalars) : d.val = fun _ ↦ if f d then 4 else 0 := by
    have he : d.val = fun _ ↦ d.val 0 := funext fun i ↦ d.property.2 i 0
    have hd : (fun _ ↦ d.val 0) ∈ diagonal := he ▸ d.property.1
    conv_lhs => rw [he]
    rcases (scalar_diagonal _).mp hd with h | h <;> simp [f, h]
  have hi : Function.Injective f := by
    intro a b e
    exact Subtype.ext ((h a).trans (by rw [e]; exact (h b).symm))
  have hs : Function.Surjective f := by
    rintro (_ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨⟨_, projective.scalar⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_eq_fintype_card]
  rfl

theorem same_planar (u v : Word) : Same planar u v ↔ perm u = perm v := by
  refine ⟨And.left, fun he ↦ ⟨he, u ++ undo v, fun i ↦ ?_, funext fun i ↦ ?_⟩⟩
  · rw [dest_append, show dest u i = dest v i from DFunLike.congr_fun he i, dest_undo]
  · rw [ticks_append, show dest u i = dest v i from DFunLike.congr_fun he i,
      eq_neg_of_add_eq_zero_right (ticks_undo v i), Pi.sub_apply, sub_eq_add_neg]

theorem root_injective : Function.Injective root := by
  have hn : ∀ a : Fin 8, a ≠ 0 → ∃ n : Fin 5, n.val • a = (4 : Fin 8) := by decide +kernel
  have hp (a : Fin 8) (n : ℕ) : root (n • a) = root a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, root_add, ih, pow_succ]
  intro a b e
  by_contra hne
  obtain ⟨n, h⟩ := hn (a - b) (sub_ne_zero.mpr hne)
  have hab : root (a - b) = 1 := by
    apply mul_right_cancel₀ (show root b ≠ 0 from norm_ne_zero_iff.mp (by simp))
    rw [← root_add, sub_add_cancel, e, one_mul]
  have hf : root 4 = -1 := by
    rw [show (4 : Fin 8) = 2 + 2 by rfl, root_add, root_two, Complex.I_mul_I]
  rw [← h, hp, hab, one_pow] at hf
  norm_num at hf

/-- The counter quotient agrees with equality of the six-level actions up to phase. -/
theorem same_projective (u v : Word) :
    Same projective u v ↔ perm u = perm v ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, root (ticks u i) = z * root (ticks v i) := by
  have hr (i : Site) : root (ticks u i) = root ((ticks u - ticks v) i) * root (ticks v i) := by
    rw [← root_add, Pi.sub_apply, sub_add_cancel]
  constructor
  · rintro ⟨he, hd⟩
    exact ⟨he, _, norm_root ((ticks u - ticks v) 0), fun i ↦ by rw [hr, hd.2 i 0]⟩
  · rintro ⟨he, z, _, hz⟩
    have h (i : Site) : root ((ticks u - ticks v) i) = z :=
      mul_right_cancel₀ (show root (ticks v i) ≠ 0 from norm_ne_zero_iff.mp (by simp))
        ((hr i).symm.trans (hz i))
    exact ⟨he, ((same_planar u v).mpr he).2, fun i j ↦ root_injective ((h i).trans (h j).symm)⟩

end TDCSG.Physics.ActionReadout.Square
