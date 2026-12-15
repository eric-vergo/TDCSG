/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Physics.SurplusMemory
public import TDCSG.Physics.MemoryBudgetRank
public import TDCSG.Physics.MemoryBudgetRoutes
public import TDCSG.Physics.FiniteFreedomPacking
import Mathlib.Tactic

/-!
# A block cap in the common-word matching experiment
-/

@[expose] public noncomputable section

open Equiv Finset Metric TDCSG.Physics.SpinMask TDCSG.Physics.SpinWrap
open TDCSG.Walls.MixedSpelling

namespace TDCSG.Physics.SurplusMemory

variable {m n B : ℕ} {q r : ℝ} {z : ℂ}
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Count nonempty alternating words of length at most the budget,
with a specified leftmost centre and nonzero planar powers. -/
def leading (m n : ℕ) : ℕ → Bool → ℕ
  | 0, _ => 0
  | B + 1, b => (order m n b - 1) * (1 + leading m n B (!b))

/-- Include the empty word once. -/
def spellings (m n B : ℕ) : ℕ := 1 + leading m n B false + leading m n B true

/-- At equal orders the alternating count is a geometric sum. -/
theorem spellings_equal (hm : 2 ≤ m) (B : ℕ) :
    (m - 2) * spellings m m B + m = 2 * (m - 1) ^ (B + 1) := by
  have hrec (b : ℕ) : spellings m m (b + 1) = (m - 1) * spellings m m b + m := by
    simp only [spellings, leading, order, ite_self, Bool.not_false, Bool.not_true]
    have h : m = m - 1 + 1 := by omega
    linear_combination h.symm
  induction B with
  | zero =>
    simp only [spellings, leading, Nat.zero_add, pow_one]
    omega
  | succ B ih =>
    rw [hrec, pow_succ _ (B + 1), ← mul_assoc, ← ih]
    have h : m - 2 + 1 = m - 1 := by omega
    linear_combination m * h

/-- Explicit threshold for the order-eight patch. -/
theorem spellings_eight (B : ℕ) : 3 * spellings 8 8 B + 4 = 7 ^ (B + 1) := by
  have h := spellings_equal (m := 8) (by decide) B
  norm_num at h
  omega

/-- Every independent assignment to the pools is transported by one
literal word with identity frame action on the complete list of probes. -/
def Pooled (r : ℝ) (B : ℕ) (X : I ↪ sites m n q z) (Y : I × J ↪ sites m n q z) : Prop :=
  ∀ f : I → J, ∃ w : Word, w.length ≤ B ∧
    ∀ i v, (eval m n r w).2 (frame (X i) v) = frame (Y (i, f i)) v

open scoped Classical in
private def alternating (m n : ℕ) (r : ℝ) : ℕ → Bool → Finset (Perm ℂ)
  | 0, _ => ∅
  | B + 1, b => ((Ico 1 (order m n b)) ×ˢ insert 1 (alternating m n r B (!b))).image
      (fun p ↦ diskPerm (order m n b) (center b) r ^ p.1 * p.2)

private theorem alternating_card (b : Bool) :
    (alternating m n r B b).card ≤ leading m n B b := by
  classical
  induction B generalizing b with
  | zero => simp [alternating, leading]
  | succ B ih =>
    rw [alternating, leading]
    refine card_image_le.trans ?_
    rw [card_product, Nat.card_Ico, add_comm]
    exact Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (Nat.add_le_add_right (ih _) _))

private theorem alternating_mono (b : Bool) :
    alternating m n r B b ⊆ alternating m n r (B + 1) b := by
  classical
  induction B generalizing b with
  | zero => simp [alternating]
  | succ B ih =>
    conv_lhs => rw [alternating]
    conv_rhs => rw [alternating]
    exact image_mono _ (product_subset_product (Subset.refl _) (insert_subset_insert _ (ih _)))

open scoped Classical in
private def menu (m n : ℕ) (r : ℝ) (B : ℕ) :=
  insert 1 (alternating m n r B false ∪ alternating m n r B true)

private theorem menu_of_mem {b : Bool} {u : Perm ℂ} (hu : u ∈ alternating m n r B b) :
    u ∈ menu m n r B := by
  classical
  cases b <;> simp [menu, hu]

private theorem prepend (hm : m ≠ 0) (hn : n ≠ 0) (b : Bool) (k : ℤ)
    (u : Perm ℂ) (hu : u = 1 ∨ u ∈ alternating m n r B (!b)) :
    diskPerm (order m n b) (center b) r ^ k * u ∈ menu m n r (B + 1) := by
  classical
  have hd : order m n b ≠ 0 := by cases b <;> assumption
  have hk := Int.emod_nonneg k (by exact_mod_cast hd : (order m n b : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos k (by omega : 0 < (order m n b : ℤ))
  rw [zpow_eq_zpow_emod' _ (diskPerm_pow_order hd _ _),
    ← Int.toNat_of_nonneg hk, zpow_natCast]
  by_cases h : (k % (order m n b : ℤ)).toNat = 0
  · rw [h, pow_zero, one_mul]
    rcases hu with rfl | hu
    · simp [menu]
    exact menu_of_mem (alternating_mono _ hu)
  apply menu_of_mem (b := b)
  rw [alternating]
  have hmem : (k % (order m n b : ℤ)).toNat ∈ Ico 1 (order m n b) :=
    mem_Ico.mpr ⟨by omega, by omega⟩
  exact mem_image.mpr ⟨(_, u), mem_product.mpr ⟨hmem,
    mem_insert.mpr hu⟩, rfl⟩

private theorem in_menu (hm : m ≠ 0) (hn : n ≠ 0) (hr : 0 ≤ r) (w : Word)
    (hw : w.length ≤ B) : (eval m n r w).1 ∈ menu m n r B := by
  classical
  induction B generalizing w with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : w.length = 0), menu]
  | succ B ih =>
    rcases w with _ | ⟨⟨b, k⟩, w⟩
    · simp [menu]
    simp only [List.length_cons, Nat.succ_le_succ_iff] at hw
    rw [eval, Prod.fst_mul, gate_zpow_fst hr]
    have h := ih w hw
    simp only [menu, mem_insert, mem_union] at h
    by_cases hb : (eval m n r w).1 ∈ alternating m n r B b
    · cases B with
      | zero => simp [alternating] at hb
      | succ B =>
        rw [alternating] at hb
        obtain ⟨⟨j, u⟩, hj, he⟩ := mem_image.mp hb
        have hu := mem_insert.mp (mem_product.mp hj).2
        dsimp only at he hu
        rw [← he, ← mul_assoc, ← zpow_natCast, order, ← zpow_add]
        exact prepend hm hn b _ u (hu.imp_right (fun h ↦ alternating_mono _ h))
    apply prepend hm hn b
    cases b <;> simp only [Bool.not_false, Bool.not_true] <;> tauto

/-- The number of distinct joint planar actions, irrespective of the number
of probes. Signed powers need only their planar residues for this count. -/
theorem common_word_bound (hm : m ≠ 0) (hn : n ≠ 0) (hr : 0 ≤ r)
    (w : I → Word) (hw : ∀ i, (w i).length ≤ B)
    (hinj : Function.Injective fun i ↦ (eval m n r (w i)).1) :
    Fintype.card I ≤ spellings m n B := by
  classical
  have h : Fintype.card I ≤ (menu m n r B).card := by
    rw [← card_univ]
    exact card_le_card_of_injOn _ (fun i _ ↦ in_menu hm hn hr _ (hw i)) hinj.injOn
  apply h.trans
  unfold menu spellings
  have h' := (card_union_le (alternating m n r B false) (alternating m n r B true)).trans
    (Nat.add_le_add (alternating_card _) (alternating_card _))
  exact (card_insert_le _ _).trans (by omega)

/-- Simultaneous matching pays for the entire Cartesian product of the pools. -/
theorem Pooled.joint {X : I ↪ sites m n q z} {Y : I × J ↪ sites m n q z}
    (h : Pooled r B X Y) (hm : m ≠ 0) (hn : n ≠ 0) (hr : 0 ≤ r) :
    Fintype.card J ^ Fintype.card I ≤ spellings m n B := by
  classical
  choose w hw hf using h
  rw [← Fintype.card_fun]
  apply common_word_bound hm hn hr w hw
  intro f g he
  funext i
  have he' (a : I → J) : (eval m n r (w a)).1 (X i) = Y (i, a i) := by
    have hh := eval_fst (N := m) (M := n) (R := r) (w a) (frame (X i) 0)
    rw [hf] at hh
    exact hh.symm
  exact congrArg Prod.snd (Y.injective (Subtype.ext
    ((he' f).symm.trans ((congrArg (fun p : Perm ℂ ↦ p (X i)) he).trans (he' g)))))

omit [Fintype I] in
/-- The independent geometric obstruction applies to each individual pool. -/
theorem Pooled.geometric [Nonempty I] {X : I ↪ sites m n q z} {Y : I × J ↪ sites m n q z}
    (h : Pooled r B X Y) (hP : 3 ≤ m.lcm n) (hr : 0 < r) (hq : 0 ≤ q) :
    (Fintype.card J : ℝ) ≤ siteBound (m.lcm n) q B := by
  let i := Classical.arbitrary I
  choose w hw hf using fun j : J ↦ h (fun _ ↦ j)
  refine matching_bound hP hr hq (X i) w hw (fun j ↦ Y (i, j)) (fun j ↦ ?_)
    (fun j k h' ↦ congrArg Prod.snd (Y.injective (Subtype.ext h'))) (fun j ↦ hf j i)
  simpa using (mem_ball.mp (Y (i, j)).property.1).le

omit [Fintype I] [Fintype J] in
/-- With no preset cap the finite experiment is always possible in an
even-order patch. A word is chosen for each assignment before taking the maximum. -/
theorem exists_pooled [Finite I] [Finite J] {m n : ℕ} (h : TDCSG.Supercritical.Admissible m n)
    (he : Even m) (hf : Even n) (hr : 128 ≤ r)
    (X : I ↪ sites m n (1 / 10) z) (Y : I × J ↪ sites m n (1 / 10) z) :
    ∃ B, Pooled r B X Y := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  let target (f : I → J) : I ↪ sites m n (1 / 10) z :=
    ⟨fun i ↦ Y (i, f i), fun _ _ h' ↦ congrArg Prod.fst (Y.injective h')⟩
  choose w hw using fun f ↦ even_matching h he hf hr X (target f)
  exact ⟨univ.sup (fun f ↦ (w f).length),
    fun f ↦ ⟨w f, le_sup (f := fun a ↦ (w a).length) (mem_univ f), hw f⟩⟩

section Average

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq I] [DecidableEq J]

/-- The output word in coordinates of the embedding of the disjoint pools.
A repeated letter gets the same target at every occurrence. -/
def output (f : I → J) (x : σ → I) : σ → I × J := fun s ↦ (x s, f (x s))

/-- Condition on every target except that of letter `i` and average the
moved matrix unit before erasure. -/
def conditionalUnit (i : I) (f : I → J) (x y : σ → I) :
    Matrix (σ → I × J) (σ → I × J) ℂ :=
  Matrix.of fun a b ↦ ∑ j : J, if output (Function.update f i j) x = a ∧
      output (Function.update f i j) y = b then (Fintype.card J : ℂ)⁻¹ else 0

/-- Exactly one column survives. Its squared norm is the inverse pool size,
even when the name on the left is repeated. -/
theorem conditional_mass (i : I) (f : I → J) (x y : σ → I)
    (hx : i ∈ Set.range x) (hy : i ∉ Set.range y) :
    mass (conditionalUnit i f x y) = (Fintype.card J : ℝ)⁻¹ := by
  let a := fun j ↦ output (Function.update f i j) x
  have ha : Function.Injective a := by
    obtain ⟨s, hs⟩ := hx
    intro j k he
    simpa [a, output, hs] using congrArg Prod.snd (congrFun he s)
  have hb (j : J) : output (Function.update f i j) y = output f y := by
    funext s
    simp [output, Function.update_of_ne (show y s ≠ i from fun he ↦ hy ⟨s, he⟩)]
  have hrow (t : σ → I × J) : (∑ b, ‖conditionalUnit i f x y t b‖ ^ 2) =
      ‖conditionalUnit i f x y t (output f y)‖ ^ 2 := by
    apply sum_eq_single_of_mem _ (mem_univ _)
    intro b _ h
    simp [conditionalUnit, hb, Ne.symm h]
  have hentry (j : J) :
      conditionalUnit i f x y (a j) (output f y) = (Fintype.card J : ℂ)⁻¹ := by
    simp only [conditionalUnit, Matrix.of_apply, hb, and_true]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact ite_eq_left rfl
    · intro k _ h
      exact ite_eq_right (fun he ↦ h (ha he))
  have hzero (t : σ → I × J) (_ : t ∈ univ) (ht : t ∉ univ.image a) :
      ‖conditionalUnit i f x y t (output f y)‖ ^ 2 = 0 := by
    have h (j : J) : output (Function.update f i j) x ≠ t :=
      fun he ↦ ht (mem_image.mpr ⟨j, mem_univ _, he⟩)
    simp [conditionalUnit, h]
  simp only [mass, hrow]
  rw [← sum_subset (subset_univ _) hzero, sum_image ha.injOn]
  simp only [hentry, norm_inv, Complex.norm_natCast, sum_const, card_univ, nsmul_eq_mul]
  have hJ : 0 < (Fintype.card J : ℝ) := by
    let _ : Nonempty J := ⟨f i⟩
    positivity
  field_simp

/-- A lower bound for the conditional coherence in the proof by independent
pools. This is a constraint on that experiment alone. -/
theorem Pooled.coherence {X : I ↪ sites m n q z} {Y : I × J ↪ sites m n q z}
    (h : Pooled r B X Y) (hm : m ≠ 0) (hn : n ≠ 0) (hr : 0 ≤ r)
    (i : I) (f : I → J) (x y : σ → I) (hx : i ∈ Set.range x) (hy : i ∉ Set.range y) :
    1 ≤ (spellings m n B : ℝ) * mass (conditionalUnit i f x y) ^ Fintype.card I := by
  let _ : Nonempty J := ⟨f i⟩
  rw [conditional_mass i f x y hx hy, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact_mod_cast h.joint hm hn hr

end Average

end TDCSG.Physics.SurplusMemory
