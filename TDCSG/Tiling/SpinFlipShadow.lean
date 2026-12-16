/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SpinFlipBasic

/-! # Three-qubit shadow inequality via commuting swaps -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

variable {m : ℕ} {V : Fin 2 → Word m → ℂ}

private abbrev Pair (m : ℕ) := Word m → Word m → ℂ

private def swap (t : Fin m) (F : Pair m) : Pair m :=
  fun x y ↦ F (Function.update x t (y t)) (Function.update y t (x t))

private def dot (F G : Pair m) : ℂ := ∑ x, ∑ y, conj (F x y) * G x y

private def prod (V : Fin 2 → Word m → ℂ) (i j : Fin 2) : Pair m :=
  fun x y ↦ V i x * V j y

private theorem dot_prod (V : Fin 2 → Word m → ℂ) (i j k l : Fin 2) :
    dot (prod V i j) (prod V k l) = overlap (V i) (V k) * overlap (V j) (V l) := by
  unfold dot prod overlap
  simp only [Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A site and its surviving register enumerate all physical words. -/
def separate (t : Fin m) :
    Bool × ({j : Fin m // j ∉ ({t} : Finset _)} → Bool) ≃ Word m where
  toFun p := (split {t}).symm (fun _ ↦ p.1, p.2)
  invFun x := (x t, (split {t} x).2)
  left_inv p := by
    apply Prod.ext
    · exact congrFun (congrArg Prod.fst ((split {t} (A := Bool)).apply_symm_apply
        (fun _ ↦ p.1, p.2))) ⟨t, by simp⟩
    · simp
  right_inv x := by
    have he : (fun _ : ({t} : Finset _) ↦ x t) = (split {t} x).1 := by
      funext j
      exact congrArg x (Finset.mem_singleton.mp j.property).symm
    simp [he]

private theorem update_separate (t : Fin m) (a b : Bool) (x) :
    Function.update (separate t (a, x)) t b = separate t (b, x) := by
  apply (separate t).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · exact Function.update_self _ _ _
  · have h := congrArg Prod.snd ((separate t).symm_apply_apply (a, x))
    refine Eq.trans ?_ h
    funext j
    exact Function.update_of_ne (mt Finset.mem_singleton.mpr j.property) _ _

private theorem swap_dot (V : Fin 2 → Word m → ℂ) (i j k l : Fin 2) (t : Fin m) :
    dot (prod V i j) (swap t (prod V k l)) =
      ∑ a, ∑ b, gram V t i k a b * gram V t j l b a := by
  unfold dot
  rw [← (separate t).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [← (separate t).sum_comp (fun y ↦ conj (prod V i j (separate t (a, _)) y) *
    swap t (prod V k l) (separate t (a, _)) y), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have ht (c : Bool) (r) : separate t (c, r) t = c :=
    congrArg Prod.fst ((separate t).symm_apply_apply (c, r))
  simp only [gram, unitGram, overlap, Finset.sum_mul, Finset.mul_sum, swap, ht, update_separate,
    prod, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  unfold branch
  simp only [separate, Equiv.coe_fn_mk]
  ring

private theorem swap_swap (t : Fin m) (F : Pair m) : swap t (swap t F) = F := by
  funext x y
  simp [swap]

private theorem commute (i j : Fin m) (F : Pair m) : swap i (swap j F) = swap j (swap i F) := by
  by_cases he : i = j
  · rw [he]
  funext x y
  simp [swap, he, Ne.symm he, Function.update_comm he]

private theorem swap_self (t : Fin m) (F G : Pair m) : dot (swap t F) (swap t G) = dot F G := by
  let e := fun p : Word m × Word m ↦
    (Function.update p.1 t (p.2 t), Function.update p.2 t (p.1 t))
  have he : Function.Involutive e := by intro p; simp [e]
  simpa only [Fintype.sum_prod_type, e, dot, swap, Function.Involutive.coe_toPerm]
    using Equiv.sum_comp he.toPerm (fun p ↦ conj (F p.1 p.2) * G p.1 p.2)

private def anti (i : Fin m) (F : Pair m) := F - swap i F

private theorem dot_anti (t : Fin m) (F G : Pair m) :
    dot (anti t F) (anti t G) = 2 * dot F (anti t G) := by
  have h := swap_self t F (swap t G)
  rw [swap_swap] at h
  have h₁ (X Y Z : Pair m) : dot X (Y - Z) = dot X Y - dot X Z := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]
  have h₂ (X Y Z : Pair m) : dot (X - Y) Z = dot X Z - dot Y Z := by
    simp [dot, sub_mul, Finset.sum_sub_distrib]
  unfold anti
  rw [h₂, h₁, h₁, swap_self, h]
  ring

private theorem anti_commute (i j : Fin m) (F : Pair m) :
    anti i (anti j F) = anti j (anti i F) := by
  have hs (t : Fin m) (X Y : Pair m) : swap t (X - Y) = swap t X - swap t Y := rfl
  unfold anti
  rw [hs, hs, commute i j]
  abel

private theorem anti_nonneg (F : Pair 3) :
    0 ≤ (dot F (anti 0 (anti 1 (anti 2 F)))).re := by
  let G := anti 0 (anti 1 (anti 2 F))
  have h : 0 ≤ (dot G G).re := by
    unfold dot
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun x _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun y _ ↦ ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  unfold G at h
  rw [dot_anti, anti_commute 0 1, dot_anti, anti_commute 0 2, anti_commute 1 2, dot_anti,
    anti_commute 2 1, anti_commute 2 0, anti_commute 1 0] at h
  norm_num at h
  linarith

private theorem full (F : Pair 3) : swap 0 (swap 1 (swap 2 F)) = fun x y ↦ F y x := by
  funext x y
  unfold swap
  congr 1 <;> funext j <;> fin_cases j <;> simp [Function.update]

private theorem swap_prod (V : Fin 2 → Word m → ℂ) (i j : Fin 2) :
    (fun x y ↦ prod V i j y x) = prod V j i := by
  funext x y
  exact mul_comm _ _

private theorem expand (F : Pair 3) :
    dot F (anti 0 (anti 1 (anti 2 F))) =
      dot F F - dot F (fun x y ↦ F y x) +
        ∑ t, (dot F (swap t (fun x y ↦ F y x)) - dot F (swap t F)) := by
  have hs (t : Fin 3) (X Y : Pair 3) : swap t (X - Y) = swap t X - swap t Y := rfl
  have hd (X Y : Pair 3) : dot F (X - Y) = dot F X - dot F Y := by
    simp [dot, mul_sub, Finset.sum_sub_distrib]
  simp only [anti, hs, hd, ← full F, Fin.sum_univ_three]
  rw [swap_swap, commute 1 0 (swap 1 _), swap_swap, commute 2 0 (swap 1 _),
    commute 2 1 (swap 2 _), swap_swap]
  ring

theorem gram_conj (V : Fin 2 → Word m → ℂ) (t : Fin m) (i j : Fin 2) (a b : Bool) :
    conj (gram V t i j a b) = gram V t j i b a := by
  simp [gram, unitGram, overlap, mul_comm]

theorem gram_sum (hc : IsCode V) (t : Fin m) (i j : Fin 2) :
    gram V t i j false false + gram V t i j true true = if i = j then 1 else 0 := by
  rw [← hc, overlap, ← (separate t).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private theorem purity (hc : IsCode V) (t : Fin m) :
    1 / 2 ≤ ∑ a, ∑ b, Complex.normSq (gram V t 0 0 a b + gram V t 1 1 a b) / 4 := by
  have h := congrArg Complex.re (gram_sum hc t 0 0)
  have g := congrArg Complex.re (gram_sum hc t 1 1)
  norm_num at h g
  let f := fun a b ↦ gram V t 0 0 a b + gram V t 1 1 a b
  have e : (f false false).re + (f true true).re = 2 := by simp only [f, Complex.add_re]; linarith
  change 1 / 2 ≤ ∑ a, ∑ b, Complex.normSq (f a b) / 4
  simp only [Fintype.sum_bool, Complex.normSq_apply]
  nlinarith [sq_nonneg ((f true true).re - 1), sq_nonneg ((f false false).re - 1),
    sq_nonneg (f true true).im, sq_nonneg (f false false).im, sq_nonneg (f false true).im,
    sq_nonneg (f false true).re, sq_nonneg (f true false).im, sq_nonneg (f true false).re]

private def difference (V : Fin 2 → Word m → ℂ) (t : Fin m) : ℝ :=
  (dot (prod V 0 1) (swap t (prod V 1 0)) - dot (prod V 0 1) (swap t (prod V 0 1))).re

private theorem difference_le (hc : IsCode V) (t : Fin m) :
    difference V t ≤ leak V t - 1 / 2 := by
  have h : leak V t = difference V t +
      ∑ a, ∑ b, Complex.normSq (gram V t 0 0 a b + gram V t 1 1 a b) / 4 := by
    unfold leak difference
    simp only [swap_dot, ← Finset.sum_sub_distrib, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← gram_conj V t 0 1 a b, ← gram_conj V t 1 1 a b, Complex.mul_conj]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.normSq_apply, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  linarith [purity hc t]

/-- Three-qubit shadow inequality in the erased matrix units. -/
theorem shadow {W : Fin 2 → Word 3 → ℂ} (hc : IsCode W) : 1 / 2 ≤ ∑ t, leak W t := by
  have h := anti_nonneg (prod W 0 1)
  rw [expand, swap_prod, dot_prod, dot_prod, Complex.add_re, Complex.re_sum] at h
  change 0 ≤ _ + ∑ t, difference W t at h
  have g := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ difference_le hc t)
  rw [Finset.sum_sub_distrib] at g
  norm_num [hc 0 0, hc 1 1, hc 0 1, hc 1 0] at g h
  linarith

theorem leak_zero (t : Fin m) (hr : Recoverable V {t}) : leak V t = 0 := by
  unfold leak
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  obtain ⟨c, he⟩ := detects_iff.mp hr.detects (fun _ ↦ a) (fun _ ↦ b)
  simp [gram, he]

private theorem short_two {W : Fin 2 → Word 2 → ℂ} (hc : IsCode W)
    (hr : ∀ t, Recoverable W {t}) : False := by
  have h (F : Pair 2) : swap 0 F = swap 1 (fun x y ↦ F y x) := by
    funext x y
    unfold swap
    congr 1 <;> funext i <;> fin_cases i <;> simp [Function.update]
  have ha := difference_le hc 0
  have hb := difference_le hc 1
  rw [leak_zero _ (hr _), difference, h, h (prod W 0 1), swap_prod, swap_prod] at ha
  rw [leak_zero _ (hr _), difference] at hb
  simp only [Complex.sub_re] at ha hb
  linarith

private theorem short_one {W : Fin 2 → Word 1 → ℂ} (hc : IsCode W)
    (hr : ∀ t, Recoverable W {t}) : False := by
  have h (F : Pair 1) : swap 0 F = fun x y ↦ F y x := by
    funext x y
    unfold swap
    congr 1 <;> funext i <;> fin_cases i <;> simp
  have ha := difference_le hc 0
  rw [leak_zero _ (hr _), difference, h, h, swap_prod, swap_prod, dot_prod, dot_prod,
    hc, hc, hc, hc] at ha
  norm_num at ha

/-- Even on the full binary cube a qubit needs at least four physical qubits
for exact recovery from each known single loss. -/
theorem four_le (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) : 4 ≤ m := by
  by_contra! h
  interval_cases m
  · have h (F : Pair 0) : F = fun x y ↦ F y x := by
      funext x y
      rw [Subsingleton.elim x y]
    have he := congrArg (dot (prod V 0 1)) (h (prod V 0 1))
    rw [swap_prod, dot_prod, dot_prod, hc, hc, hc, hc] at he
    norm_num at he
  · exact short_one hc hr
  · exact short_two hc hr
  · have he := shadow hc
    simp only [fun t ↦ leak_zero t (hr t), Finset.sum_const_zero] at he
    norm_num at he

theorem exists_leak {W : Fin 2 → Word 3 → ℂ} (hc : IsCode W) : ∃ t, 1 / 6 ≤ leak W t := by
  by_contra! h
  have g := shadow hc
  rw [Fin.sum_univ_three] at g
  linarith [h 0, h 1, h 2]

end TDCSG.Tiling.SpinFlip

open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

/-- Bound for every nontrivial code on a directed double occurrence walk. -/
theorem dimension_le_of_two_le {m k : ℕ} {T : Fin (2 * m) → Word m}
    {e : Fin m × Bool ≃ Fin (2 * m)} {V : Fin k → Word m → ℂ}
    (h : Directed T e) (hs : Supported T V) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) (hk : 2 ≤ k) : 2 * k ≤ m := by
  rcases hk.eq_or_lt with rfl | hlt
  · exact SpinFlip.four_le hc hr
  exact dimension_le h hs hc hr hlt

end TDCSG.Tiling.SwitchCode
