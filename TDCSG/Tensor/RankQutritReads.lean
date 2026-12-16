/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankGapsWalk
public import TDCSG.Walls.SwitchTable
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rounding a kernel vector on paired switch walks -/

@[expose] public section

open TDCSG.Walls.SwitchTable

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

variable {m q : ℕ} {T : Fin (2 * m) → Word m} {e : Order m}

private def score {R : Type} [AddCommGroup R] (w : Word m) (v : Fin m → R) :=
  ∑ j, if w j then -v j else v j

private def sgn (x : ℚ) : ℤ := if x < 0 then -1 else if x = 0 then 0 else 1

private theorem sgn_neg (x : ℚ) : sgn (-x) = -sgn x := by
  unfold sgn
  rcases lt_trichotomy x 0 with h | h | h <;> split_ifs <;> first | rfl | grind

private theorem sgn_two (x : ℚ) : sgn (2 * x) = sgn x := by
  norm_num [sgn, mul_neg_iff]

private theorem kernel (U : Fin q → Word m) (hq : q < m) :
    ∃ v : Fin m → ℚ, v ≠ 0 ∧ ∀ i, score (U i) v = 0 := by
  let A : Matrix (Fin q) (Fin m) ℚ := Matrix.of fun i j ↦ if U i j then -1 else 1
  have hk : A.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨v, hn, fun i ↦ ?_⟩
  have hi : (A.mulVec v) i = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  simpa [A, Matrix.mulVec, dotProduct, ite_mul, score] using hi

private theorem score_zero {U : Fin q → Word m} (o : Fin q) (h : Separates U)
    (v : Fin m → ℚ) (hv : ∀ i, score (U i) (sgn ∘ v) = 0) : v = 0 := by
  let y (j : Fin m) := if U o j then -sgn (v j) else sgn (v j)
  have hy : Signed y := by
    intro j
    simp only [y, sgn, Set.mem_Icc]
    split_ifs <;> decide
  have ht : ∑ j, y j = 0 := hv o
  have hg (i) : mass (U o) (U i) y = 0 := by
    have he : score (U i) (sgn ∘ v) = ∑ j, y j - 2 * mass (U o) (U i) y := by
      rw [mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases ha : U o j <;> cases hb : U i j <;> simp [ha, y] <;> ring
    rw [ht, hv] at he
    omega
  have hz := (separates_iff U o).mp h _ hy ht hg
  funext j
  have hh : y j = 0 := congrFun hz j
  simp only [y, sgn] at hh
  split_ifs at hh <;> first | contradiction | omega

/-- Error of replacing the coordinates by their signs, measured relative
to twice the sign of the unrounded sum. -/
private def err (v : Fin m → ℚ) (w : Word m) : ℤ :=
  score w (sgn ∘ v) - 2 * sgn (score w v)

private theorem err_flip {a b : Word m} (v : Fin m → ℚ) (h : ∃! j, a j ≠ b j)
    (hz : score a v = 0 ∨ score b v = 0) : err v a = err v b := by
  obtain ⟨j, hj, hu⟩ := h
  have he {R : Type} [CommRing R] (u : Fin m → R) :
      score a u - score b u = 2 * (if a j then -u j else u j) := by
    rw [score, score, ← Finset.sum_sub_distrib, Fintype.sum_eq_single j]
    · cases ha : a j <;> cases hb : b j <;> simp [ha, hb] at hj ⊢ <;> ring
    · intro l hl
      have he' : a l = b l := by_contra fun h' ↦ hl (hu l h')
      rw [he', sub_self]
  have hh : sgn (score a v) - sgn (score b v) = sgn (score a v - score b v) := by
    rcases hz with hz | hz <;> simp [hz, sgn_neg, show sgn 0 = 0 by decide]
  rw [he, sgn_two] at hh
  have ht := he (sgn ∘ v)
  unfold err
  cases ha : a j <;> simp [ha, sgn_neg] at hh ht <;> omega

private theorem err_compl {a b : Word m} (v : Fin m → ℚ) (h : ∀ j, b j = !(a j)) :
    err v b = -err v a := by
  have he {R : Type} [AddCommGroup R] (u : Fin m → R) : score b u = -score a u := by
    rw [score, score, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases ha : a j <;> simp [h, ha]
  rw [err, err, he, he, sgn_neg]
  ring

variable [NeZero m]

private def half (m : ℕ) [NeZero m] : Fin (2 * m) := ⟨m, by have := NeZero.pos m; omega⟩

private theorem switches (h : Directed T e)
    (hp : ∀ x : Fin (2 * m), x.val % 2 = 0 → ∀ j, T (x + half m) j = !(T x j))
    (i : ℕ) (hi : i < m) :
    ∃ j, first e j = i ∧ m ≤ second e j := by
  obtain ⟨⟨j, b⟩, hj⟩ := e.surjective ⟨i, by omega⟩
  have ht : T (half m) j ≠ T 0 j := by have hh := hp 0 rfl j; simp at hh; simp [hh]
  rw [h.eq_walk (NeZero.pos m) (half m)] at ht
  have hc := (changed e (T 0) m j).mp ht
  have hv : (e (j, b)).val = i := congrArg Fin.val hj
  refine ⟨j, ?_, hc.2⟩
  unfold first second at *
  cases b <;> omega

private theorem change_at (h : Directed T e) (j : Fin m) (x : Fin (2 * m)) :
    T x j ≠ T 0 j ↔ first e j < x.val ∧ x.val ≤ second e j := by
  rw [h.eq_walk (NeZero.pos m) x]
  exact changed _ _ _ _

private theorem band (h : Directed T e)
    (hp : ∀ x : Fin (2 * m), x.val % 2 = 0 → ∀ j, T (x + half m) j = !(T x j))
    {i : ℕ} (hi : i % 2 = 0) (hu : i + 2 ≤ m) {j : Fin m}
    (hj : i ≤ first e j ∧ first e j < i + 2) (hs : m ≤ second e j) :
    m + i ≤ second e j ∧ second e j < m + i + 2 := by
  have ht (n : ℕ) (hn : n < m) (he : n % 2 = 0) :
      (first e j < n ↔ second e j < m + n) := by
    let x : Fin (2 * m) := ⟨n, by omega⟩
    have hx : x.val = n := rfl
    have hy : (x + half m).val = m + n := by
      rw [Fin.val_add_eq_ite, show (half m).val = m from rfl]
      split <;> omega
    have hh := change_at h j (x + half m)
    rw [hp x he, hy, (by decide : ∀ a b : Bool, (!a) ≠ b ↔ a = b) _ _] at hh
    have hc := change_at h j x
    rw [hx] at hc
    rw [and_iff_left (by omega)] at hc
    rw [and_iff_right (by omega)] at hh
    rw [← hc, ← not_le, ← hh]
  have := ht i (by omega) hi
  have hb : second e j < 2 * m := max_lt (Fin.isLt _) (Fin.isLt _)
  by_cases h' : i + 2 = m
  · omega
  have := ht (i + 2) (by omega) (by omega)
  omega

/-- Each consecutive pair must be split by some observed row.
Otherwise its two normalized columns coincide. -/
private theorem split_pair {f : Fin q → Fin (2 * m)} (h : Directed T e)
    (hp : ∀ x : Fin (2 * m), x.val % 2 = 0 → ∀ j, T (x + half m) j = !(T x j))
    (o : Fin q) (hf : Separates (T ∘ f)) (i : ℕ) (hi : i % 2 = 0) (hu : i + 2 ≤ m) :
    ∃ r, (f r).val = i + 1 ∨ (f r).val = m + i + 1 := by
  obtain ⟨a, ha, hu'⟩ := switches h hp i (by omega)
  obtain ⟨b, hb, hv'⟩ := switches h hp (i + 1) (by omega)
  have h₁ := band h hp hi hu (j := a) (by omega) hu'
  have h₂ := band h hp hi hu (j := b) (by omega) hv'
  by_contra! hn
  have he (r) : T (f r) a ≠ T 0 a ↔ T (f r) b ≠ T 0 b := by
    rw [change_at h, change_at h]
    have := hn r
    omega
  have hab : a = b := hf.columns o (by
    intro r
    exact (by decide : ∀ a b c d x y : Bool, (a ≠ x ↔ b ≠ y) → (c ≠ x ↔ d ≠ y) →
      (a ≠ c ↔ b ≠ d)) _ _ _ _ _ _ (he r) (he o))
  subst a
  omega

private theorem err_even {f : Fin q → Fin (2 * m)} (h : Directed T e) (hm : Even m)
    (hp : ∀ x : Fin (2 * m), x.val % 2 = 0 → ∀ j, T (x + half m) j = !(T x j))
    (o : Fin q) (hf : Separates (T ∘ f)) (v : Fin m → ℚ)
    (hv : ∀ i, score (T (f i)) v = 0) (x : Fin (2 * m)) (hx : x.val % 2 = 0) :
    err v (T x) = 0 := by
  have hm' := Nat.even_iff.mp hm
  have step (a : Fin (2 * m)) (ha : a.val % 2 = 0) :
      err v (T a) = err v (T (next (next a))) := by
    let i := if a.val < m then a.val else a.val - m
    obtain ⟨r, hr⟩ := split_pair h hp o hf i (by unfold i; split <;> omega)
      (by unfold i; split <;> omega)
    have hval : (half m).val = m := rfl
    have he : next a = f r ∨ next (a + half m) = f r := by
      have hn (z : Fin (2 * m)) : (next z).val = if z.val + 1 < 2 * m then z.val + 1 else 0 := by
        unfold next; split <;> rfl
      simp only [Fin.ext_iff, hn, Fin.val_add_eq_ite, hval]
      unfold i at hr
      split at hr <;> split_ifs <;> omega
    have eq (y : Fin (2 * m)) (hy : next y = f r) :
        err v (T y) = err v (T (next (next y))) := by
      have hz : score (T (next y)) v = 0 := by rw [hy, hv]
      exact (err_flip v (h.unique_change _) (Or.inr hz)).trans
        (err_flip v (h.unique_change _) (Or.inl hz))
    rcases he with he | he
    · exact eq _ he
    have hn (y : Fin (2 * m)) : next (y + half m) = next y + half m := by
      have hn (z : Fin (2 * m)) : next z = z + 1 := by
        apply Fin.ext
        rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        unfold next
        split <;> dsimp only <;> split <;> omega
      rw [hn, hn, add_right_comm]
    have hn' : (next (next a)).val % 2 = 0 := by
      unfold next
      split_ifs <;> simp only at * <;> omega
    have hh := eq _ he
    rw [hn, hn, err_compl v (hp a ha), err_compl v (hp _ hn')] at hh
    exact neg_injective hh
  have const (n : ℕ) (hn : 2 * n < 2 * m) :
      err v (T 0) = err v (T ⟨2 * n, hn⟩) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let a : Fin (2 * m) := ⟨2 * n, by omega⟩
      have he : next (next a) = ⟨2 * (n + 1), hn⟩ := by
        simp [next, a, show 2 * n + 1 < 2 * m by omega,
          show 2 * n + 1 + 1 < 2 * m by omega, Nat.mul_succ]
      rw [← he, ← step a (by simp [a])]
      exact ih _
  have hc (y : Fin (2 * m)) (hy : y.val % 2 = 0) : err v (T 0) = err v (T y) := by
    have he : (⟨2 * (y.val / 2), by omega⟩ : Fin (2 * m)) = y := Fin.ext (by simp; omega)
    simpa only [he] using const (y.val / 2) (by omega)
  have hh := err_compl v (hp 0 rfl)
  rw [zero_add, ← hc _ hm'] at hh
  rw [← hc x hx]
  omega

/-- Even rows paired by complementation force the full read budget,
regardless of which of the two switches in each pair comes first. -/
theorem paired_reads (h : Directed T e) (hm : Even m)
    (hp : ∀ x : Fin (2 * m), x.val % 2 = 0 → ∀ j,
      T (x + ⟨m, by have := NeZero.pos m; omega⟩) j = !(T x j))
    (f : Fin q → Fin (2 * m)) (hf : Separates (T ∘ f)) : m ≤ q := by
  by_contra! hq
  have hpos : 0 < q := by
    by_contra! hz
    have he := hf (a₁ := fun _ ↦ false) (a₂ := fun _ ↦ true)
      (funext fun i ↦ by have := i.isLt; omega)
    exact Bool.false_ne_true (congrFun he 0)
  let o : Fin q := ⟨0, hpos⟩
  obtain ⟨v, hn, hv⟩ := kernel (T ∘ f) hq
  apply hn
  apply score_zero o hf
  intro i
  have hz : err v (T (f i)) = 0 := by
    by_cases he : (f i).val % 2 = 0
    · exact err_even h hm hp o hf v hv _ he
    let x : Fin (2 * m) := ⟨(f i).val - 1, by omega⟩
    have hx : next x = f i := by
      apply Fin.ext
      simp only [next, x]
      split <;> simp only <;> omega
    have he' := err_flip v (h.unique_change x) (Or.inr (by rw [hx]; exact hv i))
    rw [hx, err_even h hm hp o hf v hv x (by simp [x]; omega)] at he'
    exact he'.symm
  unfold err at hz
  have hw : score (T (f i)) v = 0 := hv i
  rw [hw, show sgn 0 = 0 by decide, mul_zero, sub_zero] at hz
  exact hz

/-- Even allowing arbitrary query words, three labelled reads cannot
separate the four-cube. -/
theorem four_cube (U : Fin 3 → Word 4) : ¬Separates U := by
  intro h
  let g (i : Fin 3) (j : Fin 4) := decide (U i j ≠ U 0 j)
  let c := fun j ↦ (g 1 j, g 2 j)
  have hc : Function.Injective c := by
    intro a b he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    apply h.columns 0
    intro i
    fin_cases i
    · simp
    · apply not_congr; simpa [g] using ha
    · apply not_congr; simpa [g] using hb
  let p := Equiv.ofBijective c
    ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hc, by decide⟩)
  let s (z : Bool × Bool) : ℤ := if z.1 = z.2 then 1 else -1
  let y := s ∘ p
  have hs : Signed y := by
    intro j
    simp only [Set.mem_Icc, y, Function.comp_apply, s]
    split <;> decide
  have ht : ∑ j, y j = 0 := (p.sum_comp s).trans (by decide)
  have hm (i) : mass (U 0) (U i) y = 0 := by
    let f := fun z : Bool × Bool ↦ if z.1 then s z else 0
    let l := fun z : Bool × Bool ↦ if z.2 then s z else 0
    have hf : ∑ j, f (p j) = 0 := (p.sum_comp f).trans (by decide)
    have hl : ∑ j, l (p j) = 0 := (p.sum_comp l).trans (by decide)
    fin_cases i
    · simp [mass]
    · simpa [p, c, g, f, mass, y] using hf
    · simpa [p, c, g, l, mass, y] using hl
  have he : y 0 = 0 := congrFun ((separates_iff U 0).mp h _ hs ht hm) 0
  simp only [y, Function.comp_apply, s] at he
  split at he <;> contradiction

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
