/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.StarCapacityBasic

/-! # A qubit on four separated fibers -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance

namespace TDCSG.Tiling.StarCapacity

open StarTable

variable {d : ℕ}

/-- The four prefix positions used in the qubit encoder. -/
def selected (hd : 6 ≤ d) (q : Fin 4) : Fin (d + 1) :=
  ⟨2 * q.val, by have := q.isLt; omega⟩

private theorem selected_injective (hd : 6 ≤ d) : Function.Injective (selected hd) := by
  intro p q h
  have := congrArg Fin.val h
  apply Fin.ext
  simp only [selected] at this
  omega

/-- In order, half the matrices (I,Z,X,XZ), with Bool labeling the rows. -/
def pauli (q : Fin 4) (b : Bool) (i : Fin 2) : ℂ :=
  if b = (if q.val < 2 then decide (i = 1) else !decide (i = 1)) then
    if q.val % 2 = 1 ∧ i = 1 then - (1 / 2) else 1 / 2
  else 0

private theorem pauli_gram (q : Fin 4) (i j : Fin 2) :
    ∑ b : Bool, conj (pauli q b i) * pauli q b j = if i = j then 1 / 4 else 0 := by
  fin_cases q <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Fintype.sum_bool, show conj (2 : ℂ) = 2 by exact map_ofNat _ _]

private theorem pauli_free (a b : Bool) (i j : Fin 2) :
    ∑ q : Fin 4, conj (pauli q a i) * pauli q b j =
      if a = b ∧ i = j then 1 / 2 else 0 := by
  cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Fin.sum_univ_four, show conj (2 : ℂ) = 2 by exact map_ofNat _ _]

/-- The qubit lives on the prefix lengths 0, 2, 4, 6 and their two free-bit values. -/
def column (hd : 6 ≤ d) (i : Fin 2) (w : Fin (d + 1) → Bool) : ℂ :=
  ∑ q : Fin 4, ∑ b : Bool, if w = state (selected hd q) b then pauli q b i else 0

theorem column_supported (hd : 6 ≤ d) : Supported (column hd) := by
  intro i w hw
  by_contra! h
  exact hw (by simp [column, eq_comm (a := w), h])

private theorem fiber_selected (hd : 6 ≤ d) (q : Fin 4) (a : Bool) (i : Fin 2) :
    fiber (column hd) (selected hd q) a i = pauli q a i := by
  have he (r : Fin 4) (b : Bool) :
      state (selected hd q) a = state (selected hd r) b ↔ q = r ∧ a = b := by
    constructor
    · intro h
      have hp : (selected hd q, a) = (selected hd r, b) := state_injective d h
      exact ⟨selected_injective hd (congrArg Prod.fst hp), congrArg Prod.snd hp⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [fiber, column, he]
  simp_rw [show ∀ (r : Fin 4) (b : Bool),
    (if q = r ∧ a = b then pauli r b i else 0) =
      if q = r then (if a = b then pauli r b i else 0) else 0 by
    intro r b
    split <;> simp_all,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq]

private theorem fiber_unselected (hd : 6 ≤ d) (t : Fin (d + 1))
    (ht : ∀ q, t ≠ selected hd q) : fiber (column hd) t = 0 := by
  ext b i
  have he (q : Fin 4) (a : Bool) : state t b ≠ state (selected hd q) a := by
    intro h
    have hp : (t, b) = (selected hd q, a) := state_injective d h
    exact ht q (congrArg Prod.fst hp)
  simp [fiber, column, he]

private theorem sum_selected (hd : 6 ≤ d) (f : Fin (d + 1) → ℂ)
    (hf : ∀ t, (∀ q, t ≠ selected hd q) → f t = 0) :
    ∑ t, f t = ∑ q, f (selected hd q) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (selected hd))),
    Finset.sum_image (fun _ _ _ _ h ↦ selected_injective hd h)]
  intro t _ ht
  apply hf t
  intro q hq
  exact ht (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq.symm⟩)

theorem column_isCode (hd : 6 ≤ d) : IsCode (column hd) := by
  intro i j
  rw [(column_supported hd).overlap_eq, sum_selected hd _]
  · simp only [fiber_selected, pauli_gram]
    split <;> norm_num
  · intro t ht
    simp [fiber_unselected hd t ht]

private theorem column_diagonal (hd : 6 ≤ d) (x : Fin d) (a : Bool) :
    Scalar (unitGram (column hd) {x.castSucc} (fun _ ↦ a) (fun _ ↦ a)) := by
  let c := ∑ q : Fin 4, if decide (x.val < (selected hd q).val) = a then (1 : ℂ) / 4 else 0
  refine ⟨c, fun i j ↦ ?_⟩
  have he := (column_supported hd).gram_diagonal x a i j
  rw [sum_selected hd _ (by
    intro t ht
    simp [fiber_unselected hd t ht])] at he
  change unitGram (column hd) {x.castSucc} (fun _ ↦ a) (fun _ ↦ a) i j = _
  rw [he]
  simp only [fiber_selected, pauli_gram, c]
  by_cases hij : i = j <;> simp [hij]

private theorem column_raise (hd : 6 ≤ d) (x : Fin d) (i j : Fin 2) :
    unitGram (column hd) {x.castSucc} (fun _ ↦ false) (fun _ ↦ true) i j = 0 := by
  rw [(column_supported hd).gram_raise]
  by_cases hx : ∀ q, x.castSucc ≠ selected hd q
  · simp [fiber_unselected hd _ hx]
  push Not at hx
  obtain ⟨q, hq⟩ := hx
  have hn (r : Fin 4) : x.succ ≠ selected hd r := by
    intro hr
    have := congrArg Fin.val hq
    have := congrArg Fin.val hr
    simp only [selected, Fin.val_castSucc, Fin.val_succ] at *
    omega
  simp [fiber_unselected hd _ hn]

private theorem column_free (hd : 6 ≤ d) (a b : Bool) (i j : Fin 2) :
    unitGram (column hd) {Fin.last d} (fun _ ↦ a) (fun _ ↦ b) i j =
      if a = b ∧ i = j then 1 / 2 else 0 := by
  rw [(column_supported hd).gram_last, sum_selected hd _ (by
    intro t ht
    simp [fiber_unselected hd t ht])]
  simpa only [fiber_selected] using pauli_free a b i j

/-- Each singleton has its own exact decoder on the surviving sites. -/
theorem column_recoverable (hd : 6 ≤ d) (x : Fin (d + 1)) : Recoverable (column hd) {x} := by
  apply (column_isCode hd).recoverable_iff.mpr
  apply detects_iff.mpr
  intro e f
  let k : ({x} : Finset (Fin (d + 1))) := ⟨x, by simp⟩
  have he : e = fun _ ↦ e k := funext fun l ↦ by rw [Subsingleton.elim l k]
  have hf : f = fun _ ↦ f k := funext fun l ↦ by rw [Subsingleton.elim l k]
  generalize he₀ : e k = a at he
  generalize hf₀ : f k = b at hf
  rw [he, hf]
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · refine ⟨if a = b then 1 / 2 else 0, fun i j ↦ ?_⟩
    change unitGram (column hd) {Fin.last d} (fun _ ↦ a) (fun _ ↦ b) i j = _
    rw [column_free]
    by_cases hi : i = j <;> simp [hi]
  · cases a <;> cases b
    · exact column_diagonal hd y false
    · exact ⟨0, fun i j ↦ by rw [column_raise]; split <;> rfl⟩
    · refine ⟨0, fun i j ↦ ?_⟩
      have hh := congrArg conj (column_raise hd y j i)
      rw [map_zero] at hh
      have hr := hh
      simp only [unitGram, overlap, map_sum, map_mul, starRingEnd_apply, star_star] at hr
      change unitGram (column hd) {y.castSucc} (fun _ ↦ true) (fun _ ↦ false) i j = _
      simp only [unitGram, overlap, ite_self]
      simpa only [mul_comm, RCLike.star_def] using hr
    · exact column_diagonal hd y true

end TDCSG.Tiling.StarCapacity
