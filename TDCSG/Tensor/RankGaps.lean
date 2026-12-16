/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SwitchSynthesis

/-! # Labelled line ranks and signed circulations -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

open Laminar.CrossingExample (reading)

variable {m q : ℕ} {z : Fin m × Site → ℂ}

/-- Distances to a fixed list of labelled rows distinguish the summands. -/
def Separates {ι : Type*} (T : ι → Word m) : Prop :=
  Function.Injective fun w : Word m ↦ fun i ↦ mismatches w (T i)

/-- Choose the lines before the hidden summand. Each answer is the actual flattening rank. -/
def Resolves (z : Fin m × Site → ℂ) (q : ℕ) : Prop :=
  ∃ p : Fin q → Admissible z,
    Function.Injective fun w : Word m ↦ fun i ↦ reading (term w) (physical z (p i))

theorem resolves_iff : Resolves z q ↔
    ∃ T : Fin q → Word m, (∀ i, Realizable z (T i)) ∧ Separates T := by
  constructor
  · rintro ⟨p, hp⟩
    choose T b hb using fun i ↦ (p i).property
    refine ⟨T, fun i ↦ ⟨_, _, _, hb i⟩, fun u v he ↦ hp (funext fun i ↦ ?_)⟩
    change reading (term u) (physical z (p i)) = reading (term v) (physical z (p i))
    rw [physical, hb, (ranks _ _).2, (ranks _ _).2, show mismatches u _ = _ from congrFun he i]
  · rintro ⟨T, hT, hs⟩
    choose θ t b hb using hT
    let p (i) : Admissible z := ⟨(θ i, t i), T i, b i, hb i⟩
    refine ⟨p, fun u v he ↦ hs (funext fun i ↦ ?_)⟩
    have hi : reading (term u) (physical z (p i)) = reading (term v) (physical z (p i)) :=
      congrFun he i
    have h : physical z (p i) = oriented (T i) (b i) := hb i
    rw [h, (ranks _ _).2, (ranks _ _).2] at hi
    exact pow_right_injective₀ (by decide : 0 < (4 : ℕ)) (by decide) hi

/-- A difference of two binary vectors. -/
def Signed (y : Fin m → ℤ) : Prop := ∀ j, y j ∈ Set.Icc (-1 : ℤ) 1

/-- Signed sum on the columns changed since the reference row. -/
def mass (a b : Word m) (y : Fin m → ℤ) : ℤ :=
  ∑ j, if b j ≠ a j then y j else 0

/-- Vanishing total and no net flow in any gap of the ordered read list.
The wrap back to row zero follows by telescoping. -/
def Circulation (T : Fin (q + 1) → Word m) (y : Fin m → ℤ) : Prop :=
  ∑ j, y j = 0 ∧ ∀ i : Fin q, mass (T 0) (T i.succ) y - mass (T 0) (T i.castSucc) y = 0

private def diff (a u v : Word m) (j : Fin m) : ℤ :=
  (if u j ≠ a j then 1 else 0) - (if v j ≠ a j then 1 else 0)

private theorem formula (a b u v : Word m) :
    (mismatches u b : ℤ) - mismatches v b =
      ∑ j, diff a u v j - 2 * mass a b (diff a u v) := by
  simp only [mismatches, ← Finset.sum_boole, mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold diff
  cases a j <;> cases b j <;> cases u j <;> cases v j <;> decide

private theorem diff_zero (a u v : Word m) : diff a u v = 0 ↔ u = v := by
  constructor
  · intro h
    funext j
    have hj : diff a u v j = 0 := congrFun h j
    unfold diff at hj
    cases ha : a j <;> cases hu : u j <;> cases hv : v j <;> simp_all
  · rintro rfl
    ext
    simp [diff]

/-- All labelled distances agree exactly when the signed difference has zero total
and every changed-column sum vanishes. This works with any choice of anchor. -/
theorem separates_iff {ι : Type*} (T : ι → Word m) (o : ι) :
    Separates T ↔ ∀ y, Signed y → ∑ j, y j = 0 → (∀ i, mass (T o) (T i) y = 0) → y = 0 := by
  constructor
  · intro h y hy ht hm
    let u : Word m := fun j ↦ if y j = 1 then !(T o j) else T o j
    let v : Word m := fun j ↦ if y j = -1 then !(T o j) else T o j
    have he : diff (T o) u v = y := by
      funext j
      have hj := Set.mem_Icc.mp (hy j)
      rcases (show y j = -1 ∨ y j = 0 ∨ y j = 1 by omega) with hj | hj | hj <;>
        cases hb : T o j <;> simp [diff, u, v, hb, hj]
    rw [← he, diff_zero]
    apply h
    funext i
    have hi := formula (T o) (T i) u v
    rw [he, ht, hm] at hi
    change mismatches u (T i) = mismatches v (T i)
    omega
  · intro h u v he
    have hi (i : ι) := formula (T o) (T i) u v
    have he' (i : ι) : mismatches u (T i) = mismatches v (T i) := congrFun he i
    have ht := hi o
    rw [he' o, sub_self, show mass (T o) (T o) (diff (T o) u v) = 0 by simp [mass],
      mul_zero, sub_zero] at ht
    apply (diff_zero (T o) u v).mp
    apply h _ _ ht.symm
    · intro i
      specialize hi i
      rw [he' i] at hi
      omega
    · intro j
      simp only [Set.mem_Icc, diff]
      split_ifs <;> decide

theorem circulation_iff (T : Fin (q + 1) → Word m) :
    Separates T ↔ ∀ y, Signed y → Circulation T y → y = 0 := by
  rw [separates_iff T 0]
  constructor
  · rintro h y hy ⟨ht, hg⟩
    apply h y hy ht
    intro i
    induction i using Fin.induction with
    | zero => simp [mass]
    | succ i ih => exact (sub_eq_zero.mp (hg i)).trans ih
  · intro h y hy ht hm
    exact h y hy ⟨ht, fun i ↦ by rw [hm, hm, sub_zero]⟩

/-- A pair of columns cannot always agree or always disagree. -/
theorem Separates.columns {ι : Type*} {T : ι → Word m} (h : Separates T) (o : ι)
    {a b : Fin m} (he : ∀ i, T i a ≠ T o a ↔ T i b ≠ T o b) : a = b := by
  let y (j : Fin m) : ℤ := (if a = j then 1 else 0) - (if b = j then 1 else 0)
  have hy : Signed y := by
    intro j
    simp only [Set.mem_Icc, y]
    split_ifs <;> decide
  have ht : ∑ j, y j = 0 := by simp [y, Finset.sum_sub_distrib]
  have hm (i) : mass (T o) (T i) y = 0 := by
    let f (j : Fin m) : ℤ := if T i j ≠ T o j then 1 else 0
    have hf : f a = f b := by simp only [f, he i]
    have hm : mass (T o) (T i) y = ∑ j, f j * y j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold f
      split <;> simp
    rw [hm]
    simp [y, mul_sub, Finset.sum_sub_distrib, mul_ite, hf]
  have hz := (separates_iff T o).mp h y hy ht hm
  by_contra hn
  have ha : y a = 0 := congrFun hz a
  simp [y, Ne.symm hn] at ha

/-- The first read fixes column signs. Only two patterns per remaining read are available. -/
theorem width_le {T : Fin (q + 1) → Word m} (h : Separates T) : m ≤ 2 ^ q := by
  let c (j : Fin m) (i : Fin q) := decide (T i.succ j ≠ T 0 j)
  have hc : Function.Injective c := by
    intro a b he
    apply h.columns 0
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact not_congr (by simpa [c] using congrFun he i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hc

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
