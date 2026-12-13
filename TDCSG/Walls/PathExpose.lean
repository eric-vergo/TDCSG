/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PathExposeRuns
import TDCSG.Walls.PathSort
import Mathlib.Data.List.FinRange

/-!
# A supporting line for a shortest paired-run program

Sort the positive directions and the signed negative directions by their normal
components. If the first positive direction points strictly back from the
supporting line and the final signed negative direction points strictly forward,
every test before the terminal test lies on the interior side of the line.
-/

@[expose] public section

open TDCSG.Family TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Exterior

private noncomputable def directionList (a : Label) (score : Fin 5 → ℝ) : List (Fin 5) :=
  ((List.finRange 5).flatMap fun i ↦ List.replicate (a i).toNat i).mergeSort
    fun i j ↦ decide (score i ≤ score j)

private theorem length_directionList (a : Label) (score : Fin 5 → ℝ) :
    (directionList a score).length = ∑ i, (a i).toNat := by
  rw [directionList, List.length_mergeSort, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem mem_directionList {a : Label} {score : Fin 5 → ℝ} {i : Fin 5}
    (hi : 0 < a i) : i ∈ directionList a score := by
  rw [directionList, List.mem_mergeSort, List.mem_flatMap]
  refine ⟨i, by simp, ?_⟩
  exact List.mem_replicate.mpr ⟨by omega, rfl⟩

private theorem pairwise_directionList (a : Label) (score : Fin 5 → ℝ) :
    ((directionList a score).map score).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  have ht (i j k : Fin 5) (hij : decide (score i ≤ score j))
      (hjk : decide (score j ≤ score k)) : decide (score i ≤ score k) :=
    decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  have hc (i j : Fin 5) : decide (score i ≤ score j) || decide (score j ≤ score i) := by
    rcases le_total (score i) (score j) with h | h <;> simp [h]
  simpa only [directionList, decide_eq_true_eq] using
    (List.pairwise_mergeSort ht hc
      ((List.finRange 5).flatMap fun i ↦ List.replicate (a i).toNat i))

private theorem sum_flatMap_map {α β M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun i ↦ ((g i).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem sum_directionList (a : Label) (score : Fin 5 → ℝ) :
    ((directionList a score).map dir).sum = ∑ i, ((a i).toNat : ℂ) * dir i := by
  unfold directionList
  rw [((List.mergeSort_perm _ _).map dir).sum_eq, sum_flatMap_map]
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

private theorem directionList_lengths (a : Label) (ha : weight a = 0)
    (f g : Fin 5 → ℝ) :
    (directionList a f).length = (directionList (-a) g).length ∧
      (directionList a f).length = switchLength a / 2 := by
  rw [length_directionList, length_directionList]
  simp only [Pi.neg_apply]
  have he : ((∑ i, (a i).toNat : ℕ) : ℤ) - ((∑ i, (-a i).toNat : ℕ) : ℤ) = 0 := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    simpa only [Int.toNat_sub_toNat_neg, weight_apply] using ha
  have hsum : (∑ i, (a i).toNat) + (∑ i, (-a i).toNat) = switchLength a := by
    rw [← Finset.sum_add_distrib, switchLength]
    simp
  omega

private theorem directionList_displacement (a : Label) (f g : Fin 5 → ℝ) :
    pairedDisplacement (directionList a f) (directionList (-a) g) = 2 * proj a := by
  rw [pairedDisplacement, sum_directionList, sum_directionList, ← Finset.sum_sub_distrib,
    proj_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.neg_apply, ← sub_mul]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg (a i)

private noncomputable def normalComponent (ν : ℂ) : ℂ →+ ℝ where
  toFun z := (z * star ν).re
  map_zero' := by simp
  map_add' z z' := by simp [add_mul, Complex.add_re]

private theorem normalComponent_pairedDisplacement (ν : ℂ) (xs ys : List (Fin 5)) :
    normalComponent ν (pairedDisplacement xs ys) =
      2 * ((xs.map fun i ↦ normalComponent ν (dir i)).sum +
        (ys.map fun i ↦ -normalComponent ν (dir i)).sum) := by
  simp only [pairedDisplacement, two_mul, map_add, map_sub, map_list_sum, List.map_map]
  rw [show (ys.map fun i ↦ -normalComponent ν (dir i)).sum =
      -(ys.map fun i ↦ normalComponent ν (dir i)).sum by
    induction ys with
    | nil => simp
    | cons j ys ih => simp [ih, add_comm]]
  let X := (xs.map fun i ↦ normalComponent ν (dir i)).sum
  let Y := (ys.map fun i ↦ normalComponent ν (dir i)).sum
  change (X - Y) + (X - Y) = (X + -Y) + (X + -Y)
  ring

private theorem sum_odd_prefix_lt_of_mem {xs ys : List ℝ} (hx : xs.Pairwise (· ≤ ·))
    (hy : ys.Pairwise (· ≤ ·)) (he : xs.length = ys.length)
    (hfirst : ∃ x ∈ xs, x < xs.sum + ys.sum) (hpos : ∃ y ∈ ys, 0 < y) {n : ℕ} (hn : n < xs.length) :
    (xs.take (n + 1)).sum + (ys.take n).sum < xs.sum + ys.sum := by
  cases xs with
  | nil => simp at hn
  | cons x xs =>
    cases ys using List.reverseRecOn with
    | nil => simp at he
    | append_singleton ys y =>
      have hxlt : x < (x :: xs).sum + (ys ++ [y]).sum := by
        obtain ⟨z, hz, hneg⟩ := hfirst
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hneg
        · exact ((List.pairwise_cons.mp hx).1 z hz).trans_lt hneg
      have hypos : 0 < y := by
        obtain ⟨z, hz, hpos⟩ := hpos
        rcases List.mem_append.mp hz with hz | hz
        · exact hpos.trans_le ((List.pairwise_append.mp hy).2.2 z hz y (by simp))
        · rwa [List.mem_singleton.mp hz] at hpos
      have hl : xs.length = ys.length := by simpa using he
      exact sum_odd_prefix_lt_of_first_lt hx hy hl hxlt hypos (by simpa [← hl] using hn)

/-- A sum-zero label with the stated normal-component signs has a shortest
realizing word whose earlier tests all lie strictly below its terminal test in
the normal direction. -/
theorem exists_exposed_runPairs_of_lt_terminal {a : Label} (ha : weight a = 0) (ν : ℂ)
    (hpos : 0 < (proj a * star ν).re)
    (hdirs : ∃ i j : Fin 5, 0 < a i ∧ a j < 0 ∧
      (dir i * star ν).re < (proj a * star ν).re ∧ (dir j * star ν).re < 0) :
    ∃ w, RunPairs (· ≤ 5) [] (switchLength a / 2) w ∧
      pull 5 w .a = -1 + 2 * proj a ∧
      ∀ c ∈ walls 5 w, (c * star ν).re < (pull 5 w .a * star ν).re := by
  let f := normalComponent ν
  let leftScore (i : Fin 5) := f (dir i)
  let rightScore (i : Fin 5) := -f (dir i)
  let xs := directionList a leftScore
  let ys := directionList (-a) rightScore
  let X := xs.map leftScore
  let Y := ys.map rightScore
  let B := f (-1 + 2 * proj a)
  obtain ⟨hlen, hcost⟩ := directionList_lengths a ha leftScore rightScore
  have htotal : pairedDisplacement xs ys = 2 * proj a :=
    directionList_displacement a leftScore rightScore
  have hf₂ (z : ℂ) : f (2 * z) = 2 * f z := by simp only [two_mul, map_add]
  have hnormalized : 2 * (X.sum + Y.sum) = 2 * f (proj a) := by
    have he := congrArg f htotal
    change normalComponent ν (pairedDisplacement xs ys) = f (2 * proj a) at he
    rw [normalComponent_pairedDisplacement, hf₂] at he
    exact he
  have hs : 0 < X.sum + Y.sum := by
    change 0 < f (proj a) at hpos
    linarith
  have hX : X.Pairwise (· ≤ ·) := pairwise_directionList a leftScore
  have hY : Y.Pairwise (· ≤ ·) := pairwise_directionList (-a) rightScore
  obtain ⟨i, j, hi, hj, hni, hnj⟩ := hdirs
  have hfirst : ∃ x ∈ X, x < X.sum + Y.sum := by
    refine ⟨leftScore i, List.mem_map.mpr ⟨i, mem_directionList hi, rfl⟩, ?_⟩
    change leftScore i < f (proj a) at hni
    linarith
  have hpos' : ∃ y ∈ Y, 0 < y := ⟨rightScore j,
    List.mem_map.mpr ⟨j, mem_directionList (by simpa using (neg_pos.mpr hj)), rfl⟩,
    neg_pos.mpr hnj⟩
  have hlen' : X.length = Y.length := by simpa only [X, Y, List.length_map] using hlen
  have hpull : pull 5 [] .a = -1 := rfl
  have hprefix (p q : ℕ) (h : (X.take p).sum + (Y.take q).sum < X.sum + Y.sum) :
      f (pull 5 [] .a + pairedDisplacement (xs.take p) (ys.take q)) < B := by
    change f (pull 5 [] .a + _) < f (-1 + 2 * proj a)
    rw [hpull, map_add, map_add, hf₂]
    change f (-1) + normalComponent ν (pairedDisplacement _ _) < _
    rw [normalComponent_pairedDisplacement]
    simp only [X, Y, ← List.map_take] at h
    change f (-1) + 2 * (((xs.take p).map leftScore).sum +
      ((ys.take q).map rightScore).sum) < f (-1) + 2 * f (proj a)
    linarith
  obtain ⟨w, hw, he, hwall⟩ := exists_runPairs_of_directions xs ys hlen f B []
    (by simp) (fun n hn ↦ hprefix n n (sum_even_prefix_lt hX hY hlen' hs (by simpa [X] using hn)))
    (fun n hn ↦ hprefix (n + 1) n
      (sum_odd_prefix_lt_of_mem hX hY hlen' hfirst hpos' (by simpa [X] using hn)))
  rw [hpull, htotal] at he
  refine ⟨w, ?_, he, fun c hc ↦ ?_⟩
  · change xs.length = switchLength a / 2 at hcost
    exact hcost ▸ hw
  · rw [he]
    exact hwall c hc

/-- It suffices for the first positive direction to have negative normal component. -/
theorem exists_exposed_runPairs {a : Label} (ha : weight a = 0) (ν : ℂ)
    (hpos : 0 < (proj a * star ν).re)
    (hdirs : ∃ i j : Fin 5, 0 < a i ∧ a j < 0 ∧
      (dir i * star ν).re < 0 ∧ (dir j * star ν).re < 0) :
    ∃ w, RunPairs (· ≤ 5) [] (switchLength a / 2) w ∧
      pull 5 w .a = -1 + 2 * proj a ∧
      ∀ c ∈ walls 5 w, (c * star ν).re < (pull 5 w .a * star ν).re := by
  obtain ⟨i, j, hi, hj, hni, hnj⟩ := hdirs
  exact exists_exposed_runPairs_of_lt_terminal ha ν hpos ⟨i, j, hi, hj, hni.trans hpos, hnj⟩

end TDCSG.Exterior

end
