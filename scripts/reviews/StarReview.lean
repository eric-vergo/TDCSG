/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of affine switches, star tables and qubit erasures -/

open scoped ComplexConjugate
open TDCSG.Five TDCSG.Supercritical TDCSG.CriticalRadius.Sturmian
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Walls.SwitchTable TDCSG.Tiling.StarTable TDCSG.Tiling.StarCapacity
open TDCSG.Tiling.Distance

namespace TDCSG.StarReview

variable {d : ℕ} {V : Fin 2 → (Fin (d + 1) → Bool) → ℂ}

/-- Swapping the two middle rows of the square keeps the plane menu but breaks
the registered packet order even when all sensors are available. -/
theorem swapped_square (p : ℂ) (hp : p ∈ closedUnion (necklaceRadius 5)) :
    let T := row 1 ∘ Equiv.swap 1 2
    (∃ z : Fin 2 × Site → ℂ,
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p) ∧ StableTable z T) ∧
    ¬ ∃ u v, Installed (necklaceRadius 5) ∅ u v T := by
  intro T
  constructor
  · obtain ⟨z, hz, hm⟩ := exists_orbit_walk (Nat.succ_pos 1) p hp (order 1) (fun _ ↦ false)
    exact ⟨z, hz, hm.perm (Equiv.swap 1 2)⟩
  · have hE : ¬ RelativelyDense ∅ := by simp [RelativelyDense]
    intro h
    obtain ⟨e, v, he⟩ := (installed_iff le_rfl (by decide) hE
      ((row_injective 1).comp (Equiv.swap 1 2).injective)).mp h
    have hc (j : Fin 2) : T 0 j ≠ T (TDCSG.Walls.SwitchTable.next 0) j := by
      unfold T
      fin_cases j <;> decide
    have flip (j : Fin 2) : ∃ b, e (j, b) = 0 := by
      apply (walk_change_iff e v 0 j).mp
      rw [← he, ← he]
      exact hc j
    obtain ⟨a, ha⟩ := flip 0
    obtain ⟨b, hb⟩ := flip 1
    exact zero_ne_one (congrArg Prod.fst (e.injective (ha.trans hb.symm)))

/-- Every free-bit outcome leaks on some pair. The prefix site may depend on the outcome. -/
theorem pair_leak (hc : IsCode V) (hs : Supported V) (hr : ∀ j, Recoverable V {j}) (b : Bool) :
    ∃ j : Fin d, ¬ Scalar (cylinder V {j.castSucc, Fin.last d} (fun k ↦
      if k = Fin.last d then b else false)) := by
  classical
  let active := Finset.univ.filter fun t : Fin (d + 1) ↦ ∃ i, V i (state t b) ≠ 0
  have hn : active.Nonempty := by
    by_contra h
    have hz (t : Fin (d + 1)) : V 0 (state t b) = 0 := by
      by_contra hne
      exact h ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hne⟩⟩
    have he := hs.free_gram hc (fun j ↦ (hr j).detects) b b 0 0
    rw [hs.gram_last] at he
    norm_num [fiber, hz] at he
  let t := active.min' hn
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (active.min'_mem hn)).2
  change V i (state t b) ≠ 0 at hi
  let x := fun k : Fin (d + 1) ↦ if k = Fin.last d then b else false
  have he (l m : Fin 2) : cylinder V {t, Fin.last d} x l m =
      conj (V l (state t b)) * V m (state t b) := by
    unfold cylinder
    rw [Finset.sum_eq_single (state t b)]
    · apply ite_eq_left
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hlast
      · by_cases hk : t = Fin.last d
        · simp [hk, x]
        have hlt : t.val < d := (show t < Fin.last d from lt_of_le_of_ne (Fin.le_last _) hk)
        simp [state, x, hlt, hk]
      · simp [Finset.mem_singleton.mp hlast, x]
    · intro w _ hw
      split
      · rename_i hw'
        by_cases hz : V l w = 0
        · simp [hz]
        obtain ⟨s, a, rfl⟩ := hs l w hz
        obtain rfl : a = b := by simpa [x] using hw' (Fin.last d) (by simp)
        have ht : t ≤ s := active.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hz⟩)
        have hst : s ≤ t := by
          have hbit := hw' t (by simp)
          by_cases heq : t = Fin.last d
          · rw [heq]
            exact Fin.le_last s
          have hlt : t.val < d := (show t < Fin.last d from lt_of_le_of_ne (Fin.le_last _) heq)
          change s.val ≤ t.val
          simpa only [x, state, ite_eq_left hlt, ite_eq_right heq, decide_eq_false_iff_not,
            not_lt] using hbit
        exact (hw (by rw [le_antisymm hst ht])).elim
      · rfl
    · simp
  have leak : ¬ Scalar (cylinder V {t, Fin.last d} x) := by
    obtain ⟨j, hj⟩ := exists_ne i
    rintro ⟨c, hc'⟩
    have hz : V j (state t b) = 0 := by
      simpa [he, Ne.symm hj, hi] using hc' i j
    have hzero : c = 0 := by simpa [he, hz] using (hc' j j).symm
    simpa [he, hzero, hi] using hc' i i
  by_cases ht : t = Fin.last d
  · rw [ht, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at leak
    exact (leak ((hr _).detects.cylinder x)).elim
  · exact ⟨⟨t.val, (show t < Fin.last d from lt_of_le_of_ne (Fin.le_last _) ht)⟩, leak⟩

/-- On this support exact recovery of known singletons never extends to all pairs. -/
theorem qubit_distance (hc : IsCode V) (hs : Supported V) (hr : ∀ j, Recoverable V {j}) :
    distance V = 2 := by
  obtain ⟨j, hj⟩ := pair_leak hc hs hr false
  apply le_antisymm
  · exact (distance_le (s := {j.castSucc, Fin.last d}) (V := V)
      fun h ↦ hj (h.cylinder _)).trans (by simp [Fin.ne_of_lt j.castSucc_lt_last])
  · obtain ⟨s, he, hn⟩ := hc.exists_bad
    have := hc.distance_pos
    by_contra! hlt
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    exact hn (hr j).detects

/-- One menu carries the qubit, works with the surviving sensors and cannot be sampled
in full even from the closure of a fixed mechanical family. -/
theorem common_qubit (hd : 6 ≤ d) (p : ℂ) (hp : p ∈ closedUnion (necklaceRadius 5))
    {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    ∃ (z : Fin (d + 1) × Site → ℂ) (u : Fin (d + 1) → ℂ),
      (∀ x, z x ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) p) ∧
      StableTable z (row d) ∧ Installed (necklaceRadius 5) E u (fun _ ↦ false) (row d) ∧
      (∀ i w, column hd i w ≠ 0 → Realizable z w) ∧ distance (column hd) = 2 ∧
      ∀ (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)),
        ∃ w, Realizable z w ∧ ¬ ∃ f ∈ closure (Set.range (bit a)),
          ∀ j, f (tap j) = (mask j ^^ w j) := by
  obtain ⟨z, a, ho, hm, _, _, hi⟩ :=
    common_walk le_rfl (Nat.succ_pos d) hE p hp (order d) (fun _ ↦ false)
  have hrow (i) : Realizable z (row d i) := (hm.at_center.2 _).mpr ⟨i, rfl⟩
  refine ⟨z, _, ho, hm, hi, ?_, qubit_distance (column_isCode hd) (column_supported hd)
    (column_recoverable hd), ?_⟩
  · intro i w hw
    obtain ⟨t, b, rfl⟩ := column_supported hd i w hw
    simpa only [row_index] using hrow (index d (t, b))
  · intro a tap mask
    by_contra! hall
    apply not_in_closure (show 3 ≤ d by omega) a tap mask
    intro i
    exact hall _ (hrow i)

/-- The last successful mechanical size admits no star qubit, and the first
star qubit size is already outside the mechanical family. -/
theorem thresholds :
    (∀ d, (∃ (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)),
      ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ row d i j)) → ¬ Achievable d 2) ∧
    ¬ Achievable 5 2 ∧ Achievable 6 2 ∧ ∀ n, ¬ Achievable n 3 := by
  refine ⟨fun d h hq ↦ ?_, mt qubit_iff.mp (by decide), qubit_iff.mpr (by decide),
    fun n h ↦ absurd h.dim_le (by decide)⟩
  have := (mechanical_iff d).mp h
  have := qubit_iff.mp hq
  omega

end TDCSG.StarReview
