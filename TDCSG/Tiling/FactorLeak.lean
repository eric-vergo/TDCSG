/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianWord
public import TDCSG.Physics.FibonacciErasure
public import TDCSG.Tiling.DistanceRecovery
public import TDCSG.Tiling.Shatter

/-! # Single-site leakage on contiguous mechanical factors

A complex weighting on words of a fixed slope is determined by its total
and the one-site sums. Apply this to each entry of the compressed basis
projectors modulo scalar matrices.
-/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius.Sturmian TDCSG.Physics TDCSG.Suspension
open TDCSG.Tiling.Distance
open scoped ComplexConjugate

namespace TDCSG.Tiling.FactorLeak

variable {n : ℕ} {a : ℝ} {w : Fin n → Bool}

/-- A contiguous word in chronological order. The intercept absorbs the starting time. -/
def Mechanical (a : ℝ) (w : Fin n → Bool) : Prop :=
  ∃ x : ℝ, ∀ k, w k = bit a x k.val

private theorem Mechanical.normalized (h : Mechanical a w) :
    ∃ x ∈ Ico (0 : ℝ) 1, ∀ k, w k = bit a x k.val := by
  obtain ⟨x, hx⟩ := h
  refine ⟨Int.fract x, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun k ↦ ?_⟩
  rw [hx]
  simp only [bit, Int.fract, sub_add_eq_add_sub, Int.floor_sub_intCast,
    sub_sub_sub_cancel_right]

private theorem step (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) (k : ℕ) :
    ⌊x + (↑(k + 1 : ℕ) : ℝ) * a⌋ - ⌊x + k * a⌋ = if bit a x k then 1 else 0 := by
  have hl := Int.floor_mono (show x + k * a ≤ x + (↑(k + 1 : ℕ) : ℝ) * a by
    push_cast; linarith [ha.1])
  have hu := Int.floor_mono (show x + (↑(k + 1 : ℕ) : ℝ) * a ≤ x + k * a + 1 by
    push_cast; linarith [ha.2])
  rw [Int.floor_add_one] at hu
  simp only [bit, decide_eq_true_eq]
  split <;> omega

/-- Vanishing total and one-site sums force every complex weight to vanish.
The slope may be rational. No lower bound on the factor length is required. -/
theorem weights_zero (ha : a ∈ Icc (0 : ℝ) 1) (f : (Fin n → Bool) → ℂ)
    (hf : ∀ w, f w ≠ 0 → Mechanical a w) (ht : ∑ w, f w = 0)
    (hs : ∀ k, ∑ w, (if w k then f w else 0) = 0) : ∀ w, f w = 0 := by
  classical
  let T := Finset.univ.filter fun w ↦ f w ≠ 0
  have mem (w) : w ∈ T ↔ f w ≠ 0 := by simp [T]
  have phase (w) (hw : w ∈ T) := (hf w ((mem w).mp hw)).normalized
  choose! x hx hbit using phase
  let P (k : ℕ) (w : Fin n → Bool) := ⌊x w + k * a⌋
  have hP (k : ℕ) (hk : k ≤ n) : ∑ w, (P k w : ℂ) * f w = 0 := by
    induction k with
    | zero =>
      apply Finset.sum_eq_zero
      intro w _
      by_cases hw : w ∈ T
      · simp [P, Int.floor_eq_zero_iff.mpr (hx w hw)]
      · simp [not_ne_iff.mp (mt (mem w).mpr hw)]
    | succ k ih =>
      have he (w) : (P (k + 1) w : ℂ) * f w =
          (P k w : ℂ) * f w + if w ⟨k, hk⟩ then f w else 0 := by
        by_cases hw : w ∈ T
        · have hd : P (k + 1) w - P k w = if w ⟨k, hk⟩ then 1 else 0 := by
            rw [hbit w hw]
            exact step ha (x w) k
          rw [sub_eq_iff_eq_add.mp hd]
          split <;> push_cast <;> ring
        · simp [not_ne_iff.mp (mt (mem w).mpr hw)]
      simp_rw [he]
      rw [Finset.sum_add_distrib, ih (by omega), hs, add_zero]
  intro w
  by_contra hw
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image T x ⟨w, (mem w).mpr hw⟩
  have hrest : (T.erase u).Nonempty := by
    by_contra hn
    apply (mem u).mp hu
    rw [← ht]
    exact (Finset.sum_eq_single u (fun v _ hv ↦ by
      by_contra hv'
      exact hn ⟨v, Finset.mem_erase.mpr ⟨hv, (mem v).mpr hv'⟩⟩) (by simp)).symm
  obtain ⟨v, hv, hnext⟩ := Finset.exists_max_image (T.erase u) x hrest
  obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
  have sep : ∃ k ≤ n, P k v < P k u := by
    by_contra! h
    have he (k : ℕ) (hk : k ≤ n) : P k u = P k v :=
      le_antisymm (h k hk) (Int.floor_mono (add_le_add_left (hmax v hv) _))
    apply hne
    funext k
    rw [hbit v hv, hbit u hu]
    simp only [bit]
    exact congrArg (fun b : ℤ ↦ decide (b = 1))
      (congrArg₂ (· - ·) (he (k.val + 1) k.isLt).symm (he k.val k.isLt.le).symm)
  obtain ⟨k, hk, hsep⟩ := sep
  -- The penultimate phase bounds every remaining word from above.
  have he (y) (hy : y ≠ u) : ((P k u : ℂ) - 1) * f y = (P k y : ℂ) * f y := by
    by_cases h : y ∈ T
    · have hle : P k y ≤ P k v :=
        Int.floor_mono (add_le_add_left (hnext y (Finset.mem_erase.mpr ⟨hy, h⟩)) _)
      have hge := Int.floor_mono (show x u + k * a ≤ x y + k * a + 1 by
        linarith [(hx u hu).2, (hx y h).1])
      rw [Int.floor_add_one] at hge
      have : P k u - 1 = P k y := by unfold P at *; omega
      rw [← Int.cast_one (R := ℂ), ← Int.cast_sub, this]
    · simp [not_ne_iff.mp (mt (mem y).mpr h)]
  apply (mem u).mp hu
  have ht' := congrArg (fun z : ℂ ↦ ((P k u : ℂ) - 1) * z) ht
  simp only [Finset.mul_sum, mul_zero] at ht'
  have hd := sub_eq_zero.mpr ((hP k hk).trans ht'.symm)
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u
    (fun y _ hy ↦ sub_eq_zero.mpr (he y hy).symm) (by simp)] at hd
  linear_combination hd


variable {L : Type} [DecidableEq L] [Nontrivial L] {V : L → (Fin n → Bool) → ℂ}

/-- Some single-site bit projector already has nonscalar compression. -/
theorem exists_leak (h : IsCode V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hV : ∀ i w, V i w ≠ 0 → Mechanical a w) :
    ∃ k, ¬ Scalar (cylinder V {k} (fun _ ↦ true)) := by
  by_contra! hs
  obtain ⟨w, hw⟩ := h.exists_atom
  obtain ⟨b, _, _⟩ := exists_pair_ne L
  apply hw
  refine ⟨conj (V b w) * V b w, fun i j ↦ ?_⟩
  let f (y : Fin n → Bool) := conj (V i y) * V j y -
    if i = j then conj (V b y) * V b y else 0
  have hf (y) (hy : f y ≠ 0) : Mechanical a y := by
    by_contra hn
    have hz (l : L) : V l y = 0 := by_contra fun hne ↦ hn (hV l y hne)
    exact hy (by simp [f, hz])
  have ht : ∑ y, f y = 0 := by
    have ho := h
    unfold IsCode Code.overlap at ho
    by_cases hij : i = j <;> simp [f, hij, Finset.sum_sub_distrib, ho]
  have hc (k : Fin n) : ∑ y, (if y k then f y else 0) = 0 := by
    obtain ⟨c, hc⟩ := hs k
    simp only [cylinder, Finset.mem_singleton, forall_eq] at hc
    by_cases hij : i = j
    · subst j
      have hd (p : Prop) [Decidable p] (z t : ℂ) :
          (if p then z - t else 0) = (if p then z else 0) - (if p then t else 0) := by
        split <;> simp
      simp [f, hd, Finset.sum_sub_distrib, hc]
    · simpa [f, hij] using hc i j
  have he (y : Fin n → Bool) : (∀ k ∈ Finset.univ, y k = w k) ↔ y = w := by
    simp [funext_iff]
  simp only [cylinder, he]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact sub_eq_zero.mp (weights_zero ha f hf ht hc w)

/-- The exact distance on any subfamily of the length-`n` factors at one slope. -/
theorem distance_eq (h : IsCode V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hV : ∀ i w, V i w ≠ 0 → Mechanical a w) : distance V = 1 := by
  obtain ⟨k, hk⟩ := exists_leak h ha hV
  exact le_antisymm (by
    simpa using distance_le (s := {k}) (V := V) fun hd ↦ hk (hd.cylinder _)) h.distance_pos

/-- Even a decoder informed of the single lost site cannot work at every site. -/
theorem exists_bad_erasure [Fintype L] (h : IsCode V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hV : ∀ i w, V i w ≠ 0 → Mechanical a w) :
    ∃ k, ¬ Recoverable V {k} := by
  obtain ⟨k, hk⟩ := exists_leak h ha hV
  exact ⟨k, fun hr ↦ hk ((h.recoverable_iff.mp hr).cylinder _)⟩

/-- A later starting time changes only the intercept. -/
theorem mechanical_factor (a x : ℝ) (s : ℕ) :
    Mechanical a (fun k : Fin n ↦ bit a x (s + k.val)) := by
  refine ⟨x + s * a, fun k ↦ ?_⟩
  simp only [bit, Nat.cast_add, Nat.cast_one, add_mul, add_assoc]

private theorem lower_bit (x : ℝ) (s : ℤ) (k : ℕ) :
    decide (Fibonacci.lower x (s + k) = 1) = bit alpha (x + s * alpha) k := by
  simp only [Fibonacci.lower, bit, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
    add_mul, add_assoc]

/-- A genuine factor of the fivefold path record, with true for a six-letter return. -/
theorem mechanical_record {x : ℝ} (hx : x ∈ Ico 0 1) (s : ℕ) :
    Mechanical alpha (fun k : Fin n ↦ Fibonacci.record x (s + k.val)) := by
  refine ⟨x + (s : ℤ) * alpha, fun k ↦ ?_⟩
  rw [← lower_bit, Bool.eq_iff_iff, Fibonacci.record_eq hx, decide_eq_true_eq, Nat.cast_add]

/-- Includes negative starts and both seam conventions in the two-sided hull. -/
theorem mechanical_hull {u : ℤ → ℤ} (hu : u ∈ Fibonacci.hull) (s : ℤ) :
    Mechanical alpha (fun k : Fin n ↦ decide (u (s + k.val) = 1)) := by
  let O := ⋂ k : Fin n, {v : ℤ → ℤ | v (s + k.val) = u (s + k.val)}
  have ho : IsOpen O := isOpen_iInter_of_finite fun k ↦
    (isOpen_discrete ({u (s + k.val)} : Set ℤ)).preimage
      (show Continuous (fun v : ℤ → ℤ ↦ v (s + k.val)) from continuous_apply _)
  obtain ⟨v, hv, x, _, rfl⟩ := mem_closure_iff.mp hu O ho (by simp [O])
  refine ⟨x + s * alpha, fun k ↦ ?_⟩
  have he : Fibonacci.lower x (s + k.val) = u (s + k.val) := mem_iInter.mp hv k
  simp only [← he, lower_bit]

/-- Each nonzero row may use a different intercept and starting time on an actual path. -/
theorem record_distance (h : IsCode V)
    (hV : ∀ i w, V i w ≠ 0 → ∃ x ∈ Ico (0 : ℝ) 1, ∃ s : ℕ,
      ∀ k, w k = Fibonacci.record x (s + k.val)) : distance V = 1 := by
  apply distance_eq h (a := alpha) ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2.le⟩
  intro i w hw
  obtain ⟨x, hx, s, he⟩ := hV i w hw
  rw [funext he]
  exact mechanical_record hx s

/-- The distance obstruction persists on the closed two-sided Fibonacci hull. -/
theorem hull_distance (h : IsCode V)
    (hV : ∀ i w, V i w ≠ 0 → ∃ u ∈ Fibonacci.hull, ∃ s : ℤ,
      ∀ k, w k = decide (u (s + k.val) = 1)) : distance V = 1 := by
  apply distance_eq h (a := alpha) ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2.le⟩
  intro i w hw
  obtain ⟨u, hu, s, he⟩ := hV i w hw
  rw [funext he]
  exact mechanical_hull hu s

end TDCSG.Tiling.FactorLeak
