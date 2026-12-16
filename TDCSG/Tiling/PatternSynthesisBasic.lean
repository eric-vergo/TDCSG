/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.FactorLeakSamples

/-! # The sharp two-cut bound for mechanical readings -/

@[expose] public noncomputable section

open TDCSG.CriticalRadius.Sturmian

namespace TDCSG.Tiling.PatternSynthesis

variable {m k p : ℕ} {a : ℝ}

/-- The first half consists of prefixes of ones, the second half of suffixes. -/
def row (i : Fin (2 * m)) (j : Fin m) : Bool :=
  decide (j.val < i.val ∧ i.val ≤ j.val + m)

@[simp]
theorem row_true (i : Fin (2 * m)) (j : Fin m) :
    row i j = true ↔ j.val < i.val ∧ i.val ≤ j.val + m := by simp [row]

theorem row_injective (m : ℕ) : Function.Injective (row (m := m)) := by
  suffices h : ∀ i l : Fin (2 * m), i < l → row i ≠ row l by
    intro i l e
    exact le_antisymm (not_lt.mp fun hl ↦ h l i hl e.symm) (not_lt.mp fun hl ↦ h i l hl e)
  intro i l hil he
  have ht (j : Fin m) := (row_true i j).symm.trans ((iff_of_eq
    (congrArg (· = true) (congrFun he j))).trans (row_true l j))
  by_cases hi : i.val < m
  · by_cases hl : l.val ≤ m
    · specialize ht ⟨i, hi⟩
      simp at ht
      omega
    · specialize ht ⟨m - 1, by omega⟩
      simp at ht
      omega
  · specialize ht ⟨i.val - m, by omega⟩
    simp at ht
    omega

/-- Records of all real starting phases on the same ordered list of taps. -/
def language (a : ℝ) (t : Fin m → ℕ) : Finset (Fin m → Bool) := by
  classical
  exact Finset.univ.filter fun w ↦ ∃ x, ∀ j, bit a x (t j) = w j

/-- All rows appear in one word, with the indicated starts and a common stride. -/
def Reads (m k : ℕ) (s : Fin (2 * m) → ℕ) (w : ℕ → Bool) : Prop :=
  ∀ i (j : Fin m), w (s i + j.val * k) = row i j

private theorem same_floor {x y b : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1)
    (hc : Int.fract (-b) ≤ x → Int.fract (-b) ≤ y) :
    ⌊x + b⌋ = ⌊y + b⌋ := by
  let z := ⌊-b⌋
  have hz : Int.fract (-b) = -b - z := rfl
  rw [hz] at hc
  by_cases h : -b - z ≤ x
  · have he (t : ℝ) (ht : -b - z ≤ t) (ht' : t < 1) : ⌊t + b⌋ = -z := by
      rw [Int.floor_eq_iff, Int.cast_neg]
      constructor <;> linarith [Int.floor_le (-b)]
    rw [he x h hx, he y (hc h) (hyx.trans_lt hx)]
  · have he (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ x) : ⌊t + b⌋ = -z - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [Int.lt_floor_add_one (-b)]
    rw [he x (hy.trans hyx) le_rfl, he y hy hyx]

private theorem normalize (x a c : ℝ) (i : ℕ) :
    bit a x i = bit a (Int.fract (x + c) - c) i := by
  rw [show Int.fract (x + c) - c = x - ⌊x + c⌋ by unfold Int.fract; ring]
  simp only [bit, sub_add_eq_add_sub, Int.floor_sub_intCast, sub_sub_sub_cancel_right]

/-- Even with repetitions, arbitrary order and arbitrary real slope, the phase origin
costs no additional cut. Centering at one tap puts it among the two cuts per tap. -/
theorem card_language_le (hm : 0 < m) (a : ℝ) (t : Fin m → ℕ) :
    (language a t).card ≤ 2 * m := by
  classical
  let j₀ : Fin m := ⟨0, hm⟩
  let c := t j₀ * a
  let cut := fun i : ℕ ↦ Int.fract (-(i * a - c))
  let C := (Finset.univ.image fun j ↦ cut (t j)) ∪
    (Finset.univ.image fun j ↦ cut (t j + 1))
  have hzero : 0 ∈ C :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, by simp [cut, c]⟩)
  have hsub : language a t ⊆ C.image (fun y j ↦ bit a (y - c) (t j)) := by
    intro w hw
    obtain ⟨x, h⟩ := (Finset.mem_filter.mp hw).2
    let u := Int.fract (x + c)
    let T := C.filter (· ≤ u)
    have h0 : 0 ∈ T := Finset.mem_filter.mpr ⟨hzero, Int.fract_nonneg _⟩
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image T id ⟨0, h0⟩
    obtain ⟨hy, hyx⟩ := Finset.mem_filter.mp hy
    have he (i : ℕ) (hi : cut i ∈ C) : ⌊u - c + i * a⌋ = ⌊y - c + i * a⌋ := by
      rw [sub_add_eq_add_sub, sub_add_eq_add_sub, add_sub_assoc, add_sub_assoc]
      exact same_floor (hmax 0 h0) hyx (Int.fract_lt_one _) fun hc ↦
        hmax _ (Finset.mem_filter.mpr ⟨hi, hc⟩)
    refine Finset.mem_image.mpr ⟨y, hy, funext fun j ↦ ?_⟩
    rw [← h j, normalize x a c]
    change bit a (y - c) (t j) = bit a (u - c) (t j)
    rw [bit, bit, he _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
      he _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_image_le.trans
  apply (Finset.card_union_le _ _).trans
  simpa only [Finset.card_univ, Fintype.card_fin, two_mul] using
    Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := fun j ↦ cut (t j)))
      (Finset.card_image_le (s := Finset.univ) (f := fun j ↦ cut (t j + 1)))

theorem bit_shift (a x : ℝ) (s t : ℕ) :
    bit a x (s + t) = bit a (x + s * a) t := by
  simp only [bit, Nat.cast_add, Nat.cast_one, add_mul, add_assoc]

/-- A progression attaining the table already exhausts all starting phases. -/
theorem Reads.exhaust {s : Fin (2 * m) → ℕ} (h : Reads m k s (bit a 0)) (hm : 0 < m) :
    language a (fun j : Fin m ↦ j.val * k) = Finset.univ.image row := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0 + s i * a, fun j ↦ ?_⟩
    rw [← bit_shift, h]
  · rw [Finset.card_image_of_injective _ (row_injective m), Finset.card_univ, Fintype.card_fin]
    exact card_language_le hm _ _

/-- A fixed periodic source cannot continue to supply the tables at unbounded sizes. -/
theorem Reads.period_le_bound {s : Fin (2 * m) → ℕ} {w : ℕ → Bool} (h : Reads m k s w)
    (hw : Function.Periodic w p) (hp : 0 < p) : 2 * m ≤ p := by
  let f : Fin (2 * m) → Fin p := fun i ↦ ⟨s i % p, Nat.mod_lt _ hp⟩
  have hf : Function.Injective f := by
    intro i l he
    have e : s i % p = s l % p := congrArg Fin.val he
    apply row_injective m
    funext j
    rw [← h i, ← h l, ← hw.map_mod_nat (s i + _), ← hw.map_mod_nat (s l + _),
      Nat.add_mod (s i), Nat.add_mod (s l), e]
  simpa using Fintype.card_le_of_injective f hf

end TDCSG.Tiling.PatternSynthesis
