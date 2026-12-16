/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.StarTableBasic
public import TDCSG.Tiling.SampleTable
public import TDCSG.Walls.SwitchTable

/-! # A maximal switch table outside all mechanical phase languages -/

@[expose] public section

open TDCSG.CriticalRadius.Sturmian TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace TDCSG.Tiling.StarTable

variable {d : ℕ}

/-- First visit the prefixes in increasing order with last bit zero, then in
decreasing order with last bit one. -/
def index (d : ℕ) : Fin (d + 1) × Bool ≃ Fin (2 * (d + 1)) where
  toFun p := ⟨if p.2 then 2 * d + 1 - p.1.val else p.1.val, by split <;> omega⟩
  invFun i := if h : i.val ≤ d then (⟨i.val, by omega⟩, false)
    else (⟨2 * d + 1 - i.val, by omega⟩, true)
  left_inv := by
    rintro ⟨t, b⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
      simp [Fin.ext_iff] <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    split <;> simp
    omega

/-- Switch columns from zero up to `d`, back down from `d - 1` to zero, then `d` again. -/
def order (d : ℕ) : Fin (d + 1) × Bool ≃ Fin (2 * (d + 1)) where
  toFun p := ⟨if p.2 then (if p.1.val < d then 2 * d - p.1.val else 2 * d + 1)
    else p.1.val, by split_ifs <;> omega⟩
  invFun i := if h : i.val ≤ d then (⟨i.val, by omega⟩, false)
    else (⟨if i.val ≤ 2 * d then 2 * d - i.val else d, by split <;> omega⟩, true)
  left_inv := by
    rintro ⟨t, b⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
      simp [Fin.ext_iff] <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    split <;> simp
    split_ifs <;> omega

/-- The walk from zero, omitting the repeated terminal row. -/
def row (d : ℕ) (i : Fin (2 * (d + 1))) : Word (d + 1) :=
  walk (order d) (fun _ ↦ false) i.val

theorem row_index (t : Fin (d + 1)) (b : Bool) :
    row d (index d (t, b)) = state t b := by
  funext j
  cases b <;> simp [row, walk, order, index, state] <;> split_ifs <;>
    grind

theorem row_injective (d : ℕ) : Function.Injective (row d) := by
  intro i k h
  obtain ⟨⟨s, a⟩, rfl⟩ := (index d).surjective i
  obtain ⟨⟨t, b⟩, rfl⟩ := (index d).surjective k
  rw [row_index, row_index] at h
  exact congrArg (index d) (state_injective d (a₁ := (s, a)) (a₂ := (t, b)) h)

theorem range_row (d : ℕ) :
    Set.range (row d) = Set.range (fun p : Fin (d + 1) × Bool ↦ state p.1 p.2) := by
  rw [← (index d).surjective.range_comp (row d)]
  exact congrArg Set.range (funext fun p ↦ row_index p.1 p.2)

/-- Install on distinct sites after the excluded region is disclosed. -/
theorem install (d : ℕ) {r : ℝ} {E : Set ℂ} (hr : necklaceRadius 5 ≤ r)
    (hE : ¬ RelativelyDense E) :
    ∃ a : Fin (d + 1) → Label, (∀ j, weight (a j) = 0) ∧
      Function.Injective (internal ∘ a) ∧
      Walls.SwitchTable.Installed r E (internal ∘ a) (fun _ ↦ false) (row d) :=
  Walls.SwitchTable.install hr hE (order d) (fun _ ↦ false)

private theorem floor_reflect (z δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ ⌊z⌋ + 1 - z) :
    ⌊-z - δ⌋ = -⌊z⌋ - 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith [Int.floor_le z]

/-- Even at integer ties a common change of phase exchanges the readings at two taps.
Reflect with an offset no greater than the slack at all four endpoints. -/
theorem exchange (a x : ℝ) (i j : ℕ) :
    ∃ y, bit a y i = bit a x j ∧ bit a y j = bit a x i := by
  let u (k : ℕ) := x + k * a
  let gap (k : ℕ) := (⌊u k⌋ : ℝ) + 1 - u k
  have hg (k : ℕ) : 0 < gap k := sub_pos.mpr (Int.lt_floor_add_one _)
  let δ := min (min (gap i) (gap (i + 1))) (min (gap j) (gap (j + 1)))
  have hδ : 0 < δ := by simp [δ, lt_min_iff, hg]
  let y := -x - (i + j + 1 : ℝ) * a - δ
  have flip (k l : ℕ) (h : k + l = i + j) (h₀ : δ ≤ gap l) (h₁ : δ ≤ gap (l + 1)) :
      bit a y k = bit a x l := by
    have hk : (k : ℝ) + l = i + j := by exact_mod_cast h
    have he : y + ↑(k + 1 : ℕ) * a = -u l - δ := by
      unfold y u
      rw [← hk, Nat.cast_add_one]
      ring
    have he' : y + k * a = -u (l + 1) - δ := by
      unfold y u
      rw [← hk, Nat.cast_add_one]
      ring
    rw [bit, bit, he, he', floor_reflect _ _ hδ h₀, floor_reflect _ _ hδ h₁]
    rw [show -⌊u l⌋ - 1 - (-⌊u (l + 1)⌋ - 1) = ⌊u (l + 1)⌋ - ⌊u l⌋ by ring]
  exact ⟨y, flip i j rfl ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)), flip j i (Nat.add_comm _ _)
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))⟩

/-- A maximal table with arbitrary phases exhausts the phase language, so each
two-column projection contains the reversal of every reading. -/
theorem reverse_pair {m : ℕ} (hm : 0 < m) {T : Fin (2 * m) → Word m}
    (hinj : Function.Injective T) {a : ℝ} {tap : Fin m → ℕ}
    (h : ∀ i, ∃ x, ∀ j, bit a x (tap j) = T i j) (i : Fin (2 * m)) (j k : Fin m) :
    ∃ l, T l j = T i k ∧ T l k = T i j := by
  classical
  have he : Finset.univ.image T = PatternSynthesis.language a tap := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h l⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact PatternSynthesis.card_language_le hm _ _
  obtain ⟨x, hx⟩ := h i
  obtain ⟨y, hy, hy'⟩ := exchange a x (tap j) (tap k)
  have hmem : (fun l ↦ bit a y (tap l)) ∈ Finset.univ.image T := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, fun _ ↦ rfl⟩
  obtain ⟨l, -, hl⟩ := Finset.mem_image.mp hmem
  exact ⟨l, (congrFun hl _).trans (hy.trans (hx _)), (congrFun hl _).trans (hy'.trans (hx _))⟩

/-- Any mechanical realization must give distinct mask bits to every two prefix
sites. A strict inclusion of the unmasked columns rules out a shared polarity. -/
theorem mask_injective {a : ℝ} {tap : Fin (d + 1) → ℕ} {mask : Word (d + 1)}
    (h : ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ row d i j)) :
    Function.Injective (fun j : Fin d ↦ mask j.castSucc) := by
  let T := fun i j ↦ mask j ^^ row d i j
  have hinj : Function.Injective T := by
    intro i l e
    exact row_injective d (funext fun j ↦ Bool.xor_right_inj.mp (congrFun e j))
  have hne (j k : Fin d) (hjk : j < k) : mask j.castSucc ≠ mask k.castSucc := by
    intro he
    obtain ⟨l, hl, hl'⟩ := reverse_pair (Nat.succ_pos d) hinj h
      (index d (k.castSucc, false)) j.castSucc k.castSucc
    obtain ⟨⟨s, b⟩, rfl⟩ := (index d).surjective l
    simp only [T, he, row_index, state_castSucc, Bool.xor_right_inj, Fin.val_castSucc,
      decide_eq_decide] at hl hl'
    omega
  intro j k he
  exact le_antisymm (le_of_not_gt fun hlt ↦ hne k j hlt he.symm)
    (le_of_not_gt fun hlt ↦ hne j k hlt he)

/-- The star cannot occur even with independent phases per row, arbitrary taps in
any order, and an arbitrary fixed mask. No restriction on the real slope is needed. -/
theorem not_mechanical (hd : 3 ≤ d) (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)) :
    ¬ ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ row d i j) := by
  intro h
  have hle := Fintype.card_le_of_injective _ (mask_injective h)
  simp only [Fintype.card_fin, Fintype.card_bool] at hle
  omega

/-- The obstruction persists if each row may be selected from a different word
in the product-topology closure of the phase family. -/
theorem not_in_closure (hd : 3 ≤ d) (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)) :
    ¬ ∀ i, ∃ w ∈ closure (Set.range (bit a)), ∀ j, w (tap j) = (mask j ^^ row d i j) := by
  intro h
  apply not_mechanical hd a tap mask
  intro i
  obtain ⟨w, hw, he⟩ := h i
  let f := fun w : ℕ → Bool ↦ w ∘ tap
  have hf : Continuous f := continuous_pi fun j ↦ continuous_apply (tap j)
  have hmem := image_closure_subset_closure_image hf (Set.mem_image_of_mem f hw)
  rw [(isClosed_discrete _).closure_eq] at hmem
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hmem
  exact ⟨x, fun j ↦ (congrFun hx j).trans (he j)⟩

open TDCSG.Physics

/-- Up through three sites, all rows fit on the same sixteen-return golden path
and the same periodic control, with identical starts, taps and mask. -/
theorem small (hd : d ≤ 2) :
    ∃ (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)) (s : Fin (2 * (d + 1)) → ℕ),
      Function.Injective tap ∧ Function.Injective s ∧ ∀ i j,
        s i + tap j < 16 ∧
        Fibonacci.record 0 (s i + tap j) = (mask j ^^ row d i j) ∧
        bit (8 / 13) 0 (s i + tap j) = (mask j ^^ row d i j) := by
  suffices h : ∃ (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)) (s : Fin (2 * (d + 1)) → ℕ),
      Function.Injective tap ∧ Function.Injective s ∧ ∀ i j, ∃ k : Fin 16,
        s i + tap j = k.val ∧ SampleTable.returnBits k = (mask j ^^ row d i j) by
    obtain ⟨tap, mask, s, ht, hs, he⟩ := h
    refine ⟨tap, mask, s, ht, hs, fun i j ↦ ?_⟩
    obtain ⟨k, hk, hw⟩ := he i j
    rw [hk, SampleTable.prefix_eq, SampleTable.rational_prefix_eq, hw]
    exact ⟨k.isLt, rfl, rfl⟩
  interval_cases d
  · refine ⟨![0], ![false], ![0, 1], ?_⟩
    unfold Function.Injective
    decide
  · refine ⟨![0, 2], ![false, false], ![0, 8, 4, 2], ?_⟩
    unfold Function.Injective
    decide
  · refine ⟨![0, 4, 2], ![false, true, false], ![0, 8, 3, 1, 4, 2], ?_⟩
    unfold Function.Injective
    decide

/-- A mechanical phase language contains the masked star for some choice of
parameters exactly up through three sites. -/
theorem mechanical_iff (d : ℕ) :
    (∃ (a : ℝ) (tap : Fin (d + 1) → ℕ) (mask : Word (d + 1)),
      ∀ i, ∃ x, ∀ j, bit a x (tap j) = (mask j ^^ row d i j)) ↔ d ≤ 2 := by
  constructor
  · rintro ⟨a, tap, mask, h⟩
    exact le_of_not_gt fun hd ↦ not_mechanical hd a tap mask h
  · intro hd
    obtain ⟨tap, mask, s, -, -, h⟩ := small hd
    refine ⟨8 / 13, tap, mask, fun i ↦ ⟨0 + s i * (8 / 13 : ℝ), fun j ↦ ?_⟩⟩
    rw [← PatternSynthesis.bit_shift]
    exact (h i j).2.2

end TDCSG.Tiling.StarTable
