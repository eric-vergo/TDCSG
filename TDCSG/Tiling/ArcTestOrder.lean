/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.ArcTestTaps
public import TDCSG.Tiling.ArcTestTwelve
import Mathlib.Data.Fin.Tuple.Sort

/-! # Phase order forces a double occurrence walk -/

@[expose] public section

open TDCSG.CriticalRadius.Sturmian TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.ArcTest

variable {m : ℕ} {T : Fin (2 * m) → Word m} {a : ℝ} {tap : Fin m → ℕ} {v : Word m}

private theorem no_alternation {x y z t : ℝ} (h₁ : x ≤ y) (h₂ : y ≤ z)
    (h₃ : z ≤ t) (h₄ : t < x + 1) (a : ℝ) (n : ℕ) :
    ¬ (bit a x n ≠ bit a y n ∧ bit a y n ≠ bit a z n ∧ bit a z n ≠ bit a t n) := by
  have hf (k : ℕ) : ⌊x + k * a⌋ ≤ ⌊y + k * a⌋ ∧ ⌊y + k * a⌋ ≤ ⌊z + k * a⌋ ∧
      ⌊z + k * a⌋ ≤ ⌊t + k * a⌋ ∧ ⌊t + k * a⌋ ≤ ⌊x + k * a⌋ + 1 := by
    refine ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith),
      Int.floor_mono (by linarith), ?_⟩
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by linarith)
  have := hf n
  have := hf (n + 1)
  simp only [bit, Ne, decide_eq_decide]
  omega

private theorem next_val (i : Fin (2 * m)) :
    (next i).val = i.val + 1 ∨ ((next i).val = 0 ∧ i.val + 1 = 2 * m) := by
  unfold next
  split <;> simp
  omega

private theorem unique_edge {x : Fin (2 * m) → ℝ} (hx : Monotone x)
    (hr : ∀ i, x i ∈ Set.Ico 0 1) (ht : ∀ i j, bit a (x i) (tap j) = masked T v i j)
    {i k : Fin (2 * m)} {j : Fin m} (hi : T i j ≠ T (next i) j)
    (hk : T k j ≠ T (next k) j) (he : T i j = T k j) : i = k := by
  have bad (p q r s : Fin (2 * m)) (h₁ : p ≤ q) (h₂ : q ≤ r) (h₃ : r ≤ s) :
      ¬ (T p j ≠ T q j ∧ T q j ≠ T r j ∧ T r j ≠ T s j) := by
    have h := no_alternation (hx h₁) (hx h₂) (hx h₃)
      (by linarith [(hr s).2, (hr p).1]) a (tap j)
    simpa only [ht, masked, Ne, Bool.xor_right_inj] using h
  have hl (p q : Fin (2 * m)) (hpq : p < q) (hp : T p j ≠ T (next p) j)
      (hq : T q j ≠ T (next q) j) (heq : T p j = T q j) : False := by
    have := next_val p
    have h₁ : p ≤ next p := by omega
    have h₂ : next p ≤ q := by omega
    rcases next_val q with h | ⟨h, -⟩
    · exact bad p _ _ (next q) h₁ h₂ (by omega) ⟨hp, by rw [← heq]; exact Ne.symm hp, hq⟩
    · exact bad (next q) _ _ _ (by omega) h₁ h₂
        ⟨by rw [heq]; exact Ne.symm hq, hp, by rw [← heq]; exact Ne.symm hp⟩
  rcases lt_trichotomy i k with h | h | h
  · exact (hl i k h hi hk he).elim
  · exact h
  · exact (hl k i h hk hi he.symm).elim

/-- Over one period, no two edges depart the same bit in the same state.
At maximum size all directed switches are used once. -/
theorem phase_order {x : Fin (2 * m) → ℝ} (hx : Monotone x)
    (hr : ∀ i, x i ∈ Set.Ico 0 1) (ht : ∀ i j, bit a (x i) (tap j) = masked T v i j)
    (hi : Function.Injective T) : ∃! e, Directed T e := by
  have hchange (i : Fin (2 * m)) : ∃ j, T i j ≠ T (next i) j := by
    by_contra! hall
    have := hi (funext hall)
    have := next_val i
    omega
  choose g hg using hchange
  let key (i : Fin (2 * m)) := (g i, T i (g i))
  have hinj : Function.Injective key := by
    intro i k he
    have hj : g i = g k := congrArg Prod.fst he
    have hb : T i (g i) = T k (g k) := congrArg Prod.snd he
    have h := hg i
    rw [hj] at h hb
    exact unique_edge hx hr ht h (hg k) hb
  let f := Equiv.ofBijective key
    ((Fintype.bijective_iff_injective_and_card key).mpr ⟨hinj, by simp [Nat.mul_comm]⟩)
  have hkey (i : Fin (2 * m)) (j : Fin m) (b : Bool) (he : f.symm (j, b) = i) :
      T i j = b ∧ T i j ≠ T (next i) j := by
    have hf : (j, b) = (g i, T i (g i)) := f.symm_apply_eq.mp he
    cases hf
    exact ⟨rfl, hg i⟩
  have hd : Directed T f.symm := by
    refine fun i j b ↦ ⟨hkey i j b, fun ⟨hb, hc⟩ ↦ ?_⟩
    obtain ⟨he, hs⟩ := hkey _ j b rfl
    exact unique_edge hx hr ht hs hc (he.trans hb.symm)
  refine ⟨f.symm, hd, fun e he ↦ ?_⟩
  apply Equiv.ext
  rintro ⟨j, b⟩
  exact ((hd _ j b).mpr ((he _ j b).mp rfl)).symm

/-- Sorting fractional phases of arbitrary independent witnesses recovers a
compatible order, even at floor ties and for slopes outside the unit interval. -/
theorem sorted_order (h : ReadsAt (masked T v) a tap) (hi : Function.Injective T) :
    ∃ σ : Equiv.Perm (Fin (2 * m)), ∃! e, Directed (T ∘ σ) e := by
  choose x hx using h
  let y := Int.fract ∘ x
  let σ := Tuple.sort y
  refine ⟨σ, phase_order (v := v) (a := a) (tap := tap) (Tuple.monotone_sort y)
    (fun i ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) ?_ (hi.comp σ.injective)⟩
  intro i j
  change bit a (Int.fract (x (σ i))) (tap j) = masked T v (σ i) j
  rw [← hx]
  simp only [bit, Int.fract, sub_add_eq_add_sub, Int.floor_sub_intCast, sub_sub_sub_cancel_right]

end TDCSG.Tiling.ArcTest
