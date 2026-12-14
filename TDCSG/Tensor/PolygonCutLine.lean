/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.PolygonCutBasic

/-!
# Four genuine half-plane readings through a pair of sites

Perturb the normal and threshold together. The perturbation prescribes both endpoint
signs independently, while every other sign is stable on a finite sample.
-/

@[expose] public section

open Filter Topology

namespace TDCSG.Tensor.PolygonCut

noncomputable section

variable {F : Type*} (z : F → ℂ)

/-- Signed doubled area, positive for a left turn. -/
def turn (i j k : F) : ℝ :=
  ((z j).re - (z i).re) * ((z k).im - (z i).im) -
    ((z j).im - (z i).im) * ((z k).re - (z i).re)

/-- Distinct positions with no third mark on a line through two others. -/
structure General : Prop where
  injective : Function.Injective z
  nonzero : ∀ {i j k}, i ≠ j → k ≠ i → k ≠ j → turn z i j k ≠ 0

/-- Marks strictly to the left of the directed line. -/
def side (i j : F) := {k | 0 < turn z i j k}

@[simp] theorem turn_left (i j : F) : turn z i j i = 0 := by simp [turn]
@[simp] theorem turn_right (i j : F) : turn z i j j = 0 := by unfold turn; ring
@[simp] theorem turn_self (i k : F) : turn z i i k = 0 := by simp [turn]

theorem turn_swap (i j k : F) : turn z j i k = -turn z i j k := by unfold turn; ring

theorem turn_flip (i j k : F) : turn z i k j = -turn z i j k := by unfold turn; ring

theorem turn_rotate (i j k : F) : turn z j k i = turn z i j k := by unfold turn; ring

/-- A cut available to the detector, using the same thresholds as the integral. -/
def Available (A : Set F) : Prop := ∃ t h, above z t h = A

variable {z} {i j : F} [Finite F]

private theorem stable (a b : ℝ) (ha : a ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, (0 < a + δ * b ↔ 0 < a) := by
  have h : ContinuousAt (fun δ : ℝ ↦ a + δ * b) 0 := by fun_prop
  rcases lt_or_gt_of_ne ha with h' | h'
  · filter_upwards [(h.eventually_lt (continuousAt_const (y := (0 : ℝ)))
      (by simpa)).filter_mono nhdsWithin_le_nhds] with δ hδ
    exact iff_of_false (not_lt.mpr hδ.le) (not_lt.mpr h'.le)
  · filter_upwards [((continuousAt_const (y := (0 : ℝ))).eventually_lt h
      (by simpa)).filter_mono nhdsWithin_le_nhds] with δ hδ
    exact iff_of_true hδ h'

/-- All four endpoint conventions are realizable by open half-planes. -/
theorem available_union (hz : General z) (h : i ≠ j) {s : Set F} (hs : s ⊆ {i, j}) :
    Available z (side z i j ∪ s) := by
  classical
  let x := (z j).re - (z i).re
  let y := (z j).im - (z i).im
  let L := x ^ 2 + y ^ 2
  have hL : 0 < L := by
    simpa [Complex.normSq_apply, L, x, y, sq] using
      (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hz.injective.ne h.symm)))
  let u : ℝ := if i ∈ s then 1 else -1
  let v : ℝ := if j ∈ s then 1 else -1
  let b (k : F) := u * L + (v - u) *
    (x * ((z k).re - (z i).re) + y * ((z k).im - (z i).im))
  have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k,
      (0 < turn z i j k + δ * b k ↔ k ∈ side z i j ∪ s) := by
    refine eventually_all.mpr fun k ↦ ?_
    by_cases hi : k = i
    · subst k
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hb : b i = u * L := by simp [b]
      by_cases hm : i ∈ s <;> simp [side, hb, u, hm, hδ, hL, hL.le]
    by_cases hj : k = j
    · subst k
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hb : b j = v * L := by unfold b L x y; ring
      by_cases hm : j ∈ s <;> simp [side, hb, v, hm, hδ, hL, hL.le]
    have hk : k ∉ s := fun hk ↦ by simpa [hi, hj] using hs hk
    simpa [side, hk] using stable _ (b k) (hz.nonzero h hi hj)
  obtain ⟨δ, hδ⟩ := ev.exists
  let n : ℂ := ⟨-y + δ * (v - u) * x, x + δ * (v - u) * y⟩
  have hn : n ≠ 0 := by
    intro e
    have he : x * n.im - y * n.re = L := by simp [n, L]; ring
    rw [e] at he
    simp only [Complex.zero_im, Complex.zero_re, mul_zero, sub_zero] at he
    exact hL.ne he
  let a := (z i).re * n.re + (z i).im * n.im - δ * u * L
  refine ⟨n.arg, a / ‖n‖, ?_⟩
  ext k
  change a / ‖n‖ < proj n.arg (z k) ↔ _
  rw [← hδ, proj, Complex.cos_arg hn, Complex.sin_arg,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hn),
    ← sub_pos]
  have he : (z k).re * n.re + (z k).im * n.im - a = turn z i j k + δ * b k := by
    simp [a, n, b, turn, x, y]
    ring
  rw [he]

/-- Input table indexed only by realizable cuts. -/
abbrev Readings (z : F → ℂ) := {A : Set F // Available z A} → ℕ

/-- Restrict a cut function to the available readings. -/
def observe (z : F → ℂ) (H : Set F → ℕ) : Readings z := fun A ↦ H A

open Classical in
/-- The pair query only asks for cuts with half-plane witnesses. -/
def query (hz : General z) (R : Readings z) (i j : F) : ℕ :=
  if h : i ≠ j then
    let read := fun (s : Set F) (hs : s ⊆ {i, j}) ↦
      R ⟨side z i j ∪ s, available_union hz h hs⟩
    read {i} (by simp) + read {j} (by simp) -
      (read ∅ (by simp) + read {i, j} (by exact Set.Subset.rfl))
  else 0

theorem query_observe (hz : General z) (H : Set F → ℕ) (h : i ≠ j) :
    query hz (observe z H) i j = diff H (side z i j) i j := by
  simp [query, h, observe, diff, Set.union_insert]

end

end TDCSG.Tensor.PolygonCut
