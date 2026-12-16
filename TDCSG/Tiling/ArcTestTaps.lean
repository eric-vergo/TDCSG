/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.ArcTestLengths
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Realizing sector lengths by common irrational taps -/

@[expose] public noncomputable section

open TDCSG.CriticalRadius.Sturmian TDCSG.Tensor.CrossingPower
open TDCSG.Tensor.CrossingPower.CutSynthesis Set

namespace TDCSG.Tiling.ArcTest

variable {m : ℕ} {T : Fin (2 * m) → Word m} {a b d : ℝ} {w : Fin (2 * m) → ℝ}

/-- Strictly increasing phases inside a common copy of the period. -/
def Ordered (T : Fin (2 * m) → Word m) (a : ℝ) : Prop :=
  ∃ (tap : Fin m → ℕ) (x : Fin (2 * m) → ℝ), StrictMono x ∧
    (∀ i, x i ∈ Ioo 0 1) ∧ ∀ i j, bit a (x i) (tap j) = T i j

private theorem hit (ha : Irrational a) {l u : ℝ} (h : l < u) :
    ∃ (n : ℕ) (z : ℤ) (x : ℝ), x ∈ Ioo l u ∧ n * a = x + z := by
  have hd : DenseRange (fun n : ℕ ↦ n • (a : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using ha
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨n, x, hx, e⟩ := hd.exists_mem_open (ho _ isOpen_Ioo) ((nonempty_Ioo.mpr h).image _)
  change (x : AddCircle (1 : ℝ)) = n • (a : AddCircle (1 : ℝ)) at e
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at e
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := n * a - x)).mp
    (by rw [AddCircle.coe_sub, e, sub_self])
  rw [zsmul_eq_mul, mul_one] at hz
  exact ⟨n, z, x, hx, by linarith⟩

private theorem floor_edge (hd : 0 < d) (hw : ∀ i, d ≤ w i) (hs : ∑ i, w i = 1)
    (i k : Fin (2 * m)) {u : ℝ} (hu : 0 < u) (hu' : u < d / 2) :
    ⌊edge w i - d / 2 - edge w k + u⌋ = if k < i then 0 else -1 := by
  obtain ⟨hi, hi'⟩ := edge_bounds hd hw hs i
  obtain ⟨hk, hk'⟩ := edge_bounds hd hw hs k
  split
  · rename_i h
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [edge_sep hd hw h]
  · rename_i h
    have hx : edge w i ≤ edge w k := by
      rcases (le_of_not_gt h).eq_or_lt with rfl | h'
      · exact le_rfl
      · linarith [edge_sep hd hw h']
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith

private theorem tap_at_edge (hd : 0 < d) (hw : ∀ i, d ≤ w i) (hs : ∑ i, w i = 1)
    (ha : Irrational a) (hab : |a - b| < d / 8) (p q : Fin (2 * m)) (hpq : p < q) (v : Bool)
    (hb : b = if v then 1 + edge w p - edge w q else edge w q - edge w p) :
    ∃ n : ℕ, ∀ i, bit a (edge w i - d / 2) n =
      (v ^^ decide (p < i) ^^ decide (q < i)) := by
  let k := if v then p else q
  let l := if v then q else p
  let c : ℤ := if v then 1 else 0
  have eb : b = ↑c + edge w k - edge w l := by cases v <;> simp_all [k, l, c]
  obtain ⟨n, z, x, ⟨hx, hx'⟩, he⟩ := hit ha
    (show -edge w k + d / 8 < -edge w k + d / 4 by linarith)
  let u := x + edge w k
  have hu : d / 8 < u := by unfold u; linarith
  have hu' : u < d / 4 := by unfold u; linarith
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hab
  refine ⟨n, fun i ↦ ?_⟩
  have e₀ : edge w i - d / 2 + n * a = edge w i - d / 2 - edge w k + u + z := by
    unfold u
    linarith
  have e₁ : edge w i - d / 2 + ↑(n + 1 : ℕ) * a =
      edge w i - d / 2 - edge w l + (u + (a - b)) + ↑(z + c) := by
    push_cast
    unfold u
    linarith
  rw [bit, e₀, e₁, Int.floor_add_intCast, Int.floor_add_intCast,
    floor_edge hd hw hs i l (by linarith) (by linarith),
    floor_edge hd hw hs i k (by linarith) (by linarith)]
  cases v <;> simp [l, k, c] <;> split_ifs <;> simp_all <;> omega

/-- Every weighted realization works on an open interval of irrational slopes.
Take phases half a minimum sector before each right endpoint. -/
theorem ordered_near (hm : 0 < m) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    (ht : ∀ i, T i = walk e v i.val) (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    (hs : ∑ i, w i = 1) (hb : ∀ j, ∑ i, (if T i j then w i else 0) = b)
    (ha : Irrational a) (hab : |a - b| < d / 8) :
    a ∈ Ioo 0 1 ∧ Ordered T a := by
  have cols (j : Fin m) : (d ≤ b ∧ b ≤ 1 - d) ∧
      ∃ n : ℕ, ∀ i, bit a (edge w i - d / 2) n = T i j := by
    obtain ⟨p, q, hpq, ht'⟩ := endpoints e v ht j
    have hb' := (hb j).symm.trans (length_eq hs hpq ht')
    obtain ⟨n, hn⟩ := tap_at_edge hd hw hs ha hab p q hpq (v j) hb'
    refine ⟨?_, n, fun i ↦ (hn i).trans (ht' i).symm⟩
    obtain ⟨hp, -⟩ := edge_bounds hd hw hs p
    obtain ⟨-, hq⟩ := edge_bounds hd hw hs q
    split at hb' <;> constructor <;> linarith [edge_sep hd hw hpq]
  obtain ⟨h₁, h₂⟩ := (cols ⟨0, hm⟩).1
  obtain ⟨h₃, h₄⟩ := abs_lt.mp hab
  choose tap ht' using fun j ↦ (cols j).2
  refine ⟨⟨by linarith, by linarith⟩, tap, fun i ↦ edge w i - d / 2, ?_, ?_, fun i j ↦ ht' j i⟩
  · intro i k hik
    dsimp only
    linarith [edge_sep hd hw hik]
  · intro i
    obtain ⟨hi, hi'⟩ := edge_bounds hd hw hs i
    constructor <;> linarith

theorem Balanced.ordered (h : Balanced T) (hm : 0 < m)
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) (ht : ∀ i, T i = walk e v i.val) :
    ∃ a : ℝ, Irrational a ∧ a ∈ Ioo 0 1 ∧ Ordered T a := by
  obtain ⟨b, w, hw, hs, hb⟩ := h
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
  obtain ⟨a, ha, ha₁, ha₂⟩ := exists_irrational_btwn
    (show b < b + w k / 8 by linarith [hw k])
  exact ⟨a, ha, ordered_near hm e v ht (hw k) (fun i ↦ hk i (Finset.mem_univ _)) hs hb ha
    (by rw [abs_of_pos (sub_pos.mpr ha₁)]; linarith)⟩

end TDCSG.Tiling.ArcTest
