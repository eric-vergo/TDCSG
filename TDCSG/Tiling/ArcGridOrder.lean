/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcGridMass
import Mathlib.Data.Nat.ModEq

/-! # Rational taps for prescribed positive sector masses -/

@[expose] public noncomputable section

open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.CriticalRadius.Sturmian TDCSG.Tiling.ArcTest

namespace TDCSG.Tiling.ArcGrid

variable {m p q : ℕ} {T : Fin (2 * m) → Word m}

private theorem hit_residue (hq : 0 < q) (hc : p.Coprime q) {s : ℕ} (hs : s < q) :
    ∃ n < q, n * p % q = s := by
  let f : Fin q → Fin q := fun n ↦ ⟨n.val * p % q, Nat.mod_lt _ hq⟩
  have hi : Function.Injective f := by
    intro x y hxy
    apply Fin.ext
    have h : x.val * p ≡ y.val * p [MOD q] := congrArg Fin.val hxy
    have h' := h.cancel_right_of_coprime hc.symm
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h'
  obtain ⟨n, hn⟩ := Finite.surjective_of_injective hi ⟨s, hs⟩
  exact ⟨n.val, n.isLt, congrArg Fin.val hn⟩

private theorem floor_edge {d : ℝ} {w : Fin (2 * m) → ℝ}
    (hd : 0 < d) (hw : ∀ i, d ≤ w i) (hs : ∑ i, w i = 1) (i k : Fin (2 * m)) :
    ⌊edge w i - d / 2 - edge w k⌋ = if k < i then 0 else -1 := by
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

private theorem tap_at_edge (hq : 0 < q) (hc : p.Coprime q)
    {w : Fin (2 * m) → ℝ} {d : ℝ} (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    (hs : ∑ i, w i = 1) (hg : ∀ i, ∃ s : ℕ, edge w i = (s : ℝ) / q)
    (u v : Fin (2 * m)) (huv : u < v) (b : Bool)
    (hb : (p : ℝ) / q = if b then 1 + edge w u - edge w v else edge w v - edge w u) :
    ∃ n < q, ∀ i, bit ((p : ℝ) / q) (edge w i - d / 2) n =
      (b ^^ decide (u < i) ^^ decide (v < i)) := by
  let k := if b then u else v
  let l := if b then v else u
  let c : ℤ := if b then 1 else 0
  have eb : (p : ℝ) / q = ↑c + edge w k - edge w l := by cases b <;> simp_all [k, l, c]
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨s, hsk⟩ := hg k
  obtain ⟨hk, hk'⟩ := edge_bounds hd hw hs k
  have hsq : s ≤ q := by
    rw [hsk] at hk'
    exact_mod_cast (by simpa only [one_mul] using (div_le_iff₀ hqr).mp hk' : (s : ℝ) ≤ q)
  have hs₀ : 0 < s := by
    by_contra! h
    obtain rfl : s = 0 := by omega
    simp [hsk] at hk
    linarith
  obtain ⟨n, hn, hnp⟩ := hit_residue hq hc (s := q - s) (by omega)
  let z : ℤ := ((n * p) / q : ℕ) + 1
  have he : (n : ℝ) * ((p : ℝ) / q) = (z : ℝ) - edge w k := by
    have hm := Nat.mod_add_div (n * p) q
    rw [hnp] at hm
    have hm' : ((q - s : ℕ) : ℝ) + (q : ℝ) * ((n * p) / q : ℕ) = (n : ℝ) * p := by
      exact_mod_cast hm
    have hz : (z : ℝ) = (↑((n * p) / q : ℕ) : ℝ) + 1 := by
      simp only [z, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [hz, hsk]
    field_simp
    rw [Nat.cast_sub hsq] at hm'
    nlinarith
  refine ⟨n, hn, fun i ↦ ?_⟩
  have e₀ : edge w i - d / 2 + n * ((p : ℝ) / q) = edge w i - d / 2 - edge w k + z := by
    linarith
  have e₁ : edge w i - d / 2 + (↑(n + 1 : ℕ) : ℝ) * ((p : ℝ) / q) =
      edge w i - d / 2 - edge w l + ↑(z + c) := by
    push_cast
    rw [add_mul, one_mul]
    linarith
  rw [bit, e₀, e₁, Int.floor_add_intCast, Int.floor_add_intCast,
    floor_edge hd hw hs i l, floor_edge hd hw hs i k]
  cases b <;> simp [l, k, c] <;> split_ifs <;> simp_all <;> omega

/-- Positive integer sector masses realize any compatible switch order.
Each tap can be taken in one period of the rational slope. -/
theorem AtMass.witnesses (h : AtMass T p q) (hpq : p < q) (hc : p.Coprime q)
    (e : Fin m × Bool ≃ Fin (2 * m)) (b : Word m)
    (ht : ∀ i, T i = walk e b i.val) :
    ∃ (tap : Fin m → ℕ) (x : Fin (2 * m) → ℝ), (∀ j, tap j < q) ∧ StrictMono x ∧
      (∀ i, x i ∈ Set.Ioo 0 1) ∧ ∀ i j, bit ((p : ℝ) / q) (x i) (tap j) = T i j := by
  obtain ⟨mass, hm, hsum, hcol⟩ := h
  have hq : 0 < q := by omega
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  let w (i : Fin (2 * m)) : ℝ := (mass i : ℝ) / q
  let d : ℝ := 1 / q
  have hd : 0 < d := div_pos zero_lt_one hqr
  have hw (i) : d ≤ w i := by
    apply div_le_div_of_nonneg_right _ hqr.le
    exact_mod_cast hm i
  have hs : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hqr.ne']
  have hexpand (f : Fin (2 * m) → Prop) [DecidablePred f] :
      (∑ i, if f i then w i else 0) =
        ((∑ i, if f i then mass i else 0 : ℕ) : ℝ) / q := by
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp [w, *]
  have hmean (j : Fin m) : (∑ i, if T i j then w i else 0) = (p : ℝ) / q := by
    rw [hexpand, hcol]
  have hg (i : Fin (2 * m)) : ∃ s : ℕ, edge w i = (s : ℝ) / q :=
    ⟨_, hexpand (· ≤ i)⟩
  have hread (j : Fin m) : ∃ n < q, ∀ i, bit ((p : ℝ) / q) (edge w i - d / 2) n = T i j := by
    obtain ⟨u, v, huv, hj⟩ := endpoints e b ht j
    have hb := (hmean j).symm.trans (length_eq hs huv hj)
    obtain ⟨n, hn, hnj⟩ := tap_at_edge hq hc hd hw hs hg u v huv (b j) hb
    exact ⟨n, hn, fun i ↦ (hnj i).trans (hj i).symm⟩
  choose tap htap h using hread
  refine ⟨tap, fun i ↦ edge w i - d / 2, htap, ?_, ?_, fun i j ↦ h j i⟩
  · intro i k hik
    dsimp only
    linarith [edge_sep hd hw hik]
  · intro i
    obtain ⟨hi, hi'⟩ := edge_bounds hd hw hs i
    constructor <;> linarith

end TDCSG.Tiling.ArcGrid
