/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Distant intervals with small variation of both profiles

After orienting both turn functions to be increasing, their sum has bounded
variation on the positive ray. Use adjacent intervals far out on this ray.
-/

@[expose] public section

open Set

namespace TDCSG.Smoothing

variable {f g : ℝ → ℝ}

private theorem orient_profile (hc : Continuous f) (hi : InjOn f (Ioi 0)) (hf : SmallTurns f) :
    ∃ F : ℝ → ℝ, MonotoneOn F (Ioi 0) ∧ (∀ r ∈ Ioi 0, F r ≤ 1 / 2) ∧
      ∀ x y, |f x - f y| = |F x - F y| := by
  let : Inhabited (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  have hor : StrictMono (domRestrict (Ioi 0) f) ∨ StrictAnti (domRestrict (Ioi 0) f) :=
    Continuous.strictMono_of_inj hc.continuousOn.domRestrict hi.injective
  rcases hor with hm | ha
  · refine ⟨f, (strictMono_domRestrict.mp hm).monotoneOn, ?_, fun _ _ ↦ rfl⟩
    exact fun r hr ↦ (le_abs_self _).trans (hf r hr).2.le
  · refine ⟨fun r ↦ -f r, ?_, fun r hr ↦ (neg_le_abs _).trans (hf r hr).2.le, ?_⟩
    · intro x hx y hy hxy
      exact neg_le_neg (ha.antitone (show (⟨x, hx⟩ : Ioi (0 : ℝ)) ≤ ⟨y, hy⟩ from hxy))
    · intro x y
      rw [neg_sub_neg, abs_sub_comm]

private theorem variation_le {a b x y : ℝ} (hm : MonotoneOn f (Ioi 0)) (ha : 0 < a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x - f y| ≤ f b - f a := by
  have hx' : 0 < x := ha.trans_le hx.1
  have hy' : 0 < y := ha.trans_le hy.1
  have hb := hx'.trans_le hx.2
  exact abs_sub_le_iff.mpr
    ⟨sub_le_sub (hm hx' hb hx.2) (hm ha hy' hy.1), sub_le_sub (hm hy' hb hy.2) (hm ha hx' hx.1)⟩

private theorem small_increment (H : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (hH : H n - H 0 < n * δ) : ∃ i < n, H (i + 1) - H i < δ := by
  by_contra! h
  have hsum (m : ℕ) (hm : m ≤ n) : m * δ ≤ H m - H 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), h m (by omega)]
  exact hH.not_ge (hsum n le_rfl)

/-- Both profiles have oscillation strictly below `1 / (Dk)²` on a common
interval of width ten, arbitrarily far out and at distance comparable to `k²`. -/
theorem exists_small_window (hcf : Continuous f) (hcg : Continuous g)
    (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0)) (hf : SmallTurns f) (hg : SmallTurns g)
    {D : ℕ} (hD : 0 < D) (R : ℝ) :
    ∃ k j : ℕ, 2 ≤ k ∧ 10 * k ^ 2 ≤ j ∧ j ≤ 20 * k ^ 2 ∧ R ≤ j ∧
      (∀ x ∈ Icc (j - 5 : ℝ) (j + 5 : ℝ), ∀ y ∈ Icc (j - 5 : ℝ) (j + 5 : ℝ),
        |f x - f y| < 1 / ((↑(D * k) : ℝ) ^ 2)) ∧
      (∀ x ∈ Icc (j - 5 : ℝ) (j + 5 : ℝ), ∀ y ∈ Icc (j - 5 : ℝ) (j + 5 : ℝ),
        |g x - g y| < 1 / ((↑(D * k) : ℝ) ^ 2)) := by
  obtain ⟨F, hF, hbF, heF⟩ := orient_profile hcf hif hf
  obtain ⟨G, hG, hbG, heG⟩ := orient_profile hcg hig hg
  let H (r : ℝ) := F r + G r
  have hmono : MonotoneOn H (Ioi 0) := fun _ hx _ hy hxy ↦
    add_le_add (hF hx hy hxy) (hG hx hy hxy)
  let U := H '' Ioi 0
  have hU : BddAbove U := by
    refine ⟨1, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    unfold H
    linarith [hbF r hr, hbG r hr]
  have hn : U.Nonempty := ⟨H 1, 1, one_pos, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hn
    (sub_lt_self (sSup U) (by positivity : 0 < 1 / (D : ℝ) ^ 2))
  change 0 < a at ha
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (max R a))
  obtain ⟨hk₂, hkR, hka⟩ := (max_lt_iff.mp hk).imp_right max_lt_iff.mp
  have hk' : 2 ≤ k := by exact_mod_cast hk₂.le
  let x (i : ℕ) : ℝ := ↑(10 * k ^ 2 + 10 * i : ℕ) - 5
  have hx (i : ℕ) : a ≤ x i := by
    unfold x
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 1), Nat.cast_nonneg (α := ℝ) i]
  let δ : ℝ := 1 / ((↑(D * k) : ℝ) ^ 2)
  have hδ : ((k ^ 2 : ℕ) : ℝ) * δ = 1 / (D : ℝ) ^ 2 := by
    have : 0 < k := by omega
    unfold δ
    push_cast
    field_simp
  have htotal : H (x (k ^ 2)) - H (x 0) < ((k ^ 2 : ℕ) : ℝ) * δ := by
    rw [hδ]
    have he : H (x (k ^ 2)) ∈ U := ⟨_, ha.trans_le (hx _), rfl⟩
    linarith only [ht, le_csSup hU he, hmono ha (ha.trans_le (hx 0)) (hx 0)]
  obtain ⟨i, hi, hv⟩ := small_increment (fun i ↦ H (x i)) (k ^ 2) δ htotal
  let j := 10 * k ^ 2 + 10 * i
  have hj : (j : ℝ) - 5 = x i := rfl
  have hj' : (j : ℝ) + 5 = x (i + 1) := by
    unfold x j
    push_cast
    ring
  have hjR : R ≤ j := by
    unfold j
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 1), Nat.cast_nonneg (α := ℝ) i]
  refine ⟨k, j, hk', by unfold j; omega, by unfold j; omega, hjR, ?_⟩
  rw [hj, hj']
  have hp := ha.trans_le (hx i)
  have hle : x i ≤ x (i + 1) := by rw [← hj, ← hj']; linarith
  have hF' := hF hp (hp.trans_le hle) hle
  have hG' := hG hp (hp.trans_le hle) hle
  change F (x (i + 1)) + G (x (i + 1)) - (F (x i) + G (x i)) < δ at hv
  constructor
  · intro u hu v hv'
    rw [heF]
    exact (variation_le hF hp hu hv').trans_lt (by linarith only [hv, hG'])
  · intro u hu v hv'
    rw [heG]
    exact (variation_le hG hp hu hv').trans_lt (by linarith only [hv, hF'])

end TDCSG.Smoothing
