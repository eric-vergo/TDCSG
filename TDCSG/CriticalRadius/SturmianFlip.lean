/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Module

/-!
# A finite obstruction from interchanges of adjacent letters

The two extensions may have independent initial points. The cost is charged at
each source relative to a reference point depending only on the current letter.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

/-- Windows at `j` and `l` agree except for an interchange at offset `t`.
Both begin and end with the length-`n` factor at `i`, outside the interchange. -/
structure Flip (s : ℕ → Bool) (i n j l t h : ℕ) : Prop where
  before : n ≤ t
  after : t + 2 ≤ h
  copies : ∀ k < n, s (j + k) = s (i + k) ∧ s (j + (h + k)) = s (i + k)
  common : ∀ k < h + n, k ≠ t → k ≠ t + 1 → s (j + k) = s (l + k)
  first : s (j + t) = true
  second : s (j + (t + 1)) = false
  first' : s (l + t) = false
  second' : s (l + (t + 1)) = true

/-- Each factor can be placed on both sides of some interchange. -/
def Flippable (s : ℕ → Bool) : Prop := ∀ i n, ∃ j l t h, Flip s i n j l t h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Bool → E → E} {c : Bool → E} {D B : ℝ} {s : ℕ → Bool} {i n j l t h : ℕ}

/-- A finite walk realizing a factor within squared budget `B`. -/
def Fits (A : Bool → E → E) (c : Bool → E) (B : ℝ) (s : ℕ → Bool) (i n : ℕ) : Prop :=
  ∃ x : ℕ → E, ∀ k < n,
    x (k + 1) = A (s (i + k)) (x k) ∧ dist (x k) (c (s (i + k))) ^ 2 ≤ B

/-- Uniform pointwise separation between the two orders of composition. -/
def Separated (A : Bool → E → E) (D : ℝ) : Prop :=
  ∀ z, D ≤ dist (A false (A true z)) (A true (A false z))

private theorem identity (x y z : E) :
    4 * dist (midpoint ℝ x y) z ^ 2 + dist x y ^ 2 =
      2 * (dist x z ^ 2 + dist y z ^ 2) := by
  have hm : midpoint ℝ x y - z = (2 : ℝ)⁻¹ • ((x - z) + (y - z)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hp := parallelogram_law_with_norm ℝ (x - z) (y - z)
  rw [sub_sub_sub_cancel_right] at hp
  simp only [dist_eq_norm, hm, norm_smul, norm_inv, Real.norm_ofNat]
  linarith

private theorem map_mid {f : E → E} (hf : Isometry f) (x y : E) :
    midpoint ℝ (f x) (f y) = f (midpoint ℝ x y) := by
  have hp := identity (f x) (f y) (f (midpoint ℝ x y))
  rw [hf.dist_eq, hf.dist_eq, hf.dist_eq] at hp
  have hq := identity x y (midpoint ℝ x y)
  rw [dist_self] at hq
  apply dist_eq_zero.mp
  nlinarith

/-- A single interchange buys `D²/16` on the original factor. -/
theorem Flip.save (f : Flip s i n j l t h) (ha : ∀ b, Isometry (A b))
    (hd : 0 < D) (hs : Separated A D)
    (hx : Fits A c B s j (h + n)) (hy : Fits A c B s l (h + n)) :
    Fits A c (B - D ^ 2 / 16) s i n := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  have hb := f.before
  have he := f.after
  let d := fun k ↦ dist (x k) (y k)
  have eq (k : ℕ) (hk : k < h + n) (ht : k ≠ t) (ht' : k ≠ t + 1) :
      d (k + 1) = d k := by
    unfold d
    rw [(hx k hk).1, (hy k hk).1, f.common k hk ht ht', (ha _).dist_eq]
  have chain (u v : ℕ) (hu : u ≤ v) (hv : v ≤ h + n)
      (ht : v ≤ t ∨ t + 2 ≤ u) : d v = d u := by
    induction v, hu using Nat.le_induction with
    | base => rfl
    | succ v _ ih => exact (eq v (by omega) (by omega) (by omega)).trans (ih (by omega) (by omega))
  have gap : D ≤ d t + d (t + 2) := by
    have H := (hs (y t)).trans (dist_triangle _ (A false (A true (x t))) _)
    unfold d
    rw [(hx (t + 1) (by omega)).1, (hx t (by omega)).1, (hy (t + 1) (by omega)).1,
      (hy t (by omega)).1, f.first, f.second, f.first', f.second']
    rw [(ha false).dist_eq, (ha true).dist_eq, dist_comm (y t)] at H
    exact H
  have choose : ∃ u, ∀ k < n, u + k < h + n ∧ u + k ≠ t ∧ u + k ≠ t + 1 ∧
      s (j + (u + k)) = s (i + k) ∧ D / 2 ≤ d (u + k) := by
    by_cases ht : D / 2 ≤ d t
    · refine ⟨0, fun k hk ↦ ?_⟩
      rw [zero_add]
      exact ⟨by omega, by omega, by omega, (f.copies k hk).1,
        (chain k t (by omega) (by omega) (.inl le_rfl)) ▸ ht⟩
    · refine ⟨h, fun k hk ↦ ⟨by omega, by omega, by omega, (f.copies k hk).2, ?_⟩⟩
      rw [chain (t + 2) (h + k) (by omega) (by omega) (.inr le_rfl)]
      linarith
  obtain ⟨u, hu⟩ := choose
  refine ⟨fun k ↦ midpoint ℝ (x (u + k)) (y (u + k)), fun k hk ↦ ?_⟩
  obtain ⟨hk', ht, ht', hw, hdist⟩ := hu k hk
  obtain ⟨xstep, xc⟩ := hx _ hk'
  obtain ⟨ystep, yc⟩ := hy _ hk'
  rw [← f.common _ hk' ht ht'] at ystep yc
  rw [← hw]
  constructor
  · dsimp only
    rw [← add_assoc u k, xstep, ystep, map_mid (ha _)]
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ D / 2) hdist 2
    unfold d at hsq
    linarith [identity (x (u + k)) (y (u + k)) (c (s (j + (u + k))))]

/-- A depth-`k` tree of interchanges with separately affordable leaves. -/
inductive FlipTree (A : Bool → E → E) (c : Bool → E) (B : ℝ) (s : ℕ → Bool) :
    ℕ → ℕ → ℕ → Prop
  | leaf {i n : ℕ} : Fits A c B s i n → FlipTree A c B s i n 0
  | branch {i n j l t h k : ℕ} : Flip s i n j l t h →
      FlipTree A c B s j (h + n) k → FlipTree A c B s l (h + n) k → FlipTree A c B s i n (k + 1)

/-- Finite depth forces linear cost in squared radius. -/
theorem FlipTree.bound {k : ℕ} (H : FlipTree A c B s i n k) (hn : 0 < n)
    (ha : ∀ b, Isometry (A b)) (hd : 0 < D) (hs : Separated A D) :
    k * (D ^ 2 / 16) ≤ B := by
  suffices Fits A c (B - k * (D ^ 2 / 16)) s i n by
    obtain ⟨x, hx⟩ := this
    exact sub_nonneg.mp ((sq_nonneg _).trans (hx 0 hn).2)
  clear hn
  induction H with
  | leaf h => simpa
  | @branch i n j l t h k f _ _ hx hy =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact f.save ha hd hs hx hy

/-- Even allowing an independent seed for every finite window cannot give a uniform budget. -/
theorem Flippable.unbounded (f : Flippable s) (ha : ∀ b, Isometry (A b))
    (hd : 0 < D) (hs : Separated A D) (H : ∀ i n, Fits A c B s i n) : False := by
  have aux (k i n : ℕ) : FlipTree A c B s i n k := by
    induction k generalizing i n with
    | zero => exact .leaf (H _ _)
    | succ k ih =>
      obtain ⟨_, _, _, _, g⟩ := f i n
      exact .branch g (ih _ _) (ih _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (B / (D ^ 2 / 16))
  exact ((div_lt_iff₀ (by positivity)).mp hk).not_ge ((aux k 0 1).bound one_pos ha hd hs)

/-- Includes ordinary bounded walks by taking both reference points equal to zero. -/
theorem Flippable.no_walk (f : Flippable s) (ha : ∀ b, Isometry (A b))
    (hd : 0 < D) (hs : Separated A D) (z : ℕ → E)
    (step : ∀ i, z (i + 1) = A (s i) (z i)) (cost : ∀ i, dist (z i) (c (s i)) ^ 2 ≤ B) :
    False := by
  apply f.unbounded (c := c) (B := B) ha hd hs
  exact fun i _ ↦ ⟨fun k ↦ z (i + k), fun k _ ↦
    ⟨by simpa only [add_assoc] using step (i + k), cost _⟩⟩

end TDCSG.CriticalRadius.Sturmian
