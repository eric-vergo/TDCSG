/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TripleCuts
public import TDCSG.CriticalRadius.Basic
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Physics.ExteriorCuts
import TDCSG.Walls.FiniteErrors
import TDCSG.Walls.BranchSingle

/-!
# Replaying a word on a translated triple

A word moving three sites with the same stabilizer has a common affine
action on these sites. After skipping idle letters it can be replayed on
a small translate in the same orbit unless a disk cuts the triples apart.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Triple

/-- All three stabilizers coincide. -/
def Sync (n : ℕ) (r : ℝ) (P : Fin 3 → ℂ) : Prop :=
  ∀ (g : GG n n r r) (i j : Fin 3), g.val (P i) = P i ↔ g.val (P j) = P j

/-- A single group element takes the ordered triple `P` to `X`. -/
def Attains (n : ℕ) (r : ℝ) (P X : Fin 3 → ℂ) : Prop :=
  ∃ g : GG n n r r, ∀ i, g.val (P i) = X i

/-- The shift is below every positive excess of a pair distance over the radius. -/
def Small (r : ℝ) (X : Fin 3 → ℂ) (δ : ℂ) : Prop :=
  ∀ i j, r < ‖X j - X i‖ → ‖δ‖ < ‖X j - X i‖ - r

variable {n : ℕ} {r : ℝ} {P X Y : Fin 3 → ℂ} {δ : ℂ}

theorem Attains.sync (h : Attains n r P X) (hs : Sync n r P) : Sync n r X := by
  obtain ⟨g, hg⟩ := h
  intro f i j
  have hh := hs (g⁻¹ * f * g) i j
  change (g.val⁻¹ (f.val (g.val (P i))) = P i ↔ g.val⁻¹ (f.val (g.val (P j))) = P j) at hh
  rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq, hg, hg] at hh
  exact hh

theorem Attains.map (h : Attains n r P X) (f : GG n n r r) :
    Attains n r P (fun i ↦ f.val (X i)) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨f * g, fun i ↦ congrArg f.val (hg i)⟩

theorem Attains.between (h : Attains n r P X) (h' : Attains n r P Y) :
    ∃ w, ∀ i, applyWord n r w (X i) = Y i := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hf⟩ := h'
  obtain ⟨w, hw⟩ := FiniteErrors.exists_wordPerm_eq (f * g⁻¹)
  refine ⟨w, fun i ↦ ?_⟩
  rw [← FiniteErrors.wordPerm_apply, hw, ← hg]
  change f.val (g.val⁻¹ (g.val (P i))) = Y i
  simpa using hf i

theorem exists_small (r : ℝ) (X : Fin 3 → ℂ) :
    ∃ ε > (0 : ℝ), ∀ δ, ‖δ‖ < ε → Small r X δ := by
  let gap (p : Fin 3 × Fin 3) :=
    if r < ‖X p.2 - X p.1‖ then ‖X p.2 - X p.1‖ - r else 1
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
  refine ⟨gap p, by unfold gap; split <;> linarith, fun δ hδ i j hij ↦ ?_⟩
  exact (hδ.trans_le (hp (i, j) (Finset.mem_univ _))).trans_eq (ite_eq_left hij)

private theorem shifted_site (hX : Function.Injective X) (hδ : Small r X δ)
    (hc : ¬ Cut r X δ) {c : ℂ} (hh : ∀ i, ‖X i - c‖ ≤ r) :
    ∃ i, ‖X i + δ - c‖ ≤ r ∧ X i + δ ≠ c := by
  by_contra! h
  apply hc
  refine ⟨c, fun i ↦ ⟨hh i, ?_⟩⟩
  by_contra! hi
  have he := h i hi
  obtain ⟨j, hji⟩ := exists_ne i
  have hj : r < ‖X j + δ - c‖ := lt_of_not_ge fun hj ↦
    hji (hX (add_right_cancel ((h j hj).trans he.symm)))
  rw [← he, add_sub_add_right_eq_sub] at hj
  have ht := norm_add_le (X j - c) δ
  rw [sub_add_eq_add_sub, ← he, add_sub_add_right_eq_sub, he] at ht
  linarith [hh j, hδ i j hj]

private theorem mem_of_move {l : Letter} {p : ℂ} (h : l.perm n r p ≠ p) :
    p ∈ closedBall l.center r := by
  by_contra hn
  have he : diskPerm n l.center r p = p := diskRotation_of_notMem hn
  apply h
  cases l
  · exact he
  · exact Equiv.Perm.inv_eq_iff_eq.mpr he.symm
  · exact he
  · exact Equiv.Perm.inv_eq_iff_eq.mpr he.symm

private theorem idle_center (hn : 1 < n) {l : Letter} {p : ℂ} (h : l.perm n r p = p)
    (hp : p ∈ closedBall l.center r) : p = l.center := by
  rw [Letter.perm_apply_of_mem hp, Letter.glob] at h
  by_contra he
  apply mul_ne_zero (sub_ne_zero.mpr (Exterior.factor_ne_one hn l)) (sub_ne_zero.mpr he)
  linear_combination h

private theorem mem_shifted (hn : 1 < n) (hX : Function.Injective X) (hδ : Small r X δ)
    (hc : ¬ Cut r X δ) {l : Letter} {u b : ℂ} (hu : ‖u‖ = 1)
    (hs : Sync n r (fun i ↦ u * (X i + δ) + b))
    (hm : ∀ i, u * X i + b ∈ closedBall l.center r) :
    ∀ i, u * (X i + δ) + b ∈ closedBall l.center r := by
  let c := (l.center - b) / u
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have he (z : ℂ) : u * z + b - l.center = u * (z - c) := by
    rw [mul_sub, show u * c = l.center - b from mul_div_cancel₀ _ hu']
    abel
  have hm' (z : ℂ) : u * z + b ∈ closedBall l.center r ↔ ‖z - c‖ ≤ r := by
    rw [mem_closedBall, dist_eq_norm, he, norm_mul, hu, one_mul]
  obtain ⟨j, hj, hj'⟩ := shifted_site hX hδ hc (c := c) fun i ↦ (hm' _).mp (hm i)
  intro i
  apply mem_of_move (n := n)
  intro hi
  let g : GG n n r r := ⟨_, l.perm_mem_GG n r⟩
  have h := idle_center hn ((hs g i j).mp hi) ((hm' _).mpr hj)
  apply mul_ne_zero hu' (sub_ne_zero.mpr hj')
  rw [← he]
  exact sub_eq_zero.mpr h

private theorem perm_affine {l : Letter} {u b z : ℂ}
    (h : u * z + b ∈ closedBall l.center r) :
    l.perm n r (u * z + b) = l.factor n * u * z + l.glob n b := by
  rw [Letter.perm_apply_of_mem h, Letter.glob, Letter.glob]
  ring

/-- Each word on the first copy has a common affine action. Its effect on
the second copy can be attained by retaining only letters moving the first. -/
theorem replay (hn : 1 < n) (hP : Sync n r P) (hX : Function.Injective X)
    (hδ : Small r X δ) (hc : ¬ Cut r X δ) (a : ℂ)
    (h₀ : Attains n r P (fun i ↦ X i + a))
    (h₁ : Attains n r P (fun i ↦ X i + δ + a)) (w : List Letter) :
    ∃ u b : ℂ, ‖u‖ = 1 ∧ u ^ n = 1 ∧
      (∀ i, applyWord n r w (X i + a) = u * X i + b) ∧
      Attains n r P (fun i ↦ u * (X i + δ) + b) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨1, a, by simp [applyWord, h₁]⟩
  | append_singleton w l ih =>
    obtain ⟨u, b, hu, hun, hw, ht⟩ := ih
    let g : GG n n r r := ⟨_, l.perm_mem_GG n r⟩
    have hs : Sync n r (fun i ↦ u * X i + b) := by
      have h := (h₀.map (FiniteErrors.wordPerm n r w)).sync hP
      simpa only [FiniteErrors.wordPerm_apply, hw] using h
    by_cases h : g.val (u * X 0 + b) = u * X 0 + b
    · refine ⟨u, b, hu, hun, fun i ↦ ?_, ht⟩
      rw [applyWord_append, hw]
      exact (hs g 0 i).mp h
    have hm (i) : u * X i + b ∈ closedBall l.center r :=
      mem_of_move (n := n) (mt (hs g i 0).mp h)
    have hm' := mem_shifted hn hX hδ hc hu (ht.sync hP) hm
    refine ⟨l.factor n * u, l.glob n b, ?_, ?_, fun i ↦ ?_, ?_⟩
    · rw [norm_mul, Letter.norm_factor, hu, one_mul]
    · rw [mul_pow, (Exterior.Branch.factor_pow_eq_one (by omega : 0 < n) l n).mpr
        (dvd_refl n), hun, one_mul]
    · rw [applyWord_append, hw]
      exact perm_affine (hm i)
    · obtain ⟨f, hf⟩ := ht.map g
      exact ⟨f, fun i ↦ (hf i).trans (perm_affine (hm' i))⟩

end TDCSG.Triple
