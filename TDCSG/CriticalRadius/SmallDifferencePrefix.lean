/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SmallDifferenceWalk
import TDCSG.CriticalRadius.SwitchPrefix

/-!
# Small difference sets of finite switch prefixes

Arbitrarily long injective switch prefixes with bounded height steps and uniformly
small difference sets give an infinite switch walk at the limiting radius with a
bounded transverse projection. At the critical radius this implies algebraicity.
-/

@[expose] public section

open Complex Set
open scoped Finset Pointwise Real

namespace TDCSG.CriticalRadius

open scoped Classical in
/-- The height and pulled-back centre pairs through vertex `k`, translated so the
first pair is zero. -/
noncomputable def smallDifferencePrefixPoints (a : ℕ → ℂ) (b : ℕ → ℤ) (k : ℕ) :
    Finset (ℤ × ℂ) :=
  (Finset.range (k + 1)).image fun i ↦ (b i - b 0, a i - a 0)

open scoped Classical in
/-- There is an injective switch prefix through some vertex `k ≥ m` at radius `r`,
with height jumps at most `L` and at most `C` times as many pair differences as
distinct heights. -/
def HasSmallDifferenceSwitchPrefix (n L C m : ℕ) (r : ℝ) : Prop :=
  ∃ (k : ℕ) (p : ℂ) (a c : ℕ → ℂ) (b : ℕ → ℤ),
    m ≤ k ∧
    InjOn (fun i ↦ (a i, c i)) (Iic k) ∧
    (∀ i ≤ k, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i ≤ k, dist p (a i) ≤ r) ∧
    (∀ i < k, ∃ j : ℕ, exp (-(2 * π * I / n)) ^ j * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    (∀ i < k, |b (i + 1) - b i| ≤ (L : ℤ)) ∧
    let A := smallDifferencePrefixPoints a b k
    #(A - A) ≤ C * #(A.image Prod.fst)

open scoped Classical in
private theorem exists_infinite_switch_walk_with_small_difference_extensions {n L C : ℕ}
    (hn : n ≠ 0) {r : ℝ}
    (hprefix : ∀ m, HasSmallDifferenceSwitchPrefix n L C m (r + 1 / ((m : ℝ) + 1))) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (b : ℕ → ℤ),
      (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ j : ℕ, exp (-(2 * π * I / n)) ^ j * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, |b (i + 1) - b i| ≤ (L : ℤ)) ∧
      ∀ T : Finset (ℤ × ℂ), (↑T : Set (ℤ × ℂ)) ⊆ range (fun i ↦ (b i, a i)) →
        ∃ A : Finset (ℤ × ℂ), T ⊆ A ∧ #(A - A) ≤ C * #(A.image Prod.fst) := by
  unfold HasSmallDifferenceSwitchPrefix at hprefix
  choose k p a c b hlength hinj hcenter hactive hstep hheight hcard using hprefix
  let Label := Icc (-(L : ℤ)) (L : ℤ)
  let : Finite Label := (finite_Icc _ _).to_subtype
  let l (m i : ℕ) : Label :=
    if hi : i < k m then ⟨b m (i + 1) - b m i, abs_le.mp (hheight m i hi)⟩
    else ⟨0, ⟨by omega, by omega⟩⟩
  have hl {m i : ℕ} (hi : i < k m) : (l m i : ℤ) = b m (i + 1) - b m i := by
    simp only [l, dite_eq_left hi]
  obtain ⟨p', a', c', f, hinf', hcenter', hactive', hstep', hmatch⟩ :=
    exists_infinite_switch_walk_of_labeled_prefixes (l := l) hn hlength hinj hcenter hactive hstep
  let b' : ℕ → ℤ := Nat.rec 0 (fun i z ↦ z + (f i : ℤ))
  have hb' (i : ℕ) : |b' (i + 1) - b' i| ≤ (L : ℤ) := by
    change |b' i + (f i : ℤ) - b' i| ≤ _
    rw [add_sub_cancel_left]
    exact abs_le.mpr (f i).2
  have htranslate {m j i : ℕ} (hj : m ≤ j)
      (he : ∀ t ≤ m, f t = l j t) (hi : i ≤ m) :
      b' i = b j i - b j 0 := by
    induction i with
    | zero => simp [b']
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      change b' i + (f i : ℤ) = _
      rw [ih hi', he i hi', hl (Nat.lt_of_succ_le ((hi.trans hj).trans (hlength j)))]
      abel
  refine ⟨p', a', c', b', hinf', hcenter', hactive', hstep', hb', fun T hT ↦ ?_⟩
  have hwitness (x : T) : ∃ i : ℕ, (b' i, a' i) = (x : ℤ × ℂ) := hT x.2
  choose i hi using hwitness
  obtain ⟨m, hm⟩ := (finite_range i).bddAbove
  obtain ⟨j, hj, he⟩ := hmatch m
  refine ⟨smallDifferencePrefixPoints (a j) (b j) (k j), fun x hx ↦ ?_, hcard j⟩
  let t : T := ⟨x, hx⟩
  have hit := hm (mem_range_self t)
  refine Finset.mem_image.2 ⟨i t, Finset.mem_range.2 (Nat.lt_succ_of_le
    ((hit.trans hj).trans (hlength j))), ?_⟩
  rw [← htranslate hj (fun u hu ↦ (he u hu).2.2) hit, ← (he (i t) hit).1]
  exact hi t

/-- Arbitrarily long small difference prefixes at radii `r + 1 / (m + 1)` yield an
infinite-range switch walk at radius `r`. Its centres lie in a single coset with
bounded transverse offsets. Bounding the additive height and the transverse
projection leaves finitely many elements of the subgroup. -/
theorem exists_infinite_switch_walk_of_small_difference_prefixes {n L C : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hprefix : ∀ m, HasSmallDifferenceSwitchPrefix n L C m (r + 1 / ((m : ℝ) + 1))) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
      (d : ℕ) (w : H →+ (Fin d → ℝ)) (B : ℝ),
      (∀ (M : ℤ) (R : ℝ), {z : H | |h z| ≤ M ∧ ‖w z‖ ≤ R}.Finite) ∧
      (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ j : ℕ, exp (-(2 * π * I / n)) ^ j * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, ∃ z : H, a i = a 0 + (z : ℂ) ∧ ‖w z‖ ≤ B := by
  obtain ⟨p, a, c, b, hinf, hcenter, hactive, hstep, hheight, hsmall⟩ :=
    exists_infinite_switch_walk_with_small_difference_extensions hn hprefix
  obtain ⟨H, h, d, w, B, hproper, hcover⟩ :=
    exists_height_projection_of_small_difference_extensions hinf hheight hsmall
  exact ⟨p, a, c, H, h, d, w, B, hproper, hinf, hcenter, hactive, hstep, hcover⟩

/-- Small difference prefixes of all lengths at slightly enlarged radii force the
critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_small_difference_prefixes {n L C : ℕ} (hn : n ≠ 0)
    (hprefix : ∀ m,
      HasSmallDifferenceSwitchPrefix n L C m (criticalRadius n + 1 / ((m : ℝ) + 1))) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨p, a, c, b, hinf, hcenter, hactive, hstep, hheight, hsmall⟩ :=
    exists_infinite_switch_walk_with_small_difference_extensions hn hprefix
  exact isAlgebraic_criticalRadius_of_small_difference_walk
    hn hinf hcenter hactive hstep hheight hsmall

end TDCSG.CriticalRadius
