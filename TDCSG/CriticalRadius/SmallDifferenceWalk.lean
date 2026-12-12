/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundedTransverseWalk
public import TDCSG.ForMathlib.DifferenceFibers
public import TDCSG.ForMathlib.HeightProjection

/-!
# Bounded transverse projections from small difference sets

Finite sets of walk vertices whose difference sets are small relative to their number
of heights yield finitely many differences of pairs with nearby height sums. Bounded
height steps then give a bounded transverse projection and a jointly proper integer
height on a subgroup covering the translated walk.
-/

@[expose] public section

open Complex Set
open scoped Finset Pointwise Real

namespace TDCSG.CriticalRadius

/-- An infinite-range sequence with bounded height steps has an additive height and
a bounded transverse projection if each finite set of its labelled vertices extends
to a finite set whose difference set is small relative to its number of heights.
Bounding the additive height and the projection leaves finitely many elements of
the resulting subgroup. -/
theorem exists_height_projection_of_small_difference_extensions {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Module.IsTorsionFree ℤ G]
    {a : ℕ → G} {b : ℕ → ℤ} {L C : ℕ}
    (hinf : (range a).Infinite) (hstep : ∀ i, |b (i + 1) - b i| ≤ (L : ℤ))
    (hsmall : ∀ T : Finset (ℤ × G),
      (↑T : Set (ℤ × G)) ⊆ range (fun i ↦ (b i, a i)) →
      ∃ A : Finset (ℤ × G), T ⊆ A ∧ #(A - A) ≤ C * #(A.image Prod.fst)) :
    ∃ (H : AddSubgroup G) (h : H →+ ℤ) (d : ℕ) (w : H →+ (Fin d → ℝ)) (B : ℝ),
      (∀ (M : ℤ) (R : ℝ), {z : H | |h z| ≤ M ∧ ‖w z‖ ≤ R}.Finite) ∧
      ∀ i, ∃ z : H, a i = a 0 + (z : G) ∧ ‖w z‖ ≤ B := by
  let S := range fun i ↦ (b i, a i)
  let h := AddMonoidHom.fst ℤ G
  have hfinite := Set.finite_add_add_sub_add_add_of_card_sub_le h (S := S) hsmall (3 * L)
  apply exists_height_projection_of_finite_height_pair_defect hinf hstep
  refine (hfinite.image Prod.snd).subset ?_
  rintro x ⟨i, j, k, l, hnear, heq⟩
  refine ⟨((b i, a i) + (b j, a j)) - ((b k, a k) + (b l, a l)), ⟨?_, ?_⟩, heq⟩
  · exact Set.sub_mem_sub (Set.add_mem_add (mem_range_self i) (mem_range_self j))
      (Set.add_mem_add (mem_range_self k) (mem_range_self l))
  · change |(b i + b j) - (b k + b l)| ≤ ((3 * L : ℕ) : ℤ)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnear

open scoped Classical in
/-- An infinite switch walk at the critical radius forces algebraicity when its
labelled vertices have bounded height steps and finite extensions with uniformly
small difference sets relative to their number of heights. -/
theorem isAlgebraic_criticalRadius_of_small_difference_walk {n L C : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} {b : ℕ → ℤ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ j : ℕ, exp (-(2 * π * I / n)) ^ j * (a (i + 1) - a i) = c (i + 1) - c i)
    (hheight : ∀ i, |b (i + 1) - b i| ≤ (L : ℤ))
    (hsmall : ∀ T : Finset (ℤ × ℂ),
      (↑T : Set (ℤ × ℂ)) ⊆ range (fun i ↦ (b i, a i)) →
      ∃ A : Finset (ℤ × ℂ), T ⊆ A ∧ #(A - A) ≤ C * #(A.image Prod.fst)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨H, h, d, w, B, hproper, hcover⟩ :=
    exists_height_projection_of_small_difference_extensions hinf hheight hsmall
  exact isAlgebraic_criticalRadius_of_bounded_transverse_walk hn {a 0} H h w B
    (fun M R ↦ (hproper M R).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩)
    hinf (fun i ↦ ⟨a 0, Finset.mem_singleton_self _, hcover i⟩) hcenter hactive hstep

end TDCSG.CriticalRadius
