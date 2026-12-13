/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockTransport
public import TDCSG.Walls.ErasureBoundSharp
import TDCSG.Walls.ErasureCodeSyndrome
import TDCSG.Walls.StarCodeCloud

/-!
# Erasure capacity of a transported binary alphabet

For an even number `n + 2 ≥ 4` of registers the same amplitude matrix
of dimension `2 ^ n - 1` works at every vertex. Even a separate choice
of matrix at each vertex cannot improve that bound.
-/

@[expose] public section

open Set TDCSG.Supercritical

namespace TDCSG.Five.Label

/-- Dimensions supported at every vertex by one choice of logical
amplitudes, with the physical pair varying over the vertices. -/
def sharedDimensions {α : Type*} (n : ℕ) (r : ℝ) (f : α → ℂ × ℂ) (s : Set α) : Set ℕ :=
  {K | ∃ V : Fin K → (Fin (n + 2) → Bool) → ℂ,
    ErasureIsometry V ∧ ∀ x ∈ s, ErasureKL r (f x).1 (f x).2 V}

variable {r : ℝ} {B k n K : ℕ}


private theorem isGreatest_of_singleton (hn : 0 < n) (he : Even (n + 2)) {p q : ℂ}
    (hne : p ≠ q) (hs : ErasureSingleton r p q) :
    IsGreatest (erasureDimensions n r p q) (2 ^ n - 1) := by
  have hpos : 0 < (2 : ℕ) ^ n := by positivity
  refine ⟨(mem_erasureDimensions_iff hn he hne).mpr ⟨by omega, fun _ ↦ by omega⟩, ?_⟩
  intro K hK
  exact Nat.le_sub_one_of_lt (((mem_erasureDimensions_iff hn he hne).mp hK).2 hs)

/-- At a single grid vertex even a vertex-specific matrix has dimension
at most `2 ^ n - 1`, and this is attained. -/
theorem PairGrid.isGreatest {f : ℕ × ℕ → ℂ × ℂ} (h : PairGrid r B f)
    (hf : Function.Injective f) (p : ℕ × ℕ) (hne : (f p).1 ≠ (f p).2)
    (hn : 0 < n) (he : Even (n + 2)) :
    IsGreatest (erasureDimensions n r (f p).1 (f p).2) (2 ^ n - 1) :=
  isGreatest_of_singleton hn he hne (h.erasureSingleton hf p hne)

/-- The sharp single-vertex bound holds at every Penrose vertex. -/
theorem PairPenroseBound.isGreatest {f : ℂ → ℂ × ℂ} (h : PairPenroseBound k r B f)
    (hf : InjOn f (penroseSide k)) {p : ℂ} (hp : p ∈ penroseSide k)
    (hne : (f p).1 ≠ (f p).2) (hn : 0 < n) (he : Even (n + 2)) :
    IsGreatest (erasureDimensions n r (f p).1 (f p).2) (2 ^ n - 1) :=
  isGreatest_of_singleton hn he hne (h.erasureSingleton hf hp hne)

/-- The complement code, with any excess logical columns removed, works
uniformly for any family of ordered pairs of distinct sites. -/
theorem mem_sharedDimensions_of_le {α : Type*} {f : α → ℂ × ℂ} {s : Set α}
    (he : Even (n + 2)) (hne : ∀ x ∈ s, (f x).1 ≠ (f x).2) (hK : K ≤ 2 ^ n - 1) :
    K ∈ sharedDimensions n r f s := by
  let e : Fin K → Fin (2 ^ n - 1) := Fin.castLE hK
  have hi : Function.Injective e :=
    fun k l h ↦ Fin.ext (congrArg (fun a : Fin (2 ^ n - 1) ↦ a.val) h)
  let V := erasureComplementCode n
  have hv : ErasureIsometry V := (erasureComplementCode_correct he (zero_ne_one : (0 : ℂ) ≠ 1)).1
  refine ⟨fun k ↦ V (e k), fun k l ↦ ?_, fun x hx i b b' g g' ↦ ?_⟩
  · simpa only [hi.eq_iff] using hv (e k) (e l)
  · obtain ⟨c, hc⟩ := (erasureComplementCode_correct he (hne x hx)).2.erasureKL r i b b' g g'
    refine ⟨c, fun k l ↦ ?_⟩
    simpa only [V, erasureOverlap, erasureSlice, hi.eq_iff] using hc (e k) (e l)

/-- Exact joint radius and dimension thresholds on the quadrant. -/
theorem grid_erasure_iff (hn : 0 < n) (he : Even (n + 2)) :
    (∃ f : ℕ × ℕ → ℂ × ℂ, Function.Injective f ∧
      (∀ p, (f p).1 ∈ closedUnion r ∧ (f p).2 ∈ closedUnion r ∧ (f p).1 ≠ (f p).2) ∧
      (∃ B, PairGrid r B f) ∧ K ∈ sharedDimensions n r f univ) ↔
        criticalRadius 5 ≤ r ∧ K ≤ 2 ^ n - 1 := by
  constructor
  · rintro ⟨f, hf, hm, ⟨B, h⟩, V, hv, hc⟩
    exact ⟨criticalRadius_le_of_pairGrid hf h,
      (h.isGreatest hf (0, 0) (hm _).2.2 hn he).2 ⟨V, hv, hc _ (mem_univ _)⟩⟩
  · rintro ⟨hr, hK⟩
    obtain ⟨f, hf, hm, h⟩ := (pairGrid_embedding_distinct_iff r).mpr hr
    exact ⟨f, hf, hm, h, mem_sharedDimensions_of_le he (fun x _ ↦ (hm x).2.2) hK⟩

/-- Exact joint radius and dimension thresholds on either Penrose side. -/
theorem penrose_erasure_iff (k : ℕ) (hn : 0 < n) (he : Even (n + 2)) :
    (∃ f : ℂ → ℂ × ℂ, InjOn f (penroseSide k) ∧
      (∀ p ∈ penroseSide k, (f p).1 ∈ closedUnion r ∧ (f p).2 ∈ closedUnion r ∧
        (f p).1 ≠ (f p).2) ∧
      (∃ B, PairPenroseBound k r B f) ∧ K ∈ sharedDimensions n r f (penroseSide k)) ↔
        criticalRadius 5 ≤ r ∧ K ≤ 2 ^ n - 1 := by
  constructor
  · rintro ⟨f, hf, hm, ⟨B, h⟩, V, hv, hc⟩
    obtain ⟨p, hp⟩ := (penroseSide_infinite k).nonempty
    exact ⟨h.criticalRadius_le hf,
      (h.isGreatest hf hp (hm _ hp).2.2 hn he).2 ⟨V, hv, hc p hp⟩⟩
  · rintro ⟨hr, hK⟩
    obtain ⟨f, hf, hm, h⟩ := (pairPenrose_embedding_distinct_iff k r).mpr hr
    exact ⟨f, hf, fun x _ ↦ hm x, h, mem_sharedDimensions_of_le he (fun x _ ↦ (hm x).2.2) hK⟩

end TDCSG.Five.Label
