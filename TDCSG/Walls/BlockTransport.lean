/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.BlockGrowth
public import TDCSG.Walls.PairedPenrose
public import TDCSG.Walls.ErasureCodeBasic
import TDCSG.Walls.FiniteErrors
import Mathlib.Order.Interval.Set.Nat

/-!
# Moving alphabets have singleton intersections

A bounded common word budget on a square grid produces quadratic growth,
which is impossible for a pair of distinct sites with equal stabilizers.
The sampled grid gives the same obstruction at any Penrose vertex.
-/

@[expose] public section

open Set

namespace TDCSG.Five.Label

variable {r : ℝ} {B k : ℕ}

/-- If translates of a pair are equal or disjoint, every element fixing
either of the two sites fixes both. -/
theorem SameStabilizer.of_not_erasureSingleton {p q : ℂ} (hpq : p ≠ q)
    (h : ¬ ErasureSingleton r p q) : SameStabilizer r p q := by
  intro g
  have hd := (not_erasureSingleton_iff hpq).mp h g 1
  simp only [image_insert_eq, image_singleton, Subgroup.coe_one, Equiv.Perm.one_apply] at hd
  have hi := g.val.injective.ne hpq
  rcases hd with he | he
  · have h₁ : g.val p ∈ ({p, q} : Set ℂ) := he ▸ mem_insert _ _
    have h₂ : g.val q ∈ ({p, q} : Set ℂ) := he ▸ mem_insert_of_mem _ (mem_singleton _)
    simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
    grind
  · refine ⟨fun hp ↦ (Set.disjoint_left.mp he (mem_insert _ _) (by simp [hp])).elim,
      fun hq ↦ (Set.disjoint_left.mp he (mem_insert_of_mem _ (mem_singleton _))
        (by simp [hq])).elim⟩

/-- Quadratic growth from any chosen corner in the grid. -/
theorem PairGrid.not_sameStabilizer {f : ℕ × ℕ → ℂ × ℂ}
    (h : PairGrid r B f) (hf : Function.Injective f)
    (p : ℕ × ℕ) (hne : (f p).1 ≠ (f p).2) : ¬ SameStabilizer r (f p).1 (f p).2 := by
  intro hs
  obtain ⟨K, hK⟩ := hs.linear_growth hne
  let N := K * (2 * B + 1) + 1
  let M := (N + N) * B
  have hN : K * (2 * B + 1) < N := Nat.lt_succ_self _
  have hpos : 0 < N := Nat.succ_pos _
  let F (a : ℕ × ℕ) := f (p.1 + a.1, p.2 + a.2)
  have hi : Function.Injective F := by
    intro a b he
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst (hf he)))
      (Nat.add_left_cancel (congrArg Prod.snd (hf he)))
  have hsub : ∀ a ∈ Iio N ×ˢ Iio N, F a ∈ pairWordBall r (f p).1 (f p).2 M := by
    rintro ⟨i, j⟩ ⟨hi, hj⟩
    change i < N at hi
    change j < N at hj
    exact h.walk (p := p) (q := (p.1 + i, p.2 + j)) (L := N) (M := N)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hcard := ncard_le_ncard_of_injOn F hsub hi.injOn (hK M).1
  rw [ncard_prod, ncard_Iio_nat] at hcard
  have hbig : K * (M + 1) < N * N := by
    calc
      _ ≤ K * (2 * B + 1) * N := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (by unfold M; nlinarith)
      _ < _ := Nat.mul_lt_mul_of_pos_right hN hpos
  exact hbig.not_ge (hcard.trans (hK M).2)

/-- At every grid vertex with distinct sites, two translates of the
binary alphabet intersect in a singleton. -/
theorem PairGrid.erasureSingleton {f : ℕ × ℕ → ℂ × ℂ}
    (h : PairGrid r B f) (hf : Function.Injective f)
    (p : ℕ × ℕ) (hne : (f p).1 ≠ (f p).2) : ErasureSingleton r (f p).1 (f p).2 := by
  by_contra hnot
  exact h.not_sameStabilizer hf p hne (SameStabilizer.of_not_erasureSingleton hne hnot)

/-- An arbitrary vertex can be joined to the sampled quadrant by a
Penrose walk. This transfers equality of stabilizers to the grid. -/
theorem PairPenroseBound.not_sameStabilizer {f : ℂ → ℂ × ℂ}
    (h : PairPenroseBound k r B f) (hf : InjOn f (penroseSide k))
    {p : ℂ} (hp : p ∈ penroseSide k) (hne : (f p).1 ≠ (f p).2) :
    ¬ SameStabilizer r (f p).1 (f p).2 := by
  intro hs
  obtain ⟨u, hi, hu, hw⟩ := h.grid
  obtain ⟨a, ha, rfl⟩ := exists_penroseLabel hp
  obtain ⟨b, hb, he⟩ := exists_penroseLabel (hu (0, 0))
  have walk := ha.shortest_walk hb
  rw [he] at walk
  obtain ⟨w, -, h₁, h₂⟩ := h.walk walk
  let g := FiniteErrors.wordPerm 5 r w
  have h₁' : g.val (f (proj a)).1 = (f (u (0, 0))).1 := by
    simpa only [g, FiniteErrors.wordPerm_apply] using h₁
  have h₂' : g.val (f (proj a)).2 = (f (u (0, 0))).2 := by
    simpa only [g, FiniteErrors.wordPerm_apply] using h₂
  have hsync := hs.map g
  have hne' := g.val.injective.ne hne
  rw [h₁', h₂'] at hsync hne'
  exact hw.not_sameStabilizer (fun x y hxy ↦ hi (hf (hu x) (hu y) hxy)) (0, 0) hne' hsync

/-- The singleton obstruction holds at every vertex of either Penrose side. -/
theorem PairPenroseBound.erasureSingleton {f : ℂ → ℂ × ℂ}
    (h : PairPenroseBound k r B f) (hf : InjOn f (penroseSide k))
    {p : ℂ} (hp : p ∈ penroseSide k) (hne : (f p).1 ≠ (f p).2) :
    ErasureSingleton r (f p).1 (f p).2 := by
  by_contra hnot
  exact h.not_sameStabilizer hf hp hne (SameStabilizer.of_not_erasureSingleton hne hnot)

end TDCSG.Five.Label
