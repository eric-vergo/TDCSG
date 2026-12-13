/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetInterior
public import TDCSG.CriticalRadius.RaySplit
public import TDCSG.CriticalRadius.SwitchDiskReduction
public import TDCSG.Family.FiveFrameReturn
import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.SplitTriangle

/-!
# Disk-dense switch walks from dense cosets and at known orders

A finite dense coset cover of an infinite switch walk gives an injective normalized
walk with a disk of centre limits in every tail. This supplies examples at order seven
and at all orders admitting such a cover. At order five the negative critical chord
endpoint gives infinitely many heights in every direction at the exact critical radius.
-/

public section

open Complex Metric Set TDCSG.Family
open scoped Topology

namespace TDCSG.CriticalRadius

/-- A single normalized switch ray with a finite dense proper-height coset cover,
a fixed disk in every tail closure and infinitely many heights in every direction.
The seed and first label also support disk-dense walks at all larger radii. -/
@[expose] def HasDiskDenseCosetWalk (n : ℕ) (r : ℝ) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
    a 0 = c 0 ∧ IsSwitchRay n r p a c ∧ Dense (H : Set ℂ) ∧
    (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    (∀ i, ∃ b ∈ A, a i - b ∈ H) ∧
    (∃ x : ℂ, ∃ ε > 0, ∀ m : ℕ, closedBall x ε ⊆ closure (a '' Ici m)) ∧
    (∀ V : ℂ, ‖V‖ = 1 → (range fun i ↦ ((a i - p) / V).im).Infinite) ∧
    ∀ s > r, HasDiskDenseSwitchWalk n r s p (c 0)

private theorem exists_closedBall_subset_closure_tails {a : ℕ → ℂ}
    (h : (interior (closure (range a))).Nonempty) :
    ∃ x : ℂ, ∃ ε > 0, ∀ m : ℕ, closedBall x ε ⊆ closure (a '' Ici m) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨x, ε / 2, half_pos hε, fun m ↦ (closedBall_subset_ball (half_lt_self hε)).trans
    (hball.trans ?_)⟩
  have hfin := (finite_Iio m).image a
  have hcover : closure (range a) ⊆ a '' Iio m ∪ closure (a '' Ici m) := by
    refine closure_minimal ?_ (hfin.isClosed.union isClosed_closure)
    rintro _ ⟨i, rfl⟩
    rcases lt_or_ge i m with hi | hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (subset_closure ⟨i, hi, rfl⟩)
  intro y hy
  by_contra hnot
  have hn : interior (closure (range a)) \ closure (a '' Ici m) ∈ 𝓝 y :=
    (isOpen_interior.sdiff isClosed_closure).mem_nhds ⟨hy, hnot⟩
  exact infinite_of_mem_nhds y hn (hfin.subset fun z hz ↦
    (hcover (interior_subset hz.1)).resolve_right hz.2)

/-- A dense coset walk yields one injective normalized walk with a finite dense coset
cover, a fixed disk in every tail closure and infinite heights in every direction. -/
theorem HasDenseCosetWalk.hasDiskDenseCosetWalk {n : ℕ} {r : ℝ} (h : HasDenseCosetWalk n r) :
    HasDiskDenseCosetWalk n r := by
  classical
  have hn := h.order_ne_zero
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  obtain ⟨b, d, hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hc hactive hstep
  choose j hj using fun i ↦ hsub (mem_range_self i)
  let e := d 0 - b 0
  let a' (i : ℕ) := b i + e
  let p' := p + e
  let A' := A.image (fun u ↦ u + e)
  have hzero : a' 0 = d 0 := by
    dsimp only [a', e]
    abel
  have hray : IsSwitchRay n r p' a' d := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i k he
      have hb : b i + e = b k + e := congrArg Prod.fst he
      have hd : d i = d k := congrArg Prod.snd he
      exact hinj (Prod.ext (add_right_cancel hb) hd)
    · intro i
      rw [← show c (j i) = d i from congrArg Prod.snd (hj i)]
      exact hc (j i)
    · intro i
      change dist (p + e) (b i + e) ≤ r
      rw [dist_add_right, ← show a (j i) = b i from congrArg Prod.fst (hj i)]
      exact hactive (j i)
    · intro i
      simpa only [a', add_sub_add_right_eq_sub] using hstep' i
  have hcoset' (i : ℕ) : ∃ u ∈ A', a' i - u ∈ H := by
    obtain ⟨u, hu, huH⟩ := hcoset (j i)
    refine ⟨u + e, Finset.mem_image_of_mem _ hu, ?_⟩
    change b i + e - (u + e) ∈ H
    rwa [add_sub_add_right_eq_sub, ← show a (j i) = b i from congrArg Prod.fst (hj i)]
  obtain ⟨x, ε, hε, hball⟩ := exists_closedBall_subset_closure_tails
    (interior_closures_nonempty_of_dense_coset_walk f hdense hproper hray.infinite_range_pulledBack
      hcoset' hray.center hray.active hray.step).1
  have hheight (V : ℂ) (hV : ‖V‖ = 1) : (range fun i ↦ ((a' i - p') / V).im).Infinite :=
    infinite_heights_of_closedBall_subset_closure_range hε
      ((hball 0).trans (closure_mono (image_subset_range _ _)))
      (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))
  have hwalk : HasInfiniteSwitchHeights n r p' :=
    ⟨a', d, hzero, hray.center, hray.active, hray.step, hheight⟩
  refine ⟨p', a', d, A', H, f, hzero, hray, hdense, hproper, hcoset',
    ⟨x, ε, hε, hball⟩, hheight, ?_⟩
  exact (forall_gt_hasDiskDenseSwitchWalk_iff_forall_gt_hasSmallFrameBasis
    hn (hray.center 0) (hzero ▸ hray.active 0)).mpr
      (fun _ hs ↦ (hwalk.hasSmallFrameBasis hn).mono hs.le)

/-- A disk-dense coset ray exists exactly when a dense coset walk exists at the
same radius. -/
theorem hasDiskDenseCosetWalk_iff_hasDenseCosetWalk {n : ℕ} {r : ℝ} :
    HasDiskDenseCosetWalk n r ↔ HasDenseCosetWalk n r := by
  refine ⟨?_, HasDenseCosetWalk.hasDiskDenseCosetWalk⟩
  rintro ⟨p, a, c, A, H, h, -, hray, hdense, hproper, hcoset, -, -, -⟩
  exact ⟨p, a, c, A, H, h, hdense, hproper, hray.infinite_range_pulledBack, hcoset,
    hray.center, hray.active, hray.step⟩

/-- At radius 13, every order of cyclotomic degree above four admits a disk-dense
coset walk. -/
theorem hasDiskDenseCosetWalk_thirteen_of_four_lt_totient {n : ℕ} (hn : 4 < n.totient) :
    HasDiskDenseCosetWalk n 13 :=
  (hasDenseCosetWalk_thirteen_of_four_lt_totient hn).hasDiskDenseCosetWalk

/-- Orders admitting a disk-dense coset ray at some radius are exactly 7, 9, 11
and all orders at least 13. -/
theorem exists_hasDiskDenseCosetWalk_iff {n : ℕ} :
    (∃ r, HasDiskDenseCosetWalk n r) ↔ n = 7 ∨ n = 9 ∨ n = 11 ∨ 13 ≤ n :=
  (exists_congr fun _ ↦ hasDiskDenseCosetWalk_iff_hasDenseCosetWalk).trans
    exists_hasDenseCosetWalk_iff

/-- Radius 13 admits a disk-dense coset ray at every eligible order. -/
theorem hasDiskDenseCosetWalk_thirteen_iff {n : ℕ} :
    HasDiskDenseCosetWalk n 13 ↔ n = 7 ∨ n = 9 ∨ n = 11 ∨ 13 ≤ n :=
  ⟨fun h ↦ exists_hasDiskDenseCosetWalk_iff.mp ⟨13, h⟩,
    fun h ↦ hasDiskDenseCosetWalk_thirteen_of_four_lt_totient (four_lt_totient_iff.mpr h)⟩

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- The order-seven close pair gives a disk-dense coset walk at its certified radius. -/
theorem hasDiskDenseCosetWalk_closePair : HasDiskDenseCosetWalk 7 1.623576492 :=
  hasDenseCosetWalk_closePair.hasDiskDenseCosetWalk

end TDCSG.Seven

namespace TDCSG.Five

open CriticalRadius Cyc

/-- At the exact order-five critical radius, the negative chord endpoint admits a
normalized switch walk with infinitely many heights in every direction. -/
theorem hasInfiniteSwitchHeights_neg_pointE :
    HasInfiniteSwitchHeights 5 (criticalRadius 5) (-embed pointE) :=
  hasInfiniteSwitchHeights_of_hasSmallFrameBasis (by decide) (by simp : leftCenter ∈
    ({leftCenter, rightCenter} : Set ℂ)) (mem_closedBall.mp five_neg_pointE_mem_left)
    five_neg_pointE_hasSmallFrameBasis

/-- At any larger radius, a single switch walk from the left centre at the negative
order-five chord endpoint has a disk of limits of centres with the left label
in every tail. -/
theorem hasDiskDenseSwitchWalk_neg_pointE {s : ℝ} (hs : criticalRadius 5 < s) :
    HasDiskDenseSwitchWalk 5 (criticalRadius 5) s (-embed pointE) leftCenter :=
  (forall_gt_hasDiskDenseSwitchWalk_iff_forall_gt_hasSmallFrameBasis (by decide) (by simp)
    (mem_closedBall.mp five_neg_pointE_mem_left)).mpr
      (fun _ ht ↦ five_neg_pointE_hasSmallFrameBasis.mono ht.le) s hs

end TDCSG.Five

end
