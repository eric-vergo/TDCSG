/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetWalk
public import TDCSG.CriticalRadius.LineStrip
public import TDCSG.CriticalRadius.SmallShifts

/-!
# Algebraicity at the least radius for a fixed coset cover

For a nondense subgroup with a proper height, line shifts give an obstruction to moving
the phase line after dividing the centres by a nonzero direction from the rotation ring.
The line cover refines a translate of the original cover, so persistence at a smaller
radius would contradict minimality for the same prescribed cosets.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- Rescaling one endpoint of a distance is equivalent to dividing the other endpoint
by the scale and scaling the resulting distance. -/
theorem dist_mul_eq_dist_div_mul (x y : ℂ) {w : ℂ} (hw : w ≠ 0) :
    dist (x * w) y = dist x (y / w) * ‖w‖ := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_mul, sub_mul, div_mul_cancel₀ _ hw]

namespace StripGraph

variable {V : Type*}

private noncomputable def divCenters (G : StripGraph V) (w : ℂ) (hw : w ≠ 0) : StripGraph V where
  center v := G.center v / w
  height := G.height
  Adj := G.Adj
  step := G.step
  step_pos := G.step_pos
  height_le := G.height_le
  finite_vertices l L x r := (G.finite_vertices l L (x * w) (r * ‖w‖)).subset fun v hv ↦
    ⟨hv.1, hv.2.1, by
      rw [dist_mul_eq_dist_div_mul _ _ hw]
      exact mul_le_mul_of_nonneg_right hv.2.2 (norm_nonneg _)⟩

private theorem active_divCenters_iff (G : StripGraph V) {w : ℂ} (hw : w ≠ 0)
    (x : ℂ) (r : ℝ) (v : V) :
    (G.divCenters w hw).Active x r v ↔ G.Active (x * w) (r * ‖w‖) v := by
  change dist x (G.center v / w) ≤ r ↔ dist (x * w) (G.center v) ≤ r * ‖w‖
  rw [dist_mul_eq_dist_div_mul _ _ hw, mul_le_mul_iff_left₀ (norm_pos_iff.2 hw)]

private noncomputable def Translation.divCenters {G : StripGraph V} (T : G.Translation)
    (w : ℂ) (hw : w ≠ 0) : (G.divCenters w hw).Translation where
  equiv := T.equiv
  shift := T.shift / w
  rise := T.rise
  center_apply v := by
    change G.center (T.equiv v) / w = G.center v / w + T.shift / w
    rw [T.center_apply, add_div]
  height_apply := T.height_apply
  adj_iff := T.adj_iff

end StripGraph

/-- If a translate of a coset cover refines another cover, every radius for the finer
cover works for the coarser one, by translating the phase and centres together. -/
theorem cosetWalkRadii_subset_of_translate {n : ℕ} {A B : Finset ℂ} {H J : AddSubgroup ℂ}
    (hJ : J ≤ H) (t : ℂ) (hB : ∀ b ∈ B, ∃ a ∈ A, ∃ z : H, b + t = a + (z : ℂ)) :
    cosetWalkRadii n B J ⊆ cosetWalkRadii n A H := by
  rintro r ⟨p, x, c, hinf, hcover, hcenter, hactive, hstep⟩
  refine ⟨p + t, fun i ↦ x i + t, c, ?_, ?_, hcenter, ?_, ?_⟩
  · rw [range_comp' (· + t) x]
    exact hinf.image (fun _ _ _ _ he ↦ add_right_cancel he)
  · intro i
    obtain ⟨b, hb, z, hz⟩ := hcover i
    obtain ⟨a, ha, w, hw⟩ := hB b hb
    refine ⟨a, ha, w + ⟨z, hJ z.2⟩, ?_⟩
    change x i + t = a + ((w : ℂ) + (z : ℂ))
    rw [hz, add_right_comm, hw, add_assoc]
  · simpa only [dist_add_right] using hactive
  · simpa only [add_sub_add_right_eq_sub] using hstep

open CosetWalk in
private theorem not_movable_of_line_walk {n : ℕ} (hn : n ≠ 0) {w : ℂ} (hw : w ≠ 0)
    (B : Finset ℂ) {J : AddSubgroup ℂ} (k : J →+ ℤ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : J | |k z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hshift : HasLineShifts w k) (hB : ∀ b ∈ B, b ∈ twiceRotationRing n)
    (hJ : J ≤ twiceRotationRing n) {r : ℝ} (hmin : r ∈ lowerBounds (cosetWalkRadii n B J))
    {p : ℂ} (v : ℕ → Vertex B J)
    (hactive : ∀ i, dist p (center (v i)) ≤ r)
    (hstep : ∀ i, Adj n (v i) (v (i + 1)))
    (hhigh : ¬ BddAbove (range fun i ↦ k (v i).2.1)) :
    ¬ ∃ d : ℝ, Movable ((fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ))
      (p / w).im (r / ‖w‖) d := by
  let G := stripGraph hn B k hproper
  let G' := G.divCenters w hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hT : G'.HasHorizontalTranslations := by
    intro x ε hε m
    obtain ⟨z, hz, hclose, hm⟩ := hshift x ε hε m
    exact ⟨(translation hn B k hproper z).divCenters w hw, hz, hclose, hm⟩
  have hactive' (i : ℕ) : G'.Active (p / w) (r / ‖w‖) (v i) := by
    apply (G.active_divCenters_iff hw _ _ _).2
    rw [div_mul_cancel₀ _ hw, div_mul_cancel₀ _ hwpos.ne']
    exact hactive i
  have hreach : G'.ReachesUnbounded (p / w) (r / ‖w‖) (v 0) :=
    G'.reachesUnbounded_of_walk v hactive' hstep hhigh
  have hsubset : range G'.center ⊆ (fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨center u, add_mem (hB _ u.1.2) (hJ u.2.1.2), rfl⟩
  rintro ⟨d, hd⟩
  have hp : linePoint (p / w).re (p / w).im = p / w := re_add_im _
  obtain ⟨s, hs, x, u, hu⟩ :=
    G'.exists_lt_reachesUnbounded_of_movable hT (hd.mono hsubset) ⟨_, v 0, hp ▸ hreach⟩
  exact ((lt_div_iff₀ hwpos).1 hs).not_ge (hmin
    (mem_cosetWalkRadii_of_reachesUnbounded rfl hu (x * w)
      fun v ↦ (G.active_divCenters_iff hw x s v).1))

open CosetWalk in
/-- At the least radius for a prescribed cover by cosets of a nondense subgroup with a
proper height, some rescaled phase line has no common transverse direction of movement. -/
theorem exists_not_movable_of_isLeast_cosetWalkRadii {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : ¬ Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : IsLeast (cosetWalkRadii n A H) r) :
    ∃ w ∈ twiceRotationRing n, w ≠ 0 ∧ ∃ y : ℝ,
      ¬ ∃ d : ℝ, Movable ((fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ))
        y (r / ‖w‖) d := by
  classical
  obtain ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩ := hr.1
  let a' (i : ℕ) := a i - a 0
  let p' := p - a 0
  have ha' (i : ℕ) : a' i ∈ twiceRotationRing n :=
    sub_first_mem_twiceRotationRing hn hcenter hstep i
  have hinf' : (range a').Infinite := by
    rw [show range a' = (fun z : ℂ ↦ z - a 0) '' range a from range_comp' (· - a 0) a]
    exact hinf.image sub_left_injective.injOn
  have hactive' (i : ℕ) : dist p' (a' i) ≤ r := by
    simpa only [a', p', dist_eq_norm, sub_sub_sub_cancel_right] using hactive i
  have hbounded : Bornology.IsBounded (range a') :=
    isBounded_closedBall.subset (by
      rintro _ ⟨i, rfl⟩
      exact mem_closedBall.2 (by rw [dist_comm]; exact hactive' i))
  let A' := A.image (fun z : ℂ ↦ z - a 0)
  have hcoset' (x : ℂ) (hx : x ∈ range a') : ∃ b ∈ A', ∃ z : H, x = b + (z : ℂ) := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨b, hb, z, hz⟩ := hcoset i
    refine ⟨b - a 0, Finset.mem_image_of_mem _ hb, z, ?_⟩
    dsimp only [a']
    rw [hz, add_sub_right_comm]
  obtain ⟨w, B, J, k, hw, hwD, hBS, hJ, hJH, _, hcover, hproper', hshift⟩ :=
    exists_line_cosets_of_not_dense_subset h hproper hdense hinf' hbounded
      (D := twiceRotationRing n) (by rintro _ ⟨i, rfl⟩; exact ha' i) A' hcoset'
  have hB (b : ℂ) (hb : b ∈ B) : b ∈ twiceRotationRing n := by
    obtain ⟨i, rfl⟩ := hBS b hb
    exact ha' i
  have hmin : r ∈ lowerBounds (cosetWalkRadii n B J) := by
    intro s hs
    refine hr.2 (cosetWalkRadii_subset_of_translate hJH (a 0) ?_ hs)
    intro b hb
    obtain ⟨i, rfl⟩ := hBS b hb
    simpa only [a', sub_add_cancel] using hcoset i
  choose b hb z hz using fun i ↦ hcover (a' i) (mem_range_self i)
  let v (i : ℕ) : Vertex B J := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a' i := (hz i).symm
  have hvactive (i : ℕ) : dist p' (center (v i)) ≤ r := by
    rw [hv]
    exact hactive' i
  have hvstep (i : ℕ) : Adj n (v i) (v (i + 1)) := by
    simpa only [Adj, hv, a', sub_sub_sub_cancel_right] using hstep i
  refine ⟨w, hwD, hw, (p' / w).im, ?_⟩
  by_cases hhigh : BddAbove (range fun i ↦ k (z i))
  · have hvinf : (range fun i ↦ center (v i)).Infinite := by simpa only [hv] using hinf'
    exact not_movable_of_line_walk hn hw B (-k) (fun L R ↦ by simpa using hproper' L R)
      hshift.neg hB hJ hmin v hvactive hvstep
      (not_bddAbove_neg_height_of_walk k hproper' v hvinf hvactive hhigh)
  · exact not_movable_of_line_walk hn hw B k hproper' hshift hB hJ hmin v hvactive hvstep hhigh

open CosetWalk in
/-- A nondense coset cover for an infinite switch walk at the critical radius yields a
rescaling and a horizontal phase line with no common transverse direction of movement. -/
theorem exists_not_movable_of_not_dense_coset_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hdense : ¬ Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ w ∈ twiceRotationRing n, w ≠ 0 ∧ ∃ y : ℝ,
      ¬ ∃ d : ℝ, Movable ((fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ))
        y (criticalRadius n / ‖w‖) d :=
  exists_not_movable_of_isLeast_cosetWalkRadii hn h hdense hproper
    (isLeast_cosetWalkRadii_of_mem_criticalRadius hn h hproper
      (A := A) ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩)

open CosetWalk in
/-- An obstruction to moving a phase line for the rescaled doubled rotation ring forces
the original radius to be algebraic. -/
theorem isAlgebraic_radius_of_not_movable_twiceRotationRing {n : ℕ} {r y : ℝ} {w : ℂ}
    (hwD : w ∈ twiceRotationRing n) (hw : w ≠ 0)
    (hy : ¬ ∃ d : ℝ, Movable ((fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ))
      y (r / ‖w‖) d) : IsAlgebraic ℚ r := by
  have hwK := mem_cyclotomicField_of_mem_twiceRotationRing hwD
  have hr : IsAlgebraic ℚ (r / ‖w‖) := by
    by_contra hr
    refine hy (exists_movable_of_not_isAlgebraic ?_ hr y)
    rintro _ ⟨z, hz, rfl⟩
    exact isAlgebraic_of_mem_cyclotomicField
      ((cyclotomicField n).div_mem (mem_cyclotomicField_of_mem_twiceRotationRing hz) hwK)
  have hnorm : IsAlgebraic ℚ ‖w‖ := by
    rw [← dist_zero_right]
    exact isAlgebraic_dist (isAlgebraic_of_mem_cyclotomicField hwK) isAlgebraic_zero
  simpa only [div_mul_cancel₀ _ (norm_pos_iff.2 hw).ne'] using hr.mul hnorm

/-- The least radius of an infinite-range walk in a prescribed finite set of cosets
is algebraic when the subgroup has a proper integer height. -/
theorem isAlgebraic_of_isLeast_cosetWalkRadii {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : IsLeast (cosetWalkRadii n A H) r) : IsAlgebraic ℚ r := by
  by_cases hdense : Dense (H : Set ℂ)
  · obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
      exists_three_contacts_of_isLeast_cosetWalkRadii hn h hdense hproper hr
    exact CosetWalk.isAlgebraic_radius_of_rotation_contacts hb hd hb₀ hd₀ hbd hq hqb hqd
  obtain ⟨w, hwD, hw, y, hy⟩ :=
    exists_not_movable_of_isLeast_cosetWalkRadii hn h hdense hproper hr
  exact isAlgebraic_radius_of_not_movable_twiceRotationRing hwD hw hy

/-- An infinite normalized switch walk at the critical radius forces algebraicity when a
finite union of cosets of a subgroup with a proper integer height covers its centres. -/
theorem isAlgebraic_criticalRadius_of_finite_coset_cover {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsAlgebraic ℚ (criticalRadius n) :=
  isAlgebraic_of_isLeast_cosetWalkRadii hn h hproper
    (isLeast_cosetWalkRadii_of_mem_criticalRadius hn h hproper
      (A := A) ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩)

end TDCSG.CriticalRadius
