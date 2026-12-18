/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.WallLowerLocal

/-! # Quadratic length lower bound for fivefold barriers -/

@[expose] public noncomputable section

open Metric Set MeasureTheory TDCSG.Suspension
open TDCSG.CriticalRadius
open scoped ENNReal

namespace TDCSG.ThinWall

local notation "R" => criticalRadius 5
local notation "A" => (1 + ‖fiveChord.dir‖)
local notation "bad" D => ⋃ u ∈ chordPrefixes, badShift D u

variable {r : ℝ} {x : ℂ} {D : Set ℂ}

/-- Each separated unit ball of shifts accounts for two units of length,
with one possible contribution per prefix to the multiplicity. -/
theorem packing_length_bound {ι : Type*} (s : Finset ι) (z : ι → ℂ) (T : Set ℂ)
    (hc : IsClosed D) (hcover : ∀ i ∈ s, closedBall (z i) 1 ⊆ bad D)
    (hsep : (s : Set ι).Pairwise fun i j ↦ 2 * A < dist (z i) (z j))
    (hT : ∀ i ∈ s, ∀ u ∈ chordPrefixes, closedBall (globalWord 5 u (z i)) A ⊆ T) :
    (s.card : ℝ≥0∞) * 2 ≤ (chordPrefixes.card : ℝ≥0∞) * μH[1] (D ∩ T) := by
  let E (i : ι) (u : List Letter) := D ∩ closedBall (globalWord 5 u (z i)) A
  have hlocal (i : ι) (hi : i ∈ s) : 2 ≤ ∑ u ∈ chordPrefixes, μH[1] (E i u) := by
    simpa [E] using diameter_le_sum_prefix_lengths (hcover i hi)
  have hsum (u : List Letter) (hu : u ∈ chordPrefixes) :
      ∑ i ∈ s, μH[1] (E i u) ≤ μH[1] (D ∩ T) := by
    have hd : (s : Set ι).PairwiseDisjoint (fun i ↦ E i u) := by
      intro i hi j hj hij
      apply Disjoint.mono inter_subset_right inter_subset_right
      apply closedBall_disjoint_closedBall
      rw [(isometry_five_word u).dist_eq, ← two_mul]
      exact hsep hi hj hij
    rw [← measure_biUnion_finset hd (fun i _ ↦ (hc.inter isClosed_closedBall).measurableSet)]
    exact measure_mono (iUnion₂_subset fun i hi ↦ inter_subset_inter_right _ (hT i hi u hu))
  calc
    _ = ∑ _i ∈ s, (2 : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ∑ u ∈ chordPrefixes, μH[1] (E i u) :=
      Finset.sum_le_sum hlocal
    _ = ∑ u ∈ chordPrefixes, ∑ i ∈ s, μH[1] (E i u) := Finset.sum_comm
    _ ≤ ∑ _u ∈ chordPrefixes, μH[1] (D ∩ T) := Finset.sum_le_sum hsum
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private def grid (L : ℝ) {n : ℕ} (i : Fin n × Fin n) : ℂ :=
  ⟨L * i.1.val, L * i.2.val⟩

private lemma norm_grid_le {L : ℝ} (hL : 0 ≤ L) {n : ℕ} (i : Fin n × Fin n) :
    ‖grid L i‖ ≤ 2 * L * n := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h (j : Fin n) : L * (j.val : ℝ) ≤ L * n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) hL
  change |L * (i.1.val : ℝ)| + |L * (i.2.val : ℝ)| ≤ _
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), two_mul, add_mul]
  exact add_le_add (h i.1) (h i.2)

private lemma one_le_abs_sub {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    rw [abs_sub_comm]
    exact (le_abs_self _).trans' (by linarith only [hle])
  · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
    exact (le_abs_self _).trans' (by linarith only [hle])

private lemma grid_dist_ge {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    {i j : Fin n × Fin n} (hij : i ≠ j) : L ≤ dist (grid L i) (grid L j) := by
  have hc {a b : Fin n} (hne : a ≠ b) : L ≤ |L * (a.val : ℝ) - L * (b.val : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hL]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_abs_sub (fun h ↦ hne (Fin.ext h))) hL
  rw [dist_eq_norm]
  by_cases h : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun he ↦ hij (Prod.ext h he)
    exact (hc h').trans (by simpa only [Complex.sub_im, grid] using
      Complex.abs_im_le_norm (grid L i - grid L j))
  · exact (hc h).trans (by simpa only [Complex.sub_re, grid] using
      Complex.abs_re_le_norm (grid L i - grid L j))

private def prefixDisplacement : ℝ := ∑ u ∈ chordPrefixes, ‖globalWord 5 u 0‖

private lemma prefixDisplacement_nonneg : 0 ≤ prefixDisplacement :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_prefix_le (u : List Letter) (hu : u ∈ chordPrefixes) (z : ℂ) :
    ‖globalWord 5 u z‖ ≤ ‖z‖ + prefixDisplacement := by
  rw [← dist_zero_right, ← dist_zero_right z]
  refine (dist_triangle _ (globalWord 5 u 0) _).trans (add_le_add ?_ ?_)
  · rw [(isometry_five_word u).dist_eq]
  · rw [dist_zero_right]
    exact Finset.single_le_sum (fun w _ ↦ norm_nonneg (globalWord 5 w 0)) hu

/-- For all sufficiently large radii, every closed barrier that leaves finite
components in a prescribed infinite fivefold orbit has quadratic length in
the disk containing both active disks. -/
theorem quadratic_length_bound :
    ∃ c > (0 : ℝ), ∃ R₀ > R, ∀ r ≥ R₀, ∀ x : ℂ,
      (orbit 5 5 r r x).Infinite → ∀ D : Set ℂ, IsClosed D →
        (∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite) →
        ENNReal.ofReal (c * r ^ 2) ≤ μH[1] (D ∩ closedBall 0 (r + 1)) := by
  let L : ℝ := 3 * A
  let P : ℝ := chordPrefixes.card + 1
  let R₀ := max (8 * L) (2 * (R + 1 + A + prefixDisplacement))
  have hA : 0 < A := by positivity
  have hL : 0 < L := by positivity
  have hP : 0 < P := by positivity
  have hR₀ : R < R₀ := by
    have hh := le_max_right (8 * L) (2 * (R + 1 + A + prefixDisplacement))
    linarith [fiveChord.radius_pos, prefixDisplacement_nonneg]
  refine ⟨2 / (8 * L) ^ 2 / P, by positivity, R₀, hR₀, ?_⟩
  intro r hr x hx D hc hf
  have hrR : R < r := hR₀.trans_le hr
  have hrL : 8 * L ≤ r := (le_max_left _ _).trans hr
  have hr' : 2 * (R + 1 + A + prefixDisplacement) ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ 8 * L).trans hrL
  let n := ⌊r / (4 * L)⌋₊
  have hgrid : 2 * L * n ≤ r / 2 := by
    have h := Nat.floor_le (show 0 ≤ r / (4 * L) by positivity)
    have hn := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp h
    linarith only [hn]
  have hgrid' : r / (8 * L) ≤ n := by
    have hn := Nat.lt_floor_add_one (r / (4 * L))
    change r / (4 * L) < (n : ℝ) + 1 at hn
    have hn' := (div_lt_iff₀ (show 0 < 4 * L by positivity)).mp hn
    apply (div_le_iff₀ (show 0 < 8 * L by positivity)).mpr
    linarith only [hn', hrL]
  have hz (i : Fin n × Fin n) : ‖grid L i‖ ≤ r / 2 :=
    (norm_grid_le hL.le i).trans hgrid
  have hm := packing_length_bound (Finset.univ : Finset (Fin n × Fin n)) (grid L)
    (closedBall 0 (r + 1)) hc ?_ ?_ ?_
  · have hmult : ENNReal.ofReal (2 * (n : ℝ) ^ 2) ≤
        ENNReal.ofReal P * μH[1] (D ∩ closedBall 0 (r + 1)) := by
      have hp : (chordPrefixes.card : ℝ≥0∞) ≤ ENNReal.ofReal P := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      have he : ENNReal.ofReal (2 * (n : ℝ) ^ 2) =
          ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ≥0∞) * 2 := by
        simp [ENNReal.ofReal_mul, Finset.card_univ, Fintype.card_prod, pow_two, mul_comm]
      exact he.trans_le (hm.trans (mul_le_mul_left hp _))
    apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal P)
      (by positivity) ENNReal.ofReal_ne_top).mp
    calc
      _ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_mul (show 0 ≤ P from hP.le)]
        apply ENNReal.ofReal_le_ofReal
        have hs := pow_le_pow_left₀ (show 0 ≤ r / (8 * L) by positivity) hgrid' 2
        have he : P * (2 / (8 * L) ^ 2 / P * r ^ 2) = 2 * (r / (8 * L)) ^ 2 := by
          field_simp
        rw [he]
        exact mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ _ := hmult
  · intro i _ y hy
    apply closedBall_subset_badShifts hrR hx hc hf
    rw [mem_closedBall, dist_zero_right]
    have hd := dist_triangle y (grid L i) 0
    rw [dist_zero_right, dist_zero_right (grid L i)] at hd
    linarith only [hd, mem_closedBall.mp hy, hz i, hr', hA, prefixDisplacement_nonneg]
  · intro i _ j _ hij
    exact (show 2 * A < L by dsimp [L]; linarith only [hA]).trans_le (grid_dist_ge hL.le hij)
  · intro i _ u hu y hy
    rw [mem_closedBall, dist_zero_right]
    have hd := dist_triangle y (globalWord 5 u (grid L i)) 0
    rw [dist_zero_right, dist_zero_right (globalWord 5 u (grid L i))] at hd
    linarith only [hd, mem_closedBall.mp hy, norm_prefix_le u hu (grid L i), hz i,
      hr', fiveChord.radius_pos]

end TDCSG.ThinWall
