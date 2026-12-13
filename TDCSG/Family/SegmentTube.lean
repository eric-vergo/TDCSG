/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameEndpoints
import Mathlib.Algebra.Order.Round
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# A tube of translation endpoints

When every point of a segment admits arbitrarily small independent frame shifts, increasing
the radius by a positive amount makes translation endpoints dense throughout the corresponding
open neighborhood of the segment. Locally, follow a straight line in the coordinates of two
small shifts. Overlapping open boxes of radius one around lattice points allow the two shifts
to be applied one at a time, even when both coordinates change together.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

private theorem abs_sub_lt_two_of_overlap {i k : ℤ} {t : ℝ}
    (hi : |t - i| < 1) (hk : |t - k| < 1) : |k - i| < 2 := by
  have h : |(k : ℝ) - i| < 2 := by
    rw [abs_sub_comm] at hk
    linarith [abs_sub_le (k : ℝ) t i]
  exact_mod_cast h

/-- If a property propagates between neighbors along a line of boxes, it holds at a
lattice point in the final box. -/
private theorem exists_near_lattice_point (A B : ℝ) (P : ℤ → ℤ → Prop) (h₀ : P 0 0)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : ℤ, |t * A - i| < 1 → |t * B - j| < 1 →
      P i j → ∀ k l : ℤ, |k - i| < 2 → |l - j| < 2 → P k l) :
    ∃ i j : ℤ, |A - i| < 1 ∧ |B - j| < 1 ∧ P i j := by
  let U (Q : ℤ → ℤ → Prop) := {t : ℝ | ∃ i j : ℤ,
    |t * A - i| < 1 ∧ |t * B - j| < 1 ∧ Q i j}
  have hopen (Q : ℤ → ℤ → Prop) : IsOpen (U Q) := by
    apply isOpen_iff_forall_mem_open.2
    rintro t ⟨i, j, hi, hj, h⟩
    refine ⟨{s : ℝ | |s * A - i| < 1} ∩ {s : ℝ | |s * B - j| < 1},
      fun s hs ↦ ⟨i, j, hs.1, hs.2, h⟩, ?_, hi, hj⟩
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)
  let Q (i j : ℤ) := ¬ P i j
  have hcover (t : ℝ) : t ∈ U P ∪ U Q := by
    have hr (s : ℝ) : |s - round s| < 1 := (abs_sub_round s).trans_lt (by norm_num)
    by_cases h : P (round (t * A)) (round (t * B))
    · exact .inl ⟨_, _, hr _, hr _, h⟩
    · exact .inr ⟨_, _, hr _, hr _, h⟩
  have hstart : (0 : ℝ) ∈ U P := ⟨0, 0, by simp, by simp, h₀⟩
  have hend : (1 : ℝ) ∈ U P := by
    by_contra h
    obtain ⟨t, ht, ⟨i, j, hi, hj, hij⟩, k, l, hk, hl, hkl⟩ :=
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _ (hopen P) (hopen Q)
        (fun t _ ↦ hcover t) ⟨0, left_mem_Icc.2 zero_le_one, hstart⟩
        ⟨1, right_mem_Icc.2 zero_le_one, (hcover 1).resolve_left h⟩
    exact hkl (hstep t ht i j hi hj hij k l (abs_sub_lt_two_of_overlap hi hk)
      (abs_sub_lt_two_of_overlap hj hl))
  simpa only [U, mem_ofPred_eq, one_mul] using hend

private theorem add_mem_frameEndpoints_of_frameShift {n : ℕ} {R S : ℝ} {p x b u : ℂ}
    (hu : FrameShift n R x u) (hb : b ∈ frameEndpoints n S p 1)
    (hmargin : ‖b - x‖ + ‖u‖ ≤ S - R) : b + u ∈ frameEndpoints n S p 1 := by
  obtain ⟨w, hw, hw'⟩ := hb
  obtain ⟨v, hv⟩ := exists_wordFace_of_frameShift (v := b - x) (w := 0)
    (r := S) hu (by rw [norm_zero]; linarith)
  refine ⟨w ++ v, (wordValid_append_iff _ _ _).2 ⟨hw, ?_⟩, fun z ↦ ?_⟩
  · simpa only [hw', sub_self, mul_zero, zero_add, add_sub_cancel] using hv.first
  · rw [globalWord_append, hv.translate, hw', add_assoc]

private theorem frameShift_unit_step {n : ℕ} {R : ℝ} {x u : ℂ} (hu : FrameShift n R x u)
    {d : ℤ} (hd : |d| < 2) :
    FrameShift n R x ((d : ℝ) • u) ∧ ‖(d : ℝ) • u‖ ≤ ‖u‖ := by
  rw [abs_lt] at hd
  have : d = 0 ∨ d = 1 ∨ d = -1 := by omega
  rcases this with rfl | rfl | rfl
  · simpa using And.intro (FrameShift.zero n R x) (norm_nonneg u)
  · simpa using hu
  · simpa using hu.neg

private theorem lattice_error_le {d u v : ℂ} {A B t : ℝ} (hd : d = A • u + B • v)
    {i j : ℤ} (hi : |t * A - i| < 1) (hj : |t * B - j| < 1) :
    ‖t • d - ((i : ℝ) • u + (j : ℝ) • v)‖ ≤ ‖u‖ + ‖v‖ := by
  rw [hd, smul_add, smul_smul, smul_smul, add_sub_add_comm, ← sub_smul, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hi.le)
    (mul_le_of_le_one_left (norm_nonneg _) hj.le)

private theorem exists_frameEndpoint_near {n : ℕ} {R S : ℝ} {p x a y u v : ℂ}
    (ha : a ∈ frameEndpoints n S p 1) (hu : FrameShift n R x u) (hv : FrameShift n R x v)
    (hdet : determinant u v ≠ 0)
    (hgap : ‖a - x‖ + ‖y - a‖ + 2 * (‖u‖ + ‖v‖) ≤ S - R) :
    ∃ b ∈ frameEndpoints n S p 1, dist y b ≤ ‖u‖ + ‖v‖ := by
  let A := determinant (y - a) v / determinant u v
  let B := determinant u (y - a) / determinant u v
  have hcoord : y - a = A • u + B • v := eq_smul_add_smul_of_determinant_ne_zero hdet
  let b (i j : ℤ) := a + ((i : ℝ) • u + (j : ℝ) • v)
  let P (i j : ℤ) := b i j ∈ frameEndpoints n S p 1
  have h₀ : P 0 0 := by simpa only [P, b, Int.cast_zero, zero_smul, add_zero] using ha
  have hstep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i j : ℤ)
      (hi : |t * A - i| < 1) (hj : |t * B - j| < 1) (hij : P i j)
      (k l : ℤ) (hk : |k - i| < 2) (hl : |l - j| < 2) : P k l := by
    have hb : ‖b i j - x‖ + ‖u‖ + ‖v‖ ≤ S - R := by
      have herr := lattice_error_le hcoord hi hj
      have ht' : ‖t • (y - a)‖ ≤ ‖y - a‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have he : b i j - x = (a - x + t • (y - a)) -
          (t • (y - a) - ((i : ℝ) • u + (j : ℝ) • v)) := by
        dsimp only [b]
        abel
      rw [he]
      linarith only [hgap, ht', herr, norm_add_le (a - x) (t • (y - a)),
        norm_sub_le (a - x + t • (y - a)) (t • (y - a) - ((i : ℝ) • u + (j : ℝ) • v))]
    obtain ⟨hku, hku'⟩ := frameShift_unit_step hu hk
    obtain ⟨hlv, hlv'⟩ := frameShift_unit_step hv hl
    have hfirst := add_mem_frameEndpoints_of_frameShift hku
      (show b i j ∈ frameEndpoints n S p 1 from hij) (by linarith [norm_nonneg v])
    have he : b k l = b i j + ((k - i : ℤ) : ℝ) • u + ((l - j : ℤ) : ℝ) • v := by
      dsimp only [b]
      rw [Int.cast_sub, Int.cast_sub, sub_smul, sub_smul]
      abel
    change b k l ∈ frameEndpoints n S p 1
    rw [he]
    refine add_mem_frameEndpoints_of_frameShift hlv hfirst ?_
    rw [add_sub_right_comm]
    linarith only [hb, hku', hlv', norm_add_le (b i j - x) (((k - i : ℤ) : ℝ) • u)]
  obtain ⟨i, j, hi, hj, hij⟩ := exists_near_lattice_point A B P h₀ hstep
  refine ⟨b i j, hij, ?_⟩
  rw [dist_eq_norm]
  dsimp only [b]
  rw [← sub_sub]
  simpa only [one_smul] using lattice_error_le (t := 1) (i := i) (j := j) hcoord
    (by rwa [one_mul]) (by rwa [one_mul])

/-- At a limit of translation endpoints, independent small shifts fill the ball given
by the increase in radius. -/
theorem HasSmallFrameBasis.ball_subset_closure_frameEndpoints {n : ℕ} {R S : ℝ} {p x : ℂ}
    (hx : HasSmallFrameBasis n R x) (hmem : x ∈ closure (frameEndpoints n S p 1)) :
    ball x (S - R) ⊆ closure (frameEndpoints n S p 1) := by
  intro y hy
  have hdist := mem_ball.1 hy
  let δ := (S - R - dist y x) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨a, ha, hax⟩ := Metric.mem_closure_iff.1 hmem δ hδ
  obtain ⟨u, v, hu, hv, huv, hdet⟩ := hx (min ε δ) (lt_min hε hδ)
  obtain ⟨hε', hδ'⟩ := lt_min_iff.1 huv
  have hgap : ‖a - x‖ + ‖y - a‖ + 2 * (‖u‖ + ‖v‖) ≤ S - R := by
    rw [← dist_eq_norm, dist_comm a, ← dist_eq_norm]
    dsimp only [δ] at hax hδ'
    linarith only [hax, hδ', dist_triangle y x a]
  obtain ⟨b, hb, hby⟩ := exists_frameEndpoint_near ha hu hv hdet hgap
  exact ⟨b, hb, hby.trans_lt hε'⟩

/-- Translation endpoints from any one seed are dense in the open tube around a
preconnected set of seeds admitting arbitrarily small independent shifts. -/
theorem ball_subset_closure_frameEndpoints_of_isPreconnected {n : ℕ} {R S : ℝ}
    {p : ℂ} {I : Set ℂ} (hRS : R < S) (hI : IsPreconnected I) (hp : p ∈ I)
    (h : ∀ x ∈ I, HasSmallFrameBasis n R x) :
    ∀ x ∈ I, ball x (S - R) ⊆ closure (frameEndpoints n S p 1) := by
  let E := frameEndpoints n S p 1
  have hint (x : ℂ) (hx : x ∈ I) (hx' : x ∈ closure E) : x ∈ interior (closure E) :=
    mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2
      ⟨S - R, sub_pos.2 hRS, (h x hx).ball_subset_closure_frameEndpoints hx'⟩)
  have hbase : p ∈ E := ⟨[], trivial, fun z ↦ by simp [globalWord]⟩
  have hsub : I ⊆ interior (closure E) := by
    refine hI.subset_of_closure_inter_subset isOpen_interior
      ⟨p, hp, hint p hp (subset_closure hbase)⟩ ?_
    rintro x ⟨hx, hx'⟩
    exact hint x hx' (closure_minimal interior_subset isClosed_closure hx)
  exact fun x hx ↦ (h x hx).ball_subset_closure_frameEndpoints (interior_subset (hsub hx))

/-- Translation endpoints from the first endpoint are dense in a neighborhood of the
whole segment whenever every seed has arbitrarily small independent frame shifts. -/
theorem segment_subset_interior_closure_frameEndpoints {n : ℕ} {R S : ℝ} {p q : ℂ}
    (hRS : R < S) (h : ∀ x ∈ segment ℝ p q, HasSmallFrameBasis n R x) :
    segment ℝ p q ⊆ interior (closure (frameEndpoints n S p 1)) := by
  intro x hx
  exact mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨S - R, sub_pos.2 hRS,
    ball_subset_closure_frameEndpoints_of_isPreconnected hRS (convex_segment p q).isPreconnected
      (left_mem_segment ℝ p q) h x hx⟩)

end TDCSG.Family

end
