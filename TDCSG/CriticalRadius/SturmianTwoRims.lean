/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianStrict
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Sharpness of the two-contact bound at optimal placement

The same reversible excursion ends the true word and starts the false word.
A single backward step from the far endpoint uses only old endpoint tests.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.Sturmian

open Set Metric Continuation

variable {n : ℕ} {a : ℝ} {h : ℂ} {w : Bool → List Letter}

theorem convexOn_selectedCost
    (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h) :
    ConvexOn ℝ univ (fun y ↦ selectedCost n w a y h) := by
  have hn (y) : 0 ≤ selectedCost n w a y h :=
    le_max_of_le_left (le_max_of_le_left (wordCost_nonneg _ _ _))
  have hd (y p) (hp : p ∈ placementTests n w) : dist y p ≤ selectedCost n w a y h := by
    rw [dist_comm]
    exact mem_closedBall.mp ((selectedCost_le_iff_placementTests (hn y) hw).mp le_rfl hp)
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy u v hu hv huv
  apply (selectedCost_le_iff_placementTests
    (add_nonneg (smul_nonneg hu (hn x)) (smul_nonneg hv (hn y))) hw).mpr
  intro p hp
  rw [mem_closedBall, dist_comm]
  exact ((convexOn_dist p convex_univ).2 hx hy hu hv huv).trans
    (add_le_add (smul_le_smul_of_nonneg_left (hd x p hp) hu)
      (smul_le_smul_of_nonneg_left (hd y p hp) hv))

private theorem active_max {A D : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hA : ConvexOn ℝ univ A) (hD : Continuous D) (h₀ : A 0 < R)
    (he : max (A c) (D c) = R) (hl : ∀ y, R ≤ max (A y) (D y)) : D c = R := by
  refine ((le_max_right _ _).trans he.le).eq_or_lt.resolve_right fun hlt ↦ ?_
  have hm : IsLocalMin A c := by
    filter_upwards [hD.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
    exact ((le_max_left _ _).trans he.le).trans ((le_max_iff.mp (hl y)).resolve_right
      (not_le_of_gt hy))
  exact h₀.not_ge ((le_max_iff.mp he.ge).resolve_right hlt.not_ge |>.trans
    (IsMinOn.of_isLocalMin_of_convex_univ hm hA 0))

namespace Seam

/-- Follow the second translation, then undo the first. -/
def step (w : Bool → List Letter) : List Letter :=
  w true ++ (w false).reverse.map Family.inverseLetter

/-- Travel backwards in increments of the segment length. -/
def path (w : Bool → List Letter) (k : ℕ) : List Letter :=
  (List.replicate k (step w)).flatten

/-- Add an outward path and its exact reversal on each side of the wrap. -/
def pair (w : Bool → List Letter) (k : ℕ) : Bool → List Letter :=
  let u := path w k ++ (path w k).reverse.map Family.inverseLetter
  fun b ↦ if b then w true ++ u else u ++ w false

private theorem append_cost (n : ℕ) (u v : List Letter) (y : ℂ) :
    wordCost n (u ++ v) y = max (wordCost n u y) (wordCost n v (globalWord n u y)) := by
  simp only [wordCost, System.price_append, run_disks]

private theorem reverse_cost (n : ℕ) (u : List Letter) (y : ℂ) :
    wordCost n (u.reverse.map Family.inverseLetter) (globalWord n u y) = wordCost n u y := by
  rw [← run_disks]
  exact (disks n).price_reverse u y

theorem global_pair (n : ℕ) (w : Bool → List Letter) (k : ℕ) (b : Bool) (y : ℂ) :
    globalWord n (pair w k b) y = globalWord n (w b) y := by
  cases b <;> simp only [pair, Bool.false_eq_true, ↓reduceIte,
    Family.globalWord_append, Family.globalWord_reverse_inverse]

private theorem cost_false (n : ℕ) (w : Bool → List Letter) (k : ℕ) (y : ℂ) :
    wordCost n (pair w k false) y = max (wordCost n (path w k) y) (wordCost n (w false) y) := by
  simp only [pair, Bool.false_eq_true, ↓reduceIte, max_self, append_cost, reverse_cost,
    Family.globalWord_append, Family.globalWord_reverse_inverse]

private theorem cost_true (n : ℕ) (w : Bool → List Letter) (k : ℕ) (y : ℂ) :
    wordCost n (pair w k true) y =
      max (wordCost n (w true) y) (wordCost n (path w k) (globalWord n (w true) y)) := by
  simp only [pair, ↓reduceIte, max_self, append_cost, reverse_cost]

variable (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h)
include hw

private theorem wrap (c : ℂ) : globalWord n (w true) (c + (1 - a) • h) = c := by
  simp only [hw, ↓reduceIte, sub_smul, one_smul]
  abel

private theorem far (c : ℂ) :
    globalWord n (w true) (c + h) = globalWord n (w false) c := by
  simp only [hw, Bool.false_eq_true, ↓reduceIte, sub_smul, one_smul]
  abel

private theorem global_step (c : ℂ) : globalWord n (step w) c = c - h := by
  unfold step
  rw [Family.globalWord_append, show globalWord n (w true) c = globalWord n (w false) (c - h)
    by simpa using far hw (c - h), Family.globalWord_reverse_inverse]

private theorem path_bound (k : ℕ) (c : ℂ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    wordCost n (path w k) (c + t • h) ≤
      max (selectedCost n w a c h) (wordCost n (path w k) c) := by
  let R := max (selectedCost n w a c h) (wordCost n (path w k) c)
  have hr : 0 ≤ R := le_max_of_le_right (wordCost_nonneg _ _ _)
  have h₁ : wordCost n (path w k) (c + h) ≤ R := by
    cases k with
    | zero => exact hr
    | succ k =>
      have he : path w (k + 1) = step w ++ path w k := by simp [path, List.replicate_succ]
      rw [he, append_cost, global_step hw, add_sub_cancel_right]
      apply max_le
      · unfold step
        rw [append_cost, far hw, reverse_cost]
        exact le_max_of_le_left (max_le
          (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_left (le_max_left _ _)))
      · apply le_max_of_le_right
        rw [show path w (k + 1) = path w k ++ step w by
          simp [path, List.replicate_succ']]
        rw [append_cost]
        exact le_max_left _ _
  have h₀ : wordCost n (path w k) c ≤ R := le_max_right _ _
  rw [show c + t • h = (1 - t) • c + t • (c + h) by
    rw [sub_smul, one_smul, smul_add]; abel]
  exact (wordCost_le_iff hr).mpr (convex_wordValid n R (path w k)
    ((wordCost_le_iff hr).mp h₀) ((wordCost_le_iff hr).mp h₁)
    (sub_nonneg.mpr hu) ht (sub_add_cancel _ _))

/-- Among the new tests, only the excursion from the base can raise the cost. -/
theorem selectedCost_pair (hp : 0 < a) (ho : a < 1) (k : ℕ) (c : ℂ) :
    selectedCost n (pair w k) a c h =
      max (selectedCost n w a c h) (wordCost n (path w k) c) := by
  have h₁ := path_bound hw k c (1 - a) (sub_nonneg.mpr ho.le) (by linarith)
  have h₂ := path_bound hw k c a hp.le ho.le
  have e : globalWord n (w true) (c + h) = c + a • h := (far hw c).trans (hw false c)
  simp only [selectedCost, cost_false, cost_true, wrap hw, e] at *
  exact le_antisymm
    (max_le (max_le (max_le (le_max_right _ _) (by order)) (max_le h₁ (by order)))
      (max_le (max_le (by order) (le_max_right _ _)) (max_le (by order) h₂)))
    (by order)

/-- The first step and its last copy put a lower bound on the cost at every base. -/
theorem path_lower (hh : h ≠ 0) (k : ℕ) (c : ℂ) :
    k * ‖h‖ ≤ 2 * wordCost n (path w (k + 1)) c := by
  have hne : step w ≠ [] := by
    intro he
    have eq := global_step hw 0
    simp [he, globalWord, hh] at eq
  obtain ⟨l, u, hl⟩ := List.exists_cons_of_ne_nil hne
  have succ (i : ℕ) : path w (i + 1) = step w ++ path w i := by
    simp [path, List.replicate_succ]
  have first (y : ℂ) : dist y l.center ≤ wordCost n (step w) y := by
    rw [hl, wordCost_cons]
    exact le_max_left _ _
  have last (i : ℕ) (y : ℂ) :
      dist (y - (i : ℂ) * h) l.center ≤ wordCost n (path w (i + 1)) y := by
    induction i generalizing y with
    | zero =>
      rw [succ, append_cost]
      apply le_max_of_le_left
      simpa using first y
    | succ i ih =>
      rw [succ (i + 1), append_cost, global_step hw]
      apply le_max_of_le_right
      convert ih (y - h) using 2
      push_cast
      ring
  have hf : dist c l.center ≤ wordCost n (path w (k + 1)) c := by
    rw [succ, append_cost]
    exact le_max_of_le_left (first c)
  have bound := (dist_triangle_right _ _ _).trans (add_le_add hf (last k c))
  rwa [dist_self_sub_right, norm_mul, Complex.norm_natCast, ← two_mul] at bound

private theorem contacts (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    {k : ℕ} {R : ℝ} {c : ℂ}
    (H : Tracks n R (pair w k) (bit a (1 - a)) (fun i ↦ c + site h a (1 - a) i))
    (he : wordCost n (path w k) c = R) :
    ∀ i, wordCost n (pair w k (bit a (1 - a) i)) (c + site h a (1 - a) i) = R ↔ i ≤ 1 := by
  let f (i) := wordCost n (pair w k (bit a (1 - a) i)) (c + site h a (1 - a) i)
  have ub (i) : f i ≤ R := (wordCost_le_iff H.pos.le).mpr (H.1 i)
  have e₀ : Int.fract (1 - a + (0 : ℕ) * a) = 1 - a := by
    simpa using Int.fract_eq_self.mpr (show 0 ≤ 1 - a ∧ 1 - a < 1 by constructor <;> linarith)
  have e₁ : Int.fract (1 - a + (1 : ℕ) * a) = 0 := by simp
  have h₀ : f 0 = R := by
    refine le_antisymm (ub _) ?_
    unfold f site
    rw [(bit_eq_true hp ho _ _).mpr e₀.ge, e₀, cost_true, wrap hw, he]
    exact le_max_right _ _
  have h₁ : f 1 = R := by
    have hb : bit a (1 - a) 1 = false := by
      apply Bool.eq_false_iff.mpr
      rw [ne_eq, bit_eq_true hp ho, e₁]
      linarith
    refine le_antisymm (ub _) ?_
    unfold f site
    rw [hb, e₁, zero_smul, add_zero, cost_false, he]
    exact le_max_left _ _
  obtain ⟨j, hj⟩ := H.contacts hn ha hp ho
  intro i
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have := hj 0 h₀
    have := hj i hi
    omega
  · interval_cases i
    · exact h₀
    · exact h₁

/-- Repeating the excursion sufficiently often makes both consecutive words
use the full minimum radius at the wrap, even after optimizing the base. -/
theorem two_rims (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hh : h ≠ 0) (B : ℝ) :
    ∃ k : ℕ, ∃ R > B, IsAlgebraic ℚ R ∧ (R : ℂ) ^ 2 ∈ cyclotomicField n ∧
      IsLeast (range (fun y ↦ selectedCost n (pair w k) a y h)) R ∧
      (∀ x r, R ≤ r ↔ ∃ z, Tracks n r (pair w k) (bit a x) z) ∧
      ∃ c ∈ cyclotomicField n,
        Tracks n R (pair w k) (bit a (1 - a)) (fun i ↦ c + site h a (1 - a) i) ∧
        ∀ i, wordCost n (pair w k (bit a (1 - a) i)) (c + site h a (1 - a) i) = R ↔ i ≤ 1 := by
  have hd := norm_pos_iff.mpr hh
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max B (selectedCost n w a 0 h) / ‖h‖)
  let v := pair w (k + 1)
  have hv (b y) : globalWord n (v b) y = y + (if b then a - 1 else a) • h :=
    (global_pair n w _ b y).trans (hw b y)
  obtain ⟨c, hc, R, hR, hs, eq, hl, ht⟩ := minimum_tracks hn ha hp ho hh hv
  have e := (selectedCost_pair hw hp ho (k + 1) c).symm.trans eq
  have lower := (le_max_right _ _).trans e.le
  have large : max B (selectedCost n w a 0 h) < R := by
    linarith [(div_lt_iff₀ hd).mp hk, path_lower hw hh k c]
  have hr := (wordCost_nonneg _ _ _).trans lower
  refine ⟨k + 1, R, (max_lt_iff.mp large).1, hR, hs, hl, fun x r ↦
    ⟨fun hle ↦ (ht x r (hr.trans hle)).mp hle,
      fun ⟨z, hz⟩ ↦ (ht x r hz.pos.le).mpr ⟨z, hz⟩⟩, c, hc, ?_⟩
  have H : Tracks n R v (bit a (1 - a)) (fun i ↦ c + site h a (1 - a) i) :=
    (tracks_iff_selectedCost hn ha hp ho hr v _).mpr ⟨c, h, hh, hv, eq.le, fun _ ↦ rfl⟩
  refine ⟨H, contacts hw hn ha hp ho H ?_⟩
  exact active_max (convexOn_selectedCost hw) (lipschitzWith_wordCost _ _).continuous
    (max_lt_iff.mp large).2 e fun y ↦ (hl.2 ⟨y, rfl⟩).trans_eq
      (selectedCost_pair hw hp ho (k + 1) y)

end Seam

/-- Equivalent spellings can force exactly two rim-using words at the
attained placement minimum, with that minimum above any given bound. -/
theorem unbounded_two_rims (hn : n ≠ 0) (ha : Irrational a) (hp : 0 < a) (ho : a < 1)
    (hh : h ≠ 0) (hw : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • h)
    (B : ℝ) :
    ∃ v : Bool → List Letter, (∀ b y, globalWord n (v b) y = globalWord n (w b) y) ∧
      ∃ R > B, IsAlgebraic ℚ R ∧ IsLeast (range (fun y ↦ selectedCost n v a y h)) R ∧
      ∃ c : ℂ, Tracks n R v (bit a (1 - a)) (fun i ↦ c + site h a (1 - a) i) ∧
        ∀ i, wordCost n (v (bit a (1 - a) i)) (c + site h a (1 - a) i) = R ↔ i ≤ 1 := by
  obtain ⟨k, R, hB, hR, _, hl, _, c, _, H, he⟩ := Seam.two_rims hw hn ha hp ho hh B
  exact ⟨Seam.pair w k, Seam.global_pair n w k, R, hB, hR, hl, c, H, he⟩

end TDCSG.CriticalRadius.Sturmian
