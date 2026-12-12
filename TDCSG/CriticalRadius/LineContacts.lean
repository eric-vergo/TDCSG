/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicContacts
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Contacts along a horizontal line of phases

For algebraic centres and a transcendental radius, a single transverse direction works at
every phase on a fixed horizontal line. At each phase, a sufficiently small displacement in
this direction preserves the weak activity of a suitable nearby phase as strict activity.
-/

@[expose] public section

open Complex Filter Metric Polynomial Set
open scoped Polynomial Topology

namespace TDCSG.CriticalRadius

/-- The point with horizontal coordinate `x` and height `y`. -/
def linePoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] theorem linePoint_re (x y : ℝ) : (linePoint x y).re = x := by simp [linePoint]

@[simp] theorem linePoint_im (x y : ℝ) : (linePoint x y).im = y := by simp [linePoint]

/-- Subtracting a real shift from a line phase changes its horizontal coordinate. -/
theorem linePoint_sub_of_im_eq_zero (x y : ℝ) {z : ℂ} (hz : z.im = 0) :
    linePoint x y - z = linePoint (x - z.re) y := by
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hz]

/-- On the horizontal line at height `y`, each phase has at most two distinct contacts. If
two contacts lie on opposite sides, then `d` points toward their average height. -/
structure Movable (S : Set ℂ) (y r d : ℝ) : Prop where
  /-- A third contact must equal one of the two distinct contacts. -/
  eq_or_eq_of_contacts : ∀ (x : ℝ) ⦃a b c : ℂ⦄,
    a ∈ S → b ∈ S → c ∈ S → a ≠ b →
    dist (linePoint x y) a = r → dist (linePoint x y) b = r → dist (linePoint x y) c = r →
    c = a ∨ c = b
  /-- The direction toward the midpoint is common to all opposing contacts. -/
  opposing : ∀ (x : ℝ) ⦃a b : ℂ⦄, a ∈ S → b ∈ S → a.re < x → x < b.re →
    dist (linePoint x y) a = r → dist (linePoint x y) b = r → d * (a.im + b.im - 2 * y) > 0

/-- A direction of movement for a set of centres works for every subset. -/
theorem Movable.mono {S T : Set ℂ} {y r d : ℝ} (h : Movable T y r d) (hST : S ⊆ T) :
    Movable S y r d := by
  exact ⟨fun x _ _ _ ha hb hc ↦ h.eq_or_eq_of_contacts x (hST ha) (hST hb) (hST hc),
    fun x _ _ ha hb ↦ h.opposing x (hST ha) (hST hb)⟩

/-- The squared distance from a line phase in Cartesian coordinates. -/
theorem dist_linePoint_sq (x y : ℝ) (a : ℂ) :
    dist (linePoint x y) a ^ 2 = (x - a.re) ^ 2 + (y - a.im) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, linePoint_re, linePoint_im, pow_two]

/-- The horizontal coordinate parametrizes the line of phases isometrically. -/
theorem isometry_linePoint (y : ℝ) : Isometry (fun x : ℝ ↦ linePoint x y) := by
  refine isometry_iff_dist_eq.2 fun x z ↦ ?_
  rw [Real.dist_eq, ← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_linePoint_sq]
  simp

/-- The horizontal coordinate of the perpendicular bisector at height `y`. -/
noncomputable def bisectorRe (a b : ℂ) (y : ℝ) : ℝ :=
  (a.re + b.re) / 2 - (y - (a.im + b.im) / 2) * (a.im - b.im) / (a.re - b.re)

/-- If the centers have different real parts, equidistance fixes the horizontal coordinate. -/
theorem dist_eq_iff_eq_bisectorRe {x y : ℝ} {a b : ℂ} (hab : a.re ≠ b.re) :
    dist (linePoint x y) a = dist (linePoint x y) b ↔ x = bisectorRe a b y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq]
  unfold bisectorRe
  conv_rhs => rw [eq_sub_iff_add_eq, add_comm x, ← eq_sub_iff_add_eq,
    div_eq_iff (sub_ne_zero.2 hab)]
  constructor
  · intro h
    linear_combination -h / 2
  · intro h
    linear_combination -2 * h

/-- The squared distance from an equidistant phase to either centre is a quadratic in the
height of the phase. -/
theorem dist_linePoint_sq_of_eq_dist {x y : ℝ} {a b : ℂ} (hab : a.re ≠ b.re)
    (h : dist (linePoint x y) a = dist (linePoint x y) b) :
    dist (linePoint x y) a ^ 2 = dist a b ^ 2 / 4 +
      dist a b ^ 2 / (a.re - b.re) ^ 2 * (y - (a.im + b.im) / 2) ^ 2 := by
  rw [(dist_eq_iff_eq_bisectorRe hab).1 h, dist_linePoint_sq, bisectorRe]
  simp only [dist_eq_norm, Complex.sq_norm, normSq_apply, sub_re, sub_im]
  field_simp [sub_ne_zero.2 hab]
  ring

/-- Two contacts with different real parts determine the squared height difference between
the phase and their midpoint. -/
theorem sq_sub_midpoint_im_of_contacts {x y r : ℝ} {a b : ℂ} (hab : a.re ≠ b.re)
    (ha : dist (linePoint x y) a = r) (hb : dist (linePoint x y) b = r) :
    (y - (a.im + b.im) / 2) ^ 2 =
      (r ^ 2 - dist a b ^ 2 / 4) * (a.re - b.re) ^ 2 / dist a b ^ 2 := by
  have hne : a ≠ b := fun h ↦ hab (congrArg Complex.re h)
  have hquad := dist_linePoint_sq_of_eq_dist hab (ha.trans hb.symm)
  rw [ha] at hquad
  apply (eq_div_iff (pow_ne_zero _ (dist_ne_zero.2 hne))).2
  rw [hquad, add_sub_cancel_left]
  field_simp [sub_ne_zero.2 hab]

private theorem quadratic_midpoint_eq {y A B M C D N : ℝ} (hy : Transcendental ℚ y)
    (hA₀ : A ≠ 0) (hA : IsAlgebraic ℚ A) (hB : IsAlgebraic ℚ B) (hM : IsAlgebraic ℚ M)
    (hC : IsAlgebraic ℚ C) (hD : IsAlgebraic ℚ D) (hN : IsAlgebraic ℚ N)
    (h : B + A * (y - M) ^ 2 = D + C * (y - N) ^ 2) : M = N := by
  let K := algebraicClosure ℚ ℝ
  let P (a b m : K) : K[X] :=
    Polynomial.C a * X ^ 2 + Polynomial.C (-2 * a * m) * X + Polynomial.C (b + a * m ^ 2)
  have heval (a b m : K) : aeval y (P a b m) = (b : ℝ) + (a : ℝ) * (y - (m : ℝ)) ^ 2 := by
    simp [P, show ((2 : K) : ℝ) = 2 from rfl]
    ring
  have hcoeff₂ (a b m : K) : (P a b m).coeff 2 = a := by
    dsimp only [P]
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    simp
  have hcoeff₁ (a b m : K) : (P a b m).coeff 1 = -2 * a * m := by
    dsimp only [P]
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    simp
  let a : K := ⟨A, mem_algebraicClosure_iff.2 hA⟩
  let b : K := ⟨B, mem_algebraicClosure_iff.2 hB⟩
  let m : K := ⟨M, mem_algebraicClosure_iff.2 hM⟩
  let c : K := ⟨C, mem_algebraicClosure_iff.2 hC⟩
  let d : K := ⟨D, mem_algebraicClosure_iff.2 hD⟩
  let n : K := ⟨N, mem_algebraicClosure_iff.2 hN⟩
  have hP : P a b m = P c d n := (transcendental_iff_injective.1 hy.algebraicClosure) (by
    rw [heval, heval]
    exact h)
  have hac : a = c := by
    simpa only [hcoeff₂] using congrArg (fun p ↦ p.coeff 2) hP
  have hmn : -2 * a * m = -2 * a * n := by
    rw [← hac] at hP
    simpa only [hcoeff₁] using congrArg (fun p ↦ p.coeff 1) hP
  have ha₀ : a ≠ 0 := fun e ↦ hA₀ (congrArg Subtype.val e)
  exact congrArg Subtype.val (mul_left_cancel₀ (mul_ne_zero (by norm_num) ha₀) hmn)

/-- A transcendental radius and algebraic centres admit a common transverse direction at
every phase of a horizontal line. -/
theorem exists_movable_of_not_isAlgebraic {S : Set ℂ} {r : ℝ}
    (hS : ∀ a ∈ S, IsAlgebraic ℚ a) (hr : ¬ IsAlgebraic ℚ r) (y : ℝ) :
    ∃ d, Movable S y r d := by
  have hcontacts (x : ℝ) {a b c : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hab : a ≠ b)
      (hxa : dist (linePoint x y) a = r) (hxb : dist (linePoint x y) b = r)
      (hxc : dist (linePoint x y) c = r) : c = a ∨ c = b := by
    by_contra! hne
    have hsphere {z : ℂ} (hz : dist (linePoint x y) z = r) : z ∈ sphere (linePoint x y) r :=
      mem_sphere.2 ((dist_comm _ _).trans hz)
    exact hr (isAlgebraic_radius_of_three_points (hS a ha) (hS b hb) (hS c hc) hab
      hne.1.symm hne.2.symm (hsphere hxa) (hsphere hxb) (hsphere hxc))
  by_cases h : ∃ (x : ℝ) (a b : ℂ), a ∈ S ∧ b ∈ S ∧ a.re < x ∧ x < b.re ∧
      dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r
  · obtain ⟨x, a, b, ha, hb, hax, hxb, hda, hdb⟩ := h
    let A (a b : ℂ) := dist a b ^ 2 / (a.re - b.re) ^ 2
    let B (a b : ℂ) := dist a b ^ 2 / 4
    let M (a b : ℂ) := (a.im + b.im) / 2
    have hA {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : IsAlgebraic ℚ (A a b) := by
      dsimp only [A]
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_dist (hS a ha) (hS b hb)).pow 2).mul
        (((isAlgebraic_re (hS a ha)).sub (isAlgebraic_re (hS b hb))).pow 2).inv
    have hB {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : IsAlgebraic ℚ (B a b) := by
      dsimp only [B]
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_dist (hS a ha) (hS b hb)).pow 2).mul (isAlgebraic_natCast 4).inv
    have hM {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) : IsAlgebraic ℚ (M a b) := by
      dsimp only [M]
      rw [div_eq_mul_inv]
      exact ((isAlgebraic_im (hS a ha)).add (isAlgebraic_im (hS b hb))).mul
        (isAlgebraic_natCast 2).inv
    have hq {x : ℝ} {a b : ℂ} (hre : a.re ≠ b.re) (ha : dist (linePoint x y) a = r)
        (hb : dist (linePoint x y) b = r) : r ^ 2 = B a b + A a b * (y - M a b) ^ 2 :=
      ha ▸ dist_linePoint_sq_of_eq_dist hre (ha.trans hb.symm)
    have hab := (hax.trans hxb).ne
    have hab₀ : a ≠ b := fun e ↦ hab (congrArg Complex.re e)
    have hA₀ : A a b ≠ 0 := div_ne_zero (pow_ne_zero _ (dist_ne_zero.2 hab₀))
      (pow_ne_zero _ (sub_ne_zero.2 hab))
    have hy : Transcendental ℚ y := by
      intro hy
      apply hr (IsAlgebraic.of_pow (n := 2) (by decide) ?_)
      rw [hq hab hda hdb]
      exact (hB ha hb).add ((hA ha hb).mul ((hy.sub (hM ha hb)).pow 2))
    refine ⟨M a b - y, hcontacts, ?_⟩
    intro u c e hc he hcu hue hdc hde
    have hmid := quadratic_midpoint_eq hy hA₀ (hA ha hb) (hB ha hb) (hM ha hb)
      (hA hc he) (hB hc he) (hM hc he)
      ((hq hab hda hdb).symm.trans (hq (hcu.trans hue).ne hdc hde))
    have hne : M a b ≠ y := fun e ↦ hy (e ▸ hM ha hb)
    have heq : c.im + e.im - 2 * y = 2 * (M a b - y) := by
      dsimp [M] at hmid ⊢
      linarith only [hmid]
    rw [heq]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]
  · refine ⟨0, hcontacts, ?_⟩
    intro x a b ha hb hax hxb hda hdb
    exact (h ⟨x, a, b, ha, hb, hax, hxb, hda, hdb⟩).elim

/-- Along the bisector of two contacts, a sufficiently small step toward their midpoint
strictly decreases the distance to either centre. -/
theorem dist_linePoint_bisectorRe_lt_of_contacts {x y r d t : ℝ} {a b : ℂ}
    (hab : a.re ≠ b.re) (ha : dist (linePoint x y) a = r) (hb : dist (linePoint x y) b = r)
    (ht : 0 < t) (htd : t * d ^ 2 < d * (a.im + b.im - 2 * y)) :
    dist (linePoint (bisectorRe a b (y + t * d)) (y + t * d)) a < r := by
  have hdist : 0 < dist a b := dist_pos.2 fun e ↦ hab (congrArg Complex.re e)
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  let M := (a.im + b.im) / 2
  have hcloser : (y + t * d - M) ^ 2 < (y - M) ^ 2 := by
    rw [← sub_neg, show (y + t * d - M) ^ 2 - (y - M) ^ 2 =
      t * (t * d ^ 2 - d * (a.im + b.im - 2 * y)) by dsimp [M]; ring]
    exact mul_neg_of_pos_of_neg ht (sub_neg.2 htd)
  rw [← sq_lt_sq₀ dist_nonneg hr, dist_linePoint_sq_of_eq_dist hab
    ((dist_eq_iff_eq_bisectorRe hab).2 rfl), ← ha,
    dist_linePoint_sq_of_eq_dist hab (ha.trans hb.symm)]
  have hpos := div_pos (pow_pos hdist (2 : ℕ)) (sq_pos_of_ne_zero (sub_ne_zero.2 hab))
  exact add_lt_add_right (mul_lt_mul_of_pos_left hcloser hpos) _

private theorem exists_lt_dist_of_opposing {x y r d : ℝ} {a b : ℂ}
    (hax : a.re < x) (hxb : x < b.re) (ha : dist (linePoint x y) a = r)
    (hb : dist (linePoint x y) b = r) (hd : 0 < d * (a.im + b.im - 2 * y)) :
    ∃ δ > 0, ∀ u : ℝ, |u - x| < δ → ∀ t : ℝ, 0 < t → t < δ →
      dist (linePoint u (y + t * d)) a < r ∨ dist (linePoint u (y + t * d)) b < r := by
  have hab := (hax.trans hxb).ne
  have hd₂ : 0 < d ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hd.ne')
  let T := d * (a.im + b.im - 2 * y) / d ^ 2
  have hT : 0 < T := div_pos hd hd₂
  let δ := min (min (x - a.re) (b.re - x)) T
  refine ⟨δ, lt_min (lt_min (sub_pos.2 hax) (sub_pos.2 hxb)) hT, ?_⟩
  intro u hu t ht htδ
  have hua : a.re < u := by
    have h := (abs_lt.1 (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1
    linarith only [h]
  have hub : u < b.re := by
    have h := (abs_lt.1 (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _)))).2
    linarith only [h]
  let v := bisectorRe a b (y + t * d)
  have hv : dist (linePoint v (y + t * d)) a = dist (linePoint v (y + t * d)) b :=
    (dist_eq_iff_eq_bisectorRe hab).2 rfl
  have hva := dist_linePoint_bisectorRe_lt_of_contacts hab ha hb ht
    ((lt_div_iff₀ hd₂).1 (htδ.trans_le (min_le_right _ _) : t < T))
  rcases le_total u v with huv | hvu
  · refine Or.inl (LE.le.trans_lt ?_ hva)
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq]
    exact add_le_add_left (pow_le_pow_left₀ (sub_nonneg.2 hua.le) (sub_le_sub_right huv _) 2) _
  · have hvb : dist (linePoint v (y + t * d)) b < r := hv ▸ hva
    refine Or.inr (LE.le.trans_lt ?_ hvb)
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq,
      sub_sq_comm u b.re, sub_sq_comm v b.re]
    exact add_le_add_left (pow_le_pow_left₀ (sub_nonneg.2 hub.le) (sub_le_sub_left hvu _) 2) _

/-- The phase depends continuously on its horizontal coordinate and height. -/
theorem continuous_linePoint : Continuous (fun p : ℝ × ℝ ↦ linePoint p.1 p.2) :=
  (continuous_ofReal.comp continuous_fst).add
    ((continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- Every sufficiently small displacement in the chosen direction strictly activates all the
centres in a finite set that are weakly active at some nearby phase on the original line. -/
theorem Movable.exists_nearby_transfer {S : Set ℂ} {y r d : ℝ} (hmove : Movable S y r d)
    (x : ℝ) {F : Set ℂ} (hF : F.Finite) (hFS : F ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : ℝ, |u - x| < δ → ∀ t : ℝ, 0 < t → t < δ →
      ∃ w : ℝ, |w - x| < ε ∧
        ∀ a ∈ F, dist (linePoint w y) a ≤ r → dist (linePoint u (y + t * d)) a < r := by
  have hshift : Continuous (fun p : ℝ × ℝ ↦ linePoint p.1 (y + p.2 * d)) :=
    continuous_linePoint.comp (continuous_fst.prodMk
      (continuous_const.add (continuous_snd.mul continuous_const)))
  have hbase : Continuous (fun p : ℝ × ℝ ↦ linePoint p.1 y) :=
    continuous_linePoint.comp (continuous_fst.prodMk continuous_const)
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, 0), ∀ a ∈ F,
      (dist (linePoint x y) a < r → dist (linePoint p.1 (y + p.2 * d)) a < r) ∧
      (r < dist (linePoint x y) a → r < dist (linePoint p.1 y) a) := by
    refine hF.eventually_all.2 fun a _ ↦ ?_
    rw [eventually_and]
    constructor
    · by_cases ha : dist (linePoint x y) a < r
      · have hdist := (hshift.dist (continuous_const (y := a))).continuousAt (x := (x, 0))
        exact (hdist.eventually_lt continuousAt_const (by simpa using ha)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (ha h).elim
    · by_cases ha : r < dist (linePoint x y) a
      · have hdist := (hbase.dist (continuous_const (y := a))).continuousAt (x := (x, 0))
        exact (continuousAt_const.eventually_lt hdist ha).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (ha h).elim
  obtain ⟨η, hη, hηnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have huniform {u t : ℝ} (hu : |u - x| < η) (ht : |t| < η) :=
    hηnear (show dist (u, t) (x, 0) < η by
      simpa [Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro hu ht)
  have hkeep {u t w : ℝ} (hu : |u - x| < η) (ht : |t| < η) (hw : |w - x| < η)
      (hcontact : ∀ a ∈ F, dist (linePoint x y) a = r →
        dist (linePoint w y) a ≤ r → dist (linePoint u (y + t * d)) a < r) :
      ∀ a ∈ F, dist (linePoint w y) a ≤ r → dist (linePoint u (y + t * d)) a < r := by
    intro a ha hwa
    rcases lt_trichotomy (dist (linePoint x y) a) r with h | h | h
    · exact (huniform hu ht a ha).1 h
    · exact hcontact a ha h hwa
    · exact (hwa.not_gt ((huniform (t := 0) hw (by simpa using hη) a ha).2 h)).elim
  let e := min ε η / 2
  have he : 0 < e := half_pos (lt_min hε hη)
  have heε : e < ε := (half_lt_self (lt_min hε hη)).trans_le (min_le_left _ _)
  have heη : e < η := (half_lt_self (lt_min hε hη)).trans_le (min_le_right _ _)
  have hleft {u t : ℝ} (hu : |u - x| < η) (ht : |t| < η)
      (h : ∀ a ∈ F, dist (linePoint x y) a = r → a.re < x →
        dist (linePoint u (y + t * d)) a < r) :
      ∃ w, |w - x| < ε ∧ ∀ a ∈ F, dist (linePoint w y) a ≤ r →
        dist (linePoint u (y + t * d)) a < r := by
    have hstep : |x - e - x| = e := by rw [show x - e - x = -e by ring, abs_neg, abs_of_pos he]
    refine ⟨x - e, by rwa [hstep], hkeep hu ht (by rwa [hstep]) ?_⟩
    intro a ha hda hwa
    apply h a ha hda
    by_contra! hax
    have hgt : r < dist (linePoint (x - e) y) a := by
      rw [← hda, ← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq,
        sub_sq_comm x a.re, sub_sq_comm (x - e) a.re]
      have hlt : a.re - x < a.re - (x - e) := by linarith only [he]
      exact add_lt_add_left ((sq_lt_sq₀ (sub_nonneg.2 hax) (sub_nonneg.2 (by linarith))).2 hlt) _
    exact hwa.not_gt hgt
  have hright {u t : ℝ} (hu : |u - x| < η) (ht : |t| < η)
      (h : ∀ a ∈ F, dist (linePoint x y) a = r → x < a.re →
        dist (linePoint u (y + t * d)) a < r) :
      ∃ w, |w - x| < ε ∧ ∀ a ∈ F, dist (linePoint w y) a ≤ r →
        dist (linePoint u (y + t * d)) a < r := by
    have hstep : |x + e - x| = e := by rw [add_sub_cancel_left, abs_of_pos he]
    refine ⟨x + e, by rwa [hstep], hkeep hu ht (by rwa [hstep]) ?_⟩
    intro a ha hda hwa
    apply h a ha hda
    by_contra! hxa
    have hgt : r < dist (linePoint (x + e) y) a := by
      rw [← hda, ← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq]
      have hlt : x - a.re < x + e - a.re := by linarith only [he]
      exact add_lt_add_left ((sq_lt_sq₀ (sub_nonneg.2 hxa) (sub_nonneg.2 (by linarith))).2 hlt) _
    exact hwa.not_gt hgt
  by_cases hpair : ∃ a ∈ S, ∃ b ∈ S, a.re < x ∧ x < b.re ∧
      dist (linePoint x y) a = r ∧ dist (linePoint x y) b = r
  · obtain ⟨a, ha, b, hb, hax, hxb, hda, hdb⟩ := hpair
    have hab : a ≠ b := fun e ↦ (hax.trans hxb).ne (congrArg Complex.re e)
    obtain ⟨θ, hθ, hθnear⟩ := exists_lt_dist_of_opposing hax hxb hda hdb
      (hmove.opposing x ha hb hax hxb hda hdb)
    refine ⟨min η θ, lt_min hη hθ, fun u hu t ht htδ ↦ ?_⟩
    have huη := hu.trans_le (min_le_left _ _)
    have htη : |t| < η := (abs_of_pos ht).symm ▸ htδ.trans_le (min_le_left _ _)
    have hcases {c : ℂ} (hc : c ∈ F) (hdc : dist (linePoint x y) c = r) : c = a ∨ c = b :=
      hmove.eq_or_eq_of_contacts x ha hb (hFS hc) hab hda hdb hdc
    rcases hθnear u (hu.trans_le (min_le_right _ _)) t ht
      (htδ.trans_le (min_le_right _ _)) with h | h
    · refine hleft huη htη fun c hc hdc hcx ↦ ?_
      rcases hcases hc hdc with rfl | rfl
      · exact h
      · exact (hcx.not_gt hxb).elim
    · refine hright huη htη fun c hc hdc hxc ↦ ?_
      rcases hcases hc hdc with rfl | rfl
      · exact (hxc.not_gt hax).elim
      · exact h
  · refine ⟨η, hη, fun u hu t ht htη ↦ ?_⟩
    have ht' : |t| < η := (abs_of_pos ht).symm ▸ htη
    by_cases hcontact : ∃ a ∈ S, a.re < x ∧ dist (linePoint x y) a = r
    · obtain ⟨a, ha, hax, hda⟩ := hcontact
      exact hright hu ht' fun b hb hdb hxb ↦
        (hpair ⟨a, ha, b, hFS hb, hax, hxb, hda, hdb⟩).elim
    · exact hleft hu ht' fun a ha hda hax ↦ (hcontact ⟨a, hFS ha, hax, hda⟩).elim

end TDCSG.CriticalRadius
