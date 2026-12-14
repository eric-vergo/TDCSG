/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Profiles

/-!
# Two crossings of an annulus under one twist

Work in the intersection of two thin annuli. A twist about zero followed by
the isometry exchanging centres has two branches, each carrying a subpath of
any crossing to another crossing. No monotonicity along the path is assumed.
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe

noncomputable section

/-- Inner radius. -/
def a : ℝ := 19 / 20

/-- Outer radius. -/
def b : ℝ := 21 / 20

/-- Both components of the intersection of the annuli. -/
def patch : Set ℂ := {z | ‖z‖ ∈ Icc a b ∧ ‖z - 1‖ ∈ Icc a b}

/-- The two turn intervals start one revolution apart. -/
def lower (i : Bool) : ℝ := if i then 5 / 4 else 1 / 4

/-- Turn interval for one crossing. -/
def band (i : Bool) := Icc (lower i) (lower i + 1 / 2)

/-- A twist in direction `s`, followed by the half turn exchanging the centres. -/
def step (s : ℝ) (f : ℝ → ℝ) (z : ℂ) := 1 - twist 0 (fun r ↦ s * f r) z

/-- A continuous turn profile spanning both strips. -/
structure Spans (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  inner : 7 / 4 ≤ f a
  outer : f b ≤ 1 / 4

/-- A parametrized crossing, in either direction. -/
structure Crossing (p : ℝ → ℂ) (u v : ℝ) : Prop where
  continuous : Continuous p
  ordered : u ≤ v
  inside : MapsTo p (Icc u v) patch
  ends : (‖p u‖ = a ∧ ‖p v‖ = b) ∨ (‖p u‖ = b ∧ ‖p v‖ = a)

theorem continuous_step {f : ℝ → ℝ} (s : ℝ) (hf : Continuous f) : Continuous (step s f) :=
  continuous_const.sub (continuous_twist (continuous_const.mul hf) 0)

theorem isCompact_patch : IsCompact patch := by
  refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage continuous_norm).inter
      (isClosed_Icc.preimage (continuous_id.sub continuous_const).norm)
  · intro z hz
    simpa [Metric.mem_closedBall] using hz.1.2

private theorem trim_up {g : ℝ → ℝ} {u v l r : ℝ} (hg : Continuous g) (huv : u ≤ v)
    (hlr : l < r) (hu : g u ≤ l) (hv : r ≤ g v) :
    ∃ x y, x ≤ y ∧ Icc x y ⊆ Icc u v ∧ MapsTo g (Icc x y) (Icc l r) ∧ g x = l ∧ g y = r := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc huv hg.continuousOn
    (show r ∈ Icc (g u) (g v) from ⟨hu.trans hlr.le, hv⟩)
  obtain ⟨y, hy, hfirst⟩ := (isCompact_Icc.inter_right (isClosed_eq hg (continuous_const
    (y := r)))).exists_isLeast (s := Icc u v ∩ {z | g z = r}) ⟨t, ht, he⟩
  obtain ⟨w, hw, he'⟩ := intermediate_value_Icc hy.1.1 hg.continuousOn
    (show l ∈ Icc (g u) (g y) from ⟨hu, hlr.le.trans hy.2.symm.le⟩)
  obtain ⟨x, hx, hlast⟩ := (isCompact_Icc.inter_right (isClosed_eq hg (continuous_const
    (y := l)))).exists_isGreatest (s := Icc u y ∩ {z | g z = l}) ⟨w, hw, he'⟩
  refine ⟨x, y, hx.1.2, Icc_subset_Icc hx.1.1 hy.1.2, ?_, hx.2, hy.2⟩
  intro z hz
  constructor
  · by_contra! h
    obtain ⟨w, hw, he⟩ := intermediate_value_Icc hz.2 hg.continuousOn
      (show l ∈ Icc (g z) (g y) from ⟨h.le, hlr.le.trans hy.2.symm.le⟩)
    have hwx := hlast (show w ∈ Icc u y ∩ {z | g z = l} from
      ⟨⟨hx.1.1.trans (hz.1.trans hw.1), hw.2⟩, he⟩)
    exact h.ne ((le_antisymm (hw.1.trans hwx) hz.1).symm ▸ hx.2)
  · by_contra! h
    obtain ⟨w, hw, he⟩ := intermediate_value_Icc (hx.1.1.trans hz.1) hg.continuousOn
      (show r ∈ Icc (g u) (g z) from ⟨hu.trans hlr.le, h.le⟩)
    have hyw := hfirst (show w ∈ Icc u v ∩ {z | g z = r} from
      ⟨⟨hw.1, hw.2.trans (hz.2.trans hy.1.2)⟩, he⟩)
    exact h.ne' ((le_antisymm hz.2 (hyw.trans hw.2)).symm ▸ hy.2)

private theorem trim {g : ℝ → ℝ} {u v l r : ℝ} (hg : Continuous g) (huv : u ≤ v)
    (hlr : l < r) (h : (g u ≤ l ∧ r ≤ g v) ∨ (g v ≤ l ∧ r ≤ g u)) :
    ∃ x y, x ≤ y ∧ Icc x y ⊆ Icc u v ∧ MapsTo g (Icc x y) (Icc l r) ∧
      ((g x = l ∧ g y = r) ∨ (g x = r ∧ g y = l)) := by
  rcases h with h | h
  · obtain ⟨x, y, hxy, hs, hm, he⟩ := trim_up hg huv hlr h.1 h.2
    exact ⟨x, y, hxy, hs, hm, .inl he⟩
  · obtain ⟨x, y, hxy, hs, hm, hx, hy⟩ :=
      trim_up hg.neg huv (neg_lt_neg hlr) (neg_le_neg h.2) (neg_le_neg h.1)
    refine ⟨x, y, hxy, hs, ?_, .inr ⟨neg_injective hx, neg_injective hy⟩⟩
    exact fun _ hz ↦ ⟨neg_le_neg_iff.mp (hm hz).2, neg_le_neg_iff.mp (hm hz).1⟩

private theorem radial_sq {z : ℂ} (hz : ‖z‖ ∈ Icc a b) :
    (19 / 20 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ (21 / 20 : ℝ) ^ 2 :=
  ⟨(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hz.1,
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hz.2⟩

theorem im_gap {z : ℂ} (hz : z ∈ patch) : 7 / 10 < |z.im| := by
  have h := radial_sq hz.1
  have k := radial_sq hz.2
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at h k
  have hl : 2 / 5 ≤ z.re := by linarith
  have hu : z.re ≤ 3 / 5 := by linarith
  apply (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp
  rw [sq_abs]
  nlinarith

private theorem quarter {s : ℝ} (hs : |s| = 1) (i : Bool) :
    phase (s * lower i) = s * Complex.I ∧
      phase (s * (lower i + 1 / 2)) = -(s * Complex.I) := by
  have hp : phase (1 / 4) = Complex.I := by
    rw [phase, Circle.coe_exp, show 2 * π * (1 / 4) = π / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hi : phase (lower i) = Complex.I := by
    cases i
    · exact hp
    · change phase (5 / 4) = _
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, phase_add, hp,
        phase_eq_one_iff.mpr ⟨1, by simp⟩, one_mul]
  have hj : phase (lower i + 1 / 2) = -Complex.I := by
    rw [phase_add, hi, show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, phase_add, hp,
      Complex.I_mul_I, mul_neg, mul_one]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl
  · simp only [one_mul, hi, hj, Complex.ofReal_one, and_self]
  · have hneg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by
      simp [phase, Circle.coe_exp]
    simp only [neg_mul, one_mul, hneg, hi, hj]
    simp [Complex.inv_I]

private theorem step_sq {s : ℝ} (hs : |s| = 1) (z : ℂ) :
    ‖1 - s * Complex.I * z‖ ^ 2 = 1 + ‖z‖ ^ 2 + 2 * (s * z.im) := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with rfl | rfl <;>
    simp [Complex.sq_norm, Complex.normSq_apply] <;> ring

private theorem endpoints {p : ℝ → ℂ} {u v s : ℝ} {f : ℝ → ℝ} {i : Bool}
    (hp : Continuous p) (huv : u ≤ v) (hQ : MapsTo p (Icc u v) patch) (hs : |s| = 1)
    (h : (f ‖p u‖ = lower i ∧ f ‖p v‖ = lower i + 1 / 2) ∨
      (f ‖p u‖ = lower i + 1 / 2 ∧ f ‖p v‖ = lower i)) :
    (‖step s f (p u)‖ ≤ a ∧ b ≤ ‖step s f (p v)‖) ∨
      (‖step s f (p v)‖ ≤ a ∧ b ≤ ‖step s f (p u)‖) := by
  let q := fun t ↦ s * (p t).im
  have hc : Continuous q := continuous_const.mul (Complex.continuous_im.comp hp)
  have hg : ∀ t ∈ Icc u v, 7 / 10 < |q t| := by
    intro t ht
    simpa [q, abs_mul, hs] using im_gap (hQ ht)
  have same : (7 / 10 < q u ∧ 7 / 10 < q v) ∨ (q u < -(7 / 10) ∧ q v < -(7 / 10)) := by
    have hn : 0 ∉ q '' Icc u v := by
      rintro ⟨t, ht, he⟩
      have := hg t ht
      rw [he, abs_zero] at this
      norm_num at this
    rcases lt_abs.mp (hg u (left_mem_Icc.mpr huv)) with hu | hu <;>
      rcases lt_abs.mp (hg v (right_mem_Icc.mpr huv)) with hv | hv
    · exact .inl ⟨hu, hv⟩
    · exact (hn (intermediate_value_Icc' huv hc.continuousOn ⟨by linarith, by linarith⟩)).elim
    · exact (hn (intermediate_value_Icc huv hc.continuousOn ⟨by linarith, by linarith⟩)).elim
    · exact .inr ⟨by linarith, by linarith⟩
  have hu := radial_sq (hQ (left_mem_Icc.mpr huv)).1
  have hv := radial_sq (hQ (right_mem_Icc.mpr huv)).1
  have he (t : ℝ) (ht : f ‖p t‖ = lower i) :
      ‖step s f (p t)‖ ^ 2 = 1 + ‖p t‖ ^ 2 + 2 * q t := by
    simpa [step, twist, ht, (quarter hs i).1, q] using step_sq hs (p t)
  have he' (t : ℝ) (ht : f ‖p t‖ = lower i + 1 / 2) :
      ‖step s f (p t)‖ ^ 2 = 1 + ‖p t‖ ^ 2 - 2 * q t := by
    simp only [step, twist, sub_zero, zero_add, ht, (quarter hs i).2]
    simpa [q, sub_eq_add_neg] using
      step_sq (s := -s) (by simpa using hs) (p t)
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  simp only [← sq_le_sq₀ (norm_nonneg _) ha, ← sq_le_sq₀ hb (norm_nonneg _)]
  rcases h with h | h
  · rw [he u h.1, he' v h.2]
    rcases same with h | h
    · right; unfold a b; constructor <;> linarith
    · left; unfold a b; constructor <;> linarith
  · rw [he' u h.1, he v h.2]
    rcases same with h | h
    · left; unfold a b; constructor <;> linarith
    · right; unfold a b; constructor <;> linarith

/-- Every crossing contains a crossing in either chosen branch of the next step. -/
theorem Crossing.advance {p : ℝ → ℂ} {u v s : ℝ} {f : ℝ → ℝ}
    (hp : Crossing p u v) (hs : |s| = 1) (hf : Spans f) (i : Bool) :
    ∃ x y, Icc x y ⊆ Icc u v ∧ (∀ t ∈ Icc x y, f ‖p t‖ ∈ band i) ∧
      Crossing (step s f ∘ p) x y := by
  have hlo : f b ≤ lower i := hf.outer.trans (by cases i <;> norm_num [lower])
  have hhi : lower i + 1 / 2 ≤ f a :=
    le_trans (by cases i <;> norm_num [lower]) hf.inner
  have hr : (f ‖p u‖ ≤ lower i ∧ lower i + 1 / 2 ≤ f ‖p v‖) ∨
      (f ‖p v‖ ≤ lower i ∧ lower i + 1 / 2 ≤ f ‖p u‖) := by
    rcases hp.ends with h | h <;> rw [h.1, h.2]
    · exact .inr ⟨hlo, hhi⟩
    · exact .inl ⟨hlo, hhi⟩
  obtain ⟨x, y, hxy, hsub, hm, he⟩ :=
    trim (hf.continuous.comp hp.continuous.norm) hp.ordered
      (show lower i < lower i + 1 / 2 by linarith) hr
  have he' := endpoints hp.continuous hxy (hp.inside.mono_left hsub) hs he
  have hc := (continuous_step s hf.continuous).comp hp.continuous
  obtain ⟨w, z, hwz, hsub', hm', he''⟩ := trim hc.norm hxy (show a < b by norm_num [a, b]) he'
  refine ⟨w, z, hsub'.trans hsub, fun _ ht ↦ hm (hsub' ht), hc, hwz, ?_, he''⟩
  intro t ht
  refine ⟨hm' ht, ?_⟩
  simpa [step, twist] using (hp.inside (hsub (hsub' ht))).1

/-- A starting path on the perpendicular bisector. -/
def start (t : ℝ) : ℂ := ⟨1 / 2, √(t ^ 2 - 1 / 4)⟩

theorem start_crosses : Crossing start a b := by
  have hab : a ≤ b := by norm_num [a, b]
  have radii (t : ℝ) (ht : t ∈ Icc a b) : ‖start t‖ = t ∧ ‖start t - 1‖ = t := by
    have ht' : 19 / 20 ≤ t := ht.1
    have hsq := Real.sq_sqrt (show 0 ≤ t ^ 2 - 1 / 4 by nlinarith)
    have hn : 0 ≤ t := by linarith
    constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) hn).mp <;>
      simp [Complex.sq_norm, Complex.normSq_apply, start] <;> nlinarith
  refine ⟨?_, hab, ?_, .inl ⟨(radii a (left_mem_Icc.mpr hab)).1,
    (radii b (right_mem_Icc.mpr hab)).1⟩⟩
  · have he : start = fun t ↦ ((1 / 2 : ℝ) : ℂ) + (√(t ^ 2 - 1 / 4) : ℂ) * Complex.I :=
      funext fun _ ↦ Complex.mk_eq_add_mul_I _ _
    rw [he]
    fun_prop
  · intro t ht
    obtain ⟨h, h'⟩ := radii t ht
    exact ⟨h.symm ▸ ht, h'.symm ▸ ht⟩

end

end TDCSG.Smoothing.Horseshoe
