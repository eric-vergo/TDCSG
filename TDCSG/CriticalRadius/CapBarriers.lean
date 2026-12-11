/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ProjectedBarriers
public import Mathlib.Topology.Order.LeftRight

/-!
# Barriers from disk caps

Mark the points of a cap and, when the directions include imaginary unit steps, the
translate of the cap by the negative imaginary unit. Every step from a positive mark
either decreases the imaginary coordinate by the distinguished length to an unmarked
point or joins two positive marks with an imaginary unit step.
-/

@[expose] public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

/-- The absolute imaginary and real components of a root step used by the cap argument. -/
def CapDirection (horizontal : Prop) (A U B V x y : ℝ) : Prop :=
  (x = 0 ∧ y = 1) ∨ (horizontal ∧ x = 1 ∧ y = 0) ∨
    (x = A ∧ y = U) ∨ (x = B ∧ y = V)

private theorem NormalizedStep.reverse {n : ℕ} {R : ℝ} {z w : ℂ}
    (h : NormalizedStep n R z w) : NormalizedStep n R w z := by
  obtain ⟨hz, hw, u, hu, he | he⟩ := h
  · exact ⟨hw, hz, u, hu, .inr (eq_sub_iff_add_eq.2 he.symm)⟩
  · exact ⟨hw, hz, u, hu, .inl (eq_add_of_sub_eq he.symm)⟩

private theorem NormalizedStep.neg {n : ℕ} {R : ℝ} {z w : ℂ}
    (h : NormalizedStep n R z w) : NormalizedStep n R (-z) (-w) := by
  obtain ⟨hz, hw, u, hu, he | he⟩ := h
  · refine ⟨by simpa using hz, by simpa using hw, u, hu, .inr ?_⟩
    rw [he]
    abel
  · refine ⟨by simpa using hz, by simpa using hw, u, hu, .inl ?_⟩
    rw [he]
    abel

private theorem finite_GG_of_marked_caps {n : ℕ} {r T A B : ℝ} {ζ : ℂ}
    {positive : ℂ → Prop}
    (hn : n ≠ 0) (hζ : ζ ^ n = 1) (hζim : ζ.im ≠ 0)
    (hA : 0 < A) (hB : 0 < B) (hT : T < (A + B) / 2) (hirr : Irrational (A / B))
    (hcap : ∀ {z : ℂ}, ‖z‖ ≤ r / 2 → T ≤ z.im → positive z)
    (hdisjoint : ∀ {z : ℂ}, positive z → ¬positive (-z))
    (hstep : ∀ {z w}, NormalizedStep n (r / 2) z w →
      (∃ k : ℤ, w.im - z.im = B * k) ∨ |w.im - z.im| = A)
    (hpositive : ∀ {z w}, NormalizedStep n (r / 2) z w → positive z →
      (positive w ∧ ∃ k : ℤ, w.im - z.im = B * k) ∨
        (¬positive w ∧ ¬positive (-w) ∧ w.im - z.im = -A)) :
    Finite (GG n n r r) := by
  classical
  let mark : ℂ → ℤ := fun z ↦ if positive z then 1 else if positive (-z) then -1 else 0
  have hmark_pos {z : ℂ} (hz : positive z) : mark z = 1 := ite_eq_left hz
  have hmark_neg (z : ℂ) : mark (-z) = -mark z := by
    by_cases hz : positive z
    · simp [mark, hz, hdisjoint hz]
    by_cases hnz : positive (-z)
    · simp [mark, hz, hnz]
    simp [mark, hz, hnz]
  have hmark_zero {z : ℂ} (hz : ¬positive z) (hnz : ¬positive (-z)) : mark z = 0 := by
    simp [mark, hz, hnz]
  have hbdd (z : ℂ) : |mark z| ≤ 1 := by
    unfold mark
    split_ifs <;> norm_num
  have hfromPositive {z w : ℂ} (hs : NormalizedStep n (r / 2) z w) (hp : positive z) :
      ∃ k : ℤ, w.im - z.im = A * ((mark w : ℝ) - mark z) + B * k := by
    rcases hpositive hs hp with ⟨hw, k, hk⟩ | ⟨hw, hnw, hd⟩
    · exact ⟨k, by simpa [hmark_pos hp, hmark_pos hw] using hk⟩
    · exact ⟨0, by simp [hmark_pos hp, hmark_zero hw hnw, hd]⟩
  have hfromMarked {z w : ℂ} (hs : NormalizedStep n (r / 2) z w) (hm : mark z ≠ 0) :
      ∃ k : ℤ, w.im - z.im = A * ((mark w : ℝ) - mark z) + B * k := by
    by_cases hp : positive z
    · exact hfromPositive hs hp
    by_cases hnp : positive (-z)
    · obtain ⟨k, hk⟩ := hfromPositive hs.neg hnp
      refine ⟨-k, ?_⟩
      simp only [neg_im, hmark_neg, Int.cast_neg] at hk ⊢
      linarith
    exact (hm (hmark_zero hp hnp)).elim
  refine finite_GG_of_finite_normalizedWalk hn fun p hp ↦
    finite_normalizedWalk_of_finite_im_image hn hζ hζim (fun q hq ↦
      finite_im_image_normalizedWalk (mark := mark) hq hB (sub_pos.2 hT) hirr
        (fun z _ ↦ hbdd z) ?_) hp
  intro z w hs
  by_cases hz : mark z = 0
  swap
  · exact .inl (hfromMarked hs hz)
  by_cases hw : mark w = 0
  swap
  · obtain ⟨k, hk⟩ := hfromMarked hs.reverse hw
    refine .inl ⟨-k, ?_⟩
    push_cast
    linarith
  rcases hstep hs with ⟨k, hk⟩ | hd
  · exact .inl ⟨k, by simpa [hz, hw] using hk⟩
  have hunmarked {v : ℂ} (hv : ‖v‖ ≤ r / 2) (hm : mark v = 0) : |v.im| < T := by
    rw [abs_lt]
    constructor
    · by_contra! h
      have hneg : positive (-v) := hcap (by simpa using hv) (by simpa using neg_le_neg h)
      simpa [hmark_neg v, hm] using hmark_pos hneg
    · by_contra! h
      simpa [hm] using hmark_pos (hcap hv h)
  obtain hd | hd := (abs_eq hA.le).1 hd
  · refine .inr ⟨hz, hw, .inl hd, ?_⟩
    have hz' := abs_lt.1 (hunmarked hs.1 hz)
    have hw' := abs_lt.1 (hunmarked hs.2.1 hw)
    rw [abs_lt]
    constructor <;> linarith [hz'.1, hw'.2]
  · refine .inr ⟨hz, hw, .inr hd, ?_⟩
    have hz' := abs_lt.1 (hunmarked hs.1 hz)
    have hw' := abs_lt.1 (hunmarked hs.2.1 hw)
    rw [abs_lt]
    constructor <;> linarith [hz'.2, hw'.1]

/-- Disk caps give projected barriers below the chosen radius if the four allowed direction
shapes satisfy the cap-width, outward-step, and translated-cap estimates. -/
theorem finite_GG_of_cap_barriers {n : ℕ} {r Rc A U B V Y : ℝ} {ζ : ℂ}
    {horizontal : Prop}
    (hn : n ≠ 0) (hζ : ζ ^ n = 1) (hζim : ζ.im ≠ 0)
    (hr : 0 ≤ r) (hR : r / 2 < Rc) (hA : 0 < A) (hB : 0 < B) (hY : 0 ≤ Y)
    (hirr : Irrational (A / B))
    (hdir : ∀ u : ℂ, u ^ n = 1 → CapDirection horizontal A U B V |u.im| |u.re|)
    (hunit : horizontal → ∃ k : ℤ, (1 : ℝ) = B * k)
    (hX : 1 / 2 < (A + B) / 2) (hcap : Rc ^ 2 ≤ ((A + B) / 2) ^ 2 + Y ^ 2)
    (hvert : Rc ≤ 1 - Y) (hU : 2 * Y < U) (hout : Rc ≤ (A + B) / 2 + A)
    (hshadow : horizontal → 0 < (A + B) / 2 - 1 + A ∧
      Rc ^ 2 ≤ ((A + B) / 2 - 1 + A) ^ 2 + (U - Y) ^ 2)
    (hother : Rc ≤ V - Y ∨ (¬horizontal ∧ B < (A + B) / 2 ∧ Y < V ∧
      Rc ^ 2 ≤ ((A + B) / 2 - B) ^ 2 + (V - Y) ^ 2)) :
    Finite (GG n n r r) := by
  let R := r / 2
  let X := (A + B) / 2
  have hR₀ : 0 ≤ R := div_nonneg hr (by norm_num)
  have hRR : R ^ 2 < Rc ^ 2 := pow_lt_pow_left₀ hR hR₀ (by decide)
  have hv : R < 1 - Y := hR.trans_le hvert
  have hR₁ : R < 1 := by linarith
  have hT₀ : ∀ᶠ T : ℝ in 𝓝 X, 1 / 2 < T := eventually_gt_nhds hX
  have hTcap : ∀ᶠ T : ℝ in 𝓝 X, R ^ 2 < T ^ 2 + Y ^ 2 := by
    apply (show ContinuousAt (fun t : ℝ ↦ t ^ 2 + Y ^ 2) X by fun_prop).eventually
    exact eventually_gt_nhds (hRR.trans_le hcap)
  have hTout : ∀ᶠ T : ℝ in 𝓝 X, R < T + A := by
    apply (show ContinuousAt (fun t : ℝ ↦ t + A) X by fun_prop).eventually
    exact eventually_gt_nhds (hR.trans_le hout)
  have hTshadow : ∀ᶠ T : ℝ in 𝓝 X, horizontal → 0 < T - 1 + A ∧
      R ^ 2 < (T - 1 + A) ^ 2 + (U - Y) ^ 2 := by
    by_cases hh : horizontal
    · obtain ⟨hx, hs⟩ := hshadow hh
      have h1 := (show ContinuousAt (fun t : ℝ ↦ t - 1 + A) X by fun_prop).eventually
        (eventually_gt_nhds hx)
      have h2 := (show ContinuousAt (fun t : ℝ ↦ (t - 1 + A) ^ 2 + (U - Y) ^ 2) X
        by fun_prop).eventually (eventually_gt_nhds (hRR.trans_le hs))
      exact (h1.and h2).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hh h).elim
  have hTother : ∀ᶠ T : ℝ in 𝓝 X, R < V - Y ∨ (¬horizontal ∧ B < T ∧ Y < V ∧
      R ^ 2 < (T - B) ^ 2 + (V - Y) ^ 2) := by
    rcases hother with h | ⟨hh, hx, hyv, hs⟩
    · exact Eventually.of_forall fun _ ↦ .inl (hR.trans_le h)
    have h1 := eventually_gt_nhds hx
    have h2 := (show ContinuousAt (fun t : ℝ ↦ (t - B) ^ 2 + (V - Y) ^ 2) X
      by fun_prop).eventually (eventually_gt_nhds (hRR.trans_le hs))
    exact (h1.and h2).mono fun _ ⟨h₁, h₂⟩ ↦ .inr ⟨hh, h₁, hyv, h₂⟩
  obtain ⟨T, hTX, hT, hcapT, houtT, hshadowT, hotherT⟩ :=
    (hT₀.and (hTcap.and (hTout.and (hTshadow.and hTother)))).exists_lt
  let positive : ℂ → Prop := fun z ↦ |z.re| ≤ Y ∧
    (T ≤ z.im ∨ (horizontal ∧ T - 1 ≤ z.im ∧ z.im ≤ R - 1))
  have hsquare {z : ℂ} (hz : ‖z‖ ≤ R) : z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [Complex.sq_norm, normSq_apply] at h
    simpa only [pow_two] using h
  have hcapMark {z : ℂ} (hz : ‖z‖ ≤ R) (htz : T ≤ z.im) : positive z := by
    refine ⟨?_, .inl htz⟩
    have hTpos : 0 ≤ T := by linarith
    have hx := pow_le_pow_left₀ hTpos htz 2
    by_contra! h
    have hy := pow_lt_pow_left₀ h hY (by decide : 2 ≠ 0)
    rw [sq_abs] at hy
    linarith [hsquare hz]
  have hdisjoint {z : ℂ} (hz : positive z) : ¬positive (-z) := by
    intro hnz
    have hz' := hz.2
    have hnz' := hnz.2
    rw [neg_im] at hnz'
    rcases hz' with h | ⟨_, h, h'⟩ <;> rcases hnz' with g | ⟨_, g, g'⟩ <;> linarith
  have hshape {z w : ℂ} (hs : NormalizedStep n R z w) :
      CapDirection horizontal A U B V |w.im - z.im| |w.re - z.re| := by
    obtain ⟨_, _, u, hu, he | he⟩ := hs
    · simpa only [he, add_im, add_re, add_sub_cancel_left] using hdir u hu
    · simpa only [he, sub_im, sub_re, sub_sub_cancel_left, abs_neg] using hdir u hu
  have hmultiple {z w : ℂ} (hs : NormalizedStep n R z w) :
      (∃ k : ℤ, w.im - z.im = B * k) ∨ |w.im - z.im| = A := by
    rcases hshape hs with ⟨hx, _⟩ | ⟨hh, hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
    · exact .inl ⟨0, by simpa using hx⟩
    · obtain ⟨k, hk⟩ := hunit hh
      rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).1 hx with h | h
      · exact .inl ⟨k, h.trans hk⟩
      · refine .inl ⟨-k, ?_⟩
        push_cast
        linarith
    · exact .inr hx
    · rcases (abs_eq hB.le).1 hx with h | h
      · exact .inl ⟨1, by simpa using h⟩
      · exact .inl ⟨-1, by simpa using h⟩
  refine finite_GG_of_marked_caps hn hζ hζim hA hB hTX hirr hcapMark hdisjoint hmultiple ?_
  intro z w hs hz
  have hzwx : -R ≤ w.im ∧ w.im ≤ R := abs_le.1 ((abs_im_le_norm w).trans hs.2.1)
  have hzx : -R ≤ z.im ∧ z.im ≤ R := abs_le.1 ((abs_im_le_norm z).trans hs.1)
  have hwy : |w.re| ≤ R := (abs_re_le_norm w).trans hs.2.1
  have hsq := hsquare hs.2.1
  have hdy (D : ℝ) (hy : |w.re - z.re| = D) : D - Y ≤ |w.re| := by
    linarith [abs_sub w.re z.re, hz.1]
  rcases hshape hs with ⟨_, hy⟩ | ⟨hh, hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact (not_le_of_gt hv ((hdy 1 hy).trans hwy)).elim
  · obtain ⟨k, hk⟩ := hunit hh
    have hyw : |w.re| ≤ Y := by
      rw [abs_eq_zero.1 hy |> sub_eq_zero.1]
      exact hz.1
    rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).1 hx with h | h
    · refine .inl ⟨⟨hyw, .inl ?_⟩, k, h.trans hk⟩
      rcases hz.2 with hcapz | ⟨_, hmin, _⟩
      · linarith [hzwx.2]
      · linarith
    · refine .inl ⟨⟨hyw, .inr ⟨hh, ?_, by linarith [hzx.2]⟩⟩, -k, ?_⟩
      · rcases hz.2 with hcapz | ⟨_, _, hmax⟩
        · linarith
        · linarith [hzwx.1]
      · push_cast
        linarith
  · have hdy' := hdy U hy
    rcases (abs_eq hA.le).1 hx with h | h
    · exfalso
      rcases hz.2 with hcapz | ⟨hh, hmin, _⟩
      · linarith [hzwx.2]
      · obtain ⟨h₀, h₁⟩ := hshadowT hh
        have hxim : T - 1 + A ≤ w.im := by linarith
        have hypos : 0 ≤ U - Y := by linarith
        have hysq := pow_le_pow_left₀ hypos hdy' 2
        rw [sq_abs] at hysq
        linarith [pow_le_pow_left₀ h₀.le hxim 2]
    · refine .inr ⟨fun hw ↦ ?_, fun hnw ↦ ?_, h⟩
      · linarith [hw.1]
      · have := hnw.1
        rw [neg_re, abs_neg] at this
        linarith
  · exfalso
    have hdy' := hdy V hy
    rcases hotherT with h | ⟨hh, hBT, hYV, hotherT⟩
    · linarith
    have hcapz : T ≤ z.im := hz.2.resolve_right fun h ↦ hh h.1
    have hxim : T - B ≤ w.im := by linarith [(abs_le.1 hx.le).1]
    have hysq := pow_le_pow_left₀ (sub_nonneg.2 hYV.le) hdy' 2
    rw [sq_abs] at hysq
    linarith [pow_le_pow_left₀ (sub_nonneg.2 hBT.le) hxim 2]

end TDCSG.CriticalRadius

end
