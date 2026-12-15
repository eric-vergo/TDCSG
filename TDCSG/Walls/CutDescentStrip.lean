/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CutDescentWalk

/-!
# Paths in strips of bounded width above the first fivefold radius

Round consecutive points of a vertical line to labels close to the required
physical target. Only finitely many differences occur between consecutive
rounded points. A single word per difference then bounds every excursion.
-/

@[expose] public section

open Complex Metric Set Relation TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius
open scoped Real goldenRatio

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5

variable {z u : ℂ} {t ρ B : ℝ} {a b : Label}

private def Near (z : ℂ) (ρ : ℝ) (a : Label) : Prop :=
  weight a = 0 ∧ ‖z - 2 * proj a‖ ≤ ρ

private theorem Near.site (ha : Near z ρ a) (ht : ρ < t - R) : Site t ((z + 1) / 2) a := by
  have hR : 1 ≤ R := one_le_criticalRadius
    ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩
  refine ⟨.inl ha.1, ?_⟩
  apply (mem_closedBall_iff_inWindow (j := 0) (y := z - 2 * proj a) (p := leftCenter)
    (by rw [dir_zero, leftCenter]; ring)).mp
  rw [mem_closedBall, dist_eq_norm, leftCenter, sub_neg_eq_add]
  exact (norm_add_le ..).trans (by rw [norm_one]; linarith [ha.2])

private theorem Near.diff (ha : Near z ρ a) (hb : Near z ρ b) : ‖proj (a - b)‖ ≤ ρ := by
  have h := (norm_sub_le _ _).trans (add_le_add hb.2 ha.2)
  rw [show z - 2 * proj b - (z - 2 * proj a) = 2 * proj (a - b) by rw [map_sub]; ring,
    norm_mul, Complex.norm_two] at h
  linarith

private theorem bounded_walk (ht : ρ < t - R) (D : ℝ) :
    ∃ N : ℕ, ∀ (z : ℂ) (a b : Label), Near z ρ a → Near z ρ b →
      ‖internal a - internal b‖ ≤ D →
      ReflTransGen (fun p q ↦ (centerGraph t ((z + 1) / 2)).Adj p q ∧
        ‖internal q - internal a‖ ≤ (N : ℝ) + 1) a b := by
  obtain ⟨s, hs, hw⟩ := cyclotomic_lens_zero ht
  let S := {a : Label | weight a = 0 ∧ ‖proj a‖ ≤ ρ ∧ ‖internal a‖ ≤ D}
  have hS : S.Finite := finite_window ..
  have words (d : S) : ∃ w, (∀ y, globalWord 5 w y = y + 2 * proj d.val) ∧
      ∀ y : ℂ, ‖y‖ ≤ ρ → ‖y + 2 * proj d.val‖ ≤ ρ → WordValid 5 s w y y := by
    obtain ⟨v, hv, he⟩ := proj_eq_pointE_mul d.property.1
    rw [he, ← mul_assoc]
    exact hw v hv
  choose w he hv using words
  let : Finite S := hS
  obtain ⟨N, hN⟩ := (finite_range (fun d : S ↦ (w d).length)).exists_le
  refine ⟨N, fun z a b ha hb hd ↦ ?_⟩
  let d : S := ⟨a - b, by simp [ha.1, hb.1], ha.diff hb, by rwa [internal_sub]⟩
  have hb' : ‖z - 2 * proj a + 2 * proj d.val‖ ≤ ρ := by
    convert hb.2 using 2
    dsimp [d]
    rw [map_sub]
    ring
  have hp := walk_of_translation ha.1 hb.1 (ha.site ht).2 (hb.site ht).2
    ((hv d _ ha.2 hb').mono hs.le) (he d)
  have hlength : ((w d).length : ℝ) ≤ N := by exact_mod_cast hN _ (mem_range_self d)
  exact ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, h.2.trans (by linarith)⟩) _ _ hp

private theorem round_near (hρ : 0 < ρ) :
    ∃ B > (0 : ℝ), ∀ z u : ℂ, ‖u‖ = 1 → ∀ p : ℂ,
      ∃ a : Label, Near z ρ a ∧ ‖u * internal a - p‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := depth_rounding_pair hρ
  refine ⟨C, hC, fun z u hu p ↦ ?_⟩
  obtain ⟨a, ha, hp, hi⟩ := hc z (2 * p / u)
  have h := mul_le_mul_of_nonneg_left hi (norm_nonneg u)
  have hu' := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ hu', mul_left_comm u, ← mul_sub, norm_mul,
    Complex.norm_two, hu, one_mul] at h
  exact ⟨a, ⟨ha, hp⟩, by rw [norm_sub_rev]; linarith⟩

/-- Internal positions of labels connected to a centre that sends the seed near zero,
restricted to a vertical strip after a rotation. -/
def strip (t ρ : ℝ) (z u : ℂ) (h W : ℝ) : Set ℂ :=
  {q | |q.re - h| ≤ W ∧ ∃ b, Site t ((z + 1) / 2) b ∧ q = u * internal b ∧
    ∃ a, weight a = 0 ∧ ‖z - 2 * proj a‖ ≤ ρ ∧ (centerGraph t ((z + 1) / 2)).Reachable a b}

private theorem Near.mem_strip (ha : Near z ρ a) (ht : ρ < t - R) {h W : ℝ}
    (he : |(u * internal a).re - h| ≤ W) :
    u * internal a ∈ strip t ρ z u h W :=
  ⟨he, a, ha.site ht, rfl, a, ha.1, ha.2, .rfl⟩

private theorem strip_step {h W : ℝ} (hu : ‖u‖ = 1)
    (hr : |(u * internal a).re - h| + B ≤ W)
    (hw : ReflTransGen (fun p q ↦ (centerGraph t ((z + 1) / 2)).Adj p q ∧
      ‖internal q - internal a‖ ≤ B) a b) (hn : Near z ρ a) :
    ReflTransGen (fun p q ↦ q ∈ strip t ρ z u h W ∧ ‖q - p‖ ≤ 1)
      (u * internal a) (u * internal b) := by
  suffices (centerGraph t ((z + 1) / 2)).Reachable a b ∧
      ReflTransGen (fun p q ↦ q ∈ strip t ρ z u h W ∧ ‖q - p‖ ≤ 1)
        (u * internal a) (u * internal b) from this.2
  induction hw with
  | refl => exact ⟨.rfl, .refl⟩
  | @tail p q _ he ih =>
    have hq := ih.1.trans he.1.reachable
    refine ⟨hq, ih.2.tail ⟨⟨?_, q, site_of_adj he.1, rfl, a, hn.1, hn.2, hq⟩, ?_⟩⟩
    · have hl : |(u * internal q).re - (u * internal a).re| ≤ B := by
        rw [← sub_re, ← mul_sub]
        exact (abs_re_le_norm _).trans (by rw [norm_mul, hu, one_mul]; exact he.2)
      exact (abs_sub_le _ _ _).trans (by linarith)
    · rw [← mul_sub, norm_mul, hu, one_mul, internal_dist_of_adj he.1]

/-- Every line admits arbitrarily long crossings along it with bounded transverse error.
The error bound is independent of seed, orientation, line and requested height. -/
theorem exists_strip_width (hρ : 0 < ρ) (ht : ρ < t - R) :
    ∃ W > (0 : ℝ), ∀ z u : ℂ, ‖u‖ = 1 → ∀ h M : ℝ,
      ∃ c ∈ strip t ρ z u h W, ∃ d : ℂ, c.im < -M ∧ M < d.im ∧
        ReflTransGen (fun p q ↦ q ∈ strip t ρ z u h W ∧ ‖q - p‖ ≤ 1) c d := by
  obtain ⟨B, hB, hr⟩ := round_near hρ
  obtain ⟨N, hN⟩ := bounded_walk ht (2 * B + 1)
  let W := B + N + 1
  refine ⟨W, by unfold W; positivity, fun z u hu h M ↦ ?_⟩
  let p (n : ℕ) : ℂ := ⟨h, n - M - B - 1⟩
  choose a ha hp using fun n ↦ hr z u hu (p n)
  let f (n : ℕ) := u * internal (a n)
  have hre (n : ℕ) : |(f n).re - h| ≤ B :=
    (abs_re_le_norm (f n - p n)).trans (hp n)
  have him (n : ℕ) : |(f n).im - (n - M - B - 1)| ≤ B :=
    (abs_im_le_norm (f n - p n)).trans (hp n)
  have hm (n : ℕ) : f n ∈ strip t ρ z u h W :=
    (ha n).mem_strip ht ((hre n).trans (by unfold W; linarith [Nat.cast_nonneg (α := ℝ) N]))
  have step (n : ℕ) : ‖internal (a n) - internal (a (n + 1))‖ ≤ 2 * B + 1 := by
    have he : p (n + 1) - p n = I := by
      apply Complex.ext <;> simp [p]
    have hd := norm_sub_le_norm_sub_add_norm_sub (f n) (p n) (f (n + 1))
    have hd' := norm_sub_le_norm_sub_add_norm_sub (f (n + 1)) (p (n + 1)) (p n)
    rw [he, norm_I] at hd'
    rw [norm_sub_rev (p n) (f (n + 1))] at hd
    unfold f at hd hd'
    rw [← mul_sub, norm_mul, hu, one_mul] at hd
    linarith [hp n, hp (n + 1)]
  have hpath (n : ℕ) : ReflTransGen (fun p q ↦ q ∈ strip t ρ z u h W ∧ ‖q - p‖ ≤ 1)
      (f 0) (f n) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have hw : |(f n).re - h| + ((N : ℝ) + 1) ≤ W := by unfold W; linarith [hre n]
      exact ih.trans (strip_step hu hw (hN z _ _ (ha n) (ha (n + 1)) (step n)) (ha n))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M + 2 * B + 1)
  refine ⟨f 0, hm 0, f n, ?_, ?_, hpath n⟩
  · have h := (abs_le.mp (him 0)).2
    rw [Nat.cast_zero] at h
    linarith
  · linarith [(abs_le.mp (him n)).1]

end TDCSG.Walls.FiniteCut
