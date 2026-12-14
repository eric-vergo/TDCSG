/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenPair
import TDCSG.Physics.SingleSeedRhomb
import TDCSG.Family.RepeatWord
import TDCSG.Walls.StarLowerAffine
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Nine witnesses at inverse word depth for moving seeds

A strict word from zero replays at any sufficiently close seed. Only its
affine constant needs a cyclotomic lift. The seed itself may be arbitrary.
-/

@[expose] public section

open Set Filter TDCSG.CriticalRadius TDCSG.Family
open scoped goldenRatio

namespace TDCSG.Five.GoldenPair

open Label Cyc

local notation "E" => embed pointE
local notation "R" => criticalRadius 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- All signed endpoints viewed from the seed at the indicated chord scale. -/
def photograph (r : ℝ) (N : ℕ) (z : ℂ) (k : ℕ) : Set ℂ :=
  {x | ∃ w : List Letter, w.length ≤ N ∧ applyWord 5 r w z = z + chordScale k * x}

theorem of_adjoin {x : ℂ} (hx : x ∈ O) : ∃ a : Label, proj a = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact ⟨basis 1, by rw [mem_singleton_iff.mp h]; simp [dir]⟩
  | algebraMap m => exact ⟨m • basis 0, by rw [map_zsmul]; simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add ..⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨convolution a b, proj_convolution ..⟩

theorem proj_mem (a : Label) : proj a ∈ O := by
  rw [proj_apply]
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  exact sum_mem fun _ _ ↦ mul_mem (intCast_mem _ _) (pow_mem hz _)

private def scale (k : ℕ) : Label := goldenRoot k 1 + goldenRoot k 1

private theorem proj_scale (k : ℕ) : proj (scale k) = chordScale k := by
  rw [scale, map_add, proj_goldenRoot, chordScale, Complex.ofReal_sub, Complex.ofReal_one,
    show dir 1 = zeta by simp [dir],
    show E = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
  ring

private theorem scale_bounds (k : ℕ) :
    2 * φ ^ k ≤ ‖internal (scale k)‖ ∧ ‖internal (scale k)‖ ≤ 4 * φ ^ k := by
  rw [scale, internal_add, ← two_mul, norm_mul, Complex.norm_two, norm_internal_goldenRoot]
  have hl : 1 ≤ longChord := by nlinarith [longChord_pos, longChord_sq, Real.goldenRatio_pos]
  have hu : longChord ≤ 2 := by nlinarith [longChord_sq, Real.goldenRatio_lt_two]
  have hφ := Real.goldenRatio_pos
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ φ ^ k by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ φ ^ k by positivity)]

private theorem scaled_affine (k : ℕ) (a : Label) :
    ∃ x ∈ O, chordScale k * proj a = 2 * E * x := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have ht : ((φ - 1 : ℝ) : ℂ) ∈ O := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← zeta_add_zeta_pow_four]
    exact add_mem hz (pow_mem hz _)
  exact ⟨_, mul_mem (pow_mem ht k) (proj_mem a), by rw [chordScale]; ring⟩

private theorem global_label (k : ℕ) (w : List Letter) :
    ∃ (i : Fin 5) (a : Label), ∀ z, globalWord 5 w z =
      dir i * (z + 1) - 1 + chordScale k * proj a := by
  obtain ⟨j, x, hx, he⟩ := globalWord_form w
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have hφ : (φ : ℂ) ∈ O := by
    rw [← neg_neg (φ : ℂ), ← zeta_sq_add_zeta_cube]
    exact neg_mem (add_mem (pow_mem hz _) (pow_mem hz _))
  obtain ⟨a, ha⟩ := of_adjoin (mul_mem (pow_mem hφ k) hx)
  refine ⟨⟨j % 5, Nat.mod_lt _ (by decide)⟩, a, fun z ↦ ?_⟩
  have hunit : ((φ - 1 : ℝ) : ℂ) * (φ : ℂ) = 1 := by
    norm_cast
    linear_combination Real.goldenRatio_sq
  simp only [dir, zeta_pow_mod, he, chordScale, ha]
  have hh : ((φ - 1 : ℝ) : ℂ) ^ k * (φ : ℂ) ^ k = 1 := by
    rw [← mul_pow, hunit, one_pow]
  linear_combination -(2 * E * x) * hh

private def constant (k : ℕ) (i : Fin 5) (a : Label) : Label :=
  basis i - basis 0 + convolution (scale k) a

private theorem proj_constant (k : ℕ) (i : Fin 5) (a : Label) :
    proj (constant k i a) = dir i - 1 + chordScale k * proj a := by
  simp [constant, proj_convolution, proj_scale]

private theorem internal_offset (i : Fin 5) : ‖internal (basis i - basis 0)‖ ≤ 2 := by
  rw [internal_sub]
  exact (norm_sub_le ..).trans (by simp [internal_basis, norm_dir]; norm_num)

variable {r ρ σ : ℝ} {z : ℂ} {N k : ℕ}

private theorem replay (hρ : 0 ≤ ρ) (hs : 2 * ρ < σ) (hr : σ < r - ρ - R) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N k : ℕ, A * φ ^ k ≤ N → 2 * ρ + 8 * ‖chordScale k‖ ≤ σ →
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (i : Fin 5) (a : Label), ‖internal a‖ ≤ 12 →
      ∀ x : ℂ, ‖x‖ ≤ 8 → chordScale k * x =
        (dir i - 1) * (z + 1) + chordScale k * proj a → x ∈ photograph r N z k := by
  obtain ⟨s, hs', C, hC⟩ := strict_depthImage_words (by linarith : 0 < σ) hr
  let A : ℝ := 100 * (C + 1 : ℝ)
  refine ⟨A, by unfold A; linarith [Nat.cast_nonneg (α := ℝ) C],
    fun N k hN hk z hz i a hi x hx he ↦ ?_⟩
  let b := constant k i a
  have hp : ‖proj b‖ ≤ σ := by
    have hb : proj b = chordScale k * x - (dir i - 1) * z := by
      rw [show b = constant k i a from rfl, proj_constant]; linear_combination -he
    rw [hb]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, norm_mul]
    have hd : ‖dir i - 1‖ ≤ 2 := (norm_sub_le ..).trans (by rw [norm_dir, norm_one]; norm_num)
    linarith [mul_le_mul hd hz (norm_nonneg _) (by norm_num),
      mul_le_mul_of_nonneg_left hx (norm_nonneg (chordScale k))]
  obtain ⟨u, hu, he'⟩ := scaled_affine k a
  have ho : proj b ∈ orbit 5 5 (r - ρ) (r - ρ) 0 :=
    (mem_orbit_zero_iff_cyclotomic (hp.trans_lt hr)).mpr
      ⟨i, u, hu, by rw [show b = constant k i a from rfl, proj_constant, he']; rfl⟩
  have hk' : 1 ≤ φ ^ k := one_le_pow₀ Real.one_lt_goldenRatio.le
  have hv : ‖starInternal (proj b)‖ ≤ ⌈50 * φ ^ k⌉₊ := by
    rw [starInternal_proj, show b = constant k i a from rfl, constant, internal_add,
      internal_convolution]
    refine (norm_add_le ..).trans (le_trans ?_ (Nat.le_ceil _))
    rw [norm_mul]
    linarith [internal_offset i, mul_le_mul (scale_bounds k).2 hi (norm_nonneg _)
      (by linarith : 0 ≤ 4 * φ ^ k)]
  obtain ⟨w, hw, hvalid, hq⟩ := hC _ _ ho hp hv
  have hw' : w.length ≤ N := by
    refine hw.trans ?_
    have hcc : (C : ℝ) * ((⌈50 * φ ^ k⌉₊ : ℝ) + 1) ≤ N := by
      refine le_trans ?_ hN
      unfold A
      nlinarith [Nat.cast_nonneg (α := ℝ) C, mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (by linarith : 0 ≤ 50 * φ ^ k)).le (Nat.cast_nonneg (α := ℝ) C)]
    exact_mod_cast hcc
  have hwz := wordValid_add (v := z) hvalid
  rw [zero_add] at hwz
  refine ⟨w, hw', ?_⟩
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid (hwz.mono (by linarith))]
  obtain ⟨j, d, hd⟩ := global_label k w
  obtain ⟨v, hv', hv''⟩ := scaled_affine k d
  rw [hd, zero_add, mul_one, show b = constant k i a from rfl, proj_constant] at hq
  have hij : j = i := by
    by_contra hne
    exact affine_classes_zero_ne hne hv' hu (by rw [← hv'', ← he']; exact hq)
  subst j
  rw [hd]
  linear_combination hq - he

private theorem outer_bound {A : ℝ} (hA : 1 ≤ A) (hn : 1 ≤ N)
    (hk : (N : ℝ) < A * φ ^ (k + 1)) {x : ℂ} (hx : x ∈ photograph r N z k) :
    ∃ (i : Fin 5) (a : Label), chordScale k * x =
      (dir i - 1) * (z + 1) + chordScale k * proj a ∧ ‖internal a‖ ≤ 4 * A := by
  obtain ⟨w, hw, he⟩ := hx
  obtain ⟨v, hv, -, hv'⟩ := exists_short_globalWord r w z
  obtain ⟨i, a, ha⟩ := global_label k v
  refine ⟨i, a, by linear_combination -he - hv' + ha z, ?_⟩
  obtain ⟨_, b, _, hb, -, hbound⟩ := globalWord_affine_bound v
  have he' : proj b = proj (constant k i a) := by
    simpa only [zero_add, mul_one, mul_zero, proj_constant] using (hb 0).symm.trans (ha 0)
  have hi := congrArg starInternal he'
  rw [starInternal_proj, starInternal_proj] at hi
  have hu : ‖internal (constant k i a)‖ ≤ 2 * (N : ℝ) := by
    rw [← hi]
    exact hbound.trans (mul_le_mul
      (by nlinarith [longChord_sq, Real.goldenRatio_lt_two] : longChord ≤ 2)
      (by exact_mod_cast hv.trans hw) (by positivity) (by norm_num))
  rw [constant, internal_add] at hu
  have hh := norm_sub_le_of_le hu (internal_offset i)
  rw [add_sub_cancel_left, internal_convolution, norm_mul] at hh
  have hg : (N : ℝ) < A * (φ ^ k * 2) := by
    rw [pow_succ] at hk
    exact hk.trans_le (by gcongr; linarith [Real.goldenRatio_lt_two])
  have hφ := Real.goldenRatio_pos
  apply le_of_mul_le_mul_left _ (show 0 < 2 * φ ^ k by positivity)
  linarith [mul_le_mul_of_nonneg_right (scale_bounds k).1 (norm_nonneg (internal a)),
    show (1 : ℝ) ≤ N by exact_mod_cast hn]

private theorem physical_scale (k : ℕ) :
    2 ≤ ‖chordScale k‖ * φ ^ k ∧ ‖chordScale k‖ * φ ^ k ≤ 4 := by
  rw [← proj_scale, scale, map_add, ← two_mul, norm_mul, Complex.norm_two,
    norm_proj_goldenRoot, mul_assoc, mul_assoc, ← mul_pow,
    show (φ - 1) * φ = 1 by nlinarith [Real.goldenRatio_sq], one_pow, mul_one]
  constructor <;> nlinarith [shortChord_pos, shortChord_sq, Real.goldenRatio_lt_two,
    Real.goldenRatio_pos]

/-- The depth and crop constants are uniform in the seed. The scale index can be
chosen before the seed is known. -/
theorem moving_witnesses (hρ : 0 ≤ ρ) (hr : 3 * ρ < r - R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      2 ≤ N * ‖chordScale k‖ ∧ N * ‖chordScale k‖ ≤ 2 * B ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∃ p, Witnesses (photograph r N z k) p B := by
  obtain ⟨σ, hs, hs'⟩ := exists_between (by linarith : 2 * ρ < r - ρ - R)
  obtain ⟨A, hA, hit⟩ := replay hρ hs hs'
  have hpos : 0 < A := by linarith
  refine ⟨4 * A + 12, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈A⌉₊), eventually_ge_atTop ⌈64 * A / (σ - 2 * ρ)⌉₊,
    eventually_ge_atTop 1] with N hN hN' hn
  have hu : A ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hpos).mpr hu)
    Real.one_lt_goldenRatio
  rw [le_div_iff₀ hpos, mul_comm] at hk
  rw [div_lt_iff₀ hpos, mul_comm] at hk'
  have hφ := Real.goldenRatio_pos
  have hmax : (N : ℝ) * ‖chordScale k‖ ≤ 8 * A := by
    rw [pow_succ] at hk'
    calc
      _ ≤ A * (φ ^ k * 2) * ‖chordScale k‖ := by
        gcongr
        exact hk'.le.trans (by gcongr; linarith [Real.goldenRatio_lt_two])
      _ ≤ 8 * A := by linarith [mul_le_mul_of_nonneg_left (physical_scale k).2 hpos.le]
  refine ⟨k, ?_, by linarith, fun z hz ↦ ?_⟩
  · have h₁ : φ ^ k ≤ (N : ℝ) := (le_mul_of_one_le_left (by positivity) hA).trans hk
    linarith [mul_le_mul_of_nonneg_right h₁ (norm_nonneg (chordScale k)), (physical_scale k).1]
  have hsmall : 2 * ρ + 8 * ‖chordScale k‖ ≤ σ := by
    have h := (div_le_iff₀ (by linarith : 0 < σ - 2 * ρ)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast hN' : (⌈64 * A / (σ - 2 * ρ)⌉₊ : ℝ) ≤ N))
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by linarith)
    linarith
  let u := (zeta - 1) * (z + 1) / chordScale k
  obtain ⟨_, hy, hy'⟩ := penroseSide_cover 0 (-u)
  obtain ⟨l, rfl, -, -, hl⟩ := exists_label_of_penroseSide hy
  let p := u + proj l
  have hp : ‖p‖ ≤ 2 := by
    rw [show -u - proj l = -(u + proj l) by ring, norm_neg] at hy'
    unfold p
    linarith [Real.goldenRatio_lt_two]
  have hp' (i : Fin 5) : chordScale k * (proj (step true i) * p) =
      (dir i - 1) * (z + 1) + chordScale k * proj (convolution (step true i) l) := by
    rw [proj_convolution, ← proj_step_mul]
    unfold p u
    rw [mul_left_comm, mul_add, mul_div_cancel₀ _ (chordScale_ne_zero _)]
    ring
  have hl' (i : Fin 5) : ‖internal (convolution (step true i) l)‖ ≤ 12 := by
    rw [internal_convolution, norm_mul]
    exact (mul_le_mul (step_bounds true i).2 hl (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨p, hp, fun j ↦ ?_, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · apply hit N k hk hsmall z hz 0 (step false j)
    · exact (step_bounds false j).2.trans (by norm_num)
    · rw [← proj_step]; exact (step_bounds false j).1.trans (by norm_num)
    · simp [proj_step]
  · apply hit N k hk hsmall z hz i _ (hl' i) _ _ (hp' i)
    rw [norm_mul]
    exact (mul_le_mul (step_bounds true i).1 hp (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · obtain ⟨i, a, he, ha⟩ := outer_bound hA hn hk' hx
    refine ⟨i, a - convolution (step true i) l, ?_, ?_⟩
    · apply mul_left_cancel₀ (chordScale_ne_zero k)
      rw [mul_add, hp', he, map_sub]
      ring
    · rw [internal_sub]
      exact norm_sub_le_of_le ha (hl' i)

/-- No two-way match at inverse depth, simultaneously for every similarity and seed. -/
theorem moving_exclusion (hρ : 0 ≤ ρ) (hr : 3 * ρ < r - R) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      2 ≤ N * ‖chordScale k‖ ∧ N * ‖chordScale k‖ ≤ 2 * B ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ S : Set ℂ, RhombTiling S → CommonWindow S →
        ∀ t d : ℂ, d ≠ 0 → ¬ Matches (photograph r N z k) ((fun x ↦ t + d * x) '' S)
          10 (1 / (1000000 * B ^ 2)) := by
  obtain ⟨B, hB, h⟩ := moving_witnesses hρ hr
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with N hN
  obtain ⟨k, hk, hk', hh⟩ := hN
  refine ⟨k, hk, hk', fun z hz S ht hc t d hd ↦ ?_⟩
  obtain ⟨p, hp⟩ := hh z hz
  exact nine_site_test hB hp ht hc hd

end TDCSG.Five.GoldenPair

end
