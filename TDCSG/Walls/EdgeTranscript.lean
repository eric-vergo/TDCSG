/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.EdgeTranscriptBasic
public import TDCSG.Physics.SingleSeed
public import TDCSG.Walls.PortalPenrosePatch
import all TDCSG.Physics.SingleSeedPenrose
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Disk transcripts of fivefold Penrose edges

Finite binary observations do not separate scaled Penrose edges from nearby
pairs in the zero orbit with the same displacement.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Five
open scoped Topology goldenRatio

namespace TDCSG.Five.EdgeTranscript

open Cyc Label Scan

local notation "R" => criticalRadius 5
local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- Sites in the open central ball of the zero orbit. -/
noncomputable def Central (r : ℝ) : Set ℂ :=
  orbit 5 5 r r 0 ∩ ball 0 (r - R)

/-- Both translated endpoints stay in the central orbit, miss the target
vertices, and agree with the original endpoints on the bounded transcripts. -/
def Collision (r : ℝ) (N : ℕ) (S : Set ℂ) (x y h : ℂ) : Prop :=
  x + h ∈ Central r \ S ∧ y + h ∈ Central r \ S ∧
    Same 5 r N x (x + h) ∧ Same 5 r N y (y + h)

/-- A finite-depth collision preserves any all-active segment translation from the record. -/
theorem Collision.wordValid_iff {r : ℝ} {N : ℕ} {S : Set ℂ} {x y h : ℂ}
    (hc : Collision r N S x y h) {w : List Letter} (hw : w.length ≤ N) :
    WordValid 5 r w x y ↔ WordValid 5 r w (x + h) (y + h) :=
  wordValid_iff_of_bits_eq (hc.2.2.1 w hw) (hc.2.2.2 w hw)

private theorem add_chordScale_mem_central {r : ℝ} {x : ℂ} {k : ℕ}
    (hx : x ∈ Central r) (hb : x + chordScale k ∈ ball 0 (r - R)) :
    x + chordScale k ∈ Central r := by
  refine ⟨(mem_orbit_zero_iff_cyclotomic (by simpa [mem_ball] using hb)).2 ?_, hb⟩
  obtain ⟨i, a, ha, he⟩ := exists_affine_of_mem_orbit_zero hx.1
  refine ⟨i, a + ((φ : ℂ) - 1) ^ k, add_mem ha (pow_mem tau_mem_adjoin _), ?_⟩
  rw [he, chordScale, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem tendsto_add_chordScale (x : ℂ) :
    Tendsto (fun k ↦ x + chordScale k) atTop (𝓝 x) := by
  simpa only [add_zero] using tendsto_const_nhds.add tendsto_chordScale

private theorem eventually_add_chordScale_notMem {S : Set ℂ}
    (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) (x : ℂ) :
    ∀ᶠ k in atTop, x + chordScale k ∉ S := by
  let B := (S ∩ closedBall 0 (‖x‖ + 1)) \ {x}
  have hB : B.Finite := (hS _).sdiff
  have hx : x ∈ Bᶜ := by simp [B]
  have hball := ball_mem_nhds x (show (0 : ℝ) < 1 by norm_num)
  have hnear := hB.isClosed.isOpen_compl.eventually_mem hx
  filter_upwards [(tendsto_add_chordScale x).eventually hnear,
    (tendsto_add_chordScale x).eventually hball] with k hk hkd
  intro hks
  apply hk
  refine ⟨⟨hks, mem_closedBall.mpr ?_⟩, ?_⟩
  · exact (dist_triangle _ x 0).trans (by rw [dist_zero_right]; linarith [mem_ball.mp hkd])
  · simpa using chordScale_ne_zero k

/-- Every sufficiently small golden chord shift gives the same bounded records
away from the tested rims, while avoiding the locally finite target at both ends. -/
theorem eventually_collision {r : ℝ} {N : ℕ} {S : Set ℂ} {x y : ℂ}
    (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) (hx : x ∈ Central r) (hy : y ∈ Central r)
    (hxr : OffRims 5 r N x) (hyr : OffRims 5 r N y) :
    ∀ᶠ k : ℕ in atTop, Collision r N S x y (chordScale k) := by
  have htx := tendsto_add_chordScale x
  have hty := tendsto_add_chordScale y
  filter_upwards [htx.eventually (isOpen_ball.eventually_mem hx.2),
    hty.eventually (isOpen_ball.eventually_mem hy.2),
    htx.eventually hxr.eventually_same, hty.eventually hyr.eventually_same,
    eventually_add_chordScale_notMem hS x, eventually_add_chordScale_notMem hS y] with
    k hxb hyb hxs hys hxS hyS
  exact ⟨⟨add_chordScale_mem_central hx hxb, hxS⟩,
    ⟨add_chordScale_mem_central hy hyb, hyS⟩, hxs, hys⟩

/-- Every pair of central orbit sites away from the tested rims has an arbitrarily
small nonzero common translation to two sites outside any locally finite target. -/
theorem exists_collision {r ε : ℝ} {N : ℕ} {S : Set ℂ} {x y : ℂ}
    (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) (hx : x ∈ Central r) (hy : y ∈ Central r)
    (hxr : OffRims 5 r N x) (hyr : OffRims 5 r N y) (hε : 0 < ε) :
    ∃ k : ℕ, ‖chordScale k‖ < ε ∧ Collision r N S x y (chordScale k) := by
  exact ((tendsto_chordScale.norm.eventually_lt_const (by simpa using hε)).and
    (eventually_collision hS hx hy hxr hyr)).exists

private theorem integral_zeta : IsIntegral ℤ zeta :=
  IsIntegral.of_pow (n := 5) (by decide) (zeta_pow_five ▸ isIntegral_one)

private theorem integral_of_mem_adjoin {a : ℂ} (ha : a ∈ O) : IsIntegral ℤ a := by
  apply (show O ≤ integralClosure ℤ ℂ from Algebra.adjoin_le ?_) ha
  rintro _ rfl
  exact integral_zeta

private theorem integral_pointE : IsIntegral ℤ E := by
  rw [show E = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
  exact integral_zeta.sub (integral_zeta.pow 2)

private theorem integral_zero_orbit_site {r : ℝ} {x : ℂ} (hx : x ∈ orbit 5 5 r r 0) :
    IsIntegral ℤ x := by
  obtain ⟨i, a, ha, rfl⟩ := exists_affine_of_mem_orbit_zero hx
  have htwo : IsIntegral ℤ (2 : ℂ) := by simpa using (isIntegral_intCast (B := ℂ) 2)
  exact ((integral_zeta.pow _).sub isIntegral_one).add
    ((htwo.mul integral_pointE).mul (integral_of_mem_adjoin ha))

/-- For a radius with nonintegral square, no signed word from the zero orbit
can reach the rim of either disk. The exclusion holds at every depth. -/
theorem offRims_of_not_isIntegral {r : ℝ} {x : ℂ} {N : ℕ}
    (hr : ¬ IsIntegral ℤ ((r : ℂ) ^ 2)) (hx : x ∈ orbit 5 5 r r 0) :
    OffRims 5 r N x := by
  intro w _ l he
  have hc : IsIntegral ℤ l.center := by
    cases l <;> simp only [Letter.center, leftCenter, rightCenter] <;>
      first | exact isIntegral_one | exact isIntegral_one.neg
  have hi := (integral_zero_orbit_site (applyWord_mem_orbit w hx)).sub hc
  apply hr
  rw [← he, dist_eq_norm, ← Complex.mul_conj']
  exact hi.mul (hi.map (Complex.conjAe.restrictScalars ℤ))

theorem finite_scaled_penrose (m k : ℕ) (L : ℝ) :
    (((chordScale k * ·) '' penroseSide m) ∩ closedBall 0 L).Finite := by
  refine ((finite_penrose_patch m 0 (L / ‖chordScale k‖)).image
    (chordScale k * ·)).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hL⟩
  refine ⟨x, ⟨hx, mem_closedBall.mpr ?_⟩, rfl⟩
  rw [dist_zero_right, le_div_iff₀ (norm_pos_iff.mpr (chordScale_ne_zero k)), mul_comm,
    ← norm_mul, ← dist_zero_right]
  exact mem_closedBall.mp hL

/-- At every sufficiently deep scale, every Penrose edge in the fixed crop
has arbitrarily near unused competitors for each finite signed depth. -/
theorem eventually_penrose_edge_collision {r : ℝ} (hr : R < r)
    (hi : ¬ IsIntegral ℤ ((r : ℂ) ^ 2)) (m : ℕ) (L : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {x y : ℂ}, ‖x‖ ≤ L → ‖y‖ ≤ L → PenroseEdge m x y →
      let a := chordScale k * x
      let b := chordScale k * y
      let S := (chordScale k * ·) '' penroseSide m
      a ∈ Central r ∧ b ∈ Central r ∧
        ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, Collision r N S a b (chordScale j) := by
  obtain ⟨s, hs, hs'⟩ := eventually_cyclotomic_ball_zero hr L
  have hl : ∀ᶠ k : ℕ in atTop, ‖chordScale k‖ * L < r - R :=
    (tendsto_chordScale.norm.mul_const L).eventually_lt_const (by simpa using sub_pos.mpr hr)
  filter_upwards [hs', hl] with k hk hkL x y hx hy hedge
  have hcentral {z : ℂ} (hz : z ∈ penroseSide m) (hzL : ‖z‖ ≤ L) :
      chordScale k * z ∈ Central r := by
    refine ⟨orbit_mono 5 5 hs.le hs.le 0 (hk.1 z (penroseSide_subset_adjoin m hz) hzL), ?_⟩
    rw [mem_ball, dist_zero_right, norm_mul]
    exact (mul_le_mul_of_nonneg_left hzL (norm_nonneg _)).trans_lt hkL
  have ha := hcentral hedge.1 hx
  have hb := hcentral hedge.2.1 hy
  exact ⟨ha, hb, fun N ↦ eventually_collision (finite_scaled_penrose m k) ha hb
    (offRims_of_not_isIntegral hi ha.1) (offRims_of_not_isIntegral hi hb.1)⟩

/-- A directed edge in the fixed crop and its arbitrarily close unused competitors
are transported by the same all-active word, even when the record also includes
all words up to a separately prescribed depth. -/
theorem eventually_penrose_edge_transport {r : ℝ} (hr : R < r)
    (hi : ¬ IsIntegral ℤ ((r : ℂ) ^ 2)) (m : ℕ) (L : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {x y : ℂ}, ‖x‖ ≤ L → ‖y‖ ≤ L → PenroseEdge m x y →
      let a := chordScale k * x
      let b := chordScale k * y
      let S := (chordScale k * ·) '' penroseSide m
      a ∈ Central r ∧ b ∈ Central r ∧
        ∃ w : List Letter, WordValid 5 r w a a ∧ applyWord 5 r w a = b ∧
          ∀ N : ℕ, ∀ᶠ j : ℕ in atTop, Collision r N S a b (chordScale j) ∧
            WordValid 5 r w (a + chordScale j) (a + chordScale j) ∧
            applyWord 5 r w (a + chordScale j) = b + chordScale j := by
  obtain ⟨s, hs, hs'⟩ := eventually_cyclotomic_ball_zero hr L
  filter_upwards [eventually_penrose_edge_collision hr hi m L, hs'] with k hc hk x y hx hy he
  obtain ⟨ha, hb, hcollision⟩ := hc hx hy he
  have hd : y - x ∈ O := sub_mem (penroseSide_subset_adjoin m he.2.1)
    (penroseSide_subset_adjoin m he.1)
  obtain ⟨w, hg, hv⟩ := hk.2 _ hd
  have hw := (hv x hx (by simpa using hy)).mono hs.le
  have hmove (h : ℂ) : globalWord 5 w (chordScale k * x + h) = chordScale k * y + h := by
    rw [hg]
    ring
  refine ⟨ha, hb, w, hw, ?_, fun N ↦ ?_⟩
  · rw [replay hw rfl]
    simpa only [add_zero] using hmove 0
  filter_upwards [hcollision (max N w.length)] with j hj
  refine ⟨⟨hj.1, hj.2.1, fun v hv ↦ hj.2.2.1 v (hv.trans (le_max_left ..)),
    fun v hv ↦ hj.2.2.2 v (hv.trans (le_max_left ..))⟩, ?_, ?_⟩
  · exact (wordValid_iff_of_bits_eq (hj.2.2.1 w (le_max_right ..))
      (hj.2.2.1 w (le_max_right ..))).mp hw
  · exact (replay hw (hj.2.2.1 w (le_max_right ..))).trans (hmove (chordScale j))

/-- The radius `5/2` is above the first fivefold threshold. -/
theorem criticalRadius_lt_five_halves : R < (5 / 2 : ℝ) := by
  rw [criticalRadius_five, Real.sqrt_lt' (by norm_num)]
  linarith [Real.goldenRatio_lt_two]

/-- The square of `5/2` is excluded by the integrality of all rim distances squared. -/
theorem not_isIntegral_five_halves_sq : ¬ IsIntegral ℤ (((5 / 2 : ℝ) : ℂ) ^ 2) := by
  have he : (((5 / 2 : ℝ) : ℂ) ^ 2) = ((25 / 4 : ℚ) : ℂ) := by norm_num
  rw [he, isIntegral_ratCast_iff]
  intro h
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.integer_of_integral h
  have hd : ((25 / 4 : ℚ)).den = 1 := hn ▸ Rat.den_intCast n
  norm_num at hd

end TDCSG.Five.EdgeTranscript

end
