/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Bounded words, strict motions and a test for transcendence

The orbit-size test allows integral squares and works with any number
field containing the rotations and the candidate square. It needs
unbounded orbit sizes strictly below the candidate at the same seed.
-/

open Set Metric TDCSG TDCSG.Continuation TDCSG.Family TDCSG.CriticalRadius
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.WordMargin

namespace WordMarginChecks

variable {m n L : ℕ} {H r s t : ℝ} {x y : ℂ}

local notation "B" => (1.623576155884372 : ℝ)
section

local notation "R" => Real.sqrt (3 / 2)
local notation "S" => Real.sqrt (1 / 2)
local notation "N" => Nat.lcm 5 7

theorem left_input : Radius N 3 2 R :=
  Radius.of_ratio (by positivity) (by decide) (by decide) (by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num)

theorem right_input : Radius N 1 2 S :=
  Radius.of_ratio (by positivity) (by decide) (by decide) (by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num)

/-- After an inactive inverse on the right, the inverse on the left is active. -/
theorem mixed_skip (h : ‖y‖ + max |r - R| |s - S| < min (gap N 3 2 1 0 R) (gap N 1 2 1 0 S)) :
    s < dist y Letter.bInv.center ∧ dist (word 5 7 r s [.bInv] y) Letter.aInv.center < r := by
  rw [← dist_zero_left] at h
  have test {w : List Letter} (hw : w.length ≤ 1) :=
    stable (m := 5) (n := 7) (by decide) left_input right_input (.zero _) h hw
  have hR : 1 < R := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hS : S < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  have hd : S < dist (0 : ℂ) Letter.bInv.center := by
    simpa [Letter.center, rightCenter] using hS
  have hi : word 5 7 R S [.bInv] 0 = 0 :=
    Equiv.Perm.inv_eq_iff_eq.mpr (permB_apply_of_notMem (mt mem_closedBall.mp hd.not_ge)).symm
  constructor
  · exact ((test (w := []) (by decide)).2 .bInv).resolve_left (fun ht ↦ hd.not_gt ht.1) |>.2
  · have ha : dist (word 5 7 R S [.bInv] 0) Letter.aInv.center < R := by
      rw [hi]
      simpa [Letter.center, leftCenter] using hR
    exact ((test (w := [.bInv]) le_rfl).2 .aInv).resolve_right (fun ht ↦ ha.not_gt ht.1) |>.2

/-- Move the seed and both radii at once by an explicit positive displacement. -/
theorem mixed_move :
    ∃ ε > (0 : ℝ), S - ε < dist (ε : ℂ) Letter.bInv.center ∧
      dist (word 5 7 (R + ε) (S - ε) [.bInv] ε) Letter.aInv.center < R + ε := by
  let δ := min (gap N 3 2 1 0 R) (gap N 1 2 1 0 S)
  have hδ : 0 < δ := lt_min (gap_pos left_input le_rfl _) (gap_pos right_input le_rfl _)
  let ε := δ / 3
  have hp : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hp, mixed_skip ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, add_sub_cancel_left, sub_right_comm, sub_self,
    zero_sub, abs_neg, max_self, abs_of_pos hp]
  change ε + ε < δ
  unfold ε
  linarith

/-- A tie destroys uniform two-sided stability already at the first test. -/
theorem tie (ε : ℝ) (hε : 0 < ε) :
    dist (word 5 7 1 1 [] 0) Letter.a.center ≤ 1 ∧
    ¬dist (word 5 7 (1 - ε) 1 [] 0) Letter.a.center ≤ 1 - ε := by
  norm_num [word, Letter.center, leftCenter]
  linarith

/-- Even in the arithmetic regime, moving off a rotation centre splits two
outputs that agree at the original seed. -/
theorem split (ε : ℝ) (hε : 0 < ε) :
    word 5 7 R S [.a] (-1) = word 5 7 R S [] (-1) ∧
    ∃ y, dist (-1 : ℂ) y < ε ∧ word 5 7 R S [.a] y ≠ word 5 7 R S [] y := by
  have act (z : ℂ) (hz : dist z (-1) ≤ R) : word 5 7 R S [.a] z = Letter.a.glob 5 z :=
    Letter.perm_apply_of_mem (mem_closedBall.mpr hz)
  constructor
  · rw [act _ (by rw [dist_self]; positivity)]
    simp [word, Letter.glob, Letter.center, leftCenter]
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε (by positivity : 0 < R))
  let z := (-1 : ℂ) + a
  have hd : dist z (-1) = a := by simp [z, dist_eq_norm, abs_of_pos ha]
  refine ⟨z, by rw [dist_comm, hd]; exact (lt_min_iff.mp ha').1, ?_⟩
  rw [act z (hd.trans_le (lt_min_iff.mp ha').2.le)]
  intro h
  have h' : (Letter.a.factor 5 - 1) * (a : ℂ) = 0 := by
    simp only [Letter.glob, Letter.center, leftCenter, z, word] at h
    linear_combination h
  exact (mul_ne_zero (sub_ne_zero.mpr
    ((isPrimitiveRoot_factor (by decide : 5 ≠ 0)).ne_one (by decide)))
    (Complex.ofReal_ne_zero.mpr ha.ne')) h'

end

noncomputable def allowance (L : ℕ) : ℝ :=
  1 / (2 * 10 ^ 88 * (L + 1 : ℝ) ^ 4)

theorem allowance_pos (L : ℕ) : 0 < allowance L := by
  unfold allowance
  positivity

set_option maxRecDepth 4096 in
/-- The full affine frame gives a strict motion below the sevenfold certificate
with one radius for all spellings within the length bound. -/
theorem seven_motion {w : List Letter} {u : ℂ} (hw : w.length ≤ L)
    (hv : WordValid 7 B w 0 0) (he : ∀ z, globalWord 7 w z = u * (z - 0) + y) :
    ∃ a : Motion 7 (B - allowance L / 2) 0 y, a.slope = u := by
  have h := seven_slack hw ((wordCost_le_iff (by norm_num : 0 ≤ B)).mpr hv)
  change wordCost 7 w 0 + allowance L ≤ B at h
  have half {u v d : ℝ} (h : u + d ≤ v) (hd : 0 < d) : u < v - d / 2 := by linarith
  have hl := half h (allowance_pos L)
  refine ⟨⟨u, wordCost 7 w 0, hl, ?_⟩, rfl⟩
  exact (mem_frameEndpoints_iff_reachableFrame (by decide)).mp
    ⟨w, (wordCost_le_iff (wordCost_nonneg 7 w 0)).mp le_rfl, he⟩

theorem seven_below :
    100 < (orbit 7 7 (B - 1 / 10 ^ 97) (B - 1 / 10 ^ 97) 0).encard := by
  exact seven_orbit (L := 100) (by norm_num)

/-- A larger orbit below the candidate forces an omitted test of bounded
conjugate size at a point of the smaller orbit. -/
theorem omitted_test (hn : 3 ≤ m.lcm n) (hx : CyclotomicSize (m.lcm n) H x)
    (hg : ∀ k : ℕ, ∃ s < r, k < (orbit m n s s x).encard)
    (ht : (orbit m n t t x).encard ≤ L) :
    ∃ z : ℂ, CyclotomicSize (m.lcm n) (H + 2 * L + 1) z ∧ t < ‖z‖ ∧ ‖z‖ < r := by
  obtain ⟨a, ha, hbig⟩ := hg L
  by_contra hex
  have step (j : ℕ) (l : Letter) (hj : l.perm j t ∈ GG m n t t) :
      MapsTo (l.perm j a) (orbit m n t t x) (orbit m n t t x) := by
    intro z hz
    by_cases h : z ∈ closedBall l.center a
    · have hz' := hz
      rw [← short_eq_orbit hn ht] at hz'
      obtain ⟨w, hw, he⟩ := hz'
      have hmem : z ∈ closedBall l.center t := by
        rw [mem_closedBall]
        by_contra! ho
        have hsize := word_size (r := t) (s := t) hn hx hw
        rw [he] at hsize
        rw [dist_eq_norm] at ho
        exact hex ⟨z - l.center, hsize.sub (center_size _ _), ho,
          by rw [← dist_eq_norm]; exact (mem_closedBall.mp h).trans_lt ha⟩
      rw [Letter.perm_apply_of_mem h, ← Letter.perm_apply_of_mem hmem]
      exact apply_mem_orbit hj hz
    · have hf : diskPerm j l.center a z = z := diskRotation_of_notMem h
      have hf' : l.perm j a z = z := by
        cases l <;> first | exact hf | exact Equiv.Perm.inv_eq_iff_eq.mpr hf.symm
      rwa [hf']
  have hm := ne_zero_of_dvd_ne_zero (by omega : m.lcm n ≠ 0) (Nat.dvd_lcm_left _ _)
  have hn' := ne_zero_of_dvd_ne_zero (by omega : m.lcm n ≠ 0) (Nat.dvd_lcm_right _ _)
  have hsub : orbit m n a a x ⊆ orbit m n t t x :=
    orbit_subset (mem_orbit_self _ _ _ _ _)
      (mem_preserving_of_mapsTo hm (iterate_genA_self hm a) (step m .a (permA_mem_GG _ _ _ _)))
      (mem_preserving_of_mapsTo hn' (iterate_genB_self hn' a) (step n .b (permB_mem_GG _ _ _ _)))
  exact hbig.not_ge ((encard_le_encard hsub).trans ht)

/-- The degree is that of any number field containing the rotations and the
squared candidate. The bound also covers candidates admitting exact rim ties. -/
theorem orbit_separation {K : IntermediateField ℚ ℂ} [NumberField K]
    (hn : 3 ≤ m.lcm n) (hx : CyclotomicSize (m.lcm n) H x)
    (hg : ∀ k : ℕ, ∃ s < r, k < (orbit m n s s x).encard)
    (hK : cyclotomicField (m.lcm n) ≤ K) (hr : (↑(r ^ 2) : ℂ) ∈ K) :
    ∃ C > (0 : ℝ), ∀ (L : ℕ) (t : ℝ), 0 ≤ t → (orbit m n t t x).encard ≤ L →
      1 ≤ C * (r ^ 2 - t ^ 2) * (H + 2 * L + 1) ^ (2 * (Module.finrank ℚ K / 2 - 1)) := by
  obtain ⟨C, hC, hsep⟩ := exists_cyclotomic_quotient_separation hn hK hr
  refine ⟨C, hC, fun L t ht hc ↦ ?_⟩
  obtain ⟨z, hz, hl, hu⟩ := omitted_test hn hx hg hc
  have ha : CyclotomicSize (m.lcm n) ((H + 2 * L + 1) ^ 2) (Complex.ofReal (‖z‖ ^ 2 * 1)) := by
    rw [mul_one, Complex.ofReal_pow, ← Complex.mul_conj', sq]
    exact hz.mul hz.conj
  have hb : CyclotomicSize (m.lcm n) ((H + 2 * L + 1) ^ 2) (↑(1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    have hH : 0 ≤ H := hx.nonneg
    exact (CyclotomicSize.one _).mono (one_le_pow₀
      (le_add_of_nonneg_left (by positivity)))
  have hlt := pow_lt_pow_left₀ hu (norm_nonneg _) (by decide : 2 ≠ 0)
  have h := hsep _ 1 _ hlt.ne one_pos ha hb
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), mul_one, ← pow_mul] at h
  refine h.trans ?_
  have := hx.nonneg
  gcongr

/-- A conditional transcendence test based on orbit size at one fixed seed. -/
theorem transcendental_of_slow_growth (hn : 3 ≤ m.lcm n) (hx : CyclotomicSize (m.lcm n) H x)
    (hg : ∀ k : ℕ, ∃ s < r, k < (orbit m n s s x).encard)
    (hsmall : ∀ e : ℕ, ∀ C > (0 : ℝ), ∃ (L : ℕ) (t : ℝ), 0 ≤ t ∧ t < r ∧
      (orbit m n t t x).encard ≤ L ∧ C * (r ^ 2 - t ^ 2) * (H + 2 * L + 1) ^ e < 1) :
    Transcendental ℚ r := by
  intro hr
  let K := cyclotomicField (m.lcm n) ⊔ IntermediateField.adjoin ℚ {(↑(r ^ 2) : ℂ)}
  have hi : IsIntegral ℚ (Letter.factor (m.lcm n) .a) := by
    apply IsIntegral.of_pow (show 0 < m.lcm n by omega)
    rw [(isPrimitiveRoot_factor (by omega : m.lcm n ≠ 0)).pow_eq_one]
    exact isIntegral_one
  let : FiniteDimensional ℚ (cyclotomicField (m.lcm n)) :=
    IntermediateField.adjoin.finiteDimensional hi
  have hs : IsIntegral ℚ (↑(r ^ 2) : ℂ) :=
    ((isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mpr (hr.pow 2)).isIntegral
  let := IntermediateField.adjoin.finiteDimensional hs
  let : NumberField K := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  have hmem : (↑(r ^ 2) : ℂ) ∈ K := (show IntermediateField.adjoin ℚ {(↑(r ^ 2) : ℂ)} ≤ K
    from le_sup_right) (IntermediateField.subset_adjoin _ _ (mem_singleton _))
  obtain ⟨C, hC, hsep⟩ := orbit_separation hn hx hg le_sup_left hmem
  obtain ⟨L, t, ht, -, hc, hlt⟩ := hsmall (2 * (Module.finrank ℚ K / 2 - 1)) C hC
  exact hlt.not_ge (hsep L t ht hc)

set_option maxRecDepth 4096 in
/-- The growth hypothesis is realized at the sevenfold certificate. -/
theorem seven_growth (k : ℕ) :
    ∃ t < B, k < (orbit 7 7 t t 0).encard := by
  let d := allowance k
  have hd : 0 < d := allowance_pos k
  refine ⟨B - d / 2, sub_lt_self B (half_pos hd), seven_orbit ?_⟩
  rw [norm_zero, zero_add, max_self, sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_pos (half_pos hd)]
  exact half_lt_self hd

/-- The small-error hypothesis fails for this rational certificate. -/
theorem seven_obstruction :
    ¬ ∀ e : ℕ, ∀ C > (0 : ℝ), ∃ (L : ℕ) (t : ℝ), 0 ≤ t ∧ t < B ∧
      (orbit 7 7 t t 0).encard ≤ L ∧ C * (B ^ 2 - t ^ 2) * (2 * L + 1 : ℝ) ^ e < 1 := by
  intro h
  have hB : IsAlgebraic ℚ B := by
    rw [show B = ↑(1.623576155884372 : ℚ) by norm_num]
    exact isAlgebraic_ratCast ℚ _
  exact transcendental_of_slow_growth (by decide) (.zero _) seven_growth
    (by simpa only [zero_add] using h) hB

#print axioms left_input
#print axioms right_input
#print axioms mixed_skip
#print axioms mixed_move
#print axioms tie
#print axioms split
#print axioms allowance_pos
#print axioms seven_motion
#print axioms seven_below
#print axioms omitted_test
#print axioms orbit_separation
#print axioms transcendental_of_slow_growth
#print axioms seven_growth
#print axioms seven_obstruction

end WordMarginChecks
