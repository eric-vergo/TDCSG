/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.WordMarginStability
import TDCSG.CriticalRadius.RotationCentresSeven

/-!
# Effective orbit growth near a disk threshold

A large orbit has many distinct points accessible by short words. The arithmetic
gap prevents these labels from merging when the seed and both radii change.
At a common radius the same estimate gives a lower bound for the error of
the finite frame thresholds. The sevenfold application uses the certified
infinite orbit of zero, without assuming the certificate is optimal.
-/

@[expose] public section

open Set TDCSG.Continuation TDCSG.Supercritical

namespace TDCSG.CriticalRadius.WordMargin

open ProjectionHeight

variable {m n P Q U V L : ℕ} {r s r' s' H : ℝ} {x y : ℂ}

/-- Images of the seed by all signed physical words of length at most `L`. -/
def short (m n : ℕ) (r s : ℝ) (L : ℕ) (x : ℂ) : Set ℂ :=
  {z | ∃ w : List Letter, w.length ≤ L ∧ word m n r s w x = z}

theorem short_subset : short m n r s L x ⊆ orbit m n r s x := by
  rintro z ⟨w, -, rfl⟩
  exact word_mem_orbit _ _ _ _ _ _

private theorem self_mem : x ∈ short m n r s L x := ⟨[], Nat.zero_le _, rfl⟩

private theorem short_mono : short m n r s L x ⊆ short m n r s (L + 1) x := by
  rintro z ⟨w, hw, rfl⟩
  exact ⟨w, Nat.le_succ_of_le hw, rfl⟩

private theorem orbit_subset_of_stop (hn : 3 ≤ m.lcm n)
    (h : short m n r s (L + 1) x ⊆ short m n r s L x) :
    orbit m n r s x ⊆ short m n r s L x := by
  have hm := ne_zero_of_dvd_ne_zero (by omega : m.lcm n ≠ 0) (Nat.dvd_lcm_left _ _)
  have hn' := ne_zero_of_dvd_ne_zero (by omega : m.lcm n ≠ 0) (Nat.dvd_lcm_right _ _)
  have step (l : Letter) :
      MapsTo (l.perm (side m n l) (side r s l)) (short m n r s L x) (short m n r s L x) := by
    rintro z ⟨w, hw, rfl⟩
    exact h ⟨w ++ [l], by simpa using hw, word_append_singleton _ _ _ _ _ _ _⟩
  exact orbit_subset self_mem
    (mem_preserving_of_mapsTo hm (iterate_genA_self hm r) (step .a))
    (mem_preserving_of_mapsTo hn' (iterate_genB_self hn' s) (step .b))

/-- Before saturation each additional letter gives at least one new point. -/
theorem lt_encard_short (hn : 3 ≤ m.lcm n) (h : L < (orbit m n r s x).encard) :
    L < (short m n r s L x).encard := by
  induction L with
  | zero => exact_mod_cast encard_pos.mpr ⟨x, self_mem⟩
  | succ L ih =>
    by_cases he : short m n r s (L + 1) x ⊆ short m n r s L x
    · exact h.trans_le (encard_le_encard ((orbit_subset_of_stop hn he).trans short_mono))
    obtain ⟨z, hz, ho⟩ := not_subset.mp he
    have hs : insert z (short m n r s L x) ⊆ short m n r s (L + 1) x :=
      insert_subset hz short_mono
    apply (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mp
    refine le_trans ?_ (encard_le_encard hs)
    rw [encard_insert_of_notMem ho, Nat.cast_succ]
    exact add_le_add_left ((ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr
      (ih ((Nat.cast_le.mpr (Nat.le_succ L)).trans_lt h))) _

/-- If the orbit has at most `L` points, words of length at most `L` exhaust it. -/
theorem short_eq_orbit (hn : 3 ≤ m.lcm n) (h : (orbit m n r s x).encard ≤ L) :
    short m n r s L x = orbit m n r s x := by
  induction L with
  | zero =>
    have hp := encard_pos.mpr ⟨x, mem_orbit_self m n r s x⟩
    simp only [Nat.cast_zero] at h
    exact False.elim (hp.not_ge h)
  | succ L ih =>
    refine short_subset.antisymm ?_
    rcases le_or_gt (orbit m n r s x).encard L with hle | hgt
    · exact (ih hle).symm.subset.trans short_mono
    by_contra he
    obtain ⟨z, hz, ho⟩ := not_subset.mp he
    have hs : insert z (short m n r s L x) ⊆ orbit m n r s x :=
      insert_subset hz short_subset
    have hb := (encard_le_encard hs).trans h
    rw [encard_insert_of_notMem (fun h' ↦ ho (short_mono h')), Nat.cast_succ] at hb
    exact hb.not_gt ((ENat.add_lt_add_iff_right ENat.one_ne_top).mpr (lt_encard_short hn hgt))

/-- Every original endpoint admits a distinct perturbed representative.
The representative need not be independent of the chosen spelling. -/
theorem encard_short_le (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hs : Radius (m.lcm n) U V s) (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : dist x y + max |r' - r| |s' - s| <
      min (gap (m.lcm n) P Q L H r) (gap (m.lcm n) U V L H s)) :
    (short m n r s L x).encard ≤ (short m n r' s' L y).encard := by
  have rep (z : ℂ) (hz : z ∈ short m n r s L x) :
      ∃ w : List Letter, w.length ≤ L ∧ word m n r s w x = z := hz
  choose! f hf he using rep
  refine encard_le_encard_of_injOn (f := fun z ↦ word m n r' s' (f z) y)
    (fun z hz ↦ ⟨f z, hf z hz, rfl⟩) ?_
  intro a ha b hb hab
  by_contra hne
  exact word_ne hn hr hs hx hmove (hf a ha) (hf b hb) (by rwa [he a ha, he b hb]) hab

/-- More than `L` orbit points persist for all parameter changes within the
depth-`L` tolerance. Both reference radii may be different. -/
theorem lt_encard_orbit (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hs : Radius (m.lcm n) U V s) (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : dist x y + max |r' - r| |s' - s| <
      min (gap (m.lcm n) P Q L H r) (gap (m.lcm n) U V L H s))
    (h : L < (orbit m n r s x).encard) : L < (orbit m n r' s' y).encard :=
  (lt_encard_short hn h).trans_le
    ((encard_short_le hn hr hs hx hmove).trans (encard_le_encard short_subset))

/-- For a fixed seed with at most `L` orbit points, depth `L` suffices to
certify equality of the two orbits under a change of radii. -/
theorem orbit_eq (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hs : Radius (m.lcm n) U V s) (hx : CyclotomicSize (m.lcm n) H x)
    (hmove : max |r' - r| |s' - s| < min (gap (m.lcm n) P Q L H r) (gap (m.lcm n) U V L H s))
    (h : (orbit m n r s x).encard ≤ L) : orbit m n r s x = orbit m n r' s' x := by
  have he : short m n r s L x = short m n r' s' L x := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (word_eq hn hr hs hx hmove hw).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, word_eq hn hr hs hx hmove hw⟩
  rw [short_eq_orbit hn h] at he
  refine he.trans (short_eq_orbit hn ?_)
  by_contra! hgt
  exact (lt_encard_short hn hgt).not_ge (he ▸ h)

/-- Nearby finite orbit sizes bound how close one can get to an infinite seed. -/
theorem gap_le_move (hn : 3 ≤ m.lcm n) (hr : Radius (m.lcm n) P Q r)
    (hx : CyclotomicSize (m.lcm n) H x) (hi : (orbit m n r r x).Infinite)
    (h : (orbit m n r' s' y).encard ≤ L) :
    gap (m.lcm n) P Q L H r ≤ dist x y + max |r' - r| |s' - r| := by
  by_contra! hlt
  exact h.not_gt (lt_encard_orbit hn hr hr hx (lt_min hlt hlt)
    (by rw [hi.encard_eq]; exact ENat.natCast_lt_top _))

/-- An infinite orbit at an arithmetic seed puts every finite frame threshold
below the given radius by an explicit amount. -/
theorem threshold_gap (ha : Admissible m n) (hr : Radius (m.lcm n) P Q r)
    (hx : CyclotomicSize (m.lcm n) H x) (hi : (orbit m n r r x).Infinite) (k : ℕ) :
    threshold m n k + gap (m.lcm n) P Q (k + 1) H r ≤ r := by
  have hn := three_le_lcm ha
  by_contra! h
  let δ := gap (m.lcm n) P Q (k + 1) H r
  have hp : 0 < δ := gap_pos hr hx.nonneg _
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min (show r - δ < threshold m n k by dsimp [δ]; linarith) (sub_lt_self r hp))
  have hd : dist x x + max |t - r| |t - r| < δ := by
    rw [dist_self, zero_add, max_self, abs_of_neg (sub_neg.mpr (lt_min_iff.mp ht').2)]
    linarith
  have hcard : ((k + 1 : ℕ) : ℕ∞) < (orbit m n t t x).encard :=
    lt_encard_orbit hn hr hr hx (lt_min hd hd) (by rw [hi.encard_eq]; exact ENat.natCast_lt_top _)
  apply (lt_min_iff.mp ht').1.not_ge
  apply (isLeast_threshold ha k).2
  refine ⟨x, ?_⟩
  rw [← image_frames_eq_orbit (by omega : m.lcm n ≠ 0) x t] at hcard
  have hle := hcard.trans_le (encard_image_le _ _)
  rw [show k + 2 = (k + 1).succ by rfl, Nat.cast_succ]
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr hle

local notation "B" => (1.623576155884372 : ℝ)
local notation "P₇" => (405894038971093 ^ 2 : ℕ)
local notation "Q₇" => (250000000000000 ^ 2 : ℕ)

/-- The reduced fraction for the sevenfold certificate gives a nonintegral
rational square. -/
theorem seven_radius : Radius 7 P₇ Q₇ B :=
  Radius.of_ratio (by norm_num) (by decide) (by decide) (by norm_num)

/-- A simpler inverse fourth power below the exact sevenfold gap at zero. -/
theorem seven_gap (L : ℕ) :
    1 / (2 * 10 ^ 88 * (L + 1 : ℝ) ^ 4) ≤ gap 7 P₇ Q₇ L 0 B := by
  unfold gap
  rw [Nat.totient_prime (by decide : Nat.Prime 7), show (7 - 1) / 2 - 1 = 2 by decide]
  apply one_div_le_one_div_of_le (by positivity)
  have h : (P₇ : ℝ) + Q₇ * (0 + 2 * L + 1 : ℝ) ^ 2 ≤
      4 * Q₇ * (L + 1 : ℝ) ^ 2 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) L]
  calc
    _ ≤ (Q₇ : ℝ) * (2 * B + 1) * (4 * Q₇ * (L + 1 : ℝ) ^ 2) ^ 2 := by gcongr
    _ = (Q₇ : ℝ) * (2 * B + 1) * (4 * (Q₇ : ℝ)) ^ 2 * (L + 1 : ℝ) ^ 4 := by
      rw [mul_pow, ← pow_mul, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Simultaneous strict slack at zero for every accepted spelling of length at most `L`. -/
theorem seven_slack {w : List Letter} (hw : w.length ≤ L) (h : wordCost 7 w 0 ≤ B) :
    wordCost 7 w 0 + 1 / (2 * 10 ^ 88 * (L + 1 : ℝ) ^ 4) ≤ B :=
  (add_le_add_right (seven_gap L) _).trans
    (wordCost_slack (by decide) seven_radius (.zero _) hw h)

/-- The nearby orbit has at least `L + 1` points. The certificate radius need
not equal the first radius. -/
theorem seven_orbit (h : ‖y‖ + max |r - B| |s - B| < 1 / (2 * 10 ^ 88 * (L + 1 : ℝ) ^ 4)) :
    L < (orbit 7 7 r s y).encard := by
  have hr : Radius (Nat.lcm 7 7) P₇ Q₇ B := by simpa using seven_radius
  by_contra! hle
  have hd := gap_le_move (by decide) hr (.zero _) RotationCentres.seven_zero hle
  rw [dist_zero_left, Nat.lcm_self] at hd
  exact (h.trans_le (seven_gap L)).not_ge hd

/-- Error below the certificate for every finite frame count, without identifying
the limit of those counts with the certificate. -/
theorem seven_threshold (k : ℕ) :
    threshold 7 7 k + 1 / (2 * 10 ^ 88 * (k + 2 : ℝ) ^ 4) ≤ B := by
  have hr : Radius (Nat.lcm 7 7) P₇ Q₇ B := by simpa using seven_radius
  have ha : Admissible 7 7 := by norm_num [Admissible]
  have h := threshold_gap ha hr (.zero _) RotationCentres.seven_zero k
  rw [Nat.lcm_self] at h
  apply le_trans _ h
  apply add_le_add_right
  have hg := seven_gap (k + 1)
  rwa [Nat.cast_succ, add_assoc, one_add_one_eq_two] at hg

end TDCSG.CriticalRadius.WordMargin

end
