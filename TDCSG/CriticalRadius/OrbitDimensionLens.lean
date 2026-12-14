/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FixedLensAlgebraicity
public import TDCSG.CriticalRadius.ProjectionHeightThreshold

/-!
# The arithmetic of the fixed lens

The three-block test only compares distances to cyclotomic integers
with conjugates of modulus at most seven. At a maximum of the entry
radius on the closure of the passing set, at least three distinct
centers must tie. Otherwise one could translate passing seeds in both
directions along a common bisector and enlarge the radius.
-/

@[expose] public section

open Complex Filter Metric Set TDCSG.Supercritical
open TDCSG.CriticalRadius.ProjectionHeight
open scoped Topology

namespace TDCSG.CriticalRadius.FixedLens

variable {m n N : ℕ} {p q : ℂ} {r s H : ℝ}

private def Agree (N : ℕ) (H : ℝ) (p q : ℂ) (r s : ℝ) : Prop :=
  ∀ c, CyclotomicSize N H c →
    (dist p c ≤ r ↔ dist q c ≤ s) ∧ (r ≤ dist p c ↔ s ≤ dist q c)

private theorem Agree.mono {L : ℝ} (h : Agree N H p q r s) (hl : L ≤ H) :
    Agree N L p q r s := fun c hc ↦ h c (hc.mono hl)

private theorem Agree.overlap (h : Agree N H p q r s) (hh : 1 ≤ H) :
    p ∈ overlap r ↔ q ∈ overlap s :=
  and_congr (h _ ((CyclotomicSize.one N).neg.mono hh)).1
    (h _ ((CyclotomicSize.one N).mono hh)).1

private theorem Agree.ge (h : Agree N H p q r s) (hh : 1 ≤ H) :
    r ≤ entry p ↔ s ≤ entry q := by
  rw [entry, entry, le_max_iff, le_max_iff]
  exact or_congr (h _ ((CyclotomicSize.one N).neg.mono hh)).2
    (h _ ((CyclotomicSize.one N).mono hh)).2

private theorem Agree.block (hn : m.lcm n ≠ 0) (h : Agree (m.lcm n) (H + 2) p q r s)
    {y : ℂ} (hy : y ∈ turns m n q) : ∃ x ∈ turns m n p, Agree (m.lcm n) H x y r s := by
  have aux {j : ℕ} {c : ℂ} (ht : Turn m n j c) (k : ℕ) :
      Agree (m.lcm n) H ((rotation j c)^[k] p) ((rotation j c)^[k] q) r s := by
    let u := Letter.factor j .a ^ k
    have hu : u ^ m.lcm n = 1 := by unfold u; rw [pow_right_comm, ht.pow hn, one_pow]
    have hu' := norm_eq_one_of_pow_eq_one hu hn
    let b := c - u * c
    have hc := ht.center (m.lcm n)
    have hb : CyclotomicSize (m.lcm n) 2 b :=
      (hc.sub ((CyclotomicSize.of_pow_eq_one hn hu).mul hc)).mono (by norm_num)
    intro a ha
    have ht' : CyclotomicSize (m.lcm n) (H + 2) ((a - b) / u) := by
      rw [div_eq_mul_inv]
      exact ((ha.sub hb).mul (CyclotomicSize.of_pow_eq_one hn
        (show u⁻¹ ^ m.lcm n = 1 by rw [inv_pow, hu, inv_one]))).mono (by simp)
    have hd (z : ℂ) : dist ((rotation j c)^[k] z) a = dist z ((a - b) / u) := by
      rw [← dist_affine_eq_dist_pullback hu', iterate_rotation]
      change dist (c + u * (z - c)) a = _
      rw [show c + u * (z - c) = u * z + b by unfold b; ring]
    rw [hd, hd]
    exact h _ ht'
  rcases hy with (⟨k, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨_, .inl ⟨k, rfl⟩, aux (.inl ⟨rfl, rfl⟩) k⟩
  · exact ⟨_, .inr ⟨k, rfl⟩, aux (.inr ⟨rfl, rfl⟩) k⟩

private theorem Agree.passing (hn : m.lcm n ≠ 0)
    (h : Agree (m.lcm n) 7 p q (entry p) (entry q)) (hp : p ∈ rimSeeds m n) :
    q ∈ rimSeeds m n := by
  have hm := ne_zero_of_dvd_ne_zero hn (Nat.dvd_lcm_left _ _)
  have hn' := ne_zero_of_dvd_ne_zero hn (Nat.dvd_lcm_right _ _)
  apply (mem_rimSeeds_iff (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn')).mpr
  intro b hb x hx ho y hy
  have aux : ∃ a ∈ anchors m n p, Agree (m.lcm n) 5 a b (entry p) (entry q) := by
    rcases hb with rfl | ⟨hb, hl, hr⟩
    · exact ⟨p, mem_insert .., h.mono (by norm_num)⟩
    obtain ⟨a, ha, hab⟩ := (h.mono (show (5 : ℝ) + 2 ≤ 7 by norm_num)).block hn hb
    have eq (c : ℂ) (hc : CyclotomicSize (m.lcm n) 1 c) (he : b ∈ sphere c (entry q)) :
        a ∈ sphere c (entry p) := by
      have he' := mem_sphere.mp he
      obtain ⟨h₁, h₂⟩ := hab c (hc.mono (by norm_num))
      exact mem_sphere.mpr ((h₁.mpr he'.le).antisymm (h₂.mpr he'.ge))
    exact ⟨a, .inr ⟨ha, eq _ (CyclotomicSize.one _).neg hl, eq _ (.one _) hr⟩, hab⟩
  obtain ⟨a, ha, hab⟩ := aux
  obtain ⟨u, hu, hux⟩ := (hab.mono (show (3 : ℝ) + 2 ≤ 5 by norm_num)).block hn hx
  obtain ⟨v, hv, hvy⟩ := (hux.mono (show (1 : ℝ) + 2 ≤ 3 by norm_num)).block hn hy
  exact (hvy.ge le_rfl).mp
    (rimTest_of_mem hp a ha u hu ((hux.overlap (by norm_num)).mpr ho) v hv)

private theorem farthest (N : ℕ) (p : ℂ) :
    ∃ a, CyclotomicSize N 7 a ∧ dist p a = entry p ∧ ∀ z, dist z a ≤ entry z := by
  rcases le_total (dist p leftCenter) (dist p rightCenter) with h | h
  · exact ⟨rightCenter, (CyclotomicSize.one N).mono (by norm_num),
      (max_eq_right h).symm, fun _ ↦ le_max_right ..⟩
  exact ⟨leftCenter, (CyclotomicSize.one N).neg.mono (by norm_num),
    (max_eq_left h).symm, fun _ ↦ le_max_left ..⟩

private def Stable (N : ℕ) (p z : ℂ) : Prop :=
  ∀ a, CyclotomicSize N 7 a → (dist p a < entry p → dist z a < entry z) ∧
    (entry p < dist p a → entry z < dist z a)

private theorem stable (hn : 3 ≤ N) (p : ℂ) : ∀ᶠ z in 𝓝 p, Stable N p z := by
  apply (eventually_all_finite (finite_cyclotomicSize hn 7)).mpr
  intro a _
  have hc : Continuous (fun z : ℂ ↦ dist z a) := continuous_id.dist continuous_const
  rcases lt_trichotomy (dist p a) (entry p) with h | h | h
  · filter_upwards [(isOpen_lt hc continuous_entry).eventually_mem h] with z hz
    exact ⟨fun _ ↦ hz, fun he ↦ (h.not_ge he.le).elim⟩
  · exact Eventually.of_forall fun _ ↦ ⟨fun he ↦ (he.ne h).elim, fun he ↦ (he.ne h.symm).elim⟩
  · filter_upwards [(isOpen_lt continuous_entry hc).eventually_mem h] with z hz
    exact ⟨fun he ↦ (h.not_ge he.le).elim, fun _ ↦ hz⟩

private theorem agree_of_shift {x y : ℂ} (hx : Stable N p x) (hy : Stable N p y)
    {d : ℝ} (hd : ∀ a, CyclotomicSize N 7 a → dist p a = entry p →
      dist y a ^ 2 - dist x a ^ 2 = d) : Agree N 7 x y (entry x) (entry y) := by
  have aux {z : ℂ} (hz : Stable N p z) :
      ∃ a, dist z a = entry z ∧ (∀ w, dist w a ≤ entry w) ∧ dist y a ^ 2 - dist x a ^ 2 = d := by
    obtain ⟨a, ha, he, hle⟩ := farthest N z
    exact ⟨a, he, hle, hd a ha ((hle p).eq_or_lt.resolve_right
      fun h ↦ (hz _ ha).1 h |>.ne he)⟩
  have hn (z : ℂ) : 0 ≤ entry z := dist_nonneg.trans (le_max_left ..)
  obtain ⟨a, ha, hal, ha'⟩ := aux hx
  obtain ⟨b, hb, hbl, hb'⟩ := aux hy
  have he : entry y ^ 2 - entry x ^ 2 = d := by
    rw [ha] at ha'
    rw [hb] at hb'
    linarith [(sq_le_sq₀ dist_nonneg (hn y)).mpr (hal y),
      (sq_le_sq₀ dist_nonneg (hn x)).mpr (hbl x)]
  intro c hc
  rcases lt_trichotomy (dist p c) (entry p) with h | h | h
  · exact ⟨iff_of_true ((hx c hc).1 h).le ((hy c hc).1 h).le,
      iff_of_false ((hx c hc).1 h).not_ge ((hy c hc).1 h).not_ge⟩
  · rw [← sq_le_sq₀ dist_nonneg (hn x), ← sq_le_sq₀ dist_nonneg (hn y),
      ← sq_le_sq₀ (hn x) dist_nonneg, ← sq_le_sq₀ (hn y) dist_nonneg]
    constructor <;> constructor <;> intro <;> linarith [hd _ hc h]
  · exact ⟨iff_of_false ((hx c hc).2 h).not_ge ((hy c hc).2 h).not_ge,
      iff_of_true ((hx c hc).2 h).le ((hy c hc).2 h).le⟩

/-- A small translation increasing the distance to one center while preserving
the difference of squared distances to a second. -/
theorem common_shift (p a b : ℂ) (hab : a ≠ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : ℂ, ‖v‖ < ε ∧ dist p a < dist (p + v) a ∧
      ∀ z, dist (z + v) b ^ 2 - dist z b ^ 2 = dist (z + v) a ^ 2 - dist z a ^ 2 := by
  let u := (b - a) * I
  have hu : u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab.symm) I_ne_zero
  let t := ε / 2 / ‖u‖
  have ht : 0 < t := by unfold t; positivity
  let v := (t : ℂ) * u
  have he : ‖v‖ = ε / 2 := by
    rw [show v = (t : ℂ) * u from rfl, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)
  have hsum : dist (p + v) a ^ 2 + dist (p + -v) a ^ 2 =
      2 * dist p a ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [← dist_zero_right v]
    simp only [dist_sq_eq_re_im, add_re, add_im, neg_re, neg_im, zero_re, zero_im]
    ring
  have eq (s : ℝ) (z : ℂ) :
      dist (z + s * u) b ^ 2 - dist z b ^ 2 = dist (z + s * u) a ^ 2 - dist z a ^ 2 := by
    simp only [dist_sq_eq_re_im, u, add_re, add_im, re_ofReal_mul, im_ofReal_mul,
      mul_I_re, mul_I_im, sub_re, sub_im]
    ring
  rcases lt_or_ge (dist p a) (dist (p + v) a) with h | h
  · exact ⟨v, by linarith, h, eq t⟩
  refine ⟨-v, by rw [norm_neg]; linarith, ?_, ?_⟩
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    have hv : 0 < ‖v‖ := he.symm ▸ half_pos hε
    linarith [(sq_le_sq₀ dist_nonneg dist_nonneg).mpr h, sq_pos_of_pos hv]
  · simpa only [ofReal_neg, neg_mul, v] using eq (-t)

/-- At every largest entry point there are three distinct tied cyclotomic
integers with conjugate bound seven. The point need only be a limit of
passing seeds. -/
theorem three_ties (h : Admissible m n) (hp : p ∈ closure (rimSeeds m n))
    (hmax : IsMaxOn entry (closure (rimSeeds m n)) p) :
    ∃ a b c, CyclotomicSize (m.lcm n) 7 a ∧ CyclotomicSize (m.lcm n) 7 b ∧
      CyclotomicSize (m.lcm n) 7 c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ∈ sphere p (entry p) ∧ b ∈ sphere p (entry p) ∧ c ∈ sphere p (entry p) := by
  have hn := three_le_lcm h
  obtain ⟨a, ha, he, hal⟩ := farthest (m.lcm n) p
  have mem {x : ℂ} (h : dist p x = entry p) : x ∈ sphere p (entry p) :=
    mem_sphere.mpr ((dist_comm ..).trans h)
  by_contra hex
  have aux : ∃ b, a ≠ b ∧ ∀ c, CyclotomicSize (m.lcm n) 7 c → dist p c = entry p →
      c = a ∨ c = b := by
    by_cases hb : ∃ b, CyclotomicSize (m.lcm n) 7 b ∧ a ≠ b ∧ dist p b = entry p
    · obtain ⟨b, hb, hab, heb⟩ := hb
      refine ⟨b, hab, fun c hc hec ↦ ?_⟩
      by_contra! hh
      exact hex ⟨a, b, c, ha, hb, hc, hab, hh.1.symm, hh.2.symm, mem he, mem heb, mem hec⟩
    exact ⟨a + 1, by simp, fun c hc hec ↦ .inl (by_contra fun h ↦ hb ⟨c, hc, Ne.symm h, hec⟩)⟩
  obtain ⟨b, hab, ht⟩ := aux
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp (stable hn p)
  obtain ⟨v, hv, hd, hshift⟩ := common_shift p a b hab ε hε
  have hc : Continuous (fun z : ℂ ↦ z + v) := continuous_id.add continuous_const
  have hv' : dist (p + v) p < ε := by simpa [dist_eq_norm] using hv
  have hd' : entry p < entry (p + v) := he.symm.trans_lt (hd.trans_le (hal _))
  have hz : ∀ᶠ z in 𝓝 p, Stable (m.lcm n) p z ∧ Stable (m.lcm n) p (z + v) ∧
      entry p < entry (z + v) := by
    filter_upwards [stable hn p, (isOpen_ball.preimage hc).eventually_mem
      (show p + v ∈ ball p ε from hv'),
      (isOpen_lt continuous_const (continuous_entry.comp hc)).eventually_mem hd'] with z hz hy hg
    exact ⟨hz, hs hy, hg⟩
  obtain ⟨z, ⟨hz₁, hz₂, hz₃⟩, hz'⟩ := mem_closure_iff_nhds.mp hp _ hz
  have hag := agree_of_shift hz₁ hz₂ (d := dist (z + v) a ^ 2 - dist z a ^ 2) (by
    intro c hc hce
    rcases ht c hc hce with rfl | rfl
    · rfl
    · exact hshift z)
  exact hz₃.not_ge (hmax (subset_closure (hag.passing (by omega) hz')))

/-- Every point attaining the largest entry on the closure belongs to the
common rotation field. -/
theorem maximizer_mem_field (h : Admissible m n) (hp : p ∈ closure (rimSeeds m n))
    (hmax : IsMaxOn entry (closure (rimSeeds m n)) p) : p ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, ha', hb', hc'⟩ := three_ties h hp hmax
  exact center_mem_of_three_points (fun _ hx ↦ conj_mem_cyclotomicField hx)
    ha.mem_field hb.mem_field hc.mem_field hab hac hbc ha' hb' hc'

private theorem largest_entry (h : Admissible m n) :
    ∃ p ∈ cyclotomicField (m.lcm n), entry p = radius m n := by
  obtain ⟨q, hq, -⟩ := (isLeast_firstRadius h).1
  have hs := closure_minimal (subset_lens h) (isCompact_overlap _).isClosed
  have hk := (isCompact_overlap _).of_isClosed_subset isClosed_closure hs
  obtain ⟨p, hp, hm⟩ := hk.exists_isMaxOn ⟨q, subset_closure hq⟩ continuous_entry.continuousOn
  refine ⟨p, maximizer_mem_field h hp hm, (entry_le_iff.mpr (hs hp)).antisymm ?_⟩
  refine csSup_le ⟨_, mem_image_of_mem _ hq⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hm (subset_closure hz)

/-- The square of the fixed lens radius lies in the common rotation field. -/
theorem radius_sq_mem (h : Admissible m n) :
    (radius m n : ℂ) ^ 2 ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨p, hp, he⟩ := largest_entry h
  obtain ⟨a, ha, he', -⟩ := farthest (m.lcm n) p
  have hd := (cyclotomicField (m.lcm n)).sub_mem hp ha.mem_field
  rw [← he, ← he', dist_eq_norm, ← mul_conj']
  exact mul_mem hd (conj_mem_cyclotomicField hd)

theorem isAlgebraic_radius (h : Admissible m n) : IsAlgebraic ℚ (radius m n) := by
  obtain ⟨p, hp, he⟩ := largest_entry h
  obtain ⟨a, ha, he', -⟩ := farthest (m.lcm n) p
  rw [← he, ← he']
  exact isAlgebraic_dist (isAlgebraic_of_mem_cyclotomicField hp)
    (isAlgebraic_of_mem_cyclotomicField ha.mem_field)

end TDCSG.CriticalRadius.FixedLens

end
