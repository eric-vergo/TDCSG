/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.CriticalRadius.LineReturnMotion
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Positive returns on a horizontal interval

A finite family of translations that returns every point of an open interval to a smaller
closed interval forces critical-radius algebraicity when one additive function strictly
increases on all those translations.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

open Complex Equiv Metric Set

/-- If every point of a set has an orbit move inside the set that strictly increases a
real-valued function, every embedded point of the set has an infinite orbit. -/
theorem infinite_orbit_of_increasing_orbit_returns {X : Type*} {n : ℕ} {r : ℝ} {K : Set X}
    {a : X} (ha : a ∈ K) {f : X → ℂ} (hf : Function.Injective f) (H : X → ℝ)
    (hmove : ∀ x ∈ K, ∃ y ∈ K, H x < H y ∧ f y ∈ orbit n n r r (f x)) :
    (orbit n n r r (f a)).Infinite := by
  intro hfin
  let C := {x ∈ K | f x ∈ orbit n n r r (f a)}
  have hC : C.Finite := (hfin.preimage hf.injOn).inter_of_right _
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image C H hC ⟨a, ha, mem_orbit_self _ _ _ _ _⟩
  obtain ⟨y, hy, hlt, hret⟩ := hmove x hx.1
  have hmem : y ∈ C := by
    refine ⟨hy, ?_⟩
    rw [← orbit_eq_of_mem hx.2]
    exact hret
  exact hlt.not_ge (hmax y hmem)

/-- If every point of a nonempty set has an orbit move inside the set that strictly increases
a real-valued function, the disk group is infinite. -/
theorem infinite_GG_of_increasing_orbit_returns {X : Type*} {n : ℕ} {r : ℝ} {K : Set X}
    (hK : K.Nonempty) {f : X → ℂ} (hf : Function.Injective f) (H : X → ℝ)
    (hmove : ∀ x ∈ K, ∃ y ∈ K, H x < H y ∧ f y ∈ orbit n n r r (f x)) :
    Infinite (GG n n r r) :=
  infinite_GG_of_infinite_orbit
    (infinite_orbit_of_increasing_orbit_returns hK.choose_spec hf H hmove)

namespace IntervalWalk

/-- An interval of orbit returns that strictly increase a common additive function gives
an infinite orbit. -/
theorem infinite_GG_of_positive_returns {n : ℕ} {V : ℂ} (hV : V ≠ 0) {r y a b : ℝ}
    (hab : a ≤ b) (h : ℝ →+ ℝ)
    (hcover : ∀ x ∈ Icc a b, ∃ d : ℝ, 0 < h d ∧ x + d ∈ Icc a b ∧
      V * linePoint (x + d) y ∈ orbit n n r r (V * linePoint x y)) : Infinite (GG n n r r) := by
  let p (x : ℝ) := V * linePoint x y
  have hp : Function.Injective p := by
    intro x z hxz
    simpa only [linePoint_re] using congrArg Complex.re (mul_left_cancel₀ hV hxz)
  refine infinite_GG_of_increasing_orbit_returns (nonempty_Icc.mpr hab) hp h fun x hx ↦ ?_
  obtain ⟨d, hd, hxd, hmove⟩ := hcover x hx
  exact ⟨x + d, hxd, by simpa only [map_add] using lt_add_of_pos_right (h x) hd, hmove⟩

/-- A finite family of tested translations forces critical-radius algebraicity if it returns
every point of an open interval to a closed subinterval and each shift strictly increases a
common additive function. -/
theorem isAlgebraic_criticalRadius_of_positive_returns {ι : Type*} [Finite ι] {n : ℕ} {V : ℂ}
    (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) {F : ι → Finset ℂ} {d : ι → ℝ}
    (h : ℝ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    (hF : ∀ i z, z ∈ F i → IsAlgebraic ℚ z) (hreal : ∀ i, Realizes n V (d i) (F i))
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hcover : ∀ x ∈ Ioo A B, ∃ i, Valid (F i) (criticalRadius n / ‖V‖) y x ∧
      x + d i ∈ Icc a b) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  have hnorm := norm_pos_iff.mpr hV
  have hr' : ¬ IsAlgebraic ℚ (criticalRadius n / ‖V‖) := by
    intro hdiv
    exact hr (by simpa only [div_mul_cancel₀ _ hnorm.ne'] using hdiv.mul (isAlgebraic_norm hValg))
  obtain ⟨s, hs, y', l, u, hlu, hsmall⟩ :=
    exists_lt_radius_of_interval_return_cover hr' hF hAa hab hbB hcover
  refine ((lt_div_iff₀ hnorm).mp hs).not_ge (criticalRadius_le ?_)
  refine infinite_GG_of_positive_returns (y := y') hV hlu h fun x hx ↦ ?_
  obtain ⟨i, htest, hret⟩ := hsmall x hx
  exact ⟨d i, hpos i, hret, hreal i s y' x htest⟩

/-- Translating words that cover an open interval with positive returns to a closed subinterval
force critical-radius algebraicity. The interval endpoints and the chart height are arbitrary. -/
theorem isAlgebraic_criticalRadius_of_positive_word_returns {ι : Type*} [Finite ι] {n : ℕ}
    (hn : n ≠ 0) {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    {word : ι → List Letter} {d : ι → ℝ} (h : ℝ →+ ℝ) (hpos : ∀ i, 0 < h (d i))
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hglob : ∀ i z, globalWord n (word i) z = z + V * (d i : ℂ))
    (hcover : ∀ x ∈ Ioo A B, ∃ i,
      WordValid n (criticalRadius n) (word i) (V * linePoint x y) (V * linePoint x y) ∧
      x + d i ∈ Icc a b) : IsAlgebraic ℚ (criticalRadius n) := by
  choose F hF hreal htest using fun i ↦ exists_realizes_word_support hn hV hValg (hglob i)
  refine isAlgebraic_criticalRadius_of_positive_returns hV hValg h hpos hF hreal
    (y := y) hAa hab hbB fun x hx ↦ ?_
  obtain ⟨i, hvalid, hret⟩ := hcover x hx
  refine ⟨i, (htest i (criticalRadius n / ‖V‖) y x).mpr ?_, hret⟩
  rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)]

/-- At any point, a word acts as the global composite of the sublist of letters whose disk
tests succeed at that point along the trajectory. -/
theorem exists_active_sublist (n : ℕ) (r : ℝ) (w : List Letter) (p : ℂ) :
    ∃ v : List Letter, v.Sublist w ∧ WordValid n r v p p ∧
      globalWord n v p = applyWord n r w p := by
  induction w generalizing p with
  | nil => exact ⟨[], .slnil, trivial, rfl⟩
  | cons l w ih =>
    by_cases hactive : p ∈ closedBall l.center r
    · obtain ⟨v, hv, hvalid, heq⟩ := ih (l.glob n p)
      exact ⟨l :: v, hv.cons_cons l, ⟨hactive, hactive, hvalid⟩, by
        simpa only [globalWord, applyWord, Letter.perm_apply_of_mem hactive] using heq⟩
    · have hfixed (c : ℂ) (hc : p ∉ closedBall c r) : diskPerm n c r p = p := by
        rw [diskPerm_apply, diskRotation_of_notMem hc]
      have hperm : l.perm n r p = p := by
        cases l
        · exact hfixed _ hactive
        · exact Perm.inv_eq_iff_eq.mpr (hfixed _ hactive).symm
        · exact hfixed _ hactive
        · exact Perm.inv_eq_iff_eq.mpr (hfixed _ hactive).symm
      obtain ⟨v, hv, hvalid, heq⟩ := ih p
      exact ⟨v, hv.cons l, hvalid, by simpa only [applyWord, hperm] using heq⟩

private theorem dist_globalWord_eq (n : ℕ) (w : List Letter) (p q : ℂ) :
    dist (globalWord n w p) (globalWord n w q) = dist p q := by
  induction w generalizing p q with
  | nil => rfl
  | cons l w ih =>
    simp only [globalWord, ih, dist_eq_norm]
    rw [show l.glob n p - l.glob n q = l.factor n * (p - q) by unfold Letter.glob; ring,
      norm_mul, Letter.norm_factor, one_mul]

private theorem dist_chart (V : ℂ) (x z y : ℝ) :
    dist (V * linePoint x y) (V * linePoint z y) = ‖V‖ * |x - z| := by
  rw [dist_eq_norm, ← mul_sub,
    show linePoint x y - linePoint z y = ((x - z : ℝ) : ℂ) by
      simp only [linePoint, Complex.ofReal_sub]; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- A global word with two chart-to-chart pairs in the same strict additive order has the
same chart displacement on both pairs. -/
theorem sub_eq_of_globalWord_increasing_pairs {n : ℕ} {w : List Letter} {V : ℂ} (hV : V ≠ 0)
    {y u v u' v' : ℝ} (h : ℝ →+ ℝ) (hsource : h u < h v) (htarget : h u' < h v')
    (hu : globalWord n w (V * linePoint u y) = V * linePoint u' y)
    (hv : globalWord n w (V * linePoint v y) = V * linePoint v' y) : u' - u = v' - v := by
  have hdist := dist_globalWord_eq n w (V * linePoint u y) (V * linePoint v y)
  rw [hu, hv, dist_chart, dist_chart] at hdist
  rcases abs_eq_abs.mp (mul_left_cancel₀ (norm_ne_zero_iff.mpr hV) hdist) with heq | heq
  · linarith only [heq]
  · have heq' : u' + u = v' + v := by linarith only [heq]
    have hH := congrArg h heq'
    simp only [map_add] at hH
    linarith only [hsource, htarget, hH]

private theorem exists_lt_addHom_in_Ioo {h : ℝ →+ ℝ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hhp : 0 < h p) (hhq : h q < 0)
    {a b : ℝ} (hab : a < b) (M : ℝ) : ∃ x ∈ Ioo a b, M < h x := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 ((M - h a) / (-h q)))
  have hm₀ : 0 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmM : M - h a < (m : ℝ) * (-h q) :=
    (div_lt_iff₀ (neg_pos.mpr hhq)).mp ((le_max_right _ _).trans_lt hm)
  let ε := (b - a) / m
  have hε : 0 < ε := div_pos (sub_pos.mpr hab) hm₀
  obtain ⟨s, hsl, hsu⟩ := exists_rat_btwn
    (div_lt_div_of_pos_right (lt_add_of_pos_right q hε) hp)
  have hs₀ : 0 < (s : ℝ) := (div_pos hq hp).trans hsl
  let t := (s : ℝ) * p - q
  have ht₀ : 0 < t := sub_pos.mpr ((div_lt_iff₀ hp).mp hsl)
  have htε : t < ε := sub_lt_iff_lt_add'.mpr ((lt_div_iff₀ hp).mp hsu)
  have htH : -h q < h t := by
    have hmul : h ((s : ℝ) * p) = (s : ℝ) * h p := by
      simpa only [Rat.smul_def] using map_rat_smul h s p
    rw [show h t = (s : ℝ) * h p - h q by rw [show t = (s : ℝ) * p - q by rfl, map_sub, hmul]]
    linarith only [mul_pos hs₀ hhp]
  refine ⟨a + (m : ℝ) * t, ⟨lt_add_of_pos_right _ (mul_pos hm₀ ht₀), ?_⟩, ?_⟩
  · have hlt := mul_lt_mul_of_pos_left htε hm₀
    rw [show (m : ℝ) * ε = b - a by
      dsimp [ε]; rw [mul_comm, div_mul_cancel₀ _ hm₀.ne']] at hlt
    linarith only [hlt]
  · have hmul : h ((m : ℝ) * t) = (m : ℝ) * h t := by
      simpa only [nsmul_eq_mul] using h.map_nsmul m t
    rw [map_add, hmul]
    linarith only [hmM, mul_lt_mul_of_pos_left htH hm₀]

/-- For a finite family of return words it suffices to cover points with arbitrarily high
values of the additive function in every open subinterval. At those points, increasing
returns must be translations, whose closed validity sets then cover the whole interval. -/
theorem isAlgebraic_criticalRadius_of_increasing_word_returns_on_dense_high_values
    {n : ℕ} (hn : n ≠ 0)
    {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) (W : Finset (List Letter)) (h : ℝ →+ ℝ)
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B) {S : Set ℝ}
    (hdense : ∀ M : ℝ, Ioo A B ⊆ closure {x | x ∈ S ∧ x ∈ Ioo A B ∧ M < h x})
    (hcover : ∀ x ∈ S, x ∈ Ioo A B → ∃ w ∈ W, ∃ z ∈ Icc a b,
      applyWord n (criticalRadius n) w (V * linePoint x y) = V * linePoint z y ∧ h x < h z) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  let r := criticalRadius n
  let p (x : ℝ) := V * linePoint x y
  let W₀ := W.biUnion fun w ↦ w.sublists.toFinset
  let I := {w : ↑W₀ // ∃ x z, globalWord n (w : List Letter) (p x) = p z}
  let word (i : I) : List Letter := i.1
  choose x₀ z₀ href using fun i : I ↦ i.2
  let J := {i : I // ∃ d : ℝ, 0 < h d ∧ ∀ z, globalWord n (word i) z = z + V * (d : ℂ)}
  choose d hd hglob using fun j : J ↦ j.2
  choose F hF hreal hvalid using fun j : J ↦ exists_realizes_word_support hn hV hValg (hglob j)
  let T (j : J) := {x | Valid (F j) (r / ‖V‖) y x ∧ x + d j ∈ Icc a b}
  let U := ⋃ j, T j
  have hU : IsClosed U := by
    refine isClosed_iUnion_of_finite fun j ↦ ?_
    have heq : T j = (⋂ c ∈ F j, {x | dist (linePoint x y) c ≤ r / ‖V‖}) ∩
        (fun x : ℝ ↦ x + d j) ⁻¹' Icc a b := by
      ext x
      simp only [T, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, Valid]
    have hcont : Continuous (fun x ↦ linePoint x y) :=
      continuous_linePoint.comp (continuous_id.prodMk continuous_const)
    rw [heq]
    exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le (hcont.dist continuous_const) continuous_const).inter
      (isClosed_Icc.preimage (continuous_id.add continuous_const))
  let bound (i : I) := max (h (x₀ i)) ((h (x₀ i) + h (z₀ i)) / 2)
  obtain ⟨M, hM⟩ := (finite_range bound).bddAbove
  have hgood (x : ℝ) (hS : x ∈ S) (hx : x ∈ Ioo A B) (hMx : M < h x) : x ∈ U := by
    obtain ⟨w, hw, z, hz, heq, hlt⟩ := hcover x hS hx
    obtain ⟨v, hv, hvvalid, hvword⟩ := exists_active_sublist n r w (p x)
    have hvW : v ∈ W₀ := Finset.mem_biUnion.mpr ⟨w, hw, by simpa using List.mem_sublists.mpr hv⟩
    have he : globalWord n v (p x) = p z := hvword.trans heq
    let i : I := ⟨⟨v, hvW⟩, x, z, he⟩
    have hbnd : bound i ≤ M := hM (mem_range_self i)
    have hne : x ≠ x₀ i := by
      intro heq
      exact hMx.not_ge (heq.symm ▸ (le_max_left (h (x₀ i)) _).trans hbnd)
    have hdist := dist_globalWord_eq n (word i) (p x) (p (x₀ i))
    rw [show globalWord n (word i) (p x) = p z from he, href i] at hdist
    change dist (V * linePoint z y) (V * linePoint (z₀ i) y) =
      dist (V * linePoint x y) (V * linePoint (x₀ i) y) at hdist
    rw [dist_chart, dist_chart] at hdist
    rcases abs_eq_abs.mp (mul_left_cancel₀ (norm_ne_zero_iff.mpr hV) hdist) with hs | hs
    · let e := z - x
      have hz₀ : z₀ i = x₀ i + e := by dsimp [e]; linarith only [hs]
      obtain ⟨_, hg⟩ := globalWord_translation_of_endpoints (a := 0) (b := e) hn hV hne
        (by simpa only [add_zero, show x + e = z by dsimp [e]; ring] using he)
        (by simpa only [add_zero, ← hz₀] using href i)
      have hshift (t : ℂ) : globalWord n (word i) t = t + V * (e : ℂ) := by
        simpa only [sub_zero] using hg t
      have hepos : 0 < h e := by simpa only [e, map_sub, sub_pos] using hlt
      let j : J := ⟨i, e, hepos, hshift⟩
      have hdj : d j = e := by
        have heq := (hglob j 0).symm.trans (hshift 0)
        rw [zero_add, zero_add] at heq
        simpa only [ofReal_re] using congrArg Complex.re (mul_left_cancel₀ hV heq)
      refine mem_iUnion.2 ⟨j, (hvalid j (r / ‖V‖) y x).mpr ?_, ?_⟩
      · simpa only [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)] using hvvalid
      · simpa only [hdj, show x + e = z by dsimp [e]; ring] using hz
    · exfalso
      have heq : z + x = z₀ i + x₀ i := by linarith only [hs]
      have heqH := congrArg h heq
      simp only [map_add] at heqH
      have hle := (le_max_right (h (x₀ i)) _).trans hbnd
      linarith only [hMx, hlt, heqH, hle]
  refine isAlgebraic_criticalRadius_of_positive_returns hV hValg h hd hF hreal
    (y := y) hAa hab hbB fun x hx ↦ ?_
  have hsubset : {z | z ∈ S ∧ z ∈ Ioo A B ∧ M < h z} ⊆ U := by
    rintro z ⟨hzS, hzI, hMz⟩
    exact hgood z hzS hzI hMz
  exact mem_iUnion.mp (hU.closure_subset (closure_mono hsubset (hdense M hx)))

/-- A finite family of words may contain inactive letters and may realize different motions
at different points. If its returns from an open interval to a closed subinterval always
admit a strict increase of a common additive function, the critical radius is algebraic. -/
theorem isAlgebraic_criticalRadius_of_increasing_word_returns {n : ℕ} (hn : n ≠ 0)
    {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) (W : Finset (List Letter)) (h : ℝ →+ ℝ)
    {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B)
    (hcover : ∀ x ∈ Ioo A B, ∃ w ∈ W, ∃ z ∈ Icc a b,
      applyWord n (criticalRadius n) w (V * linePoint x y) = V * linePoint z y ∧ h x < h z) :
    IsAlgebraic ℚ (criticalRadius n) := by
  -- The two ends of the cover supply increases in both physical directions.
  obtain ⟨_, _, zl, hzl, _, hl⟩ := hcover ((A + a) / 2)
    ⟨by linarith only [hAa], by linarith only [hAa, hab, hbB]⟩
  obtain ⟨_, _, zr, hzr, _, hr⟩ := hcover ((b + B) / 2)
    ⟨by linarith only [hAa, hab, hbB], by linarith only [hbB]⟩
  have hbig {l u : ℝ} (hlu : l < u) (M : ℝ) : ∃ x ∈ Ioo l u, M < h x := by
    apply exists_lt_addHom_in_Ioo (p := zl - (A + a) / 2) (q := (b + B) / 2 - zr)
      _ _ _ _ hlu M
    · linarith only [hzl.1, hAa]
    · linarith only [hzr.2, hbB]
    · rwa [map_sub, sub_pos]
    · rwa [map_sub, sub_neg]
  refine isAlgebraic_criticalRadius_of_increasing_word_returns_on_dense_high_values hn hV hValg W h
    (y := y) hAa hab hbB (S := univ) (fun M x hx ↦ ?_) fun x _ hx ↦ hcover x hx
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hmin : 0 < min ε (B - x) := lt_min hε (sub_pos.mpr hx.2)
  let δ := min ε (B - x) / 2
  have hδε : δ < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hδB : δ < B - x := (half_lt_self hmin).trans_le (min_le_right _ _)
  obtain ⟨z, hz, hzM⟩ := hbig (lt_add_of_pos_right x (half_pos hmin)) M
  have hz' : z < x + δ := hz.2
  have hzB : z < B := by linarith only [hz', hδB]
  refine ⟨z, ⟨mem_univ _, ⟨hx.1.trans hz.1, hzB⟩, hzM⟩, ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.1)]
  linarith only [hz', hδε]

end IntervalWalk

end TDCSG.CriticalRadius
