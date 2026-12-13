/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalChain
import TDCSG.CriticalRadius.EnclosingDisk
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Covered interval walks in disk orbits

A finite set of tests realizes a length when it guarantees an orbit move by that length in
line coordinates. If chains cover all the starting phases of the lengths in an infinite
interval walk, that walk lifts to an infinite disk orbit. At the critical radius such a cover
implies algebraicity. Words valid at the endpoints of a segment give the requisite chains
when they translate those endpoints.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Complex Metric Relation Set
open scoped Real

/-- Validity of the tests in `F` ensures an orbit move by `d` in the chart of scale `V`. -/
def Realizes (n : ℕ) (V : ℂ) (d : ℝ) (F : Finset ℂ) : Prop :=
  ∀ s y x, Valid F s y x →
    V * linePoint (x + d) y ∈ orbit n n (s * ‖V‖) (s * ‖V‖) (V * linePoint x y)

/-- At physical radius `r`, each length shorter than the width has a chain covering its
possible starting phases. -/
def Covered (n : ℕ) (V : ℂ) (S : Finset ℝ) (r y x w : ℝ) : Prop :=
  ∀ d ∈ S, d < w → Chain (Realizes n V d) (r / ‖V‖) y x (x + w - d)

variable {n : ℕ} {V : ℂ} {S : Finset ℝ} {r y x w : ℝ}

private theorem orbit_mem_of_covered_step (hV : V ≠ 0) (hcover : Covered n V S r y x w)
    {a b : ℝ} (ha : a ∈ Icc 0 w) (hb : b ∈ Icc 0 w)
    (hd : b - a ∈ S.erase w) :
    V * linePoint (x + b) y ∈ orbit n n r r (V * linePoint (x + a) y) := by
  classical
  have hwidth : b - a < w :=
    (show b - a ≤ w by linarith only [ha.1, hb.2]).lt_of_ne (Finset.mem_erase.mp hd).1
  have hchain := hcover (b - a) (Finset.mem_erase.mp hd).2 hwidth
  have ht : x + a ∈ uIcc x (x + w - (b - a)) :=
    mem_uIcc_of_le (by linarith only [ha.1]) (by linarith only [hb.2])
  obtain ⟨F, hF, _, hvalid⟩ := hchain.exists_valid (by linarith only [hwidth]) ht
  have hmove := hF _ _ _ hvalid
  rwa [div_mul_cancel₀ r (norm_ne_zero_iff.mpr hV),
    show x + a + (b - a) = x + b by ring] at hmove

/-- A covered infinite interval walk gives an infinite disk group at the physical radius. -/
theorem infinite_GG_of_covered (hV : V ≠ 0) (hw : HasInfiniteComponent S w)
    (hcover : Covered n V S r y x w) : Infinite (GG n n r r) := by
  classical
  obtain ⟨a, _, hinf⟩ := hasInfiniteComponent_erase_width_iff.mpr hw
  let p (t : ℝ) := V * linePoint (x + t) y
  have hp : Function.Injective p := by
    intro b c hbc
    have he := congrArg Complex.re (mul_left_cancel₀ hV hbc)
    simpa only [linePoint_re, add_right_inj] using he
  apply infinite_GG_of_infinite_orbit (p := p a)
  intro hfin
  refine hinf ((hfin.preimage hp.injOn).subset ?_)
  intro b hab
  change Reach (S.erase w) w a b at hab
  change p b ∈ orbit n n r r (p a)
  induction hab with
  | refl => exact mem_orbit_self _ _ _ _ _
  | @tail b c _ hstep ih =>
    obtain ⟨hb, hc, hbc⟩ := hstep
    rw [← orbit_eq_of_mem ih]
    rcases le_total b c with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hbc
      exact orbit_mem_of_covered_step hV hcover hb hc hbc
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hbc
      have hmove : p b ∈ orbit n n r r (p c) :=
        orbit_mem_of_covered_step hV hcover hc hb hbc
      rw [orbit_eq_of_mem hmove]
      exact mem_orbit_self _ _ _ _ _

/-- The norm of an algebraic complex chart scale is algebraic. -/
theorem isAlgebraic_norm (hV : IsAlgebraic ℚ V) : IsAlgebraic ℚ ‖V‖ := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mp
  change IsAlgebraic ℚ (((‖V‖ ^ 2 : ℝ) : ℂ))
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  exact hV.mul (hV.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

/-- A critical-radius cover with algebraic scale and positive algebraic lengths forces the
critical radius to be algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_of_covered (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    (hS : ∀ d ∈ S, 0 < d) (halg : ∀ d ∈ S, IsAlgebraic ℚ d)
    (hw : HasInfiniteComponent S w) (hcover : Covered n V S (criticalRadius n) y x w) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hr
  have hnorm : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hr' : ¬ IsAlgebraic ℚ (criticalRadius n / ‖V‖) := by
    intro hs
    apply hr
    simpa only [div_mul_cancel₀ _ hnorm.ne'] using hs.mul (isAlgebraic_norm hValg)
  obtain ⟨s, hs, t, _, _, ht, y', x', hchain⟩ :=
    exists_lt_radius_of_chains hS halg hr' hw hcover
  have hcover' : Covered n V S (s * ‖V‖) y' x' t := by
    unfold Covered
    rwa [mul_div_cancel_right₀ _ hnorm.ne']
  exact ((lt_div_iff₀ hnorm).mp hs).not_ge
    (criticalRadius_le (infinite_GG_of_covered hV ht hcover'))

variable {word : List Letter} {u v d : ℝ}

private theorem center_isAlgebraic (l : Letter) : IsAlgebraic ℚ l.center :=
  isAlgebraic_of_mem_centers (by cases l <;> simp [Letter.center])

private theorem factor_isAlgebraic (hn : n ≠ 0) (l : Letter) : IsAlgebraic ℚ (l.factor n) := by
  have hq : IsAlgebraic ℚ (exp (-(2 * π * I / n))) :=
    isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  have hq' : IsAlgebraic ℚ (exp (2 * π * I / n)) := by
    simpa only [← exp_neg, neg_neg] using hq.inv
  cases l <;> assumption

private theorem exists_globalWord_affine (hn : n ≠ 0) (word : List Letter) :
    ∃ k c : ℂ, IsAlgebraic ℚ k ∧ IsAlgebraic ℚ c ∧ ∀ z, globalWord n word z = k * z + c := by
  induction word with
  | nil =>
    exact ⟨1, 0, isAlgebraic_one, isAlgebraic_zero, fun z ↦ by simp [globalWord]⟩
  | cons l word ih =>
    obtain ⟨k, c, hk, hc, heq⟩ := ih
    have hf := factor_isAlgebraic hn l
    have ha := center_isAlgebraic l
    refine ⟨k * l.factor n, k * (l.center - l.factor n * l.center) + c,
      hk.mul hf, (hk.mul (ha.sub (hf.mul ha))).add hc, fun z ↦ ?_⟩
    rw [globalWord, heq, Letter.glob]
    ring

private theorem linePoint_add_real (t a y : ℝ) :
    linePoint (t + a) y = linePoint t y + (a : ℂ) := by
  simp only [linePoint, Complex.ofReal_add]
  ring

/-- If a global word translates two distinct points by the same chart displacement,
its action on the plane is that translation. -/
theorem globalWord_translation_of_endpoints {a b : ℝ}
    (hn : n ≠ 0) (hV : V ≠ 0) (huv : u ≠ v)
    (hu : globalWord n word (V * linePoint (u + a) y) = V * linePoint (u + b) y)
    (hv : globalWord n word (V * linePoint (v + a) y) = V * linePoint (v + b) y) :
    IsAlgebraic ℚ (V * ((b - a : ℝ) : ℂ)) ∧
      ∀ z, globalWord n word z = z + V * ((b - a : ℝ) : ℂ) := by
  obtain ⟨k, c, _, hc, hglob⟩ := exists_globalWord_affine hn word
  rw [hglob] at hu hv
  have hdiff : (k - 1) * (V * ((u - v : ℝ) : ℂ)) = 0 := by
    simp only [linePoint, Complex.ofReal_add, Complex.ofReal_sub] at hu hv ⊢
    linear_combination hu - hv
  have hne : V * ((u - v : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hV (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv))
  have hk : k = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  subst k
  have hshift : c = V * ((b - a : ℝ) : ℂ) := by
    simp only [linePoint, Complex.ofReal_add, Complex.ofReal_sub] at hu ⊢
    linear_combination hu
  exact ⟨hshift ▸ hc, fun z ↦ by rw [hglob, one_mul, hshift]⟩

/-- Validity of a word is equivalent to testing its two endpoints against a finite set of
algebraic centres. -/
theorem exists_word_support (hn : n ≠ 0) (word : List Letter) :
    ∃ F : Finset ℂ, (∀ z ∈ F, IsAlgebraic ℚ z) ∧
      ∀ (s : ℝ) (p q : ℂ), WordValid n s word p q ↔
        (∀ z ∈ F, dist p z ≤ s) ∧ (∀ z ∈ F, dist q z ≤ s) := by
  classical
  induction word with
  | nil => exact ⟨∅, by simp, by simp [WordValid]⟩
  | cons l word ih =>
    obtain ⟨E, hEalg, hE⟩ := ih
    let k := l.factor n
    let c := l.center - k * l.center
    have hk : IsAlgebraic ℚ k := factor_isAlgebraic hn l
    have ha := center_isAlgebraic l
    have hc : IsAlgebraic ℚ c := ha.sub (hk.mul ha)
    have hdist (p z : ℂ) : dist (l.glob n p) z = dist p ((z - c) / k) := by
      rw [show l.glob n p = k * p + c by
        simp only [Letter.glob, k, c]
        ring]
      exact dist_affine_eq_dist_pullback (l.norm_factor n)
    refine ⟨insert l.center (E.image fun z ↦ (z - c) / k), ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hz
        rw [div_eq_mul_inv]
        exact ((hEalg c' hc').sub hc).mul hk.inv
    · intro s p q
      simp only [WordValid, mem_closedBall, hE, Finset.forall_mem_insert,
        Finset.forall_mem_image, ← hdist]
      tauto

private theorem exists_chart_word_support {a : ℝ} (hn : n ≠ 0) (hV : V ≠ 0)
    (hValg : IsAlgebraic ℚ V) (ha : IsAlgebraic ℚ (a : ℂ)) :
    ∃ F : Finset ℂ, (∀ z ∈ F, IsAlgebraic ℚ z) ∧
      ∀ (s y u v : ℝ), Valid F s y u ∧ Valid F s y v ↔
        WordValid n (s * ‖V‖) word (V * linePoint (u + a) y) (V * linePoint (v + a) y) := by
  classical
  obtain ⟨E, hEalg, hE⟩ := exists_word_support hn word
  have hdist (t y : ℝ) (z : ℂ) : dist (V * linePoint (t + a) y) z =
      dist (linePoint t y) (z / V - (a : ℂ)) * ‖V‖ := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_mul]
    congr 1
    rw [linePoint_add_real]
    linear_combination div_mul_cancel₀ z hV
  refine ⟨E.image (fun z ↦ z / V - (a : ℂ)), ?_, ?_⟩
  · intro z hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    rw [div_eq_mul_inv]
    exact ((hEalg c hc).mul hValg.inv).sub ha
  · intro s y u v
    simp only [Valid, hE, Finset.forall_mem_image, hdist,
      mul_le_mul_iff_left₀ (norm_pos_iff.mpr hV)]

/-- A word valid at a point acts there as the composite of its global rotations. -/
theorem applyWord_eq_globalWord_of_valid {p : ℂ}
    (hvalid : WordValid n r word p p) : applyWord n r word p = globalWord n word p := by
  simpa using applyWord_segment hvalid (s := 0) (by simp)

/-- A translating word gives a fixed set of algebraic tests in the chart. The tests are
equivalent to validity of the word and suffice to realize its translation in the orbit. -/
theorem exists_realizes_word_support (hn : n ≠ 0) (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    (hglob : ∀ z, globalWord n word z = z + V * (d : ℂ)) :
    ∃ F : Finset ℂ, (∀ z ∈ F, IsAlgebraic ℚ z) ∧ Realizes n V d F ∧
      ∀ s y x, Valid F s y x ↔
        WordValid n (s * ‖V‖) word (V * linePoint x y) (V * linePoint x y) := by
  obtain ⟨F, hFalg, hF⟩ := exists_chart_word_support (word := word) (a := 0) hn hV hValg
    (by simpa only [Complex.ofReal_zero] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ)))
  have hvalid (s y x : ℝ) : Valid F s y x ↔
      WordValid n (s * ‖V‖) word (V * linePoint x y) (V * linePoint x y) := by
    simpa only [add_zero, and_self] using hF s y x x
  refine ⟨F, hFalg, ?_, hvalid⟩
  intro s y x hx
  rw [linePoint_add_real, mul_add, ← hglob,
    ← applyWord_eq_globalWord_of_valid ((hvalid s y x).mp hx)]
  exact applyWord_mem_orbit word (mem_orbit_self _ _ _ _ _)

/-- A word that is valid at both endpoints and translates them by `d` supplies a chain
covering the segment between them. -/
theorem chain_of_wordValid (hn : n ≠ 0) (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    (huv : u ≠ v) (hvalid : WordValid n r word (V * linePoint u y) (V * linePoint v y))
    (hu : globalWord n word (V * linePoint u y) = V * linePoint (u + d) y)
    (hv : globalWord n word (V * linePoint v y) = V * linePoint (v + d) y) :
    Chain (Realizes n V d) (r / ‖V‖) y u v := by
  obtain ⟨_, htrans⟩ := globalWord_translation_of_endpoints (a := 0) (b := d) hn hV huv
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hv)
  obtain ⟨F, hFalg, hF⟩ := exists_chart_word_support (word := word) (a := 0) hn hV hValg
    (by simpa only [Complex.ofReal_zero] using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ)))
  have hends := (hF (r / ‖V‖) y u v).mpr (by
    simpa only [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV), add_zero] using hvalid)
  refine Chain.single ⟨huv, F, ?_, hFalg, hends.1, hends.2⟩
  intro s y x hs
  have hw := (hF s y x x).mp ⟨hs, hs⟩
  simp only [add_zero] at hw
  simp only [sub_zero] at htrans
  rw [linePoint_add_real, mul_add, ← htrans,
    ← applyWord_eq_globalWord_of_valid hw]
  exact applyWord_mem_orbit word (mem_orbit_self _ _ _ _ _)

/-- A word that is valid at the translated endpoints and maps them back to the original
endpoints also covers the original segment for moves by `d`. -/
theorem chain_of_wordValid_backward (hn : n ≠ 0) (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V)
    (huv : u ≠ v)
    (hvalid : WordValid n r word (V * linePoint (u + d) y) (V * linePoint (v + d) y))
    (hu : globalWord n word (V * linePoint (u + d) y) = V * linePoint u y)
    (hv : globalWord n word (V * linePoint (v + d) y) = V * linePoint v y) :
    Chain (Realizes n V d) (r / ‖V‖) y u v := by
  obtain ⟨halg, htrans⟩ := globalWord_translation_of_endpoints (a := d) (b := 0) hn hV huv
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hv)
  have hd : IsAlgebraic ℚ (d : ℂ) := by
    simpa only [zero_sub, Complex.ofReal_neg, ← mul_assoc, inv_mul_cancel₀ hV, one_mul,
      neg_neg] using (hValg.inv.mul halg).neg
  obtain ⟨F, hFalg, hF⟩ := exists_chart_word_support (word := word) hn hV hValg hd
  have hends := (hF (r / ‖V‖) y u v).mpr (by
    simpa only [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)] using hvalid)
  refine Chain.single ⟨huv, F, ?_, hFalg, hends.1, hends.2⟩
  intro s y x hs
  have hw := (hF s y x x).mp ⟨hs, hs⟩
  have heq : globalWord n word (V * linePoint (x + d) y) = V * linePoint x y := by
    rw [htrans, linePoint_add_real, mul_add, zero_sub, Complex.ofReal_neg, mul_neg,
      add_neg_cancel_right]
  have hm := applyWord_mem_orbit word (mem_orbit_self n n (s * ‖V‖) (s * ‖V‖)
    (V * linePoint (x + d) y))
  rw [applyWord_eq_globalWord_of_valid hw, heq] at hm
  rw [orbit_eq_of_mem hm]
  exact mem_orbit_self _ _ _ _ _

end TDCSG.CriticalRadius.IntervalWalk
