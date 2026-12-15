/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianScaleTransfer
public import TDCSG.Family.FrameChain
import TDCSG.CriticalRadius.FrameQuotient
import TDCSG.CriticalRadius.OrbitChain
import TDCSG.CriticalRadius.RestrictedOrbit
import TDCSG.Family.SpinLabel
import TDCSG.Family.SpinReturnChord

/-!
# Holonomy at a sextic placement gap

A gap at one irrational field slope forces all sufficiently fine loops of
critical infinite seeds to have factor of order dividing six. This conclusion
does not require nonalgebraicity. With nonalgebraicity, short-shift spaces
stabilize uniformly and transform by the factor of the chain.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.Scale

open Set Submodule Complex Metric Continuation Family Supercritical QuarticTracks CubicRank

variable {n : ℕ} {p q u d : ℂ} {a δ ε r s : ℝ}

/-- The short-shift span at a common radius and cutoff. -/
def space (n : ℕ) (r : ℝ) (p : ℂ) (δ : ℝ) : Submodule ℚ ℂ :=
  span ℚ (shifts n n r p δ)

private theorem subfield (hn : n ≠ 0) :
    space n r p δ ≤ (cyclotomicField n).toSubmodule := by
  simpa only [space, Nat.lcm_self] using
    (shifts_le (m := n) (n := n) (r := r) (p := p) (δ := δ) (by simpa))

private theorem supported (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo 0 1)
    (hδ : 0 < δ) (h : HasTriple a (space n r p δ))
    (hs : r + (n.totient + 2 : ℝ) * δ ≤ s) : Supports n a s := by
  have hN := Nat.lcm_ne_zero hn hn
  obtain ⟨d, w, hd, hl, he, hw⟩ := words_of_triple hN ha ha' hδ h (s := s) (by simpa)
  have pair (b : Bool) := expand_mixed hN (w b)
  simp only [Nat.lcm_self] at pair
  choose v hv hv' using pair
  have valid (x : ℝ) (i : ℕ) (b : Bool) :
      WordValid n s (v b) (p + site d a x i) (p + site d a x i) := by
    apply (hv' b _ _).mpr
    apply hw
    rw [dist_eq_norm, add_sub_cancel_left, site, norm_smul,
      Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans hl.le
  refine ⟨v, fun x ↦ ⟨fun i ↦ p + site d a x i, fun i ↦ valid _ _ _, fun i ↦ ?_, ?_⟩⟩
  · dsimp only
    rw [IntervalWalk.applyWord_eq_globalWord_of_valid (valid _ _ _),
      site_step ha'.1 ha'.2, hv, he, add_assoc]
  exact infinite_range_of_injective ((add_right_injective p).comp (site_injective hd ha x))

/-- A failed fixed-slope conclusion excludes a cubic line even in the
enlarged short-shift span, uniformly over *all* seeds. -/
theorem uniform_gap (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ δ > 0, ∀ p, ¬ Line n (space n (criticalRadius n + δ) p δ) ∧
      Module.finrank ℚ (space n (criticalRadius n + δ) p δ) ≤ 4 := by
  unfold Placement at h
  push Not at h
  obtain ⟨a, ha, ha', hk, hg⟩ := h
  rw [firstRadius_eq_criticalRadius] at hg
  have hn₀ : n ≠ 0 := by omega
  have hbad := mt (infimum_iff_above hn₀ ha ha').mpr hg
  push Not at hbad
  obtain ⟨s, hs, hno⟩ := hbad
  let δ := (s - criticalRadius n) / 9
  have hδ : 0 < δ := by unfold δ; linarith
  refine ⟨δ, hδ, fun p ↦ ?_⟩
  have ht : ¬ HasTriple a (space n (criticalRadius n + δ) p δ) :=
    fun h ↦ hno (supported hn₀ ha ha' hδ h (by rw [hd]; unfold δ; norm_num; linarith))
  refine ⟨mt (hasTriple_iff_line hn hd ha hk).mpr ht, ?_⟩
  by_contra! hbig
  exact ht ((rankTest_of_degree hn₀ (subfield hn₀) hk (by omega)).triple ha.ne_zero)

private theorem sixth (hd : n.totient = 6) (hu : u ^ n = 1) (he : u ^ 12 = 1) :
    u ^ 6 = 1 := by
  have h4 : ¬4 ∣ n := by
    rintro ⟨k, rfl⟩
    rw [show 4 * k = 2 * (2 * k) by ring, Nat.totient_two_mul_of_even (even_two_mul k)] at hd
    rcases le_or_gt k 1 with h | h
    · interval_cases k <;> norm_num at hd
    have he := Nat.totient_even (show 2 < 2 * k by omega)
    obtain ⟨i, hi⟩ := he
    omega
  have h := orderOf_dvd_of_pow_eq_one he
  have h₀ : ¬4 ∣ orderOf u := fun h ↦ h4 (h.trans (orderOf_dvd_of_pow_eq_one hu))
  apply orderOf_dvd_iff_pow_eq_one.mp
  have hle := Nat.le_of_dvd (show 0 < 12 by decide) h
  clear hu he
  generalize orderOf u = k at *
  interval_cases k <;> norm_num at *

private theorem trace_line (hn : 3 ≤ n) (hd : n.totient = 6)
    (h : ∀ ε > 0, FrameChain n (criticalRadius n) ε p p u) (hu : u ^ 6 ≠ 1)
    (hδ : 0 < δ) : Line n (space n (criticalRadius n + δ) p δ) := by
  have hn₀ : n ≠ 0 := by omega
  have ha := irrational_two_mul_re_of_pow_eq_one_of_pow_twelve_ne_one hn₀ (h 1 one_pos).pow_eq_one
    (fun he ↦ hu (sixth hd (h 1 one_pos).pow_eq_one he))
  have hnorm := norm_eq_one_of_pow_eq_one (h 1 one_pos).pow_eq_one hn₀
  have hk := (CyclotomicSize.of_pow_eq_one hn₀ (h 1 one_pos).pow_eq_one).mem_field
  have he : ((2 * u.re : ℝ) : ℂ) = u + u⁻¹ := by rw [inv_eq_conj hnorm, add_conj]
  have haK : ((2 * u.re : ℝ) : ℂ) ∈ cyclotomicField n :=
    he.symm ▸ add_mem hk (inv_mem hk)
  obtain ⟨x, hx, hx₀, hsmall⟩ :=
    exists_nonzero_frameShift_norm_lt hn₀ (h 1 one_pos).infinite_left hδ
  let V := space n (criticalRadius n + δ) p δ
  have move {v : ℂ} (hv : ∀ ε > 0, FrameChain n (criticalRadius n) ε p p v) :
      v * x ∈ V := by
    obtain ⟨t, ht, hts⟩ := exists_between (lt_add_of_pos_right (criticalRadius n) hδ)
    have hframe := mem_closure_frameEndpoints_of_forall_pos_frameChain
      (fun ε hε ↦ (hv ε hε).symm) ht
    have hm := (hx.mono ht.le).inv_mul_of_mem_closure_frameEndpoints hn₀ hframe hts
    rw [inv_inv] at hm
    exact subset_span ((mem_shifts_iff hn₀).mpr ⟨by
      rw [norm_mul, norm_eq_one_of_pow_eq_one (hv 1 one_pos).pow_eq_one hn₀, one_mul]
      exact hsmall.le, hm⟩)
  have h₀ : x ∈ V :=
    subset_span ((mem_shifts_iff hn₀).mpr ⟨hsmall.le, hx.mono (by linarith)⟩)
  apply (hasTriple_iff_line hn hd ha haK).mp
  refine ⟨x, h₀, hx₀, ?_, ?_⟩
  · rw [real_smul, he, add_mul]
    exact add_mem (move h) (move fun ε hε ↦ (h ε hε).symm)
  · have hf := move fun ε hε ↦ (h ε hε).trans (h ε hε)
    have hg := move fun ε hε ↦ (h ε hε).symm.trans (h ε hε).symm
    rw [real_smul, real_smul, he, add_mul, add_mul, mul_add, mul_add,
      mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)),
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)),
      ← mul_assoc, ← mul_assoc]
    exact add_mem (add_mem hf h₀) (add_mem h₀ hg)

/-- Without any algebraicity assumption, a failed all-slope conclusion
rules out every loop factor of order not dividing six at one positive scale. -/
theorem holonomy (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ ε > 0, ∀ p u, FrameChain n (criticalRadius n) ε p p u → u ^ 6 = 1 := by
  obtain ⟨δ, hδ, hg⟩ := uniform_gap hn hd h
  apply (forall_pos_closed_frameChain_iff_exists_pos (P := fun u ↦ u ^ 6 = 1)).mp
  exact fun p _ hc ↦ by_contra fun hu ↦ (hg p).1 (trace_line hn hd hc hu hδ)

/-- At seven every sufficiently fine loop has *trivial* factor if placement fails. -/
theorem seven_holonomy (h : ¬ Placement 7) :
    ∃ ε > 0, ∀ p u, FrameChain 7 (criticalRadius 7) ε p p u → u = 1 := by
  obtain ⟨ε, hε, he⟩ := holonomy (by decide) (by decide) h
  refine ⟨ε, hε, fun p u hc ↦ ?_⟩
  have eq := hc.pow_eq_one
  rwa [show 7 = 6 + 1 by decide, pow_succ, he p u hc, one_mul] at eq

/-- The same restriction holds for limiting returns from infinite critical
seeds at one strictly larger radius. -/
theorem enlarged_holonomy (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ s > criticalRadius n, ∀ p u, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
      p ∈ closure (frameEndpoints n s p u) → u ^ 6 = 1 := by
  obtain ⟨ε, hε, he⟩ := holonomy hn hd h
  obtain ⟨s, hs, hchain⟩ := exists_gt_frameChain_of_mem_closure_frameEndpoints
    (n := n) (R := criticalRadius n) hε
  exact ⟨s, hs, fun p u hp hu ↦ he p u (hchain hp hp hu)⟩

/-- A consistent locally constant orientation on infinite critical seeds. -/
theorem orientation (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ ε > 0, ∃ f : ℂ → ℂ, (∀ p, f p ^ n = 1) ∧
      ∀ p q u, FrameChain n (criticalRadius n) ε p q u → f q = u ^ 6 * f p := by
  obtain ⟨ε, hε, he⟩ := holonomy hn hd h
  exact ⟨ε, hε, (forall_frameChain_pow_eq_one_iff_exists_label 6).mp he⟩

private theorem smaller (hn : n ≠ 0) (hrs : r ≤ s) (hδε : δ ≤ ε) :
    space n r p δ ≤ space n s p ε := by
  apply span_mono
  intro x hx
  obtain ⟨h, hx⟩ := (mem_shifts_iff hn).mp hx
  exact (mem_shifts_iff hn).mpr ⟨h.trans hδε, hx.mono hrs⟩

/-- Uniform stabilization at every infinite critical seed. A single upper
cutoff works across both the radius and the shift length. -/
theorem stable_space (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n)) (h : ¬ Placement n) :
    ∃ δ > 0, ∀ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
      let V := space n (criticalRadius n + δ) p δ
      Module.finrank ℚ V = 4 ∧ ¬ Line n V ∧
        ∀ r ∈ Icc (criticalRadius n) (criticalRadius n + δ),
          ∀ ε ∈ Ioc 0 δ, space n r p ε = V := by
  obtain ⟨δ, hδ, hg⟩ := uniform_gap hn hd h
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  intro V
  have hn₀ : n ≠ 0 := by omega
  obtain ⟨hl, hle⟩ := hg p
  have hK : Module.finrank ℚ (cyclotomicField n).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero hn₀).trans hd
  let : FiniteDimensional ℚ (cyclotomicField n).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hK]; decide)
  let : FiniteDimensional ℚ V := finiteDimensional_of_le (subfield hn₀)
  have low (ε) (hε : ε ∈ Ioc 0 δ) : 4 ≤ Module.finrank ℚ (space n (criticalRadius n) p ε) :=
    (line_or_rank hn hd ht hp hε.1).resolve_left
      (fun h ↦ hl (h.mono (smaller hn₀ (by linarith) hε.2)))
  have eq : Module.finrank ℚ V = 4 := le_antisymm hle ((low δ ⟨hδ, le_rfl⟩).trans
    (Submodule.finrank_mono (smaller hn₀ (by linarith) le_rfl)))
  refine ⟨eq, hl, fun r hr ε hε ↦ Submodule.eq_of_le_of_finrank_le
    (smaller hn₀ hr.2 hε.2) ?_⟩
  let : FiniteDimensional ℚ (space n r p ε) := finiteDimensional_of_le (subfield hn₀)
  exact eq.le.trans ((low ε hε).trans (Submodule.finrank_mono (smaller hn₀ hr.1 le_rfl)))

private theorem along_chain (hn : n ≠ 0)
    (he : ∀ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
      space n (criticalRadius n) p δ = space n (criticalRadius n + δ) p δ)
    (hc : FrameChain n (criticalRadius n) δ p q u) :
    ∀ x ∈ space n (criticalRadius n) p δ, u * x ∈ space n (criticalRadius n) q δ := by
  induction hc with
  | refl _ => exact fun _ hx ↦ by rwa [one_mul]
  | trans _ _ ih ih' => exact fun x hx ↦ by rw [mul_assoc]; exact ih' _ (ih x hx)
  | @jump p q hp hq hdist =>
    intro x hx
    rw [one_mul, he q hq]
    apply (show space n (criticalRadius n) p δ ≤ space n (criticalRadius n + δ) q δ from ?_) hx
    apply span_mono
    intro z hz
    obtain ⟨hl, a, b, hf, hg⟩ := (mem_shifts_iff hn).mp hz
    have hs : dist q p ≤ criticalRadius n + δ - criticalRadius n := by
      rw [dist_comm]; linarith
    exact (mem_shifts_iff hn).mpr ⟨hl, a, b, hf.of_dist_le hs, hg.of_dist_le hs⟩
  | @frame p q u hp hq =>
    have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp (mem_frameEndpoints_symm hn hq)
    have hu := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_frameEndpoints hn hq) hn
    intro x hx
    change x ∈ span ℚ _ at hx
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨hl, hx⟩ := (mem_shifts_iff hn).mp hx
      have hm := hx.prepend hn hf (by rw [add_sub_cancel, dist_self, sub_self])
      rw [div_inv_eq_mul, mul_comm] at hm
      exact subset_span ((mem_shifts_iff hn).mpr ⟨by simpa [norm_mul, hu] using hl, hm⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul t x _ hx => rw [mul_smul_comm]; exact smul_mem _ _ hx

/-- The rank-four spaces are locally constant under jumps and transform
by the exact linear factor under every chain of frames and jumps. -/
theorem transport (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n)) (h : ¬ Placement n) :
    ∃ δ > 0, ∀ p q u, FrameChain n (criticalRadius n) δ p q u →
      let V := space n (criticalRadius n) p δ
      Module.finrank ℚ V = 4 ∧ ¬ Line n V ∧
        ∀ x, x ∈ V ↔ u * x ∈ space n (criticalRadius n) q δ := by
  obtain ⟨δ, hδ, hv⟩ := stable_space hn hd ht h
  have he (p) (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :=
    (hv p hp).2.2 _ ⟨le_rfl, by linarith⟩ δ ⟨hδ, le_rfl⟩
  have hn₀ : n ≠ 0 := by omega
  refine ⟨δ, hδ, fun p q u hc ↦ ?_⟩
  dsimp only
  obtain ⟨hf, hl, -⟩ := hv p hc.infinite_left
  rw [← he p hc.infinite_left] at hf hl
  refine ⟨hf, hl, fun x ↦ ⟨along_chain hn₀ he hc x, fun hx ↦ ?_⟩⟩
  have hu :=
    norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one hc.pow_eq_one hn₀).trans_ne one_ne_zero)
  simpa only [inv_mul_cancel_left₀ hu] using along_chain hn₀ he hc.symm _ hx

open Filter
open scoped Topology

/-- Uniform descent of whole chains, including those at newly infinite
seeds. The same chosen representative works each time a seed occurs. -/
theorem descend (hn : n ≠ 0) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, ∃ f : ℂ → ℂ,
      (∀ p, (orbit n n s s p).Infinite → dist p (f p) < ε / 4) ∧
      ∀ p q u, FrameChain n s (ε / 2) p q u → FrameChain n r ε (f p) (f q) u := by
  classical
  filter_upwards [eventually_approx_activeTurn (n := n) (R := r)
    (show 0 < ε / 4 by positivity)] with s hs
  have near (p : ℂ) (hp : (orbit n n s s p).Infinite) :
      ∃ q, (orbit n n r r q).Infinite ∧ dist p q < ε / 4 := by
    obtain ⟨l, hl⟩ : ∃ l : Letter, p ∈ closedBall l.center s := by
      rcases setOf_infinite_orbit_subset_diskUnion n s hp with h | h
      · exact ⟨.a, h⟩
      · exact ⟨.b, h⟩
    obtain ⟨q, -, hq, hd⟩ := hs l p hl hp
    exact ⟨q, hq, hd⟩
  choose! f hf hdist using near
  refine ⟨f, hdist, fun p q u hc ↦ ?_⟩
  induction hc with
  | refl hp => exact .refl (hf _ hp)
  | trans _ _ ih ih' => exact ih.trans ih'
  | @jump x y hx hy h =>
    exact .jump (hf _ hx) (hf _ hy) ((dist_triangle_left _ _ x).trans_lt
      (by linarith [hdist _ hx, hdist _ hy, dist_triangle x y (f y)]))
  | @frame x y u hx hy =>
    have h := (FrameChain.frame (δ := ε) hx hy).infinite_right
    obtain ⟨w, hw, he⟩ := hy
    refine frameChain_of_near_valid_word hn ?_ hw (b := y - u * x)
      (fun z ↦ by rw [he]; ring) hx
      (hf _ hx) (hf _ h) ?_ ?_
    · intro l z hz hi
      obtain ⟨w, hw, hi, hd⟩ := hs l z hz hi
      exact ⟨w, hw, hi, by linarith⟩
    · rw [dist_comm]
      linarith [hdist _ hx]
    · rw [he, sub_self, mul_zero, zero_add]
      linarith [hdist _ h]

/-- One jump tolerance works throughout a right neighbourhood, including
newly infinite seeds at each enlargement. -/
theorem thick_holonomy (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ ε > 0, ∀ᶠ s in 𝓝[>] (criticalRadius n),
      ∀ p u, FrameChain n s ε p p u → u ^ 6 = 1 := by
  obtain ⟨ε, hε, he⟩ := holonomy hn hd h
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [descend (n := n) (r := criticalRadius n) (by omega) hε] with s hs
  obtain ⟨f, -, hf⟩ := hs
  exact fun p u hc ↦ he _ u (hf p p u hc)

/-- A single orientation works at a genuine enlargement, simultaneously
for all infinite seeds there. -/
theorem thick_orientation (hn : 3 ≤ n) (hd : n.totient = 6) (h : ¬ Placement n) :
    ∃ s > criticalRadius n, ∃ ε > 0, ∃ f : ℂ → ℂ, (∀ p, f p ^ n = 1) ∧
      ∀ p q u, FrameChain n s ε p q u → f q = u ^ 6 * f p := by
  obtain ⟨ε, hε, h'⟩ := thick_holonomy hn hd h
  obtain ⟨s, hs, he⟩ := (eventually_mem_nhdsWithin.and h').exists
  exact ⟨s, hs, ε, hε, (forall_frameChain_pow_eq_one_iff_exists_label 6).mp he⟩

end TDCSG.CriticalRadius.Sturmian.Scale
