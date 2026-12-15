/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CubicRankField
import TDCSG.CriticalRadius.LineDegree

/-!
# Arbitrarily small pairs in a sextic rotation field

Small pairs at one irrational real slope force a full real cubic line.
The integer span is essential to the separation argument.
-/

@[expose] public noncomputable section

open Set Submodule Complex

namespace TDCSG.CriticalRadius.Sturmian.CubicRank

open QuarticTracks

/-- The integer span contains arbitrarily small nonzero shifts whose multiples
by the given slope are also in the integer span. -/
def Pairs (S : Set ℂ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x ∈ span ℤ S, x ≠ 0 ∧ ‖x‖ < ε ∧ a • x ∈ span ℤ S

/-- Nonzero paired shifts in the integer span admit a positive lower norm bound. -/
def Gap (S : Set ℂ) (a : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ span ℤ S, x ≠ 0 → a • x ∈ span ℤ S → ε ≤ ‖x‖

variable {N : ℕ} {S : Set ℂ} {a : ℝ} {U V : Submodule ℚ ℂ}

theorem Gap.mono {T : Set ℂ} (hST : S ⊆ T) (h : Gap T a) : Gap S a := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun _ hx hx₀ hax ↦ h _ (span_mono hST hx) hx₀ (span_mono hST hax)⟩

theorem gap_iff_not_pairs : Gap S a ↔ ¬ Pairs S a := by
  constructor
  · rintro ⟨ε, hε, hg⟩ hp
    obtain ⟨x, hx, hx₀, hl, hax⟩ := hp ε hε
    exact hl.not_ge (hg x hx hx₀ hax)
  · intro hp
    by_contra hg
    apply hp
    intro ε hε
    by_contra hn
    exact hg ⟨ε, hε, fun x hx hx₀ hax ↦ le_of_not_gt fun hl ↦ hn ⟨x, hx, hx₀, hl, hax⟩⟩

private theorem size_of_mem_intSpan (hS : ∀ x ∈ S, ∃ H, CyclotomicSize N H x)
    {x : ℂ} (hx : x ∈ span ℤ S) : ∃ H, CyclotomicSize N H x := by
  induction hx using span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨0, CyclotomicSize.zero N⟩
  | add x y _ _ hx hy =>
    obtain ⟨B, hB⟩ := hx
    obtain ⟨C, hC⟩ := hy
    exact ⟨_, hB.add hC⟩
  | smul r x _ hx =>
    obtain ⟨B, hB⟩ := hx
    have hr : CyclotomicSize N |(r : ℝ)| (r : ℂ) :=
      ⟨(r : cyclotomicField N), by simp, isIntegral_intCast r,
        fun φ ↦ by rw [map_intCast, Complex.norm_intCast]⟩
    exact ⟨_, by simpa only [zsmul_eq_mul] using hr.mul hB⟩

private theorem span_le_field (hS : ∀ x ∈ S, ∃ H, CyclotomicSize N H x) :
    span ℚ S ≤ (cyclotomicField N).toSubmodule := by
  apply span_le.mpr
  intro x hx
  obtain ⟨_, z, rfl, _⟩ := hS x hx
  exact z.2

private theorem scale_le_field (hV : V ≤ (cyclotomicField N).toSubmodule)
    (ha : (a : ℂ) ∈ cyclotomicField N) : V.map (scale a) ≤ (cyclotomicField N).toSubmodule := by
  rintro _ ⟨x, hx, rfl⟩
  exact (cyclotomicField N).mul_mem ha (hV hx)

private theorem exists_pair {a : ℝ} (ha : a ≠ 0) [FiniteDimensional ℚ V]
    (h : Module.finrank ℚ ↥(V ⊔ V.map (scale a)) < 2 * Module.finrank ℚ V) :
    ∃ x ∈ V, x ≠ 0 ∧ a • x ∈ V := by
  have hi : Function.Injective (scale a) := mul_right_injective₀ (ofReal_ne_zero.mpr ha)
  have he := finrank_sup_add_finrank_inf_eq V (V.map (scale a))
  rw [← (V.equivMapOfInjective (scale a) hi).finrank_eq] at he
  have hne : V ⊓ V.map (scale a) ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at he
    omega
  obtain ⟨_, ⟨hy, x, hx, rfl⟩, hn⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨x, hx, fun h ↦ hn (by rw [h, map_zero]), hy⟩

/-- At rational rank at least four in a sextic rotation field, a rational
slope pair always exists. -/
theorem exists_pair_of_rank (hN : N ≠ 0) (hd : N.totient = 6)
    (hV : V ≤ (cyclotomicField N).toSubmodule) (ha : (a : ℂ) ∈ cyclotomicField N)
    (ha₀ : a ≠ 0) (hr : 4 ≤ Module.finrank ℚ V) :
    ∃ x ∈ V, x ≠ 0 ∧ a • x ∈ V := by
  have hdim : Module.finrank ℚ (cyclotomicField N).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero hN).trans hd
  let : FiniteDimensional ℚ (cyclotomicField N).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hdim]; decide)
  let : FiniteDimensional ℚ V := finiteDimensional_of_le hV
  have hb := Submodule.finrank_mono (sup_le hV (scale_le_field hV ha))
  apply exists_pair ha₀
  omega

private theorem two_le_finrank_of_small (hN : 3 ≤ N)
    (hsize : ∀ x ∈ S, ∃ H, CyclotomicSize N H x)
    (hsmall : ∀ ε > 0, ∃ x ∈ S, x ≠ 0 ∧ ‖x‖ < ε)
    [FiniteDimensional ℚ (span ℚ S)] : 2 ≤ Module.finrank ℚ (span ℚ S) := by
  obtain ⟨v, hv, hv₀, _⟩ := hsmall 1 one_pos
  obtain ⟨B, hB⟩ := hsize _ hv
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (normSq_pos.2 hv₀).ne'
  obtain ⟨z, hz, hn⟩ := QuarticTracks.outside hN hdet hsize hsmall
    (T := {v}) (singleton_subset_iff.mpr (subset_span (by simp))) (H := B) (by simpa using hB)
  have hlt : span ℚ ({v} : Set ℂ) < span ℚ S := lt_of_le_not_ge
    (span_mono (singleton_subset_iff.mpr hv)) (fun he ↦ hn (he (subset_span hz)))
  have hr := finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hv₀] at hr
  omega

private theorem collinear_of_small_of_rank_le_two (hN : 3 ≤ N)
    (hsize : ∀ x ∈ S, ∃ H, CyclotomicSize N H x)
    (hsmall : ∀ ε > 0, ∃ x ∈ S, x ≠ 0 ∧ ‖x‖ < ε) {v : ℂ} (hv : v ∈ S) (hv₀ : v ≠ 0)
    [FiniteDimensional ℚ (span ℚ S)] (hr : Module.finrank ℚ (span ℚ S) ≤ 2) :
    span ℚ S ≤ (span ℝ ({v} : Set ℂ)).restrictScalars ℚ := by
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero two_ne_zero (normSq_pos.2 hv₀).ne'
  apply span_le.mpr
  intro w hw
  have hd : determinant v w = 0 := by
    by_contra hne
    obtain ⟨A, hA⟩ := hsize _ hv
    obtain ⟨B, hB⟩ := hsize _ hw
    obtain ⟨z, hz, hz'⟩ := QuarticTracks.outside hN hne hsize hsmall
      (T := {v, w}) subset_span (H := max A B) (by
        rintro _ (rfl | rfl)
        · exact hA.mono (le_max_left _ _)
        · exact hB.mono (le_max_right _ _))
    have h₂ : span ℚ ({v, w} : Set ℂ) < span ℚ S := lt_of_le_not_ge
      (span_mono (pair_subset_iff.mpr ⟨hv, hw⟩)) (fun e ↦ hz' (e (subset_span hz)))
    have h₁ : span ℚ ({v} : Set ℂ) < span ℚ ({v, w} : Set ℂ) := by
      apply lt_of_le_not_ge (span_mono (singleton_subset_iff.mpr (mem_insert _ _)))
      intro h
      obtain ⟨t, rfl⟩ := mem_span_singleton.mp (h (subset_span (by simp : w ∈ ({v, w} : Set ℂ))))
      apply hne
      rw [← Rat.cast_smul_eq_qsmul ℝ]
      simp only [determinant, smul_re, smul_im, smul_eq_mul]
      ring
    let : FiniteDimensional ℚ (span ℚ ({v, w} : Set ℂ)) := finiteDimensional_of_le h₂.le
    have h₃ := finrank_lt_finrank_of_lt h₁
    rw [finrank_span_singleton hv₀] at h₃
    have := finrank_lt_finrank_of_lt h₂
    omega
  exact mem_span_singleton.mpr ⟨determinant w (I * v) / determinant v (I * v), by
    simpa [hd] using (eq_smul_add_smul_of_determinant_ne_zero (z := w) hdet).symm⟩

/-- Arbitrarily small paired integral shifts exist exactly when the rational span
contains a full line over the real cubic field. -/
theorem pairs_iff_line (hN : 3 ≤ N) (hd : N.totient = 6)
    (hsize : ∀ x ∈ S, ∃ H, CyclotomicSize N H x) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField N) : Pairs S a ↔ Line N (span ℚ S) := by
  have ht := hasTriple_iff_line (V := span ℚ S) hN hd ha haK
  refine ⟨fun h ↦ ht.mp ?_, fun h ε hε ↦ small_pair_of_triple ha (ht.mpr h) hε⟩
  let V := span ℚ S
  let T := {x : ℂ | x ∈ span ℤ S ∧ a • x ∈ span ℤ S}
  let W := span ℚ T
  let K := (cyclotomicField N).toSubmodule
  have hK : Module.finrank ℚ K = 6 := (finrank_cyclotomicField_of_ne_zero (by omega)).trans hd
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hK]; decide)
  have hV : V ≤ K := span_le_field hsize
  let : FiniteDimensional ℚ V := finiteDimensional_of_le hV
  have hZ : span ℤ S ≤ V.restrictScalars ℤ := span_le_restrictScalars ℤ ℚ S
  have hW : W ≤ V := span_le.mpr fun _ hx ↦ hZ hx.1
  have haW : W.map (scale a) ≤ V := by
    rw [map_le_iff_le_comap]
    exact span_le.mpr fun _ hx ↦ hZ hx.2
  let : FiniteDimensional ℚ W := finiteDimensional_of_le hW
  have hWsum : W ⊔ W.map (scale a) ≤ V := sup_le hW haW
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ T, x ≠ 0 ∧ ‖x‖ < ε := by
    obtain ⟨x, hx, hx₀, hl, hax⟩ := h ε hε
    exact ⟨x, ⟨hx, hax⟩, hx₀, hl⟩
  have hsizeT : ∀ x ∈ T, ∃ H, CyclotomicSize N H x :=
    fun _ hx ↦ size_of_mem_intSpan hsize hx.1
  have lift_pair (hp : ∃ x ∈ W, x ≠ 0 ∧ a • x ∈ W) : HasTriple a V := by
    obtain ⟨x, hx, hx₀, hax⟩ := hp
    exact ⟨x, hW hx, hx₀, hW hax, haW (mem_map_of_mem hax)⟩
  by_cases hbig : 5 ≤ Module.finrank ℚ V
  · exact (rankTest_of_degree (by omega) hV haK (by omega)).triple ha.ne_zero
  apply lift_pair
  have h₁ := Submodule.finrank_mono hWsum
  by_cases hw : 3 ≤ Module.finrank ℚ W
  · exact exists_pair ha.ne_zero (by omega)
  obtain ⟨v, hv, hv₀, _⟩ := hsmall 1 one_pos
  have hw' : Module.finrank ℚ (span ℚ T) ≤ 2 := by
    change Module.finrank ℚ W ≤ 2
    omega
  have hline := collinear_of_small_of_rank_le_two hN hsizeT hsmall hv hv₀ hw'
  have hline' (x : ℂ) (hx : x ∈ W ⊔ W.map (scale a)) :
      x ∈ span ℝ ({v} : Set ℂ) := by
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_sup.mp hx
    exact add_mem (hline hy) ((span ℝ ({v} : Set ℂ)).smul_mem a (hline hz))
  have h₂ := line_rank hN hv₀ (hWsum.trans hV) hline'
  have h₃ : 2 ≤ Module.finrank ℚ W := two_le_finrank_of_small hN hsizeT hsmall
  exact exists_pair ha.ne_zero (by omega)

/-- At sextic degree, one irrational real field slope with small pairs gives
arbitrarily small pairs at every irrational real field slope. -/
theorem Pairs.of_irrational (hN : 3 ≤ N) (hd : N.totient = 6)
    (hsize : ∀ x ∈ S, ∃ H, CyclotomicSize N H x) {b : ℝ}
    (ha : Irrational a) (haK : (a : ℂ) ∈ cyclotomicField N)
    (hb : Irrational b) (hbK : (b : ℂ) ∈ cyclotomicField N)
    (h : Pairs S a) : Pairs S b :=
  (pairs_iff_line hN hd hsize hb hbK).mpr ((pairs_iff_line hN hd hsize ha haK).mp h)

/-- A sextic shift space with no full real cubic line has a gap for each fixed
irrational field slope. The bound can depend on that slope. -/
theorem gap_iff_not_line (hN : 3 ≤ N) (hd : N.totient = 6)
    (hsize : ∀ x ∈ S, ∃ H, CyclotomicSize N H x) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField N) : Gap S a ↔ ¬ Line N (span ℚ S) := by
  rw [gap_iff_not_pairs, pairs_iff_line hN hd hsize ha haK]

/-- A slope outside the rotation field cannot give a nonzero pair in the integer span. -/
theorem gap_of_not_mem_field (hsize : ∀ x ∈ S, ∃ H, CyclotomicSize N H x)
    (ha : (a : ℂ) ∉ cyclotomicField N) : Gap S a := by
  refine ⟨1, one_pos, fun x hx hx₀ hax ↦ ?_⟩
  have hZ : span ℤ S ≤ (span ℚ S).restrictScalars ℤ := span_le_restrictScalars ℤ ℚ S
  have hfield := span_le_field hsize
  have h : (a • x) / x ∈ cyclotomicField N := div_mem (hfield (hZ hax)) (hfield (hZ hx))
  rw [Complex.real_smul, mul_div_cancel_right₀ _ hx₀] at h
  exact (ha h).elim

end TDCSG.CriticalRadius.Sturmian.CubicRank
