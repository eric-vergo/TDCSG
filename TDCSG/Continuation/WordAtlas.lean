/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.WordAtlasBasic
import TDCSG.Walls.PhaseSeparationTen
import TDCSG.Supercritical.TenCoverExact

/-!
# One algebra and two actual disk turns for every path
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

open TDCSG.Supercritical TDCSG.Continuation.Element

variable {x y z : ℂ} {γ : Path x y} {a : Germ (𝓝 x) ℂ} {b : Germ (𝓝 y) ℂ}
  {D : ResidueChart} {N : ℕ} {δ : ℝ}

namespace WordTranslation

private theorem overlap_small (hz : ‖z‖ < 1 / 2) : z ∈ overlap (7 / 4) := by
  have h (c : ℂ) (hc : ‖c‖ = 1) : z ∈ closedBall c (7 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  exact ⟨h _ (by simp [leftCenter]), h _ (by simp [rightCenter])⟩

/-- Approximate any point of the half-unit ball with a translation
valid at zero at radius seven quarters, using only positive turns. -/
theorem approx (hz : ‖z‖ < 1 / 2) (hδ : 0 < δ) :
    ∃ p : WordTranslation, ‖z - p.center‖ < δ := by
  have hr : overlapSuperRadius 10 10 ≤ 7 / 4 := by
    rw [overlapSuperRadius_ten]
    exact TenCover.radius_bounds.2.le.trans (by norm_num)
  have h₀ := overlap_small (z := 0) (by norm_num)
  have hd := dense_overlap_translations_ten hr (overlap_subset_activeCore 10 10 _ h₀)
  obtain ⟨c, ⟨-, hc⟩, he⟩ := Metric.mem_closure_iff.mp (hd (overlap_small hz)) δ hδ
  have hf := (mem_frameEndpoints_iff_reachableFrame (by decide : 10 ≠ 0)).mp hc
  obtain ⟨w, hw, hg, -⟩ := exists_word_of_reachableFrame hf
  refine ⟨⟨c, w.flatMap expand, forward_expand w, valid_expand hw, ?_⟩, ?_⟩
  · intro u
    simp [global_expand, hg]
  · exact (dist_eq_norm _ _).symm.trans_lt he

end WordTranslation

namespace WordPatch

variable {p q : WordPatch D}

theorem isOpen_disk (p : WordPatch D) (N : ℕ) (δ : ℝ) : IsOpen (p.disk N δ) :=
  isOpen_lt (by unfold offset; fun_prop) continuous_const

theorem mem_unit (hD : D.disk = ball 0 1) (hd : 0 < δ) (hz : z ∈ p.disk N δ) :
    p.offset N z / δ ∈ D.disk := by
  rw [hD, mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd, div_lt_iff₀ hd, one_mul]
  exact hz

theorem analytic (hD : D.disk = ball 0 1) (hd : 0 < δ) :
    AnalyticOnNhd ℂ (p.read N δ) (p.disk N δ) := by
  intro z hz
  exact (D.analytic p.a _ (mem_unit hD hd hz)).comp
    (f := fun w ↦ p.offset N w / δ) ((analyticAt_id.div_const.sub analyticAt_const).div_const)

theorem change_eq (hd : δ ≤ 1 / 8) (hz : z ∈ p.disk N δ ∩ q.disk N δ) :
    applyWord 10 2 (p.move.change q.move) (p.offset N z) = q.offset N z := by
  have hp : ‖p.offset N z‖ < δ := hz.1
  have hq : ‖q.offset N z‖ < δ := hz.2
  have he : p.offset N z + p.move.center - q.move.center = q.offset N z := by
    simp [offset]
  exact (p.move.strict_change q.move (hp.le.trans hd) (he.symm ▸ hq.le.trans hd)).2.trans he

theorem agrees_iff (hd : δ ≤ 1 / 8) :
    p.agrees q N δ ↔ EqOn (p.read N δ) (q.read N δ) (p.disk N δ ∩ q.disk N δ) := by
  constructor
  · intro h z hz
    exact (h z hz).trans (by rw [change_eq hd hz]; rfl)
  · intro h z hz
    rw [change_eq hd hz]
    exact h hz

end WordPatch

private theorem of_eq_base {f : ℂ → ℂ} (h : x = y) (hx : AnalyticAt ℂ f x)
    (hy : AnalyticAt ℂ f y) : of hx = of hy := by subst y; rfl

/-- The chart axioms imply analyticity of each reading. Physical agreement then
gives a continuous lift, with no representation assumption on the chart. -/
theorem WordAtlas.lift (hD : D.disk = ball 0 1) (h : WordAtlas D γ a b N δ) :
    Lift γ a b := by
  obtain ⟨S, -, -, hd, hd', hcov, hpatch, hagree, h₀, h₁⟩ := h
  choose P hP hmem using hcov
  have hm (t) := (hpatch _ (hP t)).2
  have ha (t) := WordPatch.analytic hD hd (γ t) (hm t (hmem t))
  let s := fun t ↦ of (ha t)
  have hc : Continuous s := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro t ht
    filter_upwards [(hpatch _ (hP t)).1.eventually_mem (hmem t),
      γ.continuous.continuousAt.eventually (hU _ _ (ha t) ht)] with u hu hu'
    have he := (WordPatch.agrees_iff hd').mp (hagree _ (hP u) _ (hP t) ⟨u, hmem u, hu⟩)
    have he' : s u = of (WordPatch.analytic hD hd _ (hm t hu)) :=
      of_eq_iff.mpr (he.eventuallyEq_of_mem (((P u).isOpen_disk N δ).inter
        ((P t).isOpen_disk N δ) |>.mem_nhds ⟨hm u (hmem u), hm t hu⟩))
    change s u ∈ U
    rw [he']
    exact hu' _
  have hf : AnalyticAt ℂ ((P 0).read N δ) x := γ.source ▸ ha 0
  have hg : AnalyticAt ℂ ((P 1).read N δ) y := γ.target ▸ ha 1
  exact ⟨_, _, hf, hg, h₀ _ (hP 0) (hmem 0), h₁ _ (hP 1) (hmem 1),
    ⟨⟨s, hc⟩, of_eq_base γ.source (ha 0) hf, of_eq_base γ.target (ha 1) hg⟩, fun _ ↦ rfl⟩

/-- The integer may be chosen using the path alone. -/
theorem exists_wordScale (γ : Path x y) :
    ∃ N : ℕ, 0 < N ∧ ∀ t, ‖γ t / (N : ℂ)‖ < 1 / 2 := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn γ.continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
  have hpos : 0 < (N : ℝ) := by linarith [hM 0 (mem_univ _), norm_nonneg (γ 0)]
  refine ⟨N, by exact_mod_cast hpos, fun t ↦ ?_⟩
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hpos]
  linarith [hM t (mem_univ _)]

variable {S : Finset ResiduePatch}

/-- Use a Lebesgue number on the graph in time × scaled plane. A ball in the plane
alone would lose the sheet information when the path returns to the same point. -/
private theorem margin (h : ResidueCover γ S) (hN : 0 < N) :
    ∃ ε > 0, ∀ t, ∃ p ∈ S, t ∈ p.times ∧
      ∀ w : ℂ, ‖w - γ t / N‖ < ε → (N : ℂ) * w ∈ p.disk := by
  let g := fun t ↦ (t, γ t / (N : ℂ))
  let U := fun p : S ↦ p.val.times ×ˢ ((fun w : ℂ ↦ (N : ℂ) * w) ⁻¹' p.val.disk)
  have ho (p : S) : IsOpen (U p) :=
    (h.2 _ p.property).1.prod (isOpen_ball.preimage (by fun_prop))
  have hc : range g ⊆ ⋃ p, U p := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨p, hp, ht⟩ := h.1 t
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ht, ?_⟩
    change (N : ℂ) * (γ t / N) ∈ p.disk
    rw [mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]
    exact (h.2 p hp).2 ht
  obtain ⟨ε, he, he'⟩ := lebesgue_number_lemma_of_metric
    (isCompact_range (show Continuous g by unfold g; fun_prop)) ho hc
  refine ⟨ε, he, fun t ↦ ?_⟩
  obtain ⟨p, hp⟩ := he' (g t) (mem_range_self _)
  refine ⟨p, p.property, (hp (mem_ball_self he)).1, fun w hw ↦ ?_⟩
  have hm : (t, w) ∈ ball (g t) ε := by
    simpa [g, mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, he] using And.intro he hw
  exact (hp hm).2

private structure Refines (γ : Path x y) (N : ℕ) (δ : ℝ) (p : WordPatch D)
    (q : ResiduePatch) : Prop where
  times : p.times ⊆ q.times
  isOpen : IsOpen p.times
  maps : MapsTo γ p.times (p.disk N δ)
  subset : p.disk N δ ⊆ q.disk
  eqOn : EqOn (p.read N δ) q.value (p.disk N δ)

private theorem refine_patch (hD : D.disk = ball 0 1)
    (hall : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) →
      ∃ a : D.A, EqOn (D.value a) f D.disk)
    (hN : 0 < N) (hd : 0 < δ) (t : unitInterval) (ht : ‖γ t / (N : ℂ)‖ < 1 / 2)
    (q : ResiduePatch) (ho : IsOpen q.times) (htq : t ∈ q.times)
    (hm : ∀ w : ℂ, ‖w - γ t / N‖ < 2 * δ → (N : ℂ) * w ∈ q.disk) :
    ∃ p : WordPatch D, t ∈ p.times ∧ Refines γ N δ p q := by
  obtain ⟨m, hm'⟩ := WordTranslation.approx ht (half_pos hd)
  let g := fun v : ℂ ↦ (N : ℂ) * (m.center + δ * v)
  have hg : MapsTo g (closedBall 0 1) q.disk := by
    intro v hv
    apply hm
    rw [add_comm, add_sub_assoc]
    have hv' : ‖v‖ ≤ 1 := by simpa [mem_closedBall] using hv
    have he : ‖(δ : ℂ) * v‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact mul_le_of_le_one_right hd.le hv'
    apply (norm_add_le _ _).trans_lt
    rw [norm_sub_rev]
    linarith
  obtain ⟨a, ha⟩ := hall (q.value ∘ g) (fun v hv ↦
    (q.analytic _ (hg hv)).comp (f := g)
      (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))))
  let p : WordPatch D := ⟨q.times ∩ γ ⁻¹' {z | ‖z / N - m.center‖ < δ}, m, a⟩
  have he (z : ℂ) : g (p.offset N z / δ) = z := by
    unfold g WordPatch.offset
    rw [mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (δ : ℂ) ≠ 0)]
    change (N : ℂ) * (m.center + (z / N - m.center)) = z
    rw [add_sub_cancel, mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)]
  refine ⟨p, ⟨htq, hm'.trans (half_lt_self hd)⟩, inter_subset_left,
    ho.inter ((p.isOpen_disk N δ).preimage γ.continuous), fun _ h ↦ h.2, ?_, ?_⟩
  · intro z hz
    have hv := WordPatch.mem_unit hD hd hz
    rw [hD] at hv
    exact he z ▸ hg (ball_subset_closedBall hv)
  · intro z hz
    exact (ha (WordPatch.mem_unit hD hd hz)).trans (congrArg q.value (he z))

/-- For any sufficiently large integer scaling, refine a lift at every
sufficiently small positive physical radius. -/
theorem Lift.wordAtlas (hD : D.disk = ball 0 1)
    (hall : ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) →
      ∃ a : D.A, EqOn (D.value a) f D.disk)
    (hN : 0 < N) (hγ : ∀ t, ‖γ t / (N : ℂ)‖ < 1 / 2) (h : Lift γ a b) :
    ∃ ε > 0, ∀ δ : ℝ, 0 < δ → δ ≤ ε → WordAtlas D γ a b N δ := by
  classical
  obtain ⟨S, hcov, hag, h₀, h₁⟩ := h.residueTransport
  obtain ⟨ρ, hr, hm⟩ := margin hcov hN
  refine ⟨min (1 / 8) (ρ / 2), by positivity, fun δ hd hδ ↦ ?_⟩
  obtain ⟨hsmall, hρ⟩ := le_min_iff.mp hδ
  have hp (t : unitInterval) :
      ∃ p : WordPatch D, t ∈ p.times ∧ ∃ q ∈ S, Refines γ N δ p q := by
    obtain ⟨q, hq, ht, hq'⟩ := hm t
    obtain ⟨p, htp, hpq⟩ := refine_patch hD hall hN hd t (hγ t) q (hcov.2 q hq).1 ht
      (fun w hw ↦ hq' w (hw.trans_le (by linarith)))
    exact ⟨p, htp, q, hq, hpq⟩
  choose P hP hQ using hp
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ (P t).times)
    (fun t ↦ (hQ t).choose_spec.2.isOpen) (fun t _ ↦ mem_iUnion.mpr ⟨t, hP t⟩)
  have href (p : WordPatch D) (hp : p ∈ T.image P) : ∃ q ∈ S, Refines γ N δ p q := by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
    exact hQ t
  refine ⟨T.image P, hN, hγ, hd, hsmall, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨u, hu, htu⟩ := mem_iUnion₂.mp (hT (mem_univ t))
    exact ⟨P u, Finset.mem_image_of_mem P hu, htu⟩
  · intro p hp
    obtain ⟨q, -, hq⟩ := href p hp
    exact ⟨hq.isOpen, hq.maps⟩
  · rintro p hp q hq ⟨t, ht, ht'⟩
    obtain ⟨p', hp', hpp⟩ := href p hp
    obtain ⟨q', hq', hqq⟩ := href q hq
    have he := hag _ hp' _ hq' ⟨t, hpp.times ht, hqq.times ht'⟩
    apply (WordPatch.agrees_iff hsmall).mpr
    intro z hz
    exact (hpp.eqOn hz.1).trans ((he ⟨hpp.subset hz.1, hqq.subset hz.2⟩).trans
      (hqq.eqOn hz.2).symm)
  · intro p hp ht
    obtain ⟨q, hq, h⟩ := href p hp
    exact (Germ.coe_eq.mpr (h.eqOn.eventuallyEq_of_mem
      ((p.isOpen_disk N δ).mem_nhds (γ.source ▸ h.maps ht)))).trans (h₀ _ hq (h.times ht))
  · intro p hp ht
    obtain ⟨q, hq, h⟩ := href p hp
    exact (Germ.coe_eq.mpr (h.eqOn.eventuallyEq_of_mem
      ((p.isOpen_disk N δ).mem_nhds (γ.target ▸ h.maps ht)))).trans (h₁ _ hq (h.times ht))

/-- One fixed unit disk algebra works for all paths, with one integer per path
and a common radius for every patch of a given lift. -/
theorem exists_universalWordChart : ∃ D : ResidueChart, UniversalWordChart D := by
  obtain ⟨D, hD, hspec, hall⟩ := ResidueChart.exists_closedDisk 0 zero_lt_one
  refine ⟨D, hD, hspec, fun γ ↦ ?_⟩
  obtain ⟨N, hN, hγ⟩ := exists_wordScale γ
  refine ⟨N, hN, hγ, fun a b ↦ ⟨⟨?_, ?_⟩, Lift.wordAtlas hD hall hN hγ⟩⟩
  · intro h
    obtain ⟨ε, he, he'⟩ := h.wordAtlas hD hall hN hγ
    exact ⟨N, ε, he' ε he le_rfl⟩
  · rintro ⟨_, _, h⟩
    exact h.lift hD

theorem lift_iff_wordTransport (hD : UniversalWordChart D) :
    Lift γ a b ↔ WordTransport D γ a b :=
  ((hD.2.2 γ).choose_spec.2.2 a b).1

theorem mem_domain_iff_wordTransport (hD : UniversalWordChart D) :
    a ∈ domain γ ↔ ∃ b, WordTransport D γ a b := by
  simp only [mem_domain, lift_iff_wordTransport hD]

theorem continuation_iff_wordTransport (hD : UniversalWordChart D)
    (a : domain γ) (b : domain γ.symm) :
    continuation γ a = b ↔ WordTransport D γ a.val b.val :=
  (continuation_iff a b).trans (lift_iff_wordTransport hD)

end

end TDCSG.Continuation.AnalyticPath
