/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RayFork
public import TDCSG.CriticalRadius.RaySync
import TDCSG.Family.Separation

/-!
# Limiting branches from failed resynchronizations

If two nearby starts cannot be synchronized by a block active at the smaller midpoint
radius, a simultaneous limit has distinct first steps. If its branches rejoin, each
visits a boundary centre absent from the other. A shared centre enjoys the midpoint
bound, and the smaller radius tends to the original radius at every interior centre.
-/

public section

open Complex Filter Metric Set
open scoped Topology Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

/-- A sequence converging to a block eventually has its exact displacements and labels. -/
theorem IsSwitchRay.eventually_matches_block (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    {s : ℕ → ℕ} {x : ℕ → ℂ × ℂ} (hx : Tendsto (switchRayShift a c ∘ s) atTop (𝓝 x))
    (m : ℕ) :
    ∀ᶠ q in atTop, ∀ l ≤ m, a (s q + l) - a (s q) = (x l).1 - (x 0).1 ∧
      c (s q + l) = (x l).2 := by
  obtain ⟨U, hU, hxU, hblock⟩ := h.exists_block_neighbourhood hn x m one_pos
  filter_upwards [hx.eventually (hU.mem_nhds hxU)] with q hq
  obtain ⟨v, -, hv⟩ := hblock (s q) hq
  have h₀ : a (s q) = (x 0).1 + v := by
    simpa only [Nat.add_zero] using (hv 0 (Nat.zero_le _)).1
  exact fun l hl ↦ ⟨by rw [(hv l hl).1, h₀, add_sub_add_right_eq_sub], (hv l hl).2⟩

/-- Active centres with the same displacement from their respective starts admit the
smaller midpoint radius. -/
private theorem midpoint_active_of_same_displacement
    {p u v x y : ℂ} {r : ℝ} (hx : dist p x ≤ r) (hy : dist p y ≤ r)
    (hxy : y - x = v - u) :
    dist (p - (v - u) / 2) x ≤ √(r ^ 2 - dist u v ^ 2 / 4) := by
  have hy' : p - (v - u) ∈ closedBall x r := by
    change dist (p - (v - u)) x ≤ r
    rw [dist_eq_norm, show p - (v - u) - x = p - y by linear_combination hxy, ← dist_eq_norm]
    exact hy
  have hd : dist p (p - (v - u)) = dist u v := by
    rw [dist_eq_norm, dist_comm u v, dist_eq_norm]
    congr 1
    ring
  simpa only [mem_closedBall, hd, show (p + (p - (v - u))) / 2 = p - (v - u) / 2 by ring] using
    Family.midpoint_mem_smaller_closedBall hx hy'

/-- When all boundary centres of the first limiting block also occur in the second,
nearby approximating blocks synchronize. -/
private theorem IsSwitchRay.eventually_resynchronizes_of_boundary_subset
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    {s t : ℕ → ℕ} {x y : ℕ → ℂ × ℂ}
    (hx : Tendsto (switchRayShift a c ∘ s) atTop (𝓝 x))
    (hy : Tendsto (switchRayShift a c ∘ t) atTop (𝓝 y))
    (hstart : x 0 = y 0) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hend : x m = y k)
    (hboundary : ∀ l ≤ m, dist p (x l).1 = r → ∃ j ≤ k, (x l).1 = (y j).1) :
    ∀ᶠ q in atTop, SwitchRayResynchronizes r p a c (s q) (t q) := by
  have hxstate (l : ℕ) :
      Tendsto (fun q ↦ (a (s q + l), c (s q + l))) atTop (𝓝 (x l)) :=
    tendsto_pi_nhds.mp hx l
  have hystate (l : ℕ) :
      Tendsto (fun q ↦ (a (t q + l), c (t q + l))) atTop (𝓝 (y l)) :=
    tendsto_pi_nhds.mp hy l
  have hx₀ : Tendsto (fun q ↦ a (s q)) atTop (𝓝 (x 0).1) := by
    simpa only [Nat.add_zero] using (hxstate 0).fst_nhds
  have hy₀ : Tendsto (fun q ↦ a (t q)) atTop (𝓝 (y 0).1) := by
    simpa only [Nat.add_zero] using (hystate 0).fst_nhds
  have hdist : Tendsto (fun q ↦ dist (a (s q)) (a (t q))) atTop (𝓝 0) := by
    simpa only [hstart, dist_self] using hx₀.dist hy₀
  have hmid : Tendsto (fun q ↦ p - (a (t q) - a (s q)) / 2) atTop (𝓝 p) := by
    simpa only [hstart, sub_self, zero_div, sub_zero] using
      tendsto_const_nhds.sub ((hy₀.sub hx₀).div_const (2 : ℂ))
  have hr : 0 ≤ r := (dist_nonneg (x := p) (y := a 0)).trans (h.active 0)
  have hrad : Tendsto (fun q ↦ √(r ^ 2 - dist (a (s q)) (a (t q)) ^ 2 / 4)) atTop (𝓝 r) := by
    let D (z : ℝ) := √(r ^ 2 - z ^ 2 / 4)
    have hD : Continuous D := by fun_prop
    have hD₀ : D 0 = r := by simp [D, Real.sqrt_sq hr]
    have hT := (hD.tendsto 0).comp hdist
    rw [hD₀] at hT
    exact hT
  have hmatches₁ := h.eventually_matches_block hn hx m
  have hmatches₂ := h.eventually_matches_block hn hy k
  have hactive : ∀ᶠ q in atTop, ∀ l ∈ Iic m,
      dist (p - (a (t q) - a (s q)) / 2) (a (s q + l)) ≤
        √(r ^ 2 - dist (a (s q)) (a (t q)) ^ 2 / 4) := by
    refine (finite_Iic m).eventually_all.mpr fun l hl ↦ ?_
    have hdist_l := (tendsto_const_nhds (x := p)).dist (hxstate l).fst_nhds
    have hle := le_of_tendsto hdist_l (.of_forall fun q ↦ h.active (s q + l))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ((hmid.dist (hxstate l).fst_nhds).eventually_lt hrad hlt).mono fun _ hq ↦ hq.le
    · obtain ⟨j, hj, hcentre⟩ := hboundary l hl heq
      filter_upwards [hmatches₁, hmatches₂] with q hq₁ hq₂
      have hdiff : a (s q + l) - a (s q) = a (t q + j) - a (t q) := by
        rw [(hq₁ l hl).1, (hq₂ j hj).1, hcentre, hstart]
      exact midpoint_active_of_same_displacement (u := a (s q)) (v := a (t q))
        (x := a (s q + l)) (y := a (t q + j)) (h.active _) (h.active _)
        (by linear_combination -hdiff)
  filter_upwards [hmatches₁, hmatches₂, hactive] with q hq₁ hq₂ hq
  refine ⟨m, k, hm, hk, ?_, ?_, Or.inl hq⟩
  · rw [(hq₁ m le_rfl).2, (hq₂ k le_rfl).2, hend]
  · rw [(hq₁ m le_rfl).1, (hq₂ k le_rfl).1, hend, hstart]

private theorem IsSwitchRay.exists_missing_boundary_of_not_resynchronizes
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    {s t : ℕ → ℕ} {x y : ℕ → ℂ × ℂ}
    (hx : Tendsto (switchRayShift a c ∘ s) atTop (𝓝 x))
    (hy : Tendsto (switchRayShift a c ∘ t) atTop (𝓝 y))
    (hstart : x 0 = y 0) (hfail : ∀ q, ¬ SwitchRayResynchronizes r p a c (s q) (t q))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hend : x m = y k) :
    ∃ l ∈ Ioo 0 m, dist p (x l).1 = r ∧ ∀ j ≤ k, (x l).1 ≠ (y j).1 := by
  by_contra! hnone
  have hsubset (l : ℕ) (hl : l ≤ m) (hbdry : dist p (x l).1 = r) :
      ∃ j ≤ k, (x l).1 = (y j).1 := by
    rcases eq_or_ne l 0 with rfl | h₀
    · exact ⟨0, Nat.zero_le k, congrArg Prod.fst hstart⟩
    rcases eq_or_ne l m with rfl | hm'
    · exact ⟨k, le_rfl, congrArg Prod.fst hend⟩
    exact hnone l ⟨Nat.pos_of_ne_zero h₀, lt_of_le_of_ne hl hm'⟩ hbdry
  obtain ⟨q, hq⟩ := (h.eventually_resynchronizes_of_boundary_subset hn hx hy
    hstart hm hk hend hsubset).exists
  exact hfail q hq

private theorem isSwitchRayLimit_of_tendsto_shift {s : ℕ → ℕ} {x : ℕ → ℂ × ℂ}
    (hs : Tendsto s atTop atTop) (hx : Tendsto (switchRayShift a c ∘ s) atTop (𝓝 x)) :
    IsSwitchRayLimit a c (fun l ↦ (x l).1) (fun l ↦ (x l).2) := by
  intro N
  refine isClosed_closure.mem_of_tendsto hx ?_
  filter_upwards [hs.eventually_ge_atTop N] with q hq
  exact subset_closure ⟨s q, hq, rfl⟩

/-- Two sequences of close labelled starts admit simultaneous limits with a common root. -/
theorem IsSwitchRay.exists_paired_shift_subseq (h : IsSwitchRay n r p a c)
    {s t : ℕ → ℕ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ q, dist (a (s q)) (a (t q)) ≤ ε q) (hlabel : ∀ q, c (s q) = c (t q)) :
    ∃ (x y : ℕ → ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (switchRayShift a c ∘ (s ∘ φ)) atTop (𝓝 x) ∧
      Tendsto (switchRayShift a c ∘ (t ∘ φ)) atTop (𝓝 y) ∧
      x 0 = y 0 := by
  obtain ⟨⟨x, y⟩, -, φ, hφ, hxy⟩ := (h.isCompact_closure_shifts.prod
    h.isCompact_closure_shifts).tendsto_subseq
      (x := fun q ↦ (switchRayShift a c (s q), switchRayShift a c (t q)))
      (fun q ↦ ⟨subset_closure (mem_range_self (s q)), subset_closure (mem_range_self (t q))⟩)
  have hx : Tendsto (switchRayShift a c ∘ (s ∘ φ)) atTop (𝓝 x) := hxy.fst_nhds
  have hy : Tendsto (switchRayShift a c ∘ (t ∘ φ)) atTop (𝓝 y) := hxy.snd_nhds
  have hstart : x 0 = y 0 := by
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp hx 0).dist (tendsto_pi_nhds.mp hy 0))
      (hε.comp hφ.tendsto_atTop) (.of_forall fun q ↦ ?_)
    simpa only [Function.comp_apply, switchRayShift, Nat.add_zero, Prod.dist_eq, hlabel (φ q),
      dist_self, max_eq_left dist_nonneg] using hclose (φ q)
  exact ⟨x, y, φ, hφ, hx, hy, hstart⟩

/-- For late starts both limits are switch rays with the same sequence of labels. -/
private theorem IsSwitchRay.exists_paired_shift_limits (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ q, dist (a (s q)) (a (t q)) ≤ ε q) (hlabel : ∀ q, c (s q) = c (t q)) :
    ∃ (x y : ℕ → ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (switchRayShift a c ∘ (s ∘ φ)) atTop (𝓝 x) ∧
      Tendsto (switchRayShift a c ∘ (t ∘ φ)) atTop (𝓝 y) ∧
      IsSwitchRayLimit a c (fun l ↦ (x l).1) (fun l ↦ (x l).2) ∧
      IsSwitchRayLimit a c (fun l ↦ (y l).1) (fun l ↦ (y l).2) ∧
      x 0 = y 0 ∧ ∀ l, (x l).2 = (y l).2 := by
  obtain ⟨x, y, φ, hφ, hx, hy, hstart⟩ := h.exists_paired_shift_subseq hε hclose hlabel
  have hxlim := isSwitchRayLimit_of_tendsto_shift (hs.comp hφ.tendsto_atTop) hx
  have hylim := isSwitchRayLimit_of_tendsto_shift (ht.comp hφ.tendsto_atTop) hy
  refine ⟨x, y, φ, hφ, hx, hy, hxlim, hylim, hstart, fun l ↦ ?_⟩
  induction l with
  | zero => exact congrArg Prod.snd hstart
  | succ l ih =>
    have hxs := (hxlim.isSwitchRay hn h).center_succ l
    have hys := (hylim.isSwitchRay hn h).center_succ l
    exact hxs.trans ((congrArg Neg.neg ih).trans hys.symm)

/-- Arbitrarily close late starts with no resynchronization yield a limiting fork. At any
labelled rejoin, each branch has an interior boundary centre absent from the whole block
of the other branch. -/
theorem IsSwitchRay.exists_limits_of_failed_resynchronizations
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0)
    (hfail : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ i j, N ≤ i ∧ N ≤ j ∧ a i ≠ a j ∧ dist (a i) (a j) < ε ∧ c i = c j ∧
        ¬ SwitchRayResynchronizes r p a c i j) :
    ∃ b d e : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧
      b 0 = e 0 ∧ b 1 ≠ e 1 ∧
      ∀ {m k : ℕ}, 0 < m → 0 < k → (b m, d m) = (e k, d k) →
        (∃ l ∈ Ioo 0 m, dist p (b l) = r ∧ ∀ j ≤ k, b l ≠ e j) ∧
        (∃ l ∈ Ioo 0 k, dist p (e l) = r ∧ ∀ j ≤ m, e l ≠ b j) := by
  let ε (q : ℕ) := (1 : ℝ) / (q + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s t hs ht _hne hclose hlabel hno using fun q : ℕ ↦
    hfail q (ε q) (by unfold ε; positivity)
  obtain ⟨x, y, φ, -, hx, hy, hxlim, hylim, hstart, hlabels⟩ :=
    h.exists_paired_shift_limits hn (tendsto_atTop_mono hs tendsto_id)
      (tendsto_atTop_mono ht tendsto_id) hε (fun q ↦ (hclose q).le) hlabel
  have hmissing₁ {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (he : x m = y k) :=
    h.exists_missing_boundary_of_not_resynchronizes hn hx hy hstart (fun q ↦ hno (φ q)) hm hk he
  have hmissing₂ {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (he : y m = x k) :=
    h.exists_missing_boundary_of_not_resynchronizes hn hy hx hstart.symm
      (fun q hq ↦ hno (φ q) hq.symm) hm hk he
  have hnext : (x 1).1 ≠ (y 1).1 := by
    intro heq
    obtain ⟨l, hl, -⟩ := hmissing₁ one_pos one_pos (Prod.ext heq (hlabels 1))
    obtain ⟨hl₀, hl₁⟩ := hl
    omega
  refine ⟨fun l ↦ (x l).1, fun l ↦ (x l).2, fun l ↦ (y l).1, hxlim,
    by simpa only [hlabels] using hylim, congrArg Prod.fst hstart, hnext, ?_⟩
  intro m k hm hk hend
  obtain ⟨hend₁, hend₂⟩ := Prod.mk.inj hend
  have hend' : x m = y k := Prod.ext hend₁ (hend₂.trans (hlabels k))
  exact ⟨hmissing₁ hm hk hend', hmissing₂ hk hm hend'.symm⟩

/-- Failure of bounded synchronization along a prescribed set of pairs of lags gives
common-start limiting rays that do not meet at any such pair of positive lags. -/
theorem IsSwitchRay.exists_limits_of_no_bounded_sync
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0) (D : ℕ → ℕ → Prop)
    (hfail : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ i j, N ≤ i ∧ N ≤ j ∧ dist (a i) (a j) < ε ∧ c i = c j ∧
        ∀ m k : ℕ, 0 < m → m ≤ N → 0 < k → k ≤ N → D m k →
          ¬ (c (i + m) = c (j + k) ∧ a (i + m) - a i = a (j + k) - a j)) :
    ∃ b d e : ℕ → ℂ, IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧ b 0 = e 0 ∧
      ∀ m k : ℕ, 0 < m → 0 < k → D m k → (b m, d m) ≠ (e k, d k) := by
  let ε (q : ℕ) := (1 : ℝ) / (q + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s t hs ht hclose hlabel hno using fun q : ℕ ↦
    hfail q (ε q) (by unfold ε; positivity)
  obtain ⟨x, y, φ, hφ, hx, hy, hxlim, hylim, hstart, hlabels⟩ :=
    h.exists_paired_shift_limits hn (tendsto_atTop_mono hs tendsto_id)
      (tendsto_atTop_mono ht tendsto_id) hε (fun q ↦ (hclose q).le) hlabel
  refine ⟨fun l ↦ (x l).1, fun l ↦ (x l).2, fun l ↦ (y l).1, hxlim,
    by simpa only [hlabels] using hylim, congrArg Prod.fst hstart, ?_⟩
  intro m k hm hk hD hend
  obtain ⟨hend₁, hend₂⟩ := Prod.mk.inj hend
  have hend' : x m = y k := Prod.ext hend₁ (hend₂.trans (hlabels k))
  obtain ⟨q, hq, hq₁, hq₂⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop (max m k)).and
    ((h.eventually_matches_block hn hx m).and (h.eventually_matches_block hn hy k))).exists
  simp only [Function.comp_apply] at hq₁ hq₂
  refine hno (φ q) m k hm ((le_max_left _ _).trans hq) hk ((le_max_right _ _).trans hq) hD ⟨?_, ?_⟩
  · rw [(hq₁ m le_rfl).2, (hq₂ k le_rfl).2, hend']
  · rw [(hq₁ m le_rfl).1, (hq₂ k le_rfl).1, hend', hstart]

end TDCSG.CriticalRadius
