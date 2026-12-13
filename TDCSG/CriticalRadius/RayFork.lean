/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RecurrentRay
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-sided limits with a common past and distinct next steps

Two shifts of one injective switch ray cannot remain translates forever. Boundedness
would force the translation to vanish. Moving close matching blocks forward to their
first disagreement and passing to a limit gives two bi-infinite walks with the same
entire past and different first outgoing displacements. The continuations may meet again.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

/-- The physical labels of an injective switch ray alternate. -/
theorem IsSwitchRay.center_succ (h : IsSwitchRay n r p a c) (i : ℕ) :
    c (i + 1) = -c i := by
  have hne : c (i + 1) ≠ c i := by
    intro he
    obtain ⟨k, hk⟩ := h.step i
    rw [he, sub_self] at hk
    have ha := sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left (pow_ne_zero k (exp_ne_zero _)))
    exact Nat.succ_ne_self i (h.injective (Prod.ext ha he))
  have hi := h.center i
  have hj := h.center (i + 1)
  simp only [mem_insert_iff, mem_singleton_iff] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj <;>
    rw [hi, hj] at hne ⊢ <;> first | contradiction | simp [leftCenter, rightCenter]

/-- A nonzero stride with constant displacement would leave the bounded disk unless the
displacement vanished, which would repeat the starting state. -/
private theorem IsSwitchRay.exists_disagreement (h : IsSwitchRay n r p a c)
    {i j : ℕ} (hij : i < j) (hc : c j = c i) (v : ℂ) :
    ∃ k, a (j + k) ≠ a (i + k) + v := by
  by_contra! he
  have hv : 0 < ‖v‖ := by
    refine norm_pos_iff.mpr fun hv ↦ hij.ne (h.injective (Prod.ext ?_ hc.symm))
    simpa only [add_zero, hv] using (he 0).symm
  let l := j - i
  have hprog (t : ℕ) : a (i + l * t) - a i = t • v := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : i + l * (t + 1) = j + l * t := by
        rw [Nat.mul_succ]
        unfold l
        omega
      rw [hidx, he, succ_nsmul, ← ih]
      abel
  obtain ⟨t, ht⟩ := exists_nat_gt ((r + r) / ‖v‖)
  have hle : ‖a (i + l * t) - a i‖ ≤ r + r := by
    rw [← dist_eq_norm]
    exact (dist_triangle _ p _).trans
      (add_le_add ((dist_comm _ _).trans_le (h.active _)) (h.active _))
  rw [hprog, nsmul_eq_mul, norm_mul, Complex.norm_natCast] at hle
  exact ((div_lt_iff₀ hv).mp ht).not_ge hle

/-- At the first disagreement the preceding block is still close and the next
displacements differ. The two central indices can be taken arbitrarily late. -/
private theorem IsSwitchRay.exists_near_fork (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ i ≥ m, ∃ j ≥ m,
      (∀ k ≤ m, dist (a (i - k), c (i - k)) (a (j - k), c (j - k)) ≤ ε) ∧
      a (i + 1) - a i ≠ a (j + 1) - a j := by
  classical
  obtain ⟨b, d, -, hl, -⟩ := h.exists_recurrent hn
  obtain ⟨i, hi, u, hu, hiu⟩ := hl.exists_block hn h 0 m m (half_pos hε)
  obtain ⟨j, hj, w, hw, hjw⟩ := hl.exists_block hn h 0 m (i + 1) (half_pos hε)
  simp only [zero_add] at hiu hjw
  let v := w - u
  have hv : ‖v‖ ≤ ε := (norm_sub_le _ _).trans (by linarith)
  have he (k : ℕ) (hk : k ≤ m) : a (j + k) = a (i + k) + v := by
    rw [(hiu k hk).1, (hjw k hk).1, add_assoc, add_sub_cancel]
  have hc (k : ℕ) : c (j + k) = c (i + k) := by
    induction k with
    | zero => exact ((hjw 0 (Nat.zero_le _)).2).trans (hiu 0 (Nat.zero_le _)).2.symm
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, h.center_succ, h.center_succ, ih]
  have hbad := h.exists_disagreement (i := i) (j := j) hj (hc 0) v
  let t := Nat.find hbad - 1
  have ht : t + 1 = Nat.find hbad := by
    have hpos : 0 < Nat.find hbad := by
      by_contra! hle
      exact Nat.find_spec hbad (he _ (hle.trans (Nat.zero_le _)))
    exact Nat.sub_add_cancel hpos
  have hmt : m ≤ t := by
    have hlt : m < Nat.find hbad := lt_of_not_ge fun hle ↦ Nat.find_spec hbad (he _ hle)
    omega
  have ht' (k : ℕ) (hk : k ≤ t) : a (j + k) = a (i + k) + v :=
    not_not.mp (Nat.find_min hbad (show k < Nat.find hbad by omega))
  refine ⟨i + t, by omega, j + t, by omega, ?_, ?_⟩
  · intro k hk
    rw [Nat.add_sub_assoc (hk.trans hmt), Nat.add_sub_assoc (hk.trans hmt),
      Prod.dist_eq, max_le_iff]
    simp only [ht' _ (Nat.sub_le _ _), hc, dist_self, dist_self_add_right]
    exact ⟨hv, hε.le⟩
  · intro hstep
    apply Nat.find_spec hbad
    rw [← ht, ← Nat.add_assoc, ← Nat.add_assoc]
    linear_combination ht' t le_rfl - hstep

/-- Extend each shift to integer indices, padding the missing past with the initial state. -/
def window (a c : ℕ → ℂ) (j : ℕ) (k : ℤ) : ℂ × ℂ :=
  (a ((j : ℤ) + k).toNat, c ((j : ℤ) + k).toNat)

/-- The padding disappears from every fixed tail as the central index tends to infinity. -/
theorem limit_of_tendsto_window {s : ℕ → ℕ} {x : ℤ → ℂ × ℂ}
    (hs : Tendsto s atTop atTop) (hx : Tendsto (window a c ∘ s) atTop (𝓝 x)) (j : ℤ) :
    IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2) := by
  intro N
  have ht : Tendsto (fun m (i : ℕ) ↦ window a c (s m) (j + i)) atTop
      (𝓝 fun i ↦ x (j + i)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mp hx (j + i)
  refine isClosed_closure.mem_of_tendsto ht ?_
  filter_upwards [hs.eventually_ge_atTop (N + j.natAbs)] with m hm
  refine subset_closure ⟨((s m : ℤ) + j).toNat, show N ≤ ((s m : ℤ) + j).toNat by omega, ?_⟩
  funext i
  simp only [switchRayShift, window, show ((s m : ℤ) + j).toNat + i =
    ((s m : ℤ) + (j + i)).toNat by omega]

/-- Two sequences of windows admit a common subsequence converging at every integer index. -/
theorem IsSwitchRay.exists_window_limits (h : IsSwitchRay n r p a c)
    (s t : ℕ → ℕ) :
    ∃ (x y : ℤ → ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (window a c ∘ s ∘ φ) atTop (𝓝 x) ∧ Tendsto (window a c ∘ t ∘ φ) atTop (𝓝 y) := by
  let D := closedBall p r ×ˢ ({leftCenter, rightCenter} : Set ℂ)
  have hD : IsCompact D := (isCompact_closedBall p r).prod
    ((finite_singleton rightCenter).insert leftCenter).isCompact
  have hK : IsCompact (univ.pi fun _ : ℤ ↦ D) := isCompact_univ_pi fun _ ↦ hD
  have hmem (i : ℕ) : window a c i ∈ univ.pi fun _ : ℤ ↦ D :=
    fun _ _ ↦ ⟨(dist_comm _ _).trans_le (h.active _), h.center _⟩
  obtain ⟨⟨x, y⟩, -, φ, hφ, hxy⟩ := (hK.prod hK).tendsto_subseq
    (x := fun m ↦ (window a c (s m), window a c (t m))) (fun _ ↦ ⟨hmem _, hmem _⟩)
  exact ⟨x, y, φ, hφ, hxy.fst_nhds, hxy.snd_nhds⟩

/-- Distinct steps remain distinct under passage to a simultaneous limit. -/
private theorem IsSwitchRay.ne_of_tendsto_window (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    {s t : ℕ → ℕ} {x y : ℤ → ℂ × ℂ}
    (hx : Tendsto (window a c ∘ s) atTop (𝓝 x)) (hy : Tendsto (window a c ∘ t) atTop (𝓝 y))
    (hne : ∀ m, a (s m + 1) - a (s m) ≠ a (t m + 1) - a (t m))
    (hzero : x 0 = y 0) : (x 1).1 ≠ (y 1).1 := by
  let D := range fun j ↦ a (j + 1) - a j
  have hD : D.Finite := finite_range_switch_displacement hn h.center h.step
  let step (z : ℤ → ℂ × ℂ) := (z 1).1 - (z 0).1
  have hs : Continuous step := (continuous_apply 1).fst.sub (continuous_apply 0).fst
  have hstep (i : ℕ) : step (window a c i) = a (i + 1) - a i := by
    simp [step, window]
  have hpair : (step x, step y) ∈ (D ×ˢ D) \ diagonal ℂ := by
    apply (hD.prod hD).sdiff.isClosed.mem_of_tendsto
      ((hs.continuousAt.tendsto.comp hx).prodMk_nhds (hs.continuousAt.tendsto.comp hy))
    refine Eventually.of_forall fun m ↦ ?_
    simp only [Function.comp_apply, hstep]
    exact ⟨⟨mem_range_self _, mem_range_self _⟩, hne m⟩
  exact fun he ↦ hpair.2 (show step x = step y by simp only [step, he, hzero])

/-- Two bi-infinite limits of the same ray agree on the entire past and take different
next steps. Each forward tail of either walk is a limit of arbitrarily late original
shifts, hence itself an injective switch ray. The two continuations may meet again. -/
theorem IsSwitchRay.exists_two_sided_fork (hn : n ≠ 0) (h : IsSwitchRay n r p a c) :
    ∃ b d e : ℤ → ℂ,
      (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ b (j + i)) (fun i ↦ d (j + i)) ∧
        IsSwitchRayLimit a c (fun i ↦ e (j + i)) (fun i ↦ d (j + i))) ∧
      (∀ j ≤ 0, b j = e j) ∧ b 1 ≠ e 1 := by
  let ε (m : ℕ) := (1 : ℝ) / (m + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs t ht hclose hne using fun m ↦
    h.exists_near_fork hn m (show 0 < ε m by unfold ε; positivity)
  obtain ⟨x, y, φ, hφ, hx, hy⟩ := h.exists_window_limits s t
  have hx' := limit_of_tendsto_window ((tendsto_atTop_mono hs tendsto_id).comp hφ.tendsto_atTop) hx
  have hy' := limit_of_tendsto_window ((tendsto_atTop_mono ht tendsto_id).comp hφ.tendsto_atTop) hy
  have he (j : ℤ) (hj : j ≤ 0) : x j = y j := by
    have hd := (tendsto_pi_nhds.mp hx j).dist (tendsto_pi_nhds.mp hy j)
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto hd (hε.comp hφ.tendsto_atTop) ?_)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop j.natAbs] with m hm
    simp only [Function.comp_apply, window, show ((s (φ m) : ℤ) + j).toNat = s (φ m) - j.natAbs by
      omega, show ((t (φ m) : ℤ) + j).toNat = t (φ m) - j.natAbs by omega]
    exact hclose _ _ hm
  have hd (j : ℤ) : (x j).2 = (y j).2 := by
    by_cases hj : j ≤ 0
    · rw [he j hj]
    have hall (i : ℕ) : (x i).2 = (y i).2 := by
      induction i with
      | zero => simp only [Nat.cast_zero, he 0 le_rfl]
      | succ i ih =>
        have hxstep := ((hx' 0).isSwitchRay hn h).center_succ i
        have hystep := ((hy' 0).isSwitchRay hn h).center_succ i
        simp only [zero_add] at hxstep hystep
        exact hxstep.trans ((congrArg Neg.neg ih).trans hystep.symm)
    simpa only [Int.toNat_of_nonneg (show 0 ≤ j by omega)] using hall j.toNat
  refine ⟨fun j ↦ (x j).1, fun j ↦ (x j).2, fun j ↦ (y j).1, fun j ↦ ⟨hx' j, ?_⟩,
    fun j hj ↦ congrArg Prod.fst (he j hj),
    h.ne_of_tendsto_window hn hx hy (fun m ↦ hne (φ m)) (he 0 le_rfl)⟩
  simpa only [hd] using hy' j

/-- For every prescribed prefix length there are two limiting switch rays agreeing through
that prefix and disagreeing at the very next centre. -/
theorem IsSwitchRay.exists_fork (hn : n ≠ 0) (h : IsSwitchRay n r p a c) (m : ℕ) :
    ∃ b d e : ℕ → ℂ, IsSwitchRay n r p b d ∧ IsSwitchRay n r p e d ∧
      IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧
      (∀ j ≤ m, b j = e j) ∧ b (m + 1) ≠ e (m + 1) := by
  obtain ⟨b, d, e, hlim, he, hne⟩ := h.exists_two_sided_fork hn
  obtain ⟨hb, he'⟩ := hlim (-(m : ℤ))
  exact ⟨_, _, _, hb.isSwitchRay hn h, he'.isSwitchRay hn h, hb, he',
    fun j hj ↦ he _ (by omega), by simpa using hne⟩

/-- The common state at index one has three distinct neighbouring pulled-back centres.
Both forward continuations lie in the shift orbit closure of the same original ray. -/
theorem IsSwitchRay.exists_three_way_fork (hn : n ≠ 0) (h : IsSwitchRay n r p a c) :
    ∃ b d e : ℕ → ℂ, IsSwitchRay n r p b d ∧ IsSwitchRay n r p e d ∧
      IsSwitchRayLimit a c b d ∧ IsSwitchRayLimit a c e d ∧ b 0 = e 0 ∧ b 1 = e 1 ∧
      b 0 ≠ b 2 ∧ b 0 ≠ e 2 ∧ b 2 ≠ e 2 := by
  obtain ⟨b, d, e, hb, he, hl, hl', heq, hne⟩ := h.exists_fork hn 1
  have hzero := heq 0 (Nat.zero_le _)
  have hd : d 0 = d 2 := by
    have hd' := hb.center_succ 1
    rw [hb.center_succ 0, neg_neg] at hd'
    exact hd'.symm
  refine ⟨b, d, e, hb, he, hl, hl', hzero, heq 1 le_rfl, ?_, ?_, hne⟩
  · exact fun h02 ↦ (show (0 : ℕ) ≠ 2 by decide) (hb.injective (Prod.ext h02 hd))
  · exact fun h02 ↦ (show (0 : ℕ) ≠ 2 by decide) (he.injective (Prod.ext (hzero.symm.trans h02) hd))

end TDCSG.CriticalRadius
