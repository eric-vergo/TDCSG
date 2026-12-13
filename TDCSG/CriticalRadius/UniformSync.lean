/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RecurrentRay

/-!
# Bounded lags from uniform resynchronization

Two nearby starts with the same physical label may repeatedly advance by different numbers
of steps while preserving their difference. If the two segments always align at visits
to an open set, each sufficiently small difference occurs with bounded lag at every late
visit to that set. The bound may depend on the difference.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- Two blocks of positive lengths at most `M` have equal displacement and final label. -/
def RaySyncStep (a c : ℕ → ℂ) (M i j m k : ℕ) : Prop :=
  0 < m ∧ m ≤ M ∧ 0 < k ∧ k ≤ M ∧ c (i + m) = c (j + k) ∧
    a (i + m) - a i = a (j + k) - a j

/-- All nearby starts with a common physical label admit uniformly short matching blocks. -/
def UniformRaySyncAt (a c : ℕ → ℂ) (ε : ℝ) (M N : ℕ) : Prop :=
  ∀ i j, N ≤ i → N ≤ j → c i = c j → dist (a i) (a j) < ε →
    ∃ m k, RaySyncStep a c M i j m k

/-- A uniform positive proximity threshold and length bound work on a tail. -/
def HasUniformRaySync (a c : ℕ → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ M N : ℕ, UniformRaySyncAt a c ε M N

/-- At visits to `U` along the first block, the second block attains the same relative
displacement and physical label. -/
def IsRaySyncPatch (p : ℂ) (a c : ℕ → ℂ) (ε : ℝ) (M N : ℕ) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ i j m k t, N ≤ i → N ≤ j → c i = c j → dist (a i) (a j) < ε →
    RaySyncStep a c M i j m k → i ≤ t → t ≤ i + m → (p - a t, c t) ∈ U →
      ∃ w, j ≤ w ∧ w ≤ j + k ∧ c w = c t ∧ a w - a t = a j - a i

variable {n : ℕ} {r ε : ℝ} {p : ℂ} {a c : ℕ → ℂ} {M N : ℕ} {U : Set (ℂ × ℂ)}

/-- Advance a pair up to a visit of the first path to `U`. Each step of the first path
costs at most `M` steps of the second. -/
private theorem UniformRaySyncAt.advance (hs : UniformRaySyncAt a c ε M N)
    (hpatch : IsRaySyncPatch p a c ε M N U) {i j t : ℕ} (hi : N ≤ i) (hj : N ≤ j)
    (hc : c i = c j) (hd : dist (a i) (a j) < ε) (ht : i ≤ t) (hU : (p - a t, c t) ∈ U)
    {L : ℕ} (hL : t ≤ i + L) :
    ∃ w, j ≤ w ∧ w ≤ j + L * M ∧ c w = c t ∧ a w - a t = a j - a i := by
  induction L generalizing i j with
  | zero =>
    obtain rfl : i = t := le_antisymm ht hL
    exact ⟨j, le_rfl, Nat.le_add_right _ _, hc.symm, rfl⟩
  | succ L ih =>
    obtain ⟨m, k, hstep⟩ := hs i j hi hj hc hd
    obtain ⟨hm, hmM, hk, hkM, he, hdisp⟩ := hstep
    rw [Nat.succ_mul]
    by_cases hle : t ≤ i + m
    · obtain ⟨w, hw, hw', hwc, hwa⟩ := hpatch i j m k t hi hj hc hd
        ⟨hm, hmM, hk, hkM, he, hdisp⟩ ht hle hU
      exact ⟨w, hw, by omega, hwc, hwa⟩
    have hgap : a (j + k) - a (i + m) = a j - a i := by linear_combination -hdisp
    have hd' : dist (a (i + m)) (a (j + k)) < ε := by
      rwa [dist_eq_norm', hgap, ← dist_eq_norm']
    obtain ⟨w, hw, hw', hwc, hwa⟩ := ih (i := i + m) (j := j + k)
      (by omega) (by omega) he hd' (by omega) (by omega)
    exact ⟨w, by omega, by omega, hwc, hwa.trans hgap⟩

/-- Repeating a block containing both endpoints repeats its signed displacement. The first
endpoint can at the same time be required to remain in any given open neighbourhood. -/
private theorem IsSwitchRay.bounded_gap_pair (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (i j : ℕ) (hU : IsOpen U) (hi : (p - a i, c i) ∈ U) :
    ∃ B : ℕ, ∀ t, ∃ u v, t ≤ u ∧ u ≤ t + B ∧ t ≤ v ∧ v ≤ t + B ∧
      (p - a u, c u) ∈ U ∧ c u = c i ∧ c v = c j ∧ a v - a u = a j - a i := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU _ hi
  obtain ⟨K, hK⟩ := hr.bounded_gap_block hn h 0 (max i j) hδ
  refine ⟨K + max i j, fun t ↦ ?_⟩
  obtain ⟨l, hl, z, hz, hblock⟩ := hK t
  simp only [zero_add] at hblock
  obtain ⟨hai, hci⟩ := hblock i (le_max_left _ _)
  obtain ⟨haj, hcj⟩ := hblock j (le_max_right _ _)
  refine ⟨t + l + i, t + l + j, by omega, by omega, by omega, by omega,
    hball ?_, hci, hcj, ?_⟩
  · rw [mem_ball, Prod.dist_eq, hai, hci]
    exact max_lt (by rw [dist_sub_left, add_comm, dist_add_self_left]; exact hz)
      (by simpa using hδ)
  · rw [hai, haj, add_sub_add_right_eq_sub]

/-- On a recurrent ray with uniform synchronization, every sufficiently small displacement
between equally labelled states occurs with bounded lag at all sufficiently late visits
to any open patch where matching blocks align. -/
theorem IsSwitchRay.exists_bounded_sync_lag (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (hs : UniformRaySyncAt a c ε M N)
    (hpatch : IsRaySyncPatch p a c ε M N U) (hU : IsOpen U)
    (hne : ∃ t, (p - a t, c t) ∈ U) {i j : ℕ} (hc : c i = c j) (hd : dist (a i) (a j) < ε) :
    ∃ B T : ℕ, ∀ t ≥ T, (p - a t, c t) ∈ U →
      ∃ w, w ≤ t + B ∧ t ≤ w + B ∧ c w = c t ∧ a w - a t = a j - a i := by
  -- First realize the given displacement at a visit to the patch.
  obtain ⟨_, hpair⟩ := h.bounded_gap_pair hn hr i j isOpen_univ (mem_univ _)
  obtain ⟨i₀, j₀, hi, _, hj, _, _, hci, hcj, hgap⟩ := hpair N
  have hc₀ := hci.trans (hc.trans hcj.symm)
  have hd₀ : dist (a i₀) (a j₀) < ε := by rwa [dist_eq_norm', hgap, ← dist_eq_norm']
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨_, hvisit⟩ := hr.bounded_gap_state (p := p) hU (subset_closure (mem_range_self t₀)) ht₀
  obtain ⟨l, _, hl⟩ := hvisit i₀
  obtain ⟨v, _, _, hvc, hv⟩ :=
    hs.advance hpatch hi hj hc₀ hd₀ (Nat.le_add_right _ _) hl le_rfl
  -- Visits carrying this particular displacement now recur with bounded gaps.
  obtain ⟨K, hK⟩ := h.bounded_gap_pair hn hr (i₀ + l) v hU hl
  refine ⟨K + K * M, i₀, fun t ht hgood ↦ ?_⟩
  obtain ⟨w, hw, _, hwc, hwa⟩ :=
    hs.advance hpatch hi hj hc₀ hd₀ ht hgood (Nat.le_add_left t i₀)
  obtain ⟨x, y, hx, hx', hy, hy', hgood', hxc, hyc, hyx⟩ := hK t
  -- Continue the pair (t,w) to the next such visit. Injectivity pins its partner to y.
  have hdw : dist (a t) (a w) < ε := by rwa [dist_eq_norm', hwa, ← dist_eq_norm']
  obtain ⟨y', hy₁, hy₂, hyc', hyx'⟩ :=
    hs.advance hpatch (hi.trans ht) (hj.trans hw) hwc.symm hdw hx hgood' hx'
  have heq : y' = y := h.injective (Prod.ext
    (sub_left_inj.1 (hyx'.trans (hwa.trans (hv.symm.trans hyx.symm))))
    (hyc'.trans (hxc.trans (hvc.symm.trans hyc.symm))))
  exact ⟨w, by omega, by omega, hwc, hwa.trans hgap⟩

/-- Even without alignment at an exact target, a matching endpoint occurs within `M` steps. -/
private theorem UniformRaySyncAt.advance_near (hs : UniformRaySyncAt a c ε M N)
    {i j t : ℕ} {z : ℂ} (hi : N ≤ i) (hj : N ≤ j) (hc : c i = c j)
    (ha : a j - a i = z) (hz : ‖z‖ < ε) (ht : i ≤ t) {L : ℕ} (hL : t ≤ i + L) :
    ∃ u ∈ Icc t (t + M), ∃ w, j ≤ w ∧ w ≤ j + L * M ∧ c u = c w ∧ a w - a u = z := by
  induction L generalizing i j with
  | zero =>
    obtain rfl : i = t := le_antisymm ht hL
    exact ⟨i, ⟨le_rfl, Nat.le_add_right _ _⟩, j, le_rfl, Nat.le_add_right _ _, hc, ha⟩
  | succ L ih =>
    obtain ⟨m, k, hm, hmM, hk, hkM, he, hd⟩ :=
      hs i j hi hj hc (by rwa [dist_eq_norm', ha])
    have hgap : a (j + k) - a (i + m) = z := by rw [← ha]; linear_combination -hd
    rw [Nat.succ_mul]
    by_cases hle : t ≤ i + m
    · exact ⟨i + m, ⟨hle, by omega⟩, j + k, by omega, by omega, he, hgap⟩
    obtain ⟨u, hu, w, hw, hw', hwc, hwa⟩ :=
      ih (by omega) (by omega) he hgap (by omega) (by omega)
    exact ⟨u, hu, w, by omega, by omega, hwc, hwa⟩

/-- Without an alignment patch, a translation shared by two matching blocks of length
`M` still occurs with bounded lag at some position in every sufficiently late window
of length `M`. -/
theorem IsSwitchRay.exists_nearby_bounded_sync_lag (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (hs : UniformRaySyncAt a c ε M N)
    {i j : ℕ} {z : ℂ} (hz : ‖z‖ < ε)
    (hblock : ∀ l ≤ M, c (i + l) = c (j + l) ∧ a (j + l) - a (i + l) = z) :
    ∃ B T : ℕ, ∀ t ≥ T, ∃ u ∈ Icc t (t + M), ∃ w,
      w ≤ u + B ∧ u ≤ w + B ∧ c w = c u ∧ a w - a u = z := by
  -- Repeat both blocks together, preserving their displacement at every internal position.
  obtain ⟨K, hK⟩ := hr.bounded_gap_block hn h 0 (max i j + M) one_pos
  let S := K + max i j
  have hvisit (t : ℕ) : ∃ x y, t ≤ x ∧ x ≤ t + S ∧ t ≤ y ∧ y ≤ t + S ∧
      ∀ l ≤ M, c (x + l) = c (y + l) ∧ a (y + l) - a (x + l) = z := by
    obtain ⟨s, hs, v, _, hrep⟩ := hK t
    simp only [zero_add] at hrep
    refine ⟨t + s + i, t + s + j, by omega, by omega, by omega, by omega, fun l hl ↦ ?_⟩
    obtain ⟨hai, hci⟩ := hrep (i + l) (by omega)
    obtain ⟨haj, hcj⟩ := hrep (j + l) (by omega)
    rw [Nat.add_assoc, Nat.add_assoc (t + s) j, hci, hcj, haj, hai, add_sub_add_right_eq_sub]
    exact hblock l hl
  obtain ⟨i₀, j₀, hi, _, hj, _, h₀⟩ := hvisit N
  obtain ⟨hc, ha⟩ := h₀ 0 (Nat.zero_le _)
  refine ⟨M + S + M + (M + S) * M, i₀, fun t ht ↦ ?_⟩
  obtain ⟨u, ⟨hu, hu'⟩, w, hw, _, hwc, hwa⟩ :=
    hs.advance_near hi hj hc ha hz ht (Nat.le_add_left t i₀)
  -- The next endpoint near x must coincide with a position in the repeated second block.
  obtain ⟨x, y, hx, hx', hy, hy', hxy⟩ := hvisit (t + M)
  obtain ⟨x', ⟨hx₁, hx₂⟩, y', hy₁, hy₂, he, hd⟩ :=
    hs.advance_near (hi.trans (ht.trans hu)) (hj.trans hw) hwc hwa hz (hu'.trans hx)
      (L := M + S) (by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hx₁
  obtain ⟨he', hd'⟩ := hxy l (by omega)
  have heq : y' = y + l :=
    h.injective (Prod.ext (sub_left_inj.1 (hd.trans hd'.symm)) (he.symm.trans he'))
  exact ⟨u, ⟨hu, hu'⟩, w, by omega, by omega, hwc.symm, hwa⟩

end TDCSG.CriticalRadius

end
