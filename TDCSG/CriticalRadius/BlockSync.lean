/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SyncPatch
import TDCSG.CriticalRadius.SyncCosets
import TDCSG.CriticalRadius.SyncReach

/-!
# Synchronization of translated blocks

On a recurrent limit of a preferred critical ray, suppose nearby matching blocks of
a fixed length can advance by bounded positive lengths to another matching pair.
A later repetition of two longer blocks bounds the lag at visits to an open patch.
Applying this bound to three small translations forces algebraicity.
-/

@[expose] public section

open Metric Set

namespace TDCSG.CriticalRadius

/-- Two blocks of `L` switches agree in their labels and differ by a fixed translation. -/
def RayBlockMatch (a c : ℕ → ℂ) (L i j : ℕ) : Prop :=
  ∀ t ≤ L, c (i + t) = c (j + t) ∧ a (j + t) - a (i + t) = a j - a i

/-- Nearby matching blocks can advance by bounded positive lengths to another match
of the same length with the same translation. -/
def HasUniformBlockSync (a c : ℕ → ℂ) (L : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ i j, RayBlockMatch a c L i j → dist (a i) (a j) < ε →
    ∃ m k, RaySyncStep a c M i j m k ∧ RayBlockMatch a c L (i + m) (j + k)

variable {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}

section

variable {L M : ℕ} {r ε : ℝ} {U : Set (ℂ × ℂ)} {z : ℂ}
  (hs : ∀ i j, RayBlockMatch a c L i j → dist (a i) (a j) < ε →
    ∃ m k, RaySyncStep a c M i j m k ∧ RayBlockMatch a c L (i + m) (j + k))
  (hpatch : IsRaySyncPatch p a c ε M 0 U)

include hs hpatch

/-- Advance a matching pair until the first path reaches or crosses `t`. If `t` visits
the patch, its partner lies within the final step on the second path. -/
private theorem RayBlockMatch.advance {i j t D : ℕ} (hij : RayBlockMatch a c L i j)
    (ha : a j - a i = z) (hz : ‖z‖ < ε) (ht : i ≤ t) (hD : t ≤ i + D) :
    ∃ u ∈ Icc t (t + M), ∃ v, j ≤ v ∧ v ≤ j + D * M ∧
      RayBlockMatch a c L u v ∧ a v - a u = z ∧
      ((p - a t, c t) ∈ U → ∃ w, w ≤ v ∧ v ≤ w + M ∧ c w = c t ∧ a w - a t = z) := by
  induction D generalizing i j with
  | zero =>
    obtain rfl : i = t := le_antisymm ht hD
    exact ⟨i, ⟨le_rfl, Nat.le_add_right _ _⟩, j, le_rfl, Nat.le_add_right _ _, hij, ha,
      fun _ ↦ ⟨j, le_rfl, Nat.le_add_right _ _, (hij 0 (Nat.zero_le _)).1.symm, ha⟩⟩
  | succ D ih =>
    have hd : dist (a i) (a j) < ε := by rwa [dist_eq_norm', ha]
    obtain ⟨m, k, hstep, hnext⟩ := hs i j hij hd
    have ⟨hm, hmM, hk, hkM, _, hdisp⟩ := hstep
    have hgap : a (j + k) - a (i + m) = z := by rw [← ha]; linear_combination -hdisp
    rw [Nat.succ_mul]
    by_cases hle : t ≤ i + m
    · refine ⟨i + m, ⟨hle, by omega⟩, j + k, by omega, by omega, hnext, hgap, fun hU ↦ ?_⟩
      obtain ⟨w, hw, hw', hwc, hwa⟩ := hpatch i j m k t (Nat.zero_le _) (Nat.zero_le _)
        (hij 0 (Nat.zero_le _)).1 hd hstep ht hle hU
      exact ⟨w, hw', by omega, hwc, hwa.trans ha⟩
    obtain ⟨u, hu, v, hv, hv', huv⟩ := ih hnext hgap (by omega) (by omega)
    exact ⟨u, hu, v, by omega, by omega, huv⟩

/-- A repeated pair of longer blocks fixes the second path's index when the first
reaches the repeated pair. This bounds the lag at the preceding patch visit. -/
private theorem IsSwitchRay.exists_bounded_block_lag (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (hz : ‖z‖ < ε)
    (hblock : IsSwitchBlockTranslation a c (L + M + 1) z) :
    ∃ B T : ℕ, ∀ t ≥ T, (p - a t, c t) ∈ U →
      ∃ w, w ≤ t + B ∧ t ≤ w + B ∧ c w = c t ∧ a w - a t = z := by
  obtain ⟨i, j, hij⟩ := hblock
  have ha : a j - a i = z := (hij 0 (Nat.zero_le _)).2
  have hmatch : RayBlockMatch a c L i j := by
    intro l hl
    rw [ha]
    exact hij l (by omega)
  obtain ⟨K, hK⟩ := hr.bounded_gap_block h.order_ne_zero h 0 (max i j + M) one_pos
  let D := M + K + max i j
  refine ⟨D + M + D * M, i, fun t ht hU ↦ ?_⟩
  obtain ⟨u, ⟨hu, hu'⟩, v, _, _, huv, hva, hvisit⟩ :=
    hmatch.advance hs hpatch ha hz ht (Nat.le_add_left t i)
  obtain ⟨w, hw, hw', hwc, hwa⟩ := hvisit hU
  -- Continue from the matched endpoints to the next copy beyond the crossing step.
  obtain ⟨s, hsK, b, _, hrep⟩ := hK (t + M)
  simp only [zero_add] at hrep
  obtain ⟨x, ⟨hx, hx'⟩, y, hy, hy', hxy, hya, _⟩ := huv.advance hs hpatch hva hz
    (t := t + M + s + i) (D := D) (by omega) (by omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hx
  have hl : l ≤ M := by omega
  obtain ⟨hai, hci⟩ := hrep (i + l) (by omega)
  obtain ⟨haj, hcj⟩ := hrep (j + l) (by omega)
  obtain ⟨hc, hd⟩ := hij l (by omega)
  have he : y = t + M + s + (j + l) := by
    have hlabel : c (t + M + s + i + l) = c y := (hxy 0 (Nat.zero_le _)).1
    rw [Nat.add_assoc (t + M + s), hci] at hlabel
    rw [Nat.add_assoc (t + M + s), hai] at hya
    refine h.injective (Prod.ext ?_ (hlabel.symm.trans (hc.trans hcj.symm)))
    change a y = a (t + M + s + (j + l))
    rw [haj]
    linear_combination hya - hd
  -- The partner is at most M steps behind v, and y is at most D * M steps ahead of v.
  exact ⟨w, by omega, by omega, hwc, hwa⟩

end

variable {S : Set ℂ} {order : LinearOrder ℂ} {b d : ℕ → ℂ}

/-- Uniform synchronization of matching blocks on one recurrent limit of a preferred
critical ray forces algebraicity. -/
theorem IsPreferredSwitchRay.isAlgebraic_of_recurrent_block_sync
    (h : IsPreferredSwitchRay n (criticalRadius n) p S order a c)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (hr : IsRecurrentSwitchRay b d) {L : ℕ} (hs : HasUniformBlockSync b d L) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := h.toIsSwitchRay.order_ne_zero
  have hray := hb.isSwitchRay hn h.toIsSwitchRay
  obtain ⟨ε, hε, M, hsync⟩ := hs
  obtain ⟨η, hη, hηε, U, hU, ⟨t, ht⟩, hpatch⟩ := h.exists_sync_patch hn hS hb hε M 0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU _ ht
  obtain ⟨v, w, u, α, β, hcoord, horder, hsmall, hblock, H, f, hp, hv, hw, hu⟩ :=
    hray.exists_small_sync_generators_of_block hn (L + M + 1) (lt_min hη (half_pos hδ))
  obtain ⟨hsmallη, hsmallδ⟩ := lt_min_iff.mp hsmall
  refine hray.isAlgebraic_of_bounded_patch_steps hn f hp hv hw hu hcoord horder (U := U) ?_ ?_
  · obtain ⟨_, hgap⟩ := hr.bounded_gap_state (p := p) isOpen_ball
      (subset_closure (mem_range_self t)) (mem_ball_self (half_pos hδ))
    intro N
    obtain ⟨k, _, hk⟩ := hgap N
    refine ⟨N + k, Nat.le_add_right N k, fun z hz ↦ hball ?_⟩
    apply mem_ball.mpr
    apply lt_of_le_of_lt (dist_triangle _ (p - b (N + k), d (N + k)) _)
    have he : dist (p - b (N + k) - z, d (N + k)) (p - b (N + k), d (N + k)) = ‖z‖ := by
      rw [Prod.dist_eq]
      simp
    rw [he]
    linarith only [hz, hsmallδ, mem_ball.mp hk]
  · intro x hx z hz
    have hnorm : ‖x‖ < η := by
      rcases hx with he | he | he <;> rw [he] <;>
        linarith only [hsmallη, norm_nonneg v, norm_nonneg w, norm_nonneg u]
    have hreal : ‖z‖ < η ∧ IsSwitchBlockTranslation b d (L + M + 1) z := by
      rcases hz with rfl | rfl
      · exact ⟨hnorm, hblock _ hx⟩
      · exact ⟨by rwa [norm_neg], (hblock _ hx).neg⟩
    exact hray.exists_bounded_block_lag (L := L)
      (fun i j hij hd ↦ hsync i j hij (hd.trans_le hηε)) hpatch hr hreal.1 hreal.2

end TDCSG.CriticalRadius

end
