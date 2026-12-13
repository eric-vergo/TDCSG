/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Five
public import TDCSG.Continuation.GermDomain
public import TDCSG.Continuation.Attainment
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.Family.RepeatWord
import TDCSG.CriticalRadius.SeedThreshold

/-!
# Common small translations

A compact set of seeds that can approach the left centre strictly admits
uniform transport of all sufficiently small frame shifts at that centre.
-/

public section

open Set Metric TDCSG.Supercritical TDCSG.CriticalRadius

namespace TDCSG.Continuation

variable {n : ℕ} {r s : ℝ} {x y v : ℂ}

namespace Common

local notation "q" => Letter.factor n Letter.a

private theorem compose {f g : ℂ → ℂ} (hf : x ∈ strictDomain n s f)
    (hg : f x ∈ strictDomain n s g) : x ∈ strictDomain n s (g ∘ f) := by
  obtain ⟨t, ht, h⟩ := hf
  obtain ⟨u, hu, h'⟩ := hg
  exact ⟨max t u, max_lt ht hu, (h.mono (le_max_left t u)).comp (h'.mono (le_max_right t u))⟩

private theorem difference {f g : ℂ → ℂ} (hf : x ∈ strictDomain n s f)
    (hg : x + v ∈ strictDomain n s g) (he : ∀ z, f z = g (z + v)) :
    x ∈ strictDomain n s (fun z ↦ z + v) := by
  obtain ⟨t, ht, hg⟩ := hg
  obtain ⟨u, hu, hl, _⟩ := hg.exists_inverse
  have h : (fun z ↦ z + v) = u ∘ f := by funext z; rw [Function.comp_apply, he, hl]
  rw [h]
  exact compose hf (by rw [he]; exact ⟨t, ht, hu⟩)

private theorem thicken {g : ℂ → ℂ} (hg : Active n r g x) (hy : dist y x < s - r) :
    y ∈ strictDomain n s g := by
  obtain ⟨w, rfl, hw⟩ := hg
  have h := Family.wordValid_add (v := y - x) hw
  rw [add_sub_cancel] at h
  refine ⟨_, ?_, w, rfl, h⟩
  rw [dist_eq_norm] at hy
  linarith

private theorem shift (hn : n ≠ 0) (hv : FrameShift n r leftCenter v)
    (hx : dist x leftCenter < s - r) (hy : dist (x + v) leftCenter < s - r) :
    x ∈ strictDomain n s (fun z ↦ z + v) := by
  obtain ⟨u, b, h, h'⟩ := hv
  apply difference (thicken ((active_iff_reachableFrame hn).mpr h') hx)
    (thicken ((active_iff_reachableFrame hn).mpr h) hy)
  intro z
  ring

private theorem rotate_shift (hn : n ≠ 0) (hr : 0 ≤ r)
    (hv : FrameShift n r leftCenter v) (k : ℕ) :
    FrameShift n r leftCenter (q ^ k * v) := by
  let l := k * n - k
  have h : q ^ l * q ^ k = 1 := by
    rw [← pow_add, show l + k = k * n from Nat.sub_add_cancel (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (Nat.pos_of_ne_zero hn)),
      pow_mul', show q ^ n = 1 from exp_rotationAngle_pow_self hn, one_pow]
  have ht := reachableFrame_rotation_pow (n := n) (c := leftCenter) (by simp)
    (mem_closedBall_self hr) l
  obtain ⟨u, b, h₁, h₂⟩ := hv
  have aux {b' : ℂ} (hb : ReachableFrame n r leftCenter (u, b')) :
      ReachableFrame n r leftCenter
        (u * q ^ l, u * (leftCenter - q ^ l * leftCenter) + b') :=
    ht.comp (g := (u, b')) (by simpa using hb)
  refine ⟨_, _, aux h₁, ?_⟩
  convert aux h₂ using 1
  apply Prod.ext
  · rfl
  · dsimp
    linear_combination u * v * h

/-- A single affine map sends both seeds strictly into the target ball. -/
private def link (n : ℕ) (s d : ℝ) (p : ℂ × ℂ) : Prop :=
  ∃ u b : ℂ, p.1 ∈ strictDomain n s (fun z ↦ u * z + b) ∧
    p.1 + p.2 ∈ strictDomain n s (fun z ↦ u * z + b) ∧
    dist (u * p.1 + b) leftCenter < d ∧ dist (u * (p.1 + p.2) + b) leftCenter < d

private theorem link_open (hs : 0 < s) (d : ℝ) :
    IsOpen {p | link n s d p} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨u, b, h₁, h₂, h₃, h₄⟩
  have ho := isOpen_strictDomain n hs (fun z ↦ u * z + b)
  have hb := isOpen_ball (x := leftCenter) (ε := d)
  have hc : Continuous fun z : ℂ ↦ u * z + b := by fun_prop
  have ha : Continuous fun p : ℂ × ℂ ↦ p.1 + p.2 := by fun_prop
  filter_upwards [(ho.preimage continuous_fst).mem_nhds h₁, (ho.preimage ha).mem_nhds h₂,
    (hb.preimage (hc.comp continuous_fst)).mem_nhds h₃,
    (hb.preimage (hc.comp ha)).mem_nhds h₄] with z hz hz' h h'
  exact ⟨u, b, hz, hz', h, h'⟩

private theorem of_link (hn : n ≠ 0) (hr : 0 ≤ r)
    (hv : FrameShift n r leftCenter v) (k : ℕ) (h : link n s (s - r) (x, q ^ k * v)) :
    x ∈ strictDomain n s (fun z ↦ z + q ^ k * v) := by
  obtain ⟨u, b, h₁, h₂, h₃, h₄⟩ := h
  have hu : u ^ n = 1 := by
    obtain ⟨_, _, ha⟩ := h₁
    exact ((active_iff_reachableFrame hn).mp ha).pow_fst_eq_one hn
  have : NeZero n := ⟨hn⟩
  obtain ⟨j, _, hj⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hu
  have hw : FrameShift n r leftCenter (u * (q ^ k * v)) := by
    rw [← hj, ← mul_assoc, ← pow_add]
    exact rotate_shift hn hr hv _
  have ht := shift hn hw h₃ (by
    rw [show u * x + b + u * (q ^ k * v) = u * (x + q ^ k * v) + b by ring]
    exact h₄)
  apply difference (compose h₁ ht) h₂
  intro z
  simp only [Function.comp_apply]
  ring

end Common


open Common

/-- Every compact set of strict seeds accumulating at the left centre shares
arbitrarily small translations in all rotated directions, provided the centre
already has an infinite orbit at some smaller radius. -/
theorem compactTranslations (hn : n ≠ 0) (hr : 0 ≤ r) (hrs : r < s)
    (hi : (orbit n n r r leftCenter).Infinite) {K : Set ℂ} (hK : IsCompact K)
    (hd : ∀ z ∈ K, leftCenter ∈ closure (strictOrbit n s z)) :
    ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, 0 < ‖v‖ ∧ ‖v‖ < ε ∧ ∀ k : ℕ,
      ∀ z ∈ K, z ∈ strictDomain n s (fun w ↦ w + Letter.factor n .a ^ k * v) := by
  have hs := hr.trans_lt hrs
  have hsub : K ×ˢ {(0 : ℂ)} ⊆ {p | link n s (s - r) p} := by
    rintro ⟨z, a⟩ ⟨hz, ha⟩
    change a = 0 at ha
    subst a
    obtain ⟨y, ⟨t, ht, hy⟩, hy'⟩ := Metric.mem_closure_iff.mp (hd z hz) _ (sub_pos.mpr hrs)
    rw [dist_comm] at hy'
    rw [← image_reachableFrames_eq_orbit hn] at hy
    obtain ⟨⟨u,b⟩, h, rfl⟩ := hy
    have hu : z ∈ strictDomain n s (fun w ↦ u * w + b) :=
      ⟨t, ht, (active_iff_reachableFrame hn).mpr h⟩
    exact ⟨u, b, hu, by simpa, hy', by simpa using hy'⟩
  obtain ⟨U, V, _, ho, hU, hV, h⟩ :=
    generalized_tube_lemma hK isCompact_singleton (link_open hs _) hsub
  obtain ⟨δ, hδ, hd'⟩ := Metric.isOpen_iff.mp ho _ (hV rfl)
  intro ε hε
  obtain ⟨v, hv, hnz, hv'⟩ := exists_nonzero_frameShift_norm_lt hn hi (lt_min hε hδ)
  refine ⟨v, norm_pos_iff.mpr hnz, (lt_min_iff.mp hv').1, fun k z hz ↦ ?_⟩
  apply of_link hn hr hv k
  apply h
  refine ⟨hU hz, hd' ?_⟩
  simpa [mem_ball, norm_pow, Letter.norm_factor] using (lt_min_iff.mp hv').2

private theorem two_lt (h : Admissible n n)
    (hs : superRadius n n < s ∨ (n = 5 ∧ s = necklaceRadius 5)) : 2 < s := by
  rcases hs with hs | ⟨rfl, rfl⟩
  · exact (two_le_superRadius h).trans_lt hs
  · exact two_lt_necklaceRadius_five

private theorem both_centres (h : Admissible n n)
    (hs : superRadius n n < s ∨ (n = 5 ∧ s = necklaceRadius 5)) (hx : x ∈ openUnion s)
    (hex : n = 5 → s = necklaceRadius 5 → x ∉ fiveNecklace) :
    leftCenter ∈ closure (strictOrbit n s x) ∧ (0 : ℂ) ∈ closure (strictOrbit n s x) := by
  have aux {t : ℝ} (ht : 2 ≤ t) (hd : closedUnion t ⊆ closure (strictOrbit n s x)) :
      leftCenter ∈ closure (strictOrbit n s x) ∧ (0 : ℂ) ∈ closure (strictOrbit n s x) := by
    refine ⟨hd (.inl (mem_closedBall_self (by linarith))), hd (.inl ?_)⟩
    rw [leftDisk, mem_closedBall, leftCenter, dist_zero_left, norm_neg, norm_one]
    linarith
  rcases hs with hs | ⟨rfl, rfl⟩
  · obtain ⟨r, hr, hx'⟩ : ∃ r < s, x ∈ closedUnion r := by
      rcases hx with hx | hx
      · exact ⟨_, mem_ball.mp hx, .inl (mem_closedBall.mpr le_rfl)⟩
      · exact ⟨_, mem_ball.mp hx, .inr (mem_closedBall.mpr le_rfl)⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hs hr)
    obtain ⟨ha, hb⟩ := max_lt_iff.mp ht
    have hx'' : x ∈ closedUnion t := by
      rcases hx' with h | h
      · exact .inl (closedBall_subset_closedBall hb.le h)
      · exact .inr (closedBall_subset_closedBall hb.le h)
    apply aux ((two_le_superRadius h).trans ha.le)
    exact ((allDense_of_superRadius_lt h ha).2 x hx'').trans
      (closure_mono (fun _ hy ↦ ⟨t, ht', hy⟩))
  · apply aux two_lt_necklaceRadius_five.le
    have he : closure (strictOrbit 5 (necklaceRadius 5) x) = closedUnion (necklaceRadius 5) :=
      Classical.byContradiction fun hh ↦ hex rfl rfl (five_exceptional_set.subset ⟨hx, hh⟩)
    exact he.ge

/-- Strict descent for every open seed outside the endpoint necklace. -/
theorem strict_to_small (h : Admissible n n)
    (hs : superRadius n n < s ∨ (n = 5 ∧ s = necklaceRadius 5)) (hx : x ∈ openUnion s)
    (hex : n = 5 → s = necklaceRadius 5 → x ∉ fiveNecklace) :
    ∃ y ∈ strictOrbit n s x, ‖y‖ ≤ 1 / 100 := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (both_centres h hs hx hex).2
    (1 / 100) (by norm_num)
  rw [dist_zero_left] at hd
  exact ⟨y, hy, hd.le⟩

/-- Closed descent also works at the necklace and the outer rim. -/
theorem closed_to_small (h : Admissible n n)
    (hs : superRadius n n < s ∨ (n = 5 ∧ s = necklaceRadius 5)) (hx : x ∈ closedUnion s) :
    ∃ y ∈ orbit n n s s x, ‖y‖ ≤ 1 / 100 := by
  have ht := two_lt h hs
  have hd : AllDense n n s (closedUnion s) := by
    rcases hs with hs | ⟨rfl, rfl⟩
    · exact allDense_of_superRadius_lt h hs
    · exact allDense_necklaceRadius_five
  have h₀ : (0 : ℂ) ∈ closedUnion s := by
    left
    rw [leftDisk, mem_closedBall, leftCenter, dist_zero_left, norm_neg, norm_one]
    linarith
  obtain ⟨y, hy, he⟩ := Metric.mem_closure_iff.mp (hd.2 x hx h₀) (1 / 100) (by norm_num)
  rw [dist_zero_left] at he
  exact ⟨y, hy, he.le⟩

/-- The whole working core misses both pentagons. -/
theorem core_not_necklace (hx : x ∈ closedUnion (1 + 1 / 20)) : x ∉ fiveNecklace := by
  have aux {z : ℂ} (hz : z ∈ necklaceLeft 5) :
      1 + 1 / 20 < dist z leftCenter ∧ 1 + 1 / 20 < dist z rightCenter := by
    have h₁ {u : ℂ} (hu : u ∈ necklaceLeft 5) : 1 + 1 / 20 < dist u leftCenter := by
      rw [Necklace.necklaceLeft_dist le_rfl hu, necklace_inner_five]
      linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 + 1 / 20 + 1 : ℝ) ^ 2 < 5)]
    refine ⟨h₁ hz, ?_⟩
    rcases Necklace.necklaceLeft_opposite le_rfl hz with rfl | rfl | h
    · simpa only [leftCenter, rightCenter, dist_neg_neg] using
        h₁ (Necklace.necklacePoint_neg_mem_left le_rfl)
    · rw [rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg]
      exact h₁ ⟨⟨0, by decide⟩, rfl⟩
    · linarith [two_lt_necklaceRadius_five]
  rintro (h | ⟨y, hy, rfl⟩)
  · exact hx.elim (aux h).1.not_ge (aux h).2.not_ge
  · rcases hx with h | h
    · rw [leftDisk, mem_closedBall, leftCenter, dist_neg_neg] at h
      exact (aux hy).2.not_ge h
    · rw [rightDisk, mem_closedBall, rightCenter, ← neg_neg (1 : ℂ), dist_neg_neg] at h
      exact (aux hy).1.not_ge h

/-- Even at the fivefold endpoint the left centre already has an infinite
orbit at some strictly smaller radius. -/
theorem left_infinite_below (h : Admissible n n)
    (hs : superRadius n n < s ∨ (n = 5 ∧ s = necklaceRadius 5)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < s ∧ (orbit n n r r leftCenter).Infinite := by
  rcases hs with hs | ⟨rfl, rfl⟩
  · have ht : 0 ≤ superRadius n n := by linarith [two_le_superRadius h]
    exact ⟨_, ht, hs, (allInfinite_superRadius h).2 _ (.inl (mem_closedBall_self ht))⟩
  · have hx : leftCenter ∈ openUnion (necklaceRadius 5) :=
      .inl (mem_ball_self (by linarith [two_lt_necklaceRadius_five]))
    obtain ⟨z, ⟨t, ht, hz⟩, hnorm⟩ := five_strict_reach hx
      (core_not_necklace (.inl (mem_closedBall_self (by norm_num))))
    let r := max 0 (max t (criticalRadius 5 + dist 0 z))
    have h₁ : t ≤ r := (le_max_left _ _).trans (le_max_right _ _)
    have h₂ : criticalRadius 5 + dist 0 z ≤ r := (le_max_right _ _).trans (le_max_right _ _)
    have hlt : r < necklaceRadius 5 := by
      unfold r
      rw [max_lt_iff, max_lt_iff, dist_zero_left]
      exact ⟨by linarith [two_lt_necklaceRadius_five], ht, by linarith [five_half_margin]⟩
    refine ⟨r, le_max_left _ _, hlt, ?_⟩
    rw [← orbit_eq_of_mem (orbit_mono 5 5 h₁ h₁ _ hz)]
    exact (infinite_orbit_add_dist five_critical_coexistence.1 z).mono (orbit_mono 5 5 h₂ h₂ _)

/-- A common displacement in every rotated direction throughout the closed core. -/
theorem coreTranslations (h : Admissible n n)
    (hs : superRadius n n < s ∨ (n = 5 ∧ s = necklaceRadius 5)) :
    ∀ ε : ℝ, 0 < ε → ∃ v : ℂ, 0 < ‖v‖ ∧ ‖v‖ < ε ∧ ∀ k : ℕ,
      ∀ z ∈ closedUnion (1 + 1 / 20),
        z ∈ strictDomain n s (fun w ↦ w + Letter.factor n .a ^ k * v) := by
  obtain ⟨r, hr, hrs, hi⟩ := left_infinite_below h hs
  apply compactTranslations (by linarith [h.left_le]) hr hrs hi
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
  intro z hz
  have ht : 1 + 1 / 20 < s := by linarith [two_lt h hs]
  have hz' : z ∈ openUnion s :=
    hz.imp (fun h ↦ closedBall_subset_ball ht h) (fun h ↦ closedBall_subset_ball ht h)
  exact (both_centres h hs hz' (fun _ _ ↦ core_not_necklace hz)).1

end TDCSG.Continuation
