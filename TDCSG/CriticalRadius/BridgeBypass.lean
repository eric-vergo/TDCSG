/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchBridge
import TDCSG.CriticalRadius.SyncReach

/-!
# Finite detours around boundary cuts on the original ray

A bridge cut gives offsets relative to a fixed state on its left tail. A finite block
of the bridge recurs arbitrarily late on the original ray up to a small translation.
For a prescribed finite set of detour offsets, every active translated offset is then
active on the bridge. Translating a detour back would contradict the cut, simultaneously
for all landing points in the part of the right tail covered by the block.
-/

@[expose] public section

open Filter Metric Relation Set
open scoped Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}

private theorem no_bypass_of_translate {u w : ℂ × ℂ} {F G : Set ℂ} {z : ℂ}
    (hsep : ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p Fᶜ) u w)
    (hact : ∀ d ∈ G, dist p (u.1 + z + d) ≤ r → dist p (u.1 + d) ≤ r) :
    ¬ ReflTransGen
      (SwitchWalk.restrictedAdj n r p ((fun d ↦ u.1 + z + d) '' (G \ ((· - u.1) '' F))))
      (u.1 + z, u.2) (w.1 + z, w.2) := by
  intro hpath
  have hvertex {y : ℂ} (hy : y ∈ (fun d ↦ u.1 + z + d) '' (G \ ((· - u.1) '' F)))
      (ha : dist p y ≤ r) : y - z ∈ Fᶜ ∧ dist p (y - z) ≤ r := by
    obtain ⟨d, ⟨hd, havoid⟩, rfl⟩ := hy
    dsimp only
    rw [add_right_comm _ z, add_sub_cancel_right]
    exact ⟨fun h ↦ havoid ⟨u.1 + d, h, add_sub_cancel_left _ _⟩, hact d hd ha⟩
  let T (y : ℂ × ℂ) := (y.1 - z, y.2)
  have hback : ReflTransGen (SwitchWalk.restrictedAdj n r p Fᶜ)
      (T (u.1 + z, u.2)) (T (w.1 + z, w.2)) := by
    apply ReflTransGen.lift T _ _ _ hpath
    rintro v y ⟨⟨hv, hav, hcv⟩, ⟨hy, hay, hcy⟩, k, hk⟩
    obtain ⟨hv', hav'⟩ := hvertex hv hav
    obtain ⟨hy', hay'⟩ := hvertex hy hay
    refine ⟨⟨hv', hav', hcv⟩, ⟨hy', hay', hcy⟩, k, ?_⟩
    simpa only [T, sub_sub_sub_cancel_right] using hk
  exact hsep (by simpa only [T, add_sub_cancel_right] using hback)

/-- At a transcendental critical radius, at most two fixed offsets obstruct every finite
set of detour offsets. Arbitrarily late segments meet the deletion at step `m` and admit
no bypass to any landing time between `2 * m` and the prescribed bound `B`. -/
theorem IsSwitchRay.exists_no_finite_bypass (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : Transcendental ℚ (criticalRadius n)) :
    ∃ m : ℕ, 0 < m ∧ ∃ F : Set ℂ, F.Finite ∧ F.ncard ≤ 2 ∧
      ∀ B ≥ 2 * m, ∀ G : Set ℂ, G.Finite → ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ i ≥ N,
        (∀ f ∈ F, criticalRadius n - ε < dist p (a i + f)) ∧
        a i ∉ (fun d ↦ a i + d) '' F ∧ a (i + m) - a i ∈ F ∧
        ∀ L ∈ Icc (2 * m) B, a (i + L) ∉ (fun d ↦ a i + d) '' F ∧
          ¬ ReflTransGen (SwitchWalk.restrictedAdj n (criticalRadius n) p
            ((fun d ↦ a i + d) '' (G \ F))) (a i, c i) (a (i + L), c (i + L)) := by
  let r := criticalRadius n
  obtain ⟨x, hlim, hx, -⟩ := h.exists_switch_bridge 0
  obtain ⟨D, hD, hsphere, hroot, hcard, M, hsep⟩ := hx.exists_boundary_cut
  let m := M + 1
  let u := x (-(m : ℤ))
  let F := (· - u.1) '' D
  have hu : u.1 ∉ D := (hsep (-(m : ℤ)) m (by omega) (by omega)).2.2.1
  refine ⟨m, Nat.succ_pos _, F, hD.image _, (ncard_image_le hD).trans (hcard htr), ?_⟩
  intro B hB G hG N ε hε
  -- A finite set of offsets cannot acquire any new active centres near the limit.
  have hstable : ∀ᶠ z : ℂ in 𝓝 0, ∀ d ∈ G,
      dist p (u.1 + z + d) ≤ r → dist p (u.1 + d) ≤ r := by
    refine hG.eventually_all.mpr fun d _ ↦ ?_
    by_cases hd : dist p (u.1 + d) ≤ r
    · exact Eventually.of_forall fun _ _ ↦ hd
    have hc : Continuous fun z : ℂ ↦ dist p (u.1 + z + d) := by fun_prop
    have hout : ∀ᶠ z : ℂ in 𝓝 0, r < dist p (u.1 + z + d) :=
      (isOpen_lt continuous_const hc).mem_nhds (by simpa using lt_of_not_ge hd)
    exact hout.mono fun _ hlt ha ↦ (hlt.not_ge ha).elim
  obtain ⟨δ, hδ, hact⟩ := Metric.eventually_nhds_iff.mp hstable
  obtain ⟨i, hi, z, hz, hblock⟩ := (hlim (-(m : ℤ))).exists_block h.order_ne_zero h
    0 B N (lt_min hε hδ)
  simp only [zero_add] at hblock
  obtain ⟨ha, hc⟩ := hblock 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, add_zero] at ha hc
  have hstart : a i = u.1 + z := ha
  have havoid {y : ℂ} (hy : y ∉ D) : y + z ∉ (fun d ↦ a i + d) '' F := by
    rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
    dsimp only at he
    rw [hstart, add_right_comm _ z, add_sub_cancel] at he
    exact hy (add_right_cancel he ▸ hw)
  refine ⟨i, hi, ?_, hstart.symm ▸ havoid hu, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hstart, add_right_comm _ z, add_sub_cancel]
    have hdist := dist_triangle p (y + z) y
    rw [dist_comm p y, mem_sphere.mp (hsphere hy), dist_eq_norm (y + z) y,
      add_sub_cancel_left] at hdist
    linarith only [hdist, (lt_min_iff.mp hz).1]
  · rw [(hblock m (by omega)).1, hstart, neg_add_cancel, add_sub_add_right_eq_sub]
    exact mem_image_of_mem _ hroot
  · rintro L ⟨hL, hLB⟩
    obtain ⟨_, _, _, hw, hno⟩ := hsep (-(m : ℤ)) (-(m : ℤ) + L) (by omega) (by omega)
    obtain ⟨haL, hcL⟩ := hblock L hLB
    rw [haL, hcL]
    refine ⟨havoid hw, ?_⟩
    rw [hstart, hc]
    exact no_bypass_of_translate hno (hact (by simpa using (lt_min_iff.mp hz).2))

/-- A finite choice of detour offsets around each deletion of at most two centres near
the boundary forces algebraicity. The landing time may vary within a bounded interval. -/
theorem IsSwitchRay.isAlgebraic_of_finite_bypass (h : IsSwitchRay n (criticalRadius n) p a c)
    (hbypass : ∀ m : ℕ, 0 < m → ∀ F : Set ℂ, F.Finite → F.ncard ≤ 2 →
      ∃ B ≥ 2 * m, ∃ G : Set ℂ, G.Finite ∧ ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧ ∀ i ≥ N,
        (∀ f ∈ F, criticalRadius n - ε < dist p (a i + f)) →
        a i ∉ (fun d ↦ a i + d) '' F → a (i + m) - a i ∈ F →
        (∀ L ∈ Icc (2 * m) B, a (i + L) ∉ (fun d ↦ a i + d) '' F) →
        ∃ L ∈ Icc (2 * m) B, ReflTransGen (SwitchWalk.restrictedAdj n (criticalRadius n) p
          ((fun d ↦ a i + d) '' (G \ F))) (a i, c i) (a (i + L), c (i + L))) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  obtain ⟨m, hm, F, hF, hcard, hcut⟩ := h.exists_no_finite_bypass htr
  obtain ⟨B, hB, G, hG, N, ε, hε, hpath⟩ := hbypass m hm F hF hcard
  obtain ⟨i, hi, hnear, hstart, hhit, hend⟩ := hcut B hB G hG N ε hε
  obtain ⟨L, hL, hreach⟩ := hpath i hi hnear hstart hhit fun l hl ↦ (hend l hl).1
  exact (hend L hL).2 hreach

end TDCSG.CriticalRadius

end
