/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PortalWalk
import TDCSG.CriticalRadius.ChordReach

/-!
# From actual word prefixes to paths avoiding portals

For a word with at most `N` letters, suppose each prefix of length at least
`min (-lo) hi` avoids `portalBad`. The left label after a prefix of length
`m` has each coordinate bounded in absolute value by `m`, so earlier prefixes
cannot encounter either cut. Each in-window centre of the current frame
is then reachable in the graph avoiding portals. Thus the final point is
either the starting point or belongs to `portalStrip`.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

local notation "R" => criticalRadius 5

variable {x z y : ℂ} {ε : ℝ} {lo hi : ℤ} {m N : ℕ}

private def OffReach (x : ℂ) (ε : ℝ) (lo hi : ℤ) (a : Label) : Prop :=
  ∃ s : Label, (s = 0 ∨ s = basis 0) ∧ (offPortalGraph x ε lo hi).Reachable s a

private theorem OffReach.step {a b : Label} (ha : OffReach x ε lo hi a)
    (he : (offPortalGraph x ε lo hi).Adj a b) : OffReach x ε lo hi b := by
  obtain ⟨s, hs, h⟩ := ha
  exact ⟨s, hs, h.trans he.reachable⟩

private def GuardedFrame (x : ℂ) (ε : ℝ) (lo hi : ℤ) (m : ℕ) (y : ℂ) : Prop :=
  ∃ (n : Label) (j : Fin 5), weight n = 0 ∧ (∀ i, |n i| ≤ (m : ℤ)) ∧
    2 * (x - proj n) = dir j * (y + 1) ∧
    (InWindow R x n → OffReach x ε lo hi n) ∧
    (InWindow R x (n + basis j) → OffReach x ε lo hi (n + basis j))

private theorem safe_adj {n : Label} {j : Fin 5} (hm : m ≤ N)
    (havoid : min (-lo) hi ≤ (m : ℤ) → y ∉ portalBad x ε lo hi N)
    (hw : weight n = 0) (hb : ∀ i, |n i| ≤ (m : ℤ))
    (he : 2 * (x - proj n) = dir j * (y + 1))
    (hL : InWindow R x n) (hR : InWindow R x (n + basis j)) :
    (offPortalGraph x ε lo hi).Adj n (n + basis j) := by
  refine ⟨CenterEdge.adj ⟨hw, ⟨j, rfl⟩, hL, hR⟩, ?_, ?_⟩
  · intro hp
    have hge : min (-lo) hi ≤ (m : ℤ) := by
      have h := abs_le.mp (hb 0)
      rcases hp with hp | hp <;> have := hp.2.1 <;> omega
    apply havoid hge
    refine ⟨n, j, hp, (hb 1).trans (by exact_mod_cast hm), ?_⟩
    rw [he, mul_div_cancel_left₀ _ (dir_ne_zero _), leftCenter]
    ring
  · have h : weight (n + basis j) ≠ 0 := by simp [hw]
    exact fun hp ↦ h (hp.elim And.left And.left)

private theorem GuardedFrame.advance (hf : GuardedFrame x ε lo hi m y) (l : Letter)
    (hm : m + 1 ≤ N)
    (havoid : min (-lo) hi ≤ ((m + 1 : ℕ) : ℤ) →
      l.perm 5 R y ∉ portalBad x ε lo hi N) :
    GuardedFrame x ε lo hi (m + 1) (l.perm 5 R y) := by
  obtain ⟨n, j, hw, hb, he, hL, hR⟩ := hf
  have hb' (i : Fin 5) : |n i| ≤ ((m + 1 : ℕ) : ℤ) := (hb i).trans (by omega)
  have hid (h : l.perm 5 R y = y) : GuardedFrame x ε lo hi (m + 1) (l.perm 5 R y) := by
    rw [h]
    exact ⟨n, j, hw, hb', he, hL, hR⟩
  have hleft (hy : y ∈ closedBall leftCenter R) (j' : Fin 5)
      (he' : 2 * (x - proj n) = dir j' * (l.perm 5 R y + 1)) :
      GuardedFrame x ε lo hi (m + 1) (l.perm 5 R y) := by
    have hwin := inWindow_of_two_mul_sub_proj (p := leftCenter) (by simpa [leftCenter] using he) hy
    exact ⟨n, j', hw, hb', he', hL,
      fun h ↦ (hL hwin).step (safe_adj hm havoid hw hb' he' hwin h)⟩
  have hright (hy : y ∈ closedBall rightCenter R) (j' : Fin 5)
      (he' : 2 * (x - proj (n + basis j - basis j')) = dir j' * (l.perm 5 R y + 1)) :
      GuardedFrame x ε lo hi (m + 1) (l.perm 5 R y) := by
    have hwin := inWindow_of_two_mul_sub_proj (p := rightCenter)
      (two_mul_sub_proj_add_basis he) hy
    have hw' : weight (n + basis j - basis j') = 0 := by simp [hw]
    have hc (i : Fin 5) : |(n + basis j - basis j') i| ≤ ((m + 1 : ℕ) : ℤ) := by
      have := abs_le.mp (hb i)
      simp only [Pi.sub_apply, Pi.add_apply, basis_apply, abs_le]
      split_ifs <;> omega
    refine ⟨_, j', hw', hc, he', ?_, by rwa [sub_add_cancel]⟩
    intro h
    have he := safe_adj hm havoid hw' hc he' h (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at he
    exact (hR hwin).step he.symm
  cases l
  · by_cases hy : y ∈ closedBall leftCenter R
    · exact hleft hy (j + 1) (two_mul_sub_proj_genA he hy)
    · exact hid (diskRotation_of_notMem hy)
  · by_cases hy : y ∈ closedBall leftCenter R
    · exact hleft hy (j - 1) (two_mul_sub_proj_permA_symm he hy)
    · exact hid (permA_symm_of_notMem hy)
  · by_cases hy : y ∈ closedBall rightCenter R
    · exact hright hy (j + 1) (two_mul_sub_proj_genB he hy)
    · exact hid (diskRotation_of_notMem hy)
  · by_cases hy : y ∈ closedBall rightCenter R
    · exact hright hy (j - 1) (two_mul_sub_proj_permB_symm he hy)
    · exact hid (permB_symm_of_notMem hy)

private theorem guardedFrame_of_avoid (hx : x = (z + 1) / 2)
    {w : List Letter} (hw : w.length ≤ N)
    (havoid : ∀ u v, w = u ++ v → min (-lo) hi ≤ (u.length : ℤ) →
      applyWord 5 R u z ∉ portalBad x ε lo hi N) :
    GuardedFrame x ε lo hi w.length (applyWord 5 R w z) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, 0, map_zero _, by simp, ?_, fun _ ↦ ⟨0, .inl rfl, .rfl⟩, ?_⟩
    · rw [hx, map_zero, sub_zero, dir_zero, one_mul, applyWord]
      ring
    · rw [zero_add]
      exact fun _ ↦ ⟨_, .inr rfl, .rfl⟩
  | append_singleton w l ih =>
    rw [List.length_append, List.length_singleton] at hw ⊢
    have hf := ih (by omega) fun u v he ↦
      havoid u (v ++ [l]) (by rw [he, List.append_assoc])
    rw [applyWord_append, applyWord, applyWord]
    refine hf.advance l hw ?_
    intro h
    have hn := havoid (w ++ [l]) [] (by simp) (by simpa using h)
    rwa [applyWord_append, applyWord, applyWord] at hn

private theorem OffReach.confined {n : Label} (h : OffReach x ε lo hi n)
    (hlo : PortalLevel x ε lo) (hhi : PortalLevel x ε hi) (hl : lo ≤ -2) (hh : 2 ≤ hi) :
    lo ≤ n 0 ∧ n 0 ≤ hi + 1 := by
  obtain ⟨s, hs, hp⟩ := h
  have hb : s 0 = 0 ∨ s 0 = 1 := by
    rcases hs with rfl | rfl <;> simp [basis_apply]
  exact hlo.confined hhi (by omega) (by omega) hp

/-- Actual words avoiding the forbidden frames after the initial free prefix
end in the prescribed strip, except for the unchanged initial point. -/
theorem applyWord_mem_portalStrip (hx : x = (z + 1) / 2)
    (hlo : PortalLevel x ε lo) (hhi : PortalLevel x ε hi) (hl : lo ≤ -2) (hh : 2 ≤ hi)
    {w : List Letter} (hw : w.length ≤ N)
    (havoid : ∀ u v, w = u ++ v → min (-lo) hi ≤ (u.length : ℤ) →
      applyWord 5 R u z ∉ portalBad x ε lo hi N) :
    applyWord 5 R w z = z ∨ applyWord 5 R w z ∈ portalStrip x lo hi N := by
  obtain ⟨g, hg, he⟩ := applyWord_mem_orbit w (mem_orbit_self 5 5 R R z)
  by_cases hz : z ∈ diskUnion R R
  · right
    have hy : applyWord 5 R w z ∈ diskUnion R R := he ▸ apply_mem_diskUnion hg hz
    obtain ⟨n, j, hn, hb, h, hL, hR⟩ := guardedFrame_of_avoid hx hw havoid
    have hb1 := abs_le.mp (hb 1)
    rcases hy with hy | hy
    · have hwin := inWindow_of_two_mul_sub_proj (p := leftCenter) (by simpa [leftCenter] using h) hy
      obtain ⟨h₁, h₂⟩ := (hL hwin).confined hlo hhi hl hh
      refine ⟨leftCenter, .inl rfl, j, n, .inl hn, hwin, h₁, h₂, by rw [abs_le]; omega, ?_⟩
      rw [h, mul_div_cancel_left₀ _ (dir_ne_zero _), leftCenter]
      ring
    · have h' := two_mul_sub_proj_add_basis h
      have hwin := inWindow_of_two_mul_sub_proj (p := rightCenter) h' hy
      obtain ⟨h₁, h₂⟩ := (hR hwin).confined hlo hhi hl hh
      refine ⟨rightCenter, .inr rfl, j, n + basis j, .inr (by simp [hn]), hwin, h₁, h₂, ?_, ?_⟩
      · simp only [Pi.add_apply, basis_apply, abs_le]
        split_ifs <;> omega
      · rw [h', mul_div_cancel_left₀ _ (dir_ne_zero _), rightCenter]
        ring
  · exact .inl (he.symm.trans (apply_eq_of_notMem_diskUnion hg hz))

end TDCSG.Five.Label
