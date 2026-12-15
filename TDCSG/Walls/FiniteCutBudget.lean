/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutBasic
public import Mathlib.Data.Set.Card

/-!
# Budgets for finite barriers

A common bound on the number of sites at all smaller radii is equivalent to
a certificate with that bound at the limit, even when the source may vary.
-/

@[expose] public section

open Set TDCSG.CriticalRadius

namespace TDCSG.Walls.FiniteCut

variable {n N : ℕ} {r s : ℝ} {x y : ℂ} {K : Set ℂ}

/-- A certificate using at most `N` sites. -/
def Within (n : ℕ) (r : ℝ) (x y : ℂ) (N : ℕ) : Prop :=
  ∃ K, Barrier n r x y K ∧ K.ncard ≤ N

theorem Within.mono (h : Within n r x y N) (hs : s ≤ r) : Within n s x y N := by
  obtain ⟨K, hK, hN⟩ := h
  exact ⟨K, hK.mono hs, hN⟩

theorem within_iff (hn : n ≠ 0) (hr : 0 < r) :
    Within n r x y N ↔ Fence n r x y ∧ (strictOrbit n r x).ncard ≤ N := by
  constructor
  · rintro ⟨K, hK, hN⟩
    exact ⟨⟨K, hK⟩, (ncard_le_ncard (hK.strictOrbit_subset hn hr) hK.finite).trans hN⟩
  · rintro ⟨hf, hN⟩
    obtain ⟨hfin, hy⟩ := (fence_iff hn hr).mp hf
    exact ⟨_, strictOrbit_barrier hn hr hfin hy, hN⟩

/-- For a prescribed cost, the strict orbit minimizes the number of sites. -/
theorem isLeast_size (hn : n ≠ 0) (hr : 0 < r) (h : Fence n r x y) :
    IsLeast {N : ℕ | Within n r x y N} (strictOrbit n r x).ncard :=
  ⟨(within_iff hn hr).mpr ⟨h, le_rfl⟩, fun _ hN ↦ ((within_iff hn hr).mp hN).2⟩

private theorem finite_patch (hr : 0 < r) (hf : K.Finite) (hk : K ⊆ strictOrbit n r x) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ K ⊆ strictOrbit n s x := by
  induction K, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    exact ⟨s, hs, hs', empty_subset _⟩
  | @insert a K _ _ ih =>
    obtain ⟨ha, hK⟩ := insert_subset_iff.mp hk
    obtain ⟨t, ht, ha⟩ := ha
    obtain ⟨s, hs, hs', hK⟩ := ih hK
    obtain ⟨u, hu, hu'⟩ := exists_between (max_lt ht hs')
    obtain ⟨htu, hsu⟩ := max_lt_iff.mp hu
    refine ⟨u, hs.trans hsu, hu', insert_subset ⟨t, htu, ha⟩ ?_⟩
    intro z hz
    obtain ⟨b, hb, hz⟩ := hK hz
    exact ⟨b, hb.trans hsu, hz⟩

/-- The exact same budget works at equality if it works throughout the open interval. -/
theorem within_iff_forall_lt (hn : n ≠ 0) (hr : 0 < r) :
    Within n r x y N ↔ ∀ s : ℝ, 0 < s → s < r → Within n s x y N := by
  refine ⟨fun h _ _ hs ↦ h.mono hs.le, fun h ↦ ?_⟩
  have bound {K : Set ℂ} (hf : K.Finite) (hk : K ⊆ strictOrbit n r x) :
      K.ncard ≤ N ∧ y ∉ K := by
    obtain ⟨s, hs, hs', hK⟩ := finite_patch hr hf hk
    obtain ⟨L, hL, hN⟩ := h s hs hs'
    have hsub := hK.trans (hL.strictOrbit_subset hn hs)
    exact ⟨(ncard_le_ncard hsub hL.finite).trans hN, fun hy ↦ hL.target (hsub hy)⟩
  have hf : (strictOrbit n r x).Finite := by
    by_contra hinf
    obtain ⟨K, hk, hf, hc⟩ := (not_finite.mp hinf).exists_subset_ncard_eq (N + 1)
    exact (Nat.lt_succ_self N).not_ge (hc.ge.trans (bound hf hk).1)
  obtain ⟨hN, hy⟩ := bound hf Subset.rfl
  exact ⟨_, strictOrbit_barrier hn hr hf hy, hN⟩

/-- Switching the root arbitrarily often cannot improve a uniform budget. -/
theorem either_within_iff_forall_lt (hn : n ≠ 0) (hr : 0 < r) :
    Within n r x y N ∨ Within n r y x N ↔
      ∀ s : ℝ, 0 < s → s < r → Within n s x y N ∨ Within n s y x N := by
  refine ⟨fun h _ _ hs ↦ h.imp (·.mono hs.le) (·.mono hs.le), fun h ↦ ?_⟩
  by_contra! hf
  obtain ⟨hf, hg⟩ := hf
  rw [within_iff_forall_lt hn hr] at hf hg
  push Not at hf hg
  obtain ⟨s, hs, hs', hf⟩ := hf
  obtain ⟨t, _, ht', hg⟩ := hg
  rcases h (max s t) (lt_max_of_lt_left hs) (max_lt hs' ht') with hx | hy
  · exact hf (hx.mono (le_max_left _ _))
  · exact hg (hy.mono (le_max_right _ _))

theorem either_iff_uniform (hn : n ≠ 0) (hr : 0 < r) :
    Fence n r x y ∨ Fence n r y x ↔
      ∃ N : ℕ, ∀ s : ℝ, 0 < s → s < r → Within n s x y N ∨ Within n s y x N := by
  simp only [← either_within_iff_forall_lt hn hr, exists_or]
  have h (a b : ℂ) : Fence n r a b ↔ ∃ N, Within n r a b N := by
    constructor
    · rintro ⟨K, hK⟩
      exact ⟨_, K, hK, le_rfl⟩
    · rintro ⟨_, K, hK, _⟩
      exact ⟨K, hK⟩
  exact or_congr (h x y) (h y x)

end TDCSG.Walls.FiniteCut
