/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.OffLine
import all TDCSG.Tensor.OrbitSweep
import all TDCSG.Tensor.OrbitSweepRamsey
import all TDCSG.CriticalRadius.LineDichotomy
import all TDCSG.CriticalRadius.ShiftLines

/-! # Sweeps and unbounded singleton recovery on arbitrary planar site sets -/

@[expose] public noncomputable section

open Set TDCSG.CriticalRadius

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {S : Set ℂ} {m n k : ℕ}

namespace OrbitSweep

open Filter Ultrafilter SignType

private lemma mem_secant {a b c : ℂ} (h : a ≠ b) (ht : turn a b c = 0) :
    c ∈ realAffineLine (a, b - a) := by
  rw [realAffineLine_eq_of_ne_zero _ (sub_ne_zero.mpr h.symm)]
  change ((c - a) / (b - a)).im = 0
  rw [Complex.div_im, ← sub_div]
  unfold turn cross at ht
  rw [show (c - a).im * (b - a).re - (c - a).re * (b - a).im = 0 by
    linear_combination ht, zero_div]

/-- With two infinite lists, it suffices that almost every final point avoids
the secant through each fixed pair from the first list. -/
private lemma lists (h : ∀ l, (S \ realAffineLine l).Infinite) :
    ∃ x y : ℕ → ℂ, (∀ i, x i ∈ S) ∧ (∀ i, y i ∈ S) ∧ Function.Injective y ∧
      ∀ i j, i < j → ∀ᶠ k in hyperfilter ℕ, turn (x i) (x j) (y k) ≠ 0 := by
  by_cases hl : ∃ l, (S ∩ realAffineLine l).Infinite
  · obtain ⟨l, hl⟩ := hl
    let x (i : ℕ) : ℂ := hl.natEmbedding _ i
    let y (i : ℕ) : ℂ := (h l).natEmbedding _ i
    have hx : Function.Injective x := Subtype.val_injective.comp (hl.natEmbedding _).injective
    refine ⟨x, y, fun i ↦ ((hl.natEmbedding _) i).property.1,
      fun i ↦ (((h l).natEmbedding _) i).property.1,
      Subtype.val_injective.comp ((h l).natEmbedding _).injective, fun i j hij ↦ ?_⟩
    have he := hx.ne hij.ne
    refine Eventually.of_forall fun k ht ↦ (((h l).natEmbedding _) k).property.2
      (realAffineLine_subset_of_two_points he ⟨((hl.natEmbedding _) i).property.2, ?_⟩
        ⟨((hl.natEmbedding _) j).property.2, ?_⟩ (mem_secant he ht))
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · push Not at hl
    have hi : S.Infinite := (h (0, 1)).mono sdiff_subset
    let x (i : ℕ) : ℂ := hi.natEmbedding _ i
    have hx : Function.Injective x := Subtype.val_injective.comp (hi.natEmbedding _).injective
    have hs (i) : x i ∈ S := ((hi.natEmbedding _) i).property
    refine ⟨x, x, hs, hs, hx, fun i j hij ↦ ?_⟩
    have hf := (hl (x i, x j - x i)).preimage hx.injOn
    exact (hf.eventually_cofinite_notMem.filter_mono hyperfilter_le_cofinite).mono
      fun k hk ht ↦ hk ⟨hs k, mem_secant (hx.ne hij.ne) ht⟩

/-- On four indices, vanishing of either remaining sign forces the first
one to vanish. The lists need not be related by any map. -/
private lemma other_signs (x y : Fin 4 → ℂ) (hy : Function.Injective y)
    {s t r : SignType} (hs : s ≠ 0)
    (hc : ∀ i j k, i < j → j < k → color x y i j k = (s, t, r)) :
    t ≠ 0 ∧ r ≠ 0 := by
  have h₁ := hc 0 1 3 (by decide) (by decide)
  have h₂ := hc 0 2 3 (by decide) (by decide)
  have h₃ := hc 1 2 3 (by decide) (by decide)
  simp only [color, Prod.mk.injEq] at h₁ h₂ h₃
  have hn : turn (x 0) (x 1) (y 3) ≠ 0 :=
    fun h ↦ hs (h₁.1.symm.trans (sign_eq_zero_iff.mpr h))
  constructor
  · intro ht
    have ha := sign_eq_zero_iff.mp (h₂.2.1.trans ht)
    have hb := sign_eq_zero_iff.mp (h₃.2.1.trans ht)
    rw [cycle, cycle] at ha hb
    apply hn
    rw [cycle, cycle]
    refine parallel (sub_ne_zero.mpr (hy.ne (show (2 : Fin 4) ≠ 3 by decide))) ha ?_
    unfold turn cross at hb
    unfold cross
    linear_combination -hb
  · intro hr
    have ha := sub_eq_zero.mp (sign_eq_zero_iff.mp (h₁.2.2.trans hr))
    have hb := sub_eq_zero.mp (sign_eq_zero_iff.mp (h₃.2.2.trans hr))
    exact hn (by simp [turn, cross, ← ha, ← hb])

/-- A sweep of any finite length exists whenever infinitely many sites
remain outside each prescribed line. Its endpoints are all distinct. -/
theorem exists_sweep_of_offLine (h : ∀ l, (S \ realAffineLine l).Infinite) (n : ℕ) :
    ∃ (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ), Sweep p a h ∧ ∀ i, p i ∈ S := by
  obtain ⟨x, y, hx, hy, hiy, ht⟩ := lists h
  have he : ∃ c, ∀ᶠ i in hyperfilter ℕ, ∀ᶠ j in hyperfilter ℕ, ∀ᶠ k in hyperfilter ℕ,
      color x y i j k = c := by
    apply eventually_exists_iff.mp
    refine Eventually.of_forall fun i ↦ eventually_exists_iff.mp ?_
    refine Eventually.of_forall fun j ↦ eventually_exists_iff.mp ?_
    exact Eventually.of_forall fun k ↦ ⟨_, rfl⟩
  obtain ⟨⟨s, t, r⟩, hc⟩ := he
  obtain ⟨g, hg, _, hp, hu⟩ := SweepRamsey.extend _ hc (max 4 (4 * n + 1))
  let f := Fin.castLE (le_max_left 4 (4 * n + 1))
  have hs : s ≠ 0 := by
    have h₀ : f 0 < f 1 := show (0 : Fin 4) < 1 by decide
    obtain ⟨_, he, hn⟩ := ((hp _ _ h₀).and (ht _ _ (hg h₀))).exists
    simp only [color, Prod.mk.injEq] at he
    exact fun h' ↦ hn (sign_eq_zero_iff.mp (he.1.trans h'))
  obtain ⟨ht', hr⟩ := other_signs (x ∘ g ∘ f) (y ∘ g ∘ f)
    (hiy.comp (hg.injective.comp (Fin.castLE_injective _))) hs
    (fun _ _ _ hij hjk ↦ hu _ _ _ hij hjk)
  exact blocks (le_max_right _ _) (x ∘ g) (y ∘ g) (fun _ ↦ hx _) (fun _ ↦ hy _)
    hs ht' hr hu

end OrbitSweep

namespace Capacity

/-- The off-line obstruction is complete, even for disconnected site sets. -/
theorem unlimited_iff_offLine :
    Unlimited S ↔ ∀ l, (S \ realAffineLine l).Infinite := by
  refine ⟨Unlimited.offLine, fun h ↦ unlimited_of_banks fun m hm ↦ ?_⟩
  obtain ⟨p, _, _, hs, hp⟩ := OrbitSweep.exists_sweep_of_offLine h (2 * m)
  exact ⟨p, hp, hs.movable hm⟩

/-- Every requested sweep may use a fresh injection of its endpoints. -/
theorem unlimited_iff_sweeps :
    Unlimited S ↔ ∀ n, ∃ (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ),
      Function.Injective p ∧ Sweep p a h ∧ ∀ i, p i ∈ S := by
  constructor
  · intro h n
    obtain ⟨p, a, t, hs, hp⟩ := OrbitSweep.exists_sweep_of_offLine h.offLine n
    exact ⟨p, a, t, hs.injective, hs, hp⟩
  · intro h
    refine unlimited_of_banks fun m hm ↦ ?_
    obtain ⟨p, _, _, _, hs, hp⟩ := h (2 * m)
    exact ⟨p, hp, hs.movable hm⟩

/-- At every width the same endpoints work for all choices of walk and initial mask. -/
theorem unlimited_iff_banks : Unlimited S ↔ ∀ m, 0 < m → Bank S m := by
  refine ⟨fun h m hm ↦ ?_, unlimited_of_banks⟩
  obtain ⟨p, _, _, _, hs, hp⟩ := unlimited_iff_sweeps.mp h (2 * m)
  exact ⟨p, hp, hs.movable hm⟩

theorem Unlimited.fits_iff (h : Unlimited S) (hk : 2 ≤ k) : Fits S m k ↔ 2 * k ≤ m :=
  ⟨fun hf ↦ hf.width hk, fun hm ↦ (unlimited_iff_banks.mp h m (by omega)).fits (by omega) hm⟩

end Capacity

end TDCSG.Tensor.CrossingPower.CutSynthesis
