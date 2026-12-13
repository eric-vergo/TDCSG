/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudgetCandidates
import TDCSG.CriticalRadius.SmallFrameRank

/-!
# Scaling a covering subgroup

Replacing `H` by the subgroup `kH` for a positive integer `k` preserves finite coset
coverability of each switch walk. If `H` has a proper integer height, then for every fixed
budget all sufficiently large `k` exclude a cover of any infinite-range switch walk by at most
that many cosets of `kH`.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

/-- The subgroup of all `k`-fold multiples of offsets in `H`. -/
def nsmulCosetSubgroup (k : ℕ) (H : AddSubgroup ℂ) : AddSubgroup ℂ :=
  H.map (nsmulAddMonoidHom k)

/-- A finite coset cover of a switch walk can be refined to a finite cover by cosets of `kH`,
keeping the walk itself. -/
theorem exists_finite_cover_nsmul_of_switch_walk {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    {H : AddSubgroup ℂ} {A : Finset ℂ} {a c : ℕ → ℂ}
    (hcover : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ m : ℕ,
      Complex.exp (-(2 * Real.pi * Complex.I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ B : Finset ℂ, ∀ i, ∃ b ∈ B, ∃ z : nsmulCosetSubgroup k H, a i = b + (z : ℂ) := by
  let J := nsmulCosetSubgroup k H
  let Q := ℂ ⧸ J
  let q := QuotientAddGroup.mk' J
  let t := QuotientAddGroup.mk' (AddCommGroup.torsion Q)
  have htor (z : H) : q (z : ℂ) ∈ AddCommGroup.torsion Q := by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨k, hk, ?_⟩
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map.2 ⟨z, z.2, rfl⟩)
  have hfinite : (range fun i ↦ t (q (a i))).Finite := by
    refine (A.finite_toSet.image (t ∘ q)).subset ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, hb, z, hz⟩ := hcover i
    refine ⟨b, hb, ?_⟩
    have hz₀ : t (q (z : ℂ)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (htor z)
    change t (q b) = t (q (a i))
    rw [hz, map_add, map_add, hz₀, add_zero]
  by_contra hnot
  have hinf : (range fun i ↦ (a i : ℂ ⧸ J)).Infinite :=
    (infinite_coset_range_iff_not_finite_cover J a).2 hnot
  have hqstep : (range fun i ↦ q (a (i + 1)) - q (a i)).Finite := by
    simpa only [← map_sub, range_comp'] using
      (finite_range_switch_displacement hn hcenter hstep).image q
  exact infinite_range_mod_torsion_of_finite_steps hinf hqstep hfinite

/-- Finite coverability at a radius persists after scaling the covering subgroup by a
positive integer. -/
theorem exists_cosetWalkRadii_nsmul_of_mem {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    {H : AddSubgroup ℂ} {A : Finset ℂ} {r : ℝ} (hr : r ∈ cosetWalkRadii n A H) :
    ∃ B : Finset ℂ, r ∈ cosetWalkRadii n B (nsmulCosetSubgroup k H) := by
  obtain ⟨p, a, c, hinf, hcover, hcenter, hactive, hstep⟩ := hr
  obtain ⟨B, hB⟩ := exists_finite_cover_nsmul_of_switch_walk hn hk hcover hcenter hstep
  exact ⟨B, p, a, c, hinf, hB, hcenter, hactive, hstep⟩

private theorem finite_nsmulCosetSubgroup_membership {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {d : ℂ} (hd : d ≠ 0) : {k : ℕ | d ∈ nsmulCosetSubgroup k H}.Finite := by
  by_cases hdH : d ∈ H
  · let d' : H := ⟨d, hdH⟩
    let S : Set H := {z | |h z| ≤ |h d'| ∧ ‖(z : ℂ)‖ ≤ ‖d‖ ∧ (z : ℂ) ≠ 0}
    have hS : S.Finite := (hproper _ _).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩
    refine (hS.biUnion (fun z hz ↦ Set.finite_singleton ⌊(‖d‖ / ‖(z : ℂ)‖)⌋₊)).subset ?_
    intro k hk
    obtain ⟨z, hzH, hzd⟩ := AddSubgroup.mem_map.1 hk
    change k • z = d at hzd
    let z' : H := ⟨z, hzH⟩
    have hk₀ : k ≠ 0 := fun he ↦ hd (by simpa only [he, zero_nsmul] using hzd.symm)
    have hz₀ : z ≠ 0 := fun he ↦ hd (by simpa only [he, nsmul_zero] using hzd.symm)
    have hh : h d' = (k : ℤ) * h z' := by
      rw [show d' = k • z' from (Subtype.ext hzd).symm, map_nsmul, nsmul_eq_mul]
    have hn : ‖d‖ = (k : ℝ) * ‖z‖ := by
      rw [← hzd, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    have hk₁ : (1 : ℤ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk₀
    have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk₀
    refine mem_iUnion₂.2 ⟨z', ⟨?_, ?_, hz₀⟩, mem_singleton_iff.2 ?_⟩
    · rw [hh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℤ))]
      exact le_mul_of_one_le_left (abs_nonneg _) hk₁
    · change ‖z‖ ≤ ‖d‖
      rw [hn]
      exact le_mul_of_one_le_left (norm_nonneg _) hk₁'
    · change k = ⌊‖d‖ / ‖z‖⌋₊
      rw [hn, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hz₀), Nat.floor_natCast]
  · exact finite_empty.subset fun k hk ↦ False.elim (hdH (by
      obtain ⟨z, hzH, rfl⟩ := AddSubgroup.mem_map.1 hk
      exact H.nsmul_mem hzH k))

/-- With a proper height, scaling any subgroup by sufficiently large integers excludes
every infinite-range switch walk in a fixed coset budget, uniformly in the radius. -/
theorem exists_large_nsmulCosetSubgroup_not_mem_cosetWalkRadii {n M : ℕ} (hn : n ≠ 0)
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ (A : Finset ℂ), A.card ≤ M → ∀ r : ℝ,
      r ∉ cosetWalkRadii n A (nsmulCosetSubgroup k H) := by
  classical
  let D : Set ℂ := (cosetBudgetGenerators n M : Set ℂ) \ {0}
  have hD : D.Finite := (cosetBudgetGenerators n M).finite_toSet.sdiff
  let S := ⋃ d ∈ D, {k : ℕ | d ∈ nsmulCosetSubgroup k H}
  have hS : S.Finite := hD.biUnion fun d hd ↦
    finite_nsmulCosetSubgroup_membership h hproper (by simpa using hd.2)
  obtain ⟨L, hL⟩ := hS.bddAbove
  refine ⟨L + 1, fun k hk A hA r hr ↦ ?_⟩
  obtain ⟨d, hd, hd₀, hdk⟩ :=
    exists_nonzero_mem_cosetBudgetGenerators_of_mem_cosetWalkRadii hn hA hr
  have hkS : k ∈ S := mem_iUnion₂.2 ⟨d, ⟨hd, by simpa using hd₀⟩, hdk⟩
  exact (Nat.not_succ_le_self L) (hk.trans (hL hkS))

end TDCSG.CriticalRadius
