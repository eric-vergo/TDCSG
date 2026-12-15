/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PhaseFibreBasic

/-! # Site normalization modulo the diagonal ratios -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)}

private theorem exists_not_mem_four (hn : 5 ≤ Fintype.card ι) (x y i j : ι) :
    ∃ k, k ∉ ({x, y, i, j} : Finset ι) := by
  have h₁ := Finset.card_insert_le x ({y, i, j} : Finset ι)
  have h₂ := Finset.card_insert_le y ({i, j} : Finset ι)
  have h₃ := Finset.card_insert_le i ({j} : Finset ι)
  rw [Finset.card_singleton] at h₃
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x, y, i, j}) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  exact ⟨k, hk⟩

private theorem fixed_classes_eq (hn : 5 ≤ Fintype.card ι) (hpos : position T = ⊤)
    {x y i j : ι} {s : ι → ℂˣ} (hs : Reach T (swap x y) s)
    (hi : swap x y i = i) (hj : swap x y j = j) :
    QuotientGroup.mk' (phaseRatios T) (s i) = QuotientGroup.mk' (phaseRatios T) (s j) := by
  obtain ⟨k, hk⟩ := exists_not_mem_four hn x y i j
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  let p := swap x y
  let q := swap i j
  have hcomm : p * q = q * p := by
    dsimp only [q]
    rw [mul_swap_eq_swap_mul, hi, hj]
  obtain ⟨t, ht⟩ : q ∈ position T := by simp [hpos]
  have hr := (hs.mul ht).ratio (hcomm.symm ▸ ht.mul hs)
  have h := QuotientGroup.eq_iff_div_mem.mpr (hr.div_mem_phaseRatios i k)
  change QuotientGroup.mk' (phaseRatios T)
    ((s (q i) * t i) / (t (p i) * s i)) =
      QuotientGroup.mk' (phaseRatios T) ((s (q k) * t k) / (t (p k) * s k)) at h
  have hpk : p k = k := swap_apply_of_ne_of_ne hk.1 hk.2.1
  have hqk : q k = k := swap_apply_of_ne_of_ne hk.2.2.1 hk.2.2.2
  rw [hpk, hqk, hi, show q i = j from swap_apply_left i j, mul_comm (t k), div_self',
    map_one] at h
  have hmem := (QuotientGroup.eq_one_iff _).mp h
  apply ((QuotientGroup.eq_iff_div_mem (N := phaseRatios T)).mpr ?_).symm
  simpa only [mul_comm (t i), mul_div_mul_right_eq_div] using hmem

private theorem exists_phaseDefects_eq_of_stars (o : ι)
    (hstar : ∀ y, y ≠ o → ∃ (s : ι → ℂˣ) (k : ι), Reach T (swap o y) s ∧ swap o y k = k ∧
      ∀ i, swap o y i = i →
        QuotientGroup.mk' (phaseRatios T) (s i) = QuotientGroup.mk' (phaseRatios T) (s k)) :
    ∃ d, phaseDefects T d = phaseRatios T := by
  let π := QuotientGroup.mk' (phaseRatios T)
  have he (y : ι) : ∃ (s : ι → ℂˣ) (k : ι), y ≠ o →
      Reach T (swap o y) s ∧ swap o y k = k ∧
        ∀ i, swap o y i = i → π (s i) = π (s k) := by
    by_cases hy : y = o
    · exact ⟨1, o, fun h ↦ (h hy).elim⟩
    · obtain ⟨s, k, hs⟩ := hstar y hy
      exact ⟨s, k, fun _ ↦ hs⟩
  choose s k hsk using he
  let d (y : ι) := if y = o then 1 else s y o / s y (k y)
  let good (p : Perm ι) : Prop :=
    ∃ (s : ι → ℂˣ) (c : ℂˣ), Reach T p s ∧ ∀ i, π (phaseTwist d p s i) = π c
  have hone : good 1 :=
    ⟨1, 1, Reach.one, fun i ↦ by rw [phaseTwist_one]; rfl⟩
  have hmul {p q : Perm ι} : good p → good q → good (p * q) := by
    rintro ⟨s, c, hs, hc⟩ ⟨t, e, ht, he⟩
    exact ⟨_, c * e, hs.mul ht, fun i ↦ by rw [phaseTwist_mul, map_mul, hc, he, map_mul]⟩
  have hstars (y : ι) : good (swap o y) := by
    by_cases hy : y = o
    · rw [hy, swap_self]
      exact hone
    obtain ⟨hs, hk, hfix⟩ := hsk y hy
    let e := s y (k y)
    have hsq : Reach T 1 (fun i ↦ s y (swap o y i) * s y i) := by
      simpa using hs.mul hs
    have hprod : π (s y y) * π (s y o) = π e * π e := by
      have h := QuotientGroup.eq_iff_div_mem.mpr (hsq.div_mem_phaseRatios o (k y))
      change π (s y (swap o y o) * s y o) = π (s y (swap o y (k y)) * s y (k y)) at h
      simpa only [e, swap_apply_left, hk, map_mul] using h
    have hdo : d o = 1 := ite_eq_left rfl
    have hdy : d y = s y o / e := ite_eq_right hy
    refine ⟨s y, e, hs, fun i ↦ ?_⟩
    by_cases hio : i = o
    · subst i
      simp [phaseTwist, hdo, hdy]
    by_cases hiy : i = y
    · subst i
      rw [phaseTwist, swap_apply_right, hdo, hdy, div_one, map_mul, map_div, ← mul_div_assoc,
        hprod, mul_div_cancel_right]
    have hi := swap_apply_of_ne_of_ne hio hiy
    rw [phaseTwist_fixed hi]
    exact hfix i hi
  have hswap (x y : ι) (hxy : x ≠ y) : good (swap x y) := by
    by_cases hx : x = o
    · exact hx ▸ hstars y
    by_cases hy : y = o
    · rw [hy, swap_comm]
      exact hstars x
    have e : swap x y = swap o x * swap o y * swap o x := by
      simpa only [swap_apply_left, swap_apply_of_ne_of_ne hy (Ne.symm hxy), swap_inv]
        using swap_apply_apply (swap o x) o y
    rw [e]
    exact hmul (hmul (hstars x) (hstars y)) (hstars x)
  have hall (p : Perm ι) : good p :=
    p.swap_induction_on hone fun _ x y hxy hp ↦ hmul (hswap x y hxy) hp
  refine ⟨d, le_antisymm ?_ phaseRatios_le_phaseDefects⟩
  rw [phaseDefects, Subgroup.closure_le]
  rintro _ ⟨a, ha, i, j, rfl⟩
  obtain ⟨s, c, hs, hc⟩ := hall a.p
  have h := QuotientGroup.eq_iff_div_mem.mpr (((Reach.step ha).ratio hs).div_mem_phaseRatios i j)
  have hratio (i : ι) : phaseTwist d a.p a.phase i / phaseTwist d a.p s i = a.phase i / s i := by
    rw [phaseTwist, phaseTwist, div_div_div_cancel_right, mul_div_mul_right_eq_div]
  apply QuotientGroup.eq_iff_div_mem.mp
  change π (a.phase i / s i) = π (a.phase j / s j) at h
  change π (phaseTwist d a.p a.phase i) = π (phaseTwist d a.p a.phase j)
  rw [← hratio, ← hratio, map_div, map_div, hc i, hc j, div_left_inj] at h
  exact h

/-- On at least five sites with full symmetric positions, the diagonal phase ratios
are exactly the generator defects in a suitable site normalization. -/
theorem exists_phaseDefects_eq_phaseRatios (hn : 5 ≤ Fintype.card ι) (hpos : position T = ⊤) :
    ∃ d, phaseDefects T d = phaseRatios T := by
  obtain ⟨o, _, _⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  apply exists_phaseDefects_eq_of_stars o
  intro y hy
  obtain ⟨s, hs⟩ : swap o y ∈ position T := by simp [hpos]
  obtain ⟨k, hk⟩ := exists_not_mem_four hn o y o y
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have hfix := swap_apply_of_ne_of_ne hk.1 hk.2.1
  exact ⟨s, k, hs, hfix, fun _ hi ↦ fixed_classes_eq hn hpos hs hi hfix⟩

/-- A proper even turn permits site normalization at every possible register size. -/
theorem exists_phaseDefects_eq_phaseRatios_of_proper_even (hpos : position T = ⊤)
    {a : Turn ι} (ha : a ∈ T) (he : Even a.p.support.card)
    (hproper : a.p.support ≠ Finset.univ) : ∃ d, phaseDefects T d = phaseRatios T := by
  obtain ⟨o, _, _⟩ := a.cycle
  apply exists_phaseDefects_eq_of_stars o
  intro y hy
  obtain ⟨s, hs, hfix⟩ := reach_swap_fixed_one hpos ha he hproper hy.symm
  have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper)
  rw [Finset.card_univ] at hlt
  have hmin := a.cycle.two_le_card_support
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {o, y}) (t := Finset.univ) (by simp [Finset.card_pair hy.symm]; omega)
  have hpk : swap o y k = k := Perm.notMem_support.mp (by rwa [Perm.support_swap hy.symm])
  exact ⟨s, k, hs, hpk, fun i hi ↦ by rw [hfix i hi, hfix k hpk]⟩

end TDCSG.Physics.SpinSection
