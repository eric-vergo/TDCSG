/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudget
public import TDCSG.CriticalRadius.SwitchDisplacements
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Finite candidates for covers with a coset budget

For a normalized walk in at most `M` cosets, representatives can be chosen as sums of at most
`M` switch displacements. Their successive discrepancies with the walk's displacements generate a
subgroup of the original covering subgroup. The representatives and generators therefore range
over explicit finite pools that depend only on the order and the budget.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace TDCSG.CriticalRadius

/-- The sums of at most `m` displacements at order `n`, allowing zero displacements. -/
noncomputable def switchWordSums (n : ℕ) : ℕ → Finset ℂ
  | 0 => {0}
  | m + 1 => switchWordSums n m + switchDisplacements n

private theorem switchWordSums_subset_succ (n m : ℕ) :
    switchWordSums n m ⊆ switchWordSums n (m + 1) := by
  intro x hx
  exact Finset.mem_add.2 ⟨x, hx, 0, zero_mem_switchDisplacements n, add_zero x⟩

open scoped Classical in
/-- A switch displacement plus the old representative minus the new one. These are all
candidate generators for the smaller covering subgroup. -/
noncomputable def cosetBudgetGenerators (n M : ℕ) : Finset ℂ :=
  ((switchDisplacements n ×ˢ switchWordSums n M) ×ˢ switchWordSums n M).image
    fun x ↦ x.1.1 + x.1.2 - x.2

private theorem exists_bounded_representatives {Q : Type*} [AddMonoid Q] (q : ℂ →+ Q)
    {n M : ℕ} {a : ℕ → ℂ} {T : Finset Q} (hT : T.card ≤ M) (ha₀ : a 0 = 0)
    (haT : ∀ i, q (a i) ∈ T) (hstep : ∀ i, a (i + 1) - a i ∈ switchDisplacements n) :
    ∃ B : Finset ℂ, B ⊆ switchWordSums n M ∧ B.card ≤ M ∧ 0 ∈ B ∧
      InjOn q (B : Set ℂ) ∧ ∀ i, ∃ b ∈ B, q b = q (a i) := by
  classical
  have hex (k : ℕ) : ∃ B : Finset ℂ, 0 ∈ B ∧ B ⊆ switchWordSums n k ∧
      InjOn q (B : Set ℂ) ∧ B.image q ⊆ T ∧
      ((∀ i, q (a i) ∈ B.image q) ∨ k + 1 ≤ B.card) := by
    induction k with
    | zero =>
      refine ⟨{0}, Finset.mem_singleton_self _, Subset.rfl, by simp, ?_, Or.inr (by simp)⟩
      simpa [← ha₀] using haT 0
    | succ k ih =>
      obtain ⟨B, hB₀, hB, hinj, hBT, hdone⟩ := ih
      by_cases hfull : ∀ i, q (a i) ∈ B.image q
      · exact ⟨B, hB₀, hB.trans (switchWordSums_subset_succ n k), hinj, hBT, Or.inl hfull⟩
      have hmore : ∃ i, q (a i) ∉ B.image q := not_forall.1 hfull
      have hzero : q (a 0) ∈ B.image q := ha₀ ▸ Finset.mem_image_of_mem q hB₀
      have hpos : Nat.find hmore ≠ 0 := fun h ↦ (h ▸ Nat.find_spec hmore) hzero
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have hnext : q (a (i + 1)) ∉ B.image q := by
        rw [← Nat.succ_eq_add_one, ← hi]
        exact Nat.find_spec hmore
      have hprev : q (a i) ∈ B.image q := by
        by_contra hnot
        exact Nat.find_min hmore (hi.symm ▸ Nat.lt_succ_self i) hnot
      obtain ⟨b, hb, hqb⟩ := Finset.mem_image.1 hprev
      let d := b + (a (i + 1) - a i)
      have hqd : q d = q (a (i + 1)) := by
        rw [show d = b + (a (i + 1) - a i) from rfl, map_add, hqb, ← map_add]
        congr 1
        abel
      have hdimage : q d ∉ B.image q := hqd ▸ hnext
      have hd : d ∉ B := fun hd ↦ hdimage (Finset.mem_image_of_mem q hd)
      refine ⟨insert d B, Finset.mem_insert_of_mem hB₀, ?_, ?_, ?_, Or.inr ?_⟩
      · exact Finset.insert_subset_iff.2
          ⟨Finset.mem_add.2 ⟨b, hB hb, _, hstep i, rfl⟩,
            hB.trans (switchWordSums_subset_succ n k)⟩
      · rw [Finset.coe_insert, Set.injOn_insert hd]
        exact ⟨hinj, by rw [← Finset.coe_image]; exact hdimage⟩
      · rw [Finset.image_insert, Finset.insert_subset_iff, hqd]
        exact ⟨haT _, hBT⟩
      · rw [Finset.card_insert_of_notMem hd]
        exact Nat.succ_le_succ (hdone.resolve_left hfull)
  obtain ⟨B, hB₀, hB, hinj, hBT, hdone⟩ := hex M
  have hcard : B.card ≤ M := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hBT).trans hT
  refine ⟨B, hB, hcard, hB₀, hinj, fun i ↦ Finset.mem_image.1 ?_⟩
  exact hdone.resolve_right (by omega) i

/-- A walk covered by at most `M` cosets has a cover drawn from the finite pools of short
representatives and discrepancies. The generated subgroup lies in the original subgroup. -/
theorem exists_cosetBudget_candidate_cover {n M : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} {r : ℝ} (hA : A.card ≤ M)
    (hr : r ∈ cosetWalkRadii n A H) :
    ∃ B ⊆ switchWordSums n M, ∃ D ⊆ cosetBudgetGenerators n M,
      B.card ≤ M ∧ AddSubgroup.closure (D : Set ℂ) ≤ H ∧
      r ∈ cosetWalkRadii n B (AddSubgroup.closure (D : Set ℂ)) := by
  classical
  obtain ⟨p, a, c, hinf, hcover, hcenter, hactive, hstep⟩ := hr
  let a' (i : ℕ) := a i - a 0
  let q := QuotientAddGroup.mk' H
  let T := A.image (fun b ↦ q (b - a 0))
  have haT (i : ℕ) : q (a' i) ∈ T := by
    obtain ⟨b, hb, z, hz⟩ := hcover i
    refine Finset.mem_image.2 ⟨b, hb, (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm⟩
    change a' i - (b - a 0) ∈ H
    rw [show a' i - (b - a 0) = (z : ℂ) by dsimp only [a']; rw [hz]; ring]
    exact z.2
  have hdisp (i : ℕ) : a' (i + 1) - a' i ∈ switchDisplacements n := by
    obtain ⟨k, hk⟩ := hstep i
    simpa only [a', sub_sub_sub_cancel_right] using
      sub_mem_switchDisplacements_of_switch hn (hcenter i) (hcenter (i + 1)) hk
  obtain ⟨B, hB, hcard, hB₀, hinj, hb⟩ := exists_bounded_representatives q
    ((Finset.card_image_le (f := fun b ↦ q (b - a 0))).trans hA)
    (sub_self (a 0)) haT hdisp
  choose b hb hqb using hb
  have hb₀ : b 0 = 0 := hinj (hb 0) hB₀ (by simpa [a'] using hqb 0)
  have hbH (i : ℕ) : a' i - b i ∈ H := QuotientAddGroup.eq_iff_sub_mem.1 (hqb i).symm
  let D := (cosetBudgetGenerators n M).filter (· ∈ H)
  let J := AddSubgroup.closure (D : Set ℂ)
  have hJ : J ≤ H := (AddSubgroup.closure_le H).2 fun _ hx ↦ (Finset.mem_filter.1 hx).2
  have hg (i : ℕ) : (a' (i + 1) - b (i + 1)) - (a' i - b i) ∈ J := by
    apply AddSubgroup.subset_closure
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ?_, H.sub_mem (hbH (i + 1)) (hbH i)⟩
    refine ⟨((a' (i + 1) - a' i, b i), b (i + 1)), Finset.mem_product.2
      ⟨Finset.mem_product.2 ⟨hdisp i, hB (hb i)⟩, hB (hb (i + 1))⟩, ?_⟩
    dsimp only
    abel
  have haJ (i : ℕ) : a' i - b i ∈ J := by
    induction i with
    | zero => simp [a', hb₀]
    | succ i ih => simpa only [sub_add_cancel] using J.add_mem (hg i) ih
  refine ⟨B, hB, D, Finset.filter_subset _ _, hcard, hJ, ?_⟩
  exact mem_cosetWalkRadii_of_translate (-a 0) hinf (fun i ↦
    ⟨b i, hb i, by simpa only [← sub_eq_add_neg] using haJ i⟩) hcenter hactive hstep

/-- Any infinite-range walk covered by a bounded number of cosets forces the subgroup to
contain a nonzero member of the finite pool of candidate generators. -/
theorem exists_nonzero_mem_cosetBudgetGenerators_of_mem_cosetWalkRadii {n M : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} {r : ℝ} (hA : A.card ≤ M)
    (hr : r ∈ cosetWalkRadii n A H) : ∃ d ∈ cosetBudgetGenerators n M, d ≠ 0 ∧ d ∈ H := by
  obtain ⟨B, _, D, hD, _, hJ, hwalk⟩ := exists_cosetBudget_candidate_cover hn hA hr
  by_contra! hzero
  have hbot : AddSubgroup.closure (D : Set ℂ) = ⊥ := by
    refine AddSubgroup.closure_eq_bot_iff.2 fun d hd ↦ mem_singleton_iff.2 ?_
    by_contra hne
    exact hzero d (hD hd) hne (hJ (AddSubgroup.subset_closure hd))
  rw [hbot] at hwalk
  obtain ⟨_, a, _, hinf, hcover, _⟩ := hwalk
  refine hinf (B.finite_toSet.subset ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨b, hb, z, hz⟩ := hcover i
  have hz₀ : (z : ℂ) = 0 := AddSubgroup.mem_bot.1 z.2
  simpa only [hz, hz₀, add_zero, Finset.mem_coe] using hb

/-- For a predicate preserved by taking subgroups, admission within the budget is equivalent
to admission for one of the covers drawn from the finite pools. -/
theorem mem_cosetBudgetRadii_iff_candidate_cover {n M : ℕ} (hn : n ≠ 0)
    {P : AddSubgroup ℂ → Prop} (hP : ∀ ⦃H J⦄, J ≤ H → P H → P J) {r : ℝ} :
    r ∈ cosetBudgetRadii n M P ↔
      ∃ B ∈ (switchWordSums n M).powerset, ∃ D ∈ (cosetBudgetGenerators n M).powerset,
        ∃ h : AddSubgroup.closure (D : Set ℂ) →+ ℤ,
          B.card ≤ M ∧ P (AddSubgroup.closure (D : Set ℂ)) ∧
          (∀ (L : ℤ) (R : ℝ), {z | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
          r ∈ cosetWalkRadii n B (AddSubgroup.closure (D : Set ℂ)) := by
  classical
  constructor
  · rintro ⟨A, H, h, hA, hPH, hproper, hr⟩
    obtain ⟨B, hB, D, hD, hcard, hJ, hwalk⟩ := exists_cosetBudget_candidate_cover hn hA hr
    let j := AddSubgroup.inclusion hJ
    refine ⟨B, Finset.mem_powerset.2 hB, D, Finset.mem_powerset.2 hD, h.comp j, hcard,
      hP hJ hPH, fun L R ↦ ?_, hwalk⟩
    exact (hproper L R).preimage (f := j) fun x _ y _ hxy ↦
      Subtype.ext (congrArg (fun z : H ↦ (z : ℂ)) hxy)
  · rintro ⟨B, _, D, _, h, hB, hPJ, hproper, hr⟩
    exact ⟨B, AddSubgroup.closure (D : Set ℂ), h, hB, hPJ, hproper, hr⟩

end TDCSG.CriticalRadius
