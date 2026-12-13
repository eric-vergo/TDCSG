/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Torus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Fibers, deck transformations and marked sections
-/

@[expose] public section

namespace TDCSG.Suspension

noncomputable section

private theorem five_torsion (x : Circle) :
    5 • x = 0 ↔ ∃ i : Fin 5, i.val • (↑((1 : ℝ) / 5) : Circle) = x := by
  rw [AddCircle.nsmul_eq_zero_iff (by decide : 0 < 5)]
  simp only [AddCircle.natCast_div_mul_eq_nsmul, Nat.cast_ofNat]
  exact ⟨fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩

@[simp]
theorem deck_apply (i : Fin 5) (p : Torus) :
    deck i p = (p.1 + i.val • (↑((1 : ℝ) / 5) : Circle), p.2) := by
  change p + (_, (0 : Circle)) = _
  exact Prod.ext rfl (add_zero _)

theorem deck_injective (p : Torus) : Function.Injective (fun i => deck i p) := by
  intro i j he
  have h : addOrderOf (↑((1 : ℝ) / 5) : Circle) = 5 := by
    simpa using AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (by decide : 0 < 5)
  simp only [deck_apply, Prod.mk.injEq, add_right_inj] at he
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (by rw [Set.mem_Iio, h]; exact i.isLt)
    (by rw [Set.mem_Iio, h]; exact j.isLt) he.1)

@[simp]
theorem cover_deck (i : Fin 5) (p : Torus) : cover (deck i p) = cover p := by
  simp only [cover, deck_apply, smul_add, (five_torsion _).mpr ⟨i, rfl⟩, add_zero]

theorem deck_flow (i : Fin 5) (τ t : ℝ) (p : Torus) :
    deck i (flow τ t p) = flow τ t (deck i p) := by
  simp [flow, add_right_comm]

theorem cover_eq_iff (p q : Torus) : cover p = cover q ↔ ∃! i, deck i p = q := by
  refine ⟨fun h => ?_, fun ⟨i, hi, _⟩ => by rw [← hi, cover_deck]⟩
  have hy := congrArg Prod.snd h
  change p.2 = q.2 at hy
  have hx := congrArg Prod.fst h
  simp only [cover, hy, sub_right_inj] at hx
  obtain ⟨i, hi⟩ := (five_torsion (q.1 - p.1)).mp (by rw [smul_sub, hx, sub_self])
  have he : deck i p = q := by rw [deck_apply, hi, add_sub_cancel, hy]
  exact ⟨i, he, fun j hj => deck_injective p (hj.trans he.symm)⟩

theorem card_fiber (q : Torus) : Nat.card {p // cover p = q} = 5 := by
  obtain ⟨p, rfl⟩ := cover_surjective q
  let f : Fin 5 → {x // cover x = cover p} := fun i => ⟨deck i p, cover_deck i p⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => deck_injective p (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨i, hi, _⟩ := (cover_eq_iff p x).mp x.property.symm
    exact ⟨i, Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- Every continuous lift of the covering through itself is a translation by a fifth. -/
theorem deck_classification {g : Torus → Torus} (hg : Continuous g) (he : cover ∘ g = cover) :
    ∃! i, g = ⇑(deck i) := by
  obtain ⟨i, hi, _⟩ := (cover_eq_iff 0 (g 0)).mp (congrFun he 0).symm
  have h := isCoveringMap_cover.eq_of_comp_eq hg (deck i).continuous
    (he.trans (funext (cover_deck i)).symm) 0 hi.symm
  exact ⟨i, h, fun j hj => deck_injective 0 (congrFun (hj.symm.trans h) 0)⟩

theorem cover_mark (i : Fin 3) : cover (mark beta i) = mark alpha i := by
  have he : -(5 • ((i.val : ℝ) * ((1 - beta) / 2))) =
      (i.val : ℝ) * ((1 - alpha) / 2) - (2 * i.val : ℕ) • (1 : ℝ) := by
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination (i.val : ℝ) / 2 * alpha_add_five_beta
  refine Prod.ext ?_ rfl
  simp only [cover, mark, smul_zero, zero_sub, ← AddCircle.coe_nsmul, ← AddCircle.coe_neg]
  rw [he, AddCircle.coe_sub, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, sub_zero]

theorem mark_injective {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Injective (mark τ) := by
  have h : 0 < (1 - τ) / 2 := by linarith [hτ.2]
  have hm (i : Fin 3) : (i.val : ℝ) * ((1 - τ) / 2) ∈ Set.Ico 0 (0 + 1) := by
    have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    exact ⟨by positivity, by nlinarith [hτ.1]⟩
  intro i j he
  have hx := congrArg Prod.fst he
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm i) (hm j)).mp hx
  exact Fin.ext (by exact_mod_cast (mul_right_cancel₀ h.ne' heq))

/-- Exactly one of the five lifts of each marked point is marked. -/
theorem deck_mark_mem_iff (i : Fin 5) (j : Fin 3) :
    deck i (mark beta j) ∈ Set.range (mark beta) ↔ i = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have he := congrArg cover hk
    rw [cover_deck, cover_mark, cover_mark] at he
    obtain rfl := mark_injective alpha_mem_Ioo he
    exact deck_injective (mark beta k) (hk.symm.trans (by simp))
  · rintro rfl
    exact ⟨j, by simp⟩

theorem denseRange_flow {τ : ℝ} (hτ : Irrational τ) (p : Torus) :
    DenseRange (fun t => flow τ t p) := by
  have hd : DenseRange (fun n : ℤ => n • (↑τ : Circle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hτ)
  rintro ⟨x, y⟩
  obtain ⟨t, ht⟩ := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).surjective (y - p.2)
  let f : Circle → Torus := fun a => (p.1 + ↑(τ * t) + a, y)
  have hf : Continuous f := by unfold f; fun_prop
  have hxy : (x, y) = f (x - (p.1 + ↑(τ * t))) := by simp [f]
  rw [hxy]
  refine hd.induction_on (p := fun a => f a ∈ closure (Set.range (fun t => flow τ t p))) _
    (isClosed_closure.preimage hf) fun n => subset_closure ⟨t + n, ?_⟩
  have hn : (↑(n : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  have hm : τ * (n : ℝ) = n • τ := by rw [zsmul_eq_mul, mul_comm]
  simp only [flow, f, mul_add, hm, AddCircle.coe_add, AddCircle.coe_zsmul, hn, ht]
  simp [add_assoc]

end

end TDCSG.Suspension
