/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskPowerPair
public import TDCSG.Walls.MaskPowerReduction

/-!
# Uniform power bound for finite weighted translation masks

Each additional tap doubles the exponent after the two-point case.
There are no assumptions on the sizes or spacing of the taps.
-/

@[expose] public section

namespace TDCSG.Walls.MaskPower

/-- The exponent for a mask with `m` taps. -/
def power (m : ℕ) := 2 ^ (m - 1)

/-- The constant for a mask with `m` taps, equal to one for one or two taps. -/
noncomputable def factor (m : ℕ) : ℝ := 2 ^ (m - 2) * 4 ^ (power m - 2)

theorem factor_pos (m : ℕ) : 0 < factor m := by
  unfold factor
  positivity

private theorem growth {m : ℕ} (hm : 2 ≤ m) :
    2 ≤ power m ∧ power (m + 1) = 2 * power m ∧
      factor (m + 1) = 2 * factor m * 4 ^ power m := by
  have hp : 2 ≤ power m := by
    unfold power
    exact (show 2 = (2 : ℕ) ^ 1 by norm_num).trans_le
      (pow_le_pow_right₀ (by decide) (by omega))
  have he : power (m + 1) = 2 * power m := by
    unfold power
    rw [show m + 1 - 1 = m - 1 + 1 by omega, pow_succ, mul_comm]
  refine ⟨hp, he, ?_⟩
  rw [factor, factor, he, show m + 1 - 2 = m - 2 + 1 by omega, pow_succ,
    show 2 * power m - 2 = power m - 2 + power m by omega, pow_add]
  ring

variable {A : Finset ℂ} {b : ℂ}

/-- At every tap the same bound holds, uniformly over all weight functions. -/
theorem control (hb : b ∈ A) : Control A b (power A.card) (factor A.card) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain h | h := (show 1 ≤ A.card from Finset.card_pos.mpr ⟨b, hb⟩).eq_or_lt
    · have hA : A = {b} := (Finset.card_eq_one.mp h.symm).elim fun x hx ↦ by
        rw [show b = x from Finset.mem_singleton.mp (hx ▸ hb), hx]
      subst A
      intro w c M ε hc hm he x
      simpa [mask, power, factor] using he (x + b)
    obtain ⟨a, ha, hab⟩ := Finset.exists_mem_ne h b
    have hb' := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    obtain h₂ | h₂ := (show 2 ≤ A.card by omega).eq_or_lt
    · have hA : A = {b, a} := by
        apply Eq.symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · simp [hab.symm, h₂.symm]
      intro w c M ε hc hm he x
      have hh := pair (u := w b) (v := w a) hab.symm hc (ε := ε) (fun z ↦ by
        simpa only [mask, hA, Finset.sum_pair hab.symm] using he z) x
      simpa [factor, power, h₂.symm] using
        hh.trans (mul_le_mul_of_nonneg_left hm ((norm_nonneg _).trans (he 0)))
    have hs : 2 ≤ (A.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨hp, he, hf⟩ := growth hs
    rw [← Finset.card_erase_add_one ha, he, hf]
    exact step hp (factor_pos _).le hab ha (ih _ (Finset.erase_ssubset ha) hb')

/-- Homogeneous power estimate from the total absolute mass and a uniform
residual. The selected tap can have any weight. -/
theorem bound (hb : b ∈ A) {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c)
    (hm : (∑' z, ‖c z‖) ≤ M) (he : ∀ z, ‖mask A w c z‖ ≤ ε) (x : ℂ) :
    ‖w b‖ * ‖c x‖ ^ power A.card ≤ factor A.card * ε * M ^ (power A.card - 1) :=
  control hb w c M ε hc hm he x

/-- Any finite mask with at least one nonzero weight is injective on summable inputs. -/
theorem cancel (hb : b ∈ A) {w c : ℂ → ℂ} (hw : w b ≠ 0)
    (hc : Summable c) (he : ∀ z, mask A w c z = 0) (x : ℂ) : c x = 0 := by
  by_contra hx
  have h := bound (w := w) hb hc le_rfl (ε := 0) (fun z ↦ by simp [he]) x
  rw [mul_zero, zero_mul] at h
  exact h.not_gt (mul_pos (norm_pos_iff.mpr hw) (pow_pos (norm_pos_iff.mpr hx) _))

/-- Zero padding allows any known finite superset of an unweighted mask. -/
theorem unweighted {U : Finset ℂ} (ha : A.Nonempty) (hu : A ⊆ U) {c : ℂ → ℂ}
    {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖∑ a ∈ A, c (z - a)‖ ≤ ε) (x : ℂ) :
    ‖c x‖ ^ power U.card ≤ factor U.card * ε * M ^ (power U.card - 1) := by
  classical
  obtain ⟨b, hb⟩ := ha
  let w (a : ℂ) : ℂ := if a ∈ A then 1 else 0
  have h (z) : mask U w c z = ∑ a ∈ A, c (z - a) := by
    unfold mask
    rw [← Finset.sum_subset hu (f := fun a ↦ w a * c (z - a))
      (fun a _ h ↦ by simp [w, h])]
    exact Finset.sum_congr rfl fun a h ↦ by simp [w, h]
  simpa only [w, ite_eq_left hb, norm_one, one_mul] using
    bound (w := w) (hu hb) hc hm (ε := ε) (fun z ↦ by rw [h]; exact he z) x

end TDCSG.Walls.MaskPower
