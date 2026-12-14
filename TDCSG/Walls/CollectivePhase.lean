/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.CollectivePhaseWords

/-!
# Sharp binary dimension with a known erasure and collective monomial errors

For `n + 1 = 2 * t` ordered registers with `2 ≤ t`, the largest logical dimension is
`n.choose t`. The balanced complement code reaches this bound with a single
matrix-unit recovery for each erased position.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace TDCSG.Five.CollectivePhase

variable {n t : ℕ} {A B : ℂ}

/-- One surviving word per column. Its amplitude has a phase determined by
the error and lost bit alone. -/
theorem code_pairing (hn : n + 1 = 2 * t) (i : Fin (n + 1)) (b d : Bool)
    (A B : ℂ) (g h : Error) (k l : Fin (n.choose t)) (F : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) :
    pairing (code n t) i b d A B g h k l F =
      (2 : ℂ)⁻¹ * (conj (g.phase n (t - b.toNat) : ℂ) * (h.phase n (t - d.toNat) : ℂ) *
        F (erasureRead (erasureSyndrome A B g.perm b) (survivor i false k))
          (erasureRead (erasureSyndrome A B h.perm d) (survivor i false l))) := by
  simp only [pairing, code_slice, apply_ite (conj : ℂ →+* ℂ), map_zero, ite_mul, mul_ite,
    zero_mul, mul_zero, conj_erasureCoefficient_mul, sum_ite_eq', mem_univ, ite_true,
    weight_survivor hn, output_survivor]

/-- Different lost bits, permutations and phases may occur on the two
sides of every overlap. -/
theorem code_kl (hn : n + 1 = 2 * t) (ht : 2 ≤ t) (hAB : A ≠ B) :
    KL A B (code n t) := by
  classical
  intro i b d g h
  refine ⟨if erasureSyndrome A B g.perm b = erasureSyndrome A B h.perm d then
    (2 : ℂ)⁻¹ * (conj (g.phase n (t - b.toNat) : ℂ) * (h.phase n (t - d.toNat) : ℂ))
    else 0, fun k l ↦ ?_⟩
  rw [code_pairing hn]
  simp only [collision, read_survivor_iff hn ht i (erasureSyndrome_distinct hAB g.perm b)
    (erasureSyndrome_distinct hAB h.perm d)]
  by_cases he : k = l <;> simp [he, mul_ite]

/-- A single decoder for each known erasure recovers every logical matrix
unit for every pair of input sites and every choice of conditional errors. -/
theorem code_recovers (hn : n + 1 = 2 * t) (ht : 2 ≤ t) : Recovers (code n t) := by
  classical
  intro i
  let S := {s : ℂ × ℂ // s.1 ≠ s.2}
  let encode (p : Fin (n.choose t) × S) := erasureRead p.2.val (survivor i false p.1)
  have hi : Function.Injective encode := by
    rintro ⟨k, s⟩ ⟨l, u⟩ he
    obtain ⟨hkl, hsu⟩ := (read_survivor_iff hn ht i s.property u.property k l).mp he
    exact Prod.ext hkl (Subtype.ext hsu)
  let recover := erasureTraceOuter (erasureSurvivorDecoder encode)
  refine ⟨recover, fun A B hAB g k l j j' ↦ ?_⟩
  calc
    _ = ∑ _ : Bool, (2 : ℂ)⁻¹ * (if k = j ∧ l = j' then 1 else 0) := by
      apply sum_congr rfl
      intro b _
      rw [code_pairing hn, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one, one_mul]
      let s : S := ⟨_, erasureSyndrome_distinct hAB (g b).perm b⟩
      change (2 : ℂ)⁻¹ * recover (encode (k, s)) (encode (l, s)) j j' = _
      simp only [recover, erasureTraceOuter, erasureSurvivorDecoder_encode hi, eq_self, true_and]
    _ = _ := by
      by_cases he : k = j ∧ l = j' <;> norm_num [he, Fintype.sum_bool]

/-- Sharp dimension for arbitrary complex amplitudes at a fixed binary alphabet. -/
theorem isGreatest_dimensions (hn : n + 1 = 2 * t) (ht : 2 ≤ t) (hAB : A ≠ B) :
    IsGreatest (dimensions n A B) (n.choose t) := by
  refine ⟨⟨code n t, code_isometry n t, code_kl hn ht hAB⟩, ?_⟩
  rintro K ⟨V, hv, h⟩
  rw [← Nat.choose_symm (show t ≤ n by omega), show n - t = n / 2 by omega]
  exact h.le_middle hAB hv

/-- The same dimension expressed by counting all balanced words and dividing by two. -/
theorem choose_eq_half (hn : n + 1 = 2 * t) : n.choose t = (2 * t).choose t / 2 := by
  cases t with
  | zero => omega
  | succ t =>
    rw [← hn, Nat.choose_succ_succ]
    have he : n.choose t = n.choose (t + 1) := by
      rw [← Nat.choose_symm (show t + 1 ≤ n by omega), show n - (t + 1) = t by omega]
    rw [he, ← two_mul, Nat.mul_div_cancel_left _ (by decide)]

theorem four_registers (hAB : A ≠ B) : IsGreatest (dimensions 3 A B) 3 :=
  isGreatest_dimensions (t := 2) rfl le_rfl hAB

theorem six_registers (hAB : A ≠ B) : IsGreatest (dimensions 5 A B) 10 :=
  isGreatest_dimensions (t := 3) rfl (by decide) hAB

end TDCSG.Five.CollectivePhase
