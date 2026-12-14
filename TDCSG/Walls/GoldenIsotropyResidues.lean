/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenIsotropyBasic

/-!
# Two finite residue computations on integer pentagonal labels

At a half-turn return one may shift the five parities or complement all
of them. At a fifth-turn return the residue is the coordinate sum modulo
five up to sign.
-/

@[expose] public section

open TDCSG.CriticalRadius

namespace TDCSG.Supercritical.GoldenIsotropy

open GoldenBridge Five Five.Label

local notation "G" => AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)

variable {v w : ℂ}

private theorem constant_of_zero (a : Label) (h : proj a = 0) : a = fun _ ↦ a 0 := by
  funext i
  have he : (fun k ↦ a (k + i) : Label) = a := by
    apply eq_of_weight_proj (weight_shift a i)
    rw [← proj_mul_conj_dir, h, zero_mul]
  simpa only [zero_add] using congrFun he 0

private theorem proj_constant (m : ℤ) : proj (fun _ ↦ m : Label) = 0 := by
  rw [proj_apply, ← Finset.mul_sum, Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir],
    show 1 + zeta + dir 2 + dir 3 + dir 4 = 0 from one_add_zeta_add, mul_zero]

private theorem proj_mem (a : Label) :
    proj a ∈ G ↔ ∃ c : Fin 2, ∀ k, a k % 2 = (c.val : ℤ) := by
  rw [mem_iff_twice_proj]
  constructor
  · rintro ⟨b, h⟩
    have hc := constant_of_zero (a - (b + b)) (by rw [map_sub, map_add, h]; ring)
    refine ⟨⟨(a 0 % 2).toNat, by omega⟩, fun k ↦ ?_⟩
    have he := congrFun hc k
    simp only [Pi.sub_apply, Pi.add_apply] at he
    dsimp
    omega
  · rintro ⟨c, h⟩
    let b : Label := fun k ↦ a k / 2
    have he : a = b + b + (fun _ ↦ (c.val : ℤ) : Label) := by
      funext k
      simp only [Pi.add_apply, b]
      have := h k
      omega
    exact ⟨b, by rw [he, map_add, map_add, proj_constant]; ring⟩

private theorem turn_mod (b : Label) (i : ℕ) (k : Fin 5) :
    turn^[i] b k % 2 = b (k + i • (2 : Fin 5)) % 2 := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', turn, succ_nsmul', ← add_assoc]
    have := ih (k + 2)
    omega

/-- Rotation of half-turn residues permits arbitrary cyclic shifts and a common bit flip. -/
theorem parity_iff (a b : Label) :
    (∃ i : ℕ, proj a - η ^ i * proj b ∈ G) ↔
      ∃ j : Fin 5, ∃ c : Fin 2, ∀ k, (a k - b (k + j)) % 2 = (c.val : ℤ) := by
  simp only [← proj_turn_iterate, ← map_sub, proj_mem, Pi.sub_apply]
  constructor
  · rintro ⟨i, c, h⟩
    refine ⟨i • (2 : Fin 5), c, fun k ↦ ?_⟩
    have := h k
    have := turn_mod b i k
    omega
  · rintro ⟨j, c, h⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin 5, i.val • (2 : Fin 5) = j := by
      fin_cases j <;> decide
    refine ⟨i.val, c, fun k ↦ ?_⟩
    have he := turn_mod b i.val k
    rw [hi] at he
    have := h k
    omega

private theorem weight_turn (a : Label) : weight (turn a) = -weight a := by
  change weight (-(fun k ↦ a (k + 2) : Label)) = _
  rw [map_neg, weight_shift]

/-- The quotient by 1 + η is detected by the label weight modulo five. -/
theorem weight_iff (a : Label) :
    (∃ b, proj a = (1 + η) * proj b) ↔ weight a % 5 = 0 := by
  constructor
  · rintro ⟨b, h⟩
    have he := constant_of_zero (a - (b + turn b))
      (by rw [map_sub, map_add, proj_turn, h]; ring)
    have hw := congrArg weight he
    rw [map_sub, map_add, weight_turn, add_neg_cancel, sub_zero] at hw
    generalize (a - (b + turn b)) 0 = m at hw
    rw [weight_apply (fun _ ↦ m : Label), Fin.sum_univ_five] at hw
    omega
  · intro h
    let m := weight a / 5
    let c : Label := a - fun _ ↦ m
    have hw : weight c = 0 := by
      rw [show c = a - (fun _ ↦ m : Label) by rfl, map_sub, weight_apply (fun _ ↦ m : Label),
        Fin.sum_univ_five]
      dsimp [m]
      omega
    rw [weight_apply, Fin.sum_univ_five] at hw
    let b : Label := ![0, c 1 + c 3, -c 0, c 3, -c 0 - c 2]
    have he : c = b + turn b := by
      funext i
      fin_cases i <;> norm_num [turn, b, Fin.reduceAdd]
      omega
    have hp : proj c = proj a := by rw [show c = a - (fun _ ↦ m : Label) by rfl, map_sub,
      proj_constant, sub_zero]
    exact ⟨b, by rw [← hp, he, map_add, proj_turn, add_mul, one_mul]⟩

/-- The zero weight class corresponds to the translation coset of the right centre. -/
theorem zero_iff_weight {a : Label} (ha : (1 + η) * v = 2 * proj a) :
    v ∈ G ↔ weight a % 5 = 0 := by
  rw [mem_iff_twice_proj, ← weight_iff]
  refine exists_congr fun b ↦ ?_
  rw [← mul_right_inj' one_add_ne_zero, ha, mul_left_comm,
    mul_right_inj' (by norm_num : (2 : ℂ) ≠ 0)]

/-- Rotation identifies opposite residues of the weight. -/
theorem sign_iff {a b : Label} (ha : (1 + η) * v = 2 * proj a)
    (hb : (1 + η) * w = 2 * proj b) :
    (∃ i : ℕ, v - η ^ i * w ∈ G) ↔
      (weight a - weight b) % 5 = 0 ∨ (weight a + weight b) % 5 = 0 := by
  have he (i : ℕ) : (1 + η) * (v - η ^ i * w) = 2 * proj (a - turn^[i] b) := by
    rw [map_sub, proj_turn_iterate, mul_sub, ha, mul_left_comm (1 + η), hb]
    ring
  simp only [fun i ↦ zero_iff_weight (he i), map_sub]
  constructor
  · rintro ⟨i, h⟩
    have hw : weight (turn^[i] b) = weight b ∨ weight (turn^[i] b) = -weight b := by
      clear h
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', weight_turn]
        omega
    omega
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, by simpa only [Function.iterate_one, weight_turn, sub_neg_eq_add]⟩

/-- A common half-turn and fifth-turn residue belongs to the translation module. -/
theorem mem_of_both (h₂ : ∃ a, v = proj a) (h₅ : (1 + η) * v ∈ G) : v ∈ G := by
  obtain ⟨b, rfl⟩ := h₂
  obtain ⟨a, ha⟩ := mem_iff_twice_proj.mp h₅
  have h := (weight_iff (a + a)).mp ⟨b, by rw [map_add, ha, two_mul]⟩
  rw [map_add] at h
  rw [zero_iff_weight ha]
  omega

end TDCSG.Supercritical.GoldenIsotropy
