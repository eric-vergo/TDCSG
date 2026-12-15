/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.ExceptionalReading
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Prescribed ratios of Euler totients under refinement

One can refine two levels beyond any finite cutoff while imposing any positive rational ratio
of their totients. The same construction gives simultaneous ratios for a finite family.
-/

@[expose] public section

namespace TDCSG.Continuation.DegreeBalance

open ExceptionalReading

private theorem prime_with_cofactor {F d Q : ℕ} (hF : 0 < F) (hd : 0 < d) (hQ : 0 < Q)
    (hc : (1 + F * d).Coprime Q) (C : ℕ) :
    ∃ p H : ℕ, p.Prime ∧ C < p ∧ 0 < H ∧ H < p ∧
      p - 1 = F * d * H ∧ H.Coprime (F * Q) := by
  let A := F * d
  let D := F * Q
  have hA : 0 < A := Nat.mul_pos hF hd
  have hD : 0 < D := Nat.mul_pos hF hQ
  have hcA : (1 + A).Coprime A := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  have hcD : (1 + A).Coprime D := (hcA.of_dvd_right (dvd_mul_right F d)).mul_right hc
  obtain ⟨p, hp, hp', hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max C (1 + A))
    (Nat.mul_pos hA hD).ne' (hcA.mul_right hcD)
  have hap := (le_max_right C (1 + A)).trans_lt hp
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hap.le).mp hmod.symm
  have he : p - 1 = A * (1 + D * t) := calc
    p - 1 = A + A * D * t := by omega
    _ = A * (1 + D * t) := by ring
  have hle := Nat.le_mul_of_pos_left (1 + D * t) hA
  exact ⟨p, 1 + D * t, hp', (le_max_left _ _).trans_lt hp, by positivity, by omega, he,
    by
      rw [mul_comm D t]
      exact (Nat.coprime_add_mul_right_left 1 D t).mpr (Nat.coprime_one_left _)⟩

private theorem prime_coprime_of_lt {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n < p) :
    p.Coprime n :=
  hp.coprime_iff_not_dvd.mpr fun hd ↦ (Nat.le_of_dvd hn hd).not_gt h

/-- Every positive rational number is a ratio of totients of integers coprime to `B!`. -/
theorem factors {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (B : ℕ) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ (u * v).Coprime B.factorial ∧
      x * u.totient = y * v.totient := by
  let F := B.factorial
  have hF : 0 < F := Nat.factorial_pos B
  obtain ⟨p, H, hp, hp', hH, hHp, he₁, hHF⟩ :=
    prime_with_cofactor hF hy Nat.one_pos (Nat.coprime_one_right _) (max F (1 + F * x))
  have hpF := prime_coprime_of_lt hp hF ((le_max_left _ _).trans_lt hp')
  have hc := (prime_coprime_of_lt hp (show 0 < 1 + F * x by positivity)
    ((le_max_right _ _).trans_lt hp')).symm
  obtain ⟨q, K, hq, hpq, hK, hKq, he₂, hKFp⟩ := prime_with_cofactor hF hx hp.pos hc p
  have hHF : H.Coprime F := by simpa only [mul_one] using hHF
  obtain ⟨hKF, hKp⟩ := Nat.coprime_mul_iff_right.mp hKFp
  have hqF := prime_coprime_of_lt hq hF (((le_max_left _ _).trans_lt hp').trans hpq)
  have hpHK := (prime_coprime_of_lt hp hH hHp).mul_right hKp.symm
  have hqHK := (prime_coprime_of_lt hq hH (hHp.trans hpq)).mul_right
    (prime_coprime_of_lt hq hK hKq)
  have hHKF := hHF.mul_left hKF
  refine ⟨p * (K * (H * K)), q * (H * (H * K)),
    Nat.mul_pos hp.pos (Nat.mul_pos hK (Nat.mul_pos hH hK)),
    Nat.mul_pos hq.pos (Nat.mul_pos hH (Nat.mul_pos hH hK)),
    (hpF.mul_left (hKF.mul_left hHKF)).mul_left (hqF.mul_left (hHF.mul_left hHKF)), ?_⟩
  rw [Nat.totient_mul ((hpHK.of_dvd_right (dvd_mul_left K H)).mul_right hpHK),
    Nat.totient_mul ((hqHK.of_dvd_right (dvd_mul_right H K)).mul_right hqHK),
    Nat.totient_mul_of_dvd (dvd_mul_left K H), Nat.totient_mul_of_dvd (dvd_mul_right H K),
    Nat.totient_prime hp, Nat.totient_prime hq, he₁, he₂]
  ring

private theorem refine_mul {a d B C : ℕ} (ha : 0 < a) (hd : 0 < d) (hB : B ≤ C)
    (haC : a ≤ C) (hc : d.Coprime C.factorial) :
    Refines B a (a * d) ∧ (a * d).totient = a.totient * d.totient :=
  ⟨⟨d, rfl, hd, fun _ hi hi' ↦ hc.symm.of_dvd_left (Nat.dvd_factorial hi (hi'.trans hB))⟩,
    Nat.totient_mul (hc.symm.of_dvd_left (Nat.dvd_factorial ha haC))⟩

/-- Refine both positive levels while imposing a scaled totient equality. -/
theorem refines_ratio {a b X Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hX : 0 < X) (hY : 0 < Y)
    (B : ℕ) : ∃ N M : ℕ, Refines B a N ∧ Refines B b M ∧ X * N.totient = Y * M.totient := by
  let C := max B (max a b)
  obtain ⟨u, v, hu, hv, hc, he⟩ := factors (Nat.mul_pos hX (Nat.totient_pos.mpr ha))
    (Nat.mul_pos hY (Nat.totient_pos.mpr hb)) C
  obtain ⟨huC, hvC⟩ := Nat.coprime_mul_iff_left.mp hc
  obtain ⟨huR, huT⟩ := refine_mul ha hu (le_max_left B (max a b))
    ((le_max_left a b).trans (le_max_right B _)) huC
  obtain ⟨hvR, hvT⟩ := refine_mul hb hv (le_max_left B (max a b))
    ((le_max_right a b).trans (le_max_right B _)) hvC
  refine ⟨a * u, b * v, huR, hvR, ?_⟩
  rwa [huT, hvT, ← mul_assoc, ← mul_assoc]

private theorem refines_finset {ι : Type*} (s : Finset ι) (a X : ι → ℕ) (B D : ℕ)
    (ha : ∀ i, 0 < a i) (hX : ∀ i, 0 < X i) :
    ∃ N : ι → ℕ, ∃ T : ℕ, D < T ∧ ∀ i ∈ s, 0 < N i ∧ Refines B (a i) (N i) ∧
      X i * (N i).totient = T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a, D + 1, by omega, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨N, T, hDT, hN⟩ := ih
    let C := B + a i + ∑ j ∈ s, N j
    obtain ⟨u, v, hu, hv, hc, he⟩ := factors (D.zero_le.trans_lt hDT)
      (Nat.mul_pos (hX i) (Nat.totient_pos.mpr (ha i))) C
    obtain ⟨huC, hvC⟩ := Nat.coprime_mul_iff_left.mp hc
    have hBC : B ≤ C := by unfold C; omega
    refine ⟨fun j ↦ if j = i then a i * v else N j * u, T * u.totient,
      hDT.trans_le (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hu)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [ite_true, eq_self]
      obtain ⟨hr, ht⟩ := refine_mul (ha j) hv hBC (by unfold C; omega) hvC
      exact ⟨Nat.mul_pos (ha j) hv, hr, by rwa [ht, ← mul_assoc, eq_comm]⟩
    · simp only [ne_of_mem_of_not_mem hj hi, ite_false]
      obtain ⟨hn, hr, ht⟩ := hN j hj
      have hle : N j ≤ ∑ l ∈ s, N l := Finset.single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) hj
      obtain ⟨hr', ht'⟩ := refine_mul hn hu hBC (by unfold C; omega) huC
      exact ⟨Nat.mul_pos hn hu, hr.trans hr', by rw [ht', ← mul_assoc, ht]⟩

/-- A finite family of positive levels realizes all prescribed scaled totient equalities
with an arbitrarily large common value, retaining every divisibility test through `B`. -/
theorem refines_family {ι : Type*} [Finite ι] (a X : ι → ℕ) (B D : ℕ)
    (ha : ∀ i, 0 < a i) (hX : ∀ i, 0 < X i) :
    ∃ N : ι → ℕ, ∃ T : ℕ, D < T ∧ ∀ i, Refines B (a i) (N i) ∧ X i * (N i).totient = T := by
  let := Fintype.ofFinite ι
  obtain ⟨N, T, hT, hN⟩ := refines_finset Finset.univ a X B D ha hX
  exact ⟨N, T, hT, fun i ↦ (hN i (Finset.mem_univ i)).2⟩

end TDCSG.Continuation.DegreeBalance
