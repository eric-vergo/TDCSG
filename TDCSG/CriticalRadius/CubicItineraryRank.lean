/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicRankField

/-!
# Rank on every subsequence of a marked orbit

The second increment replaces the first on reaching a perfect square.
The marks are taken modulo one before embedding on a physical segment.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicItinerary

open Set Submodule CubicRank

variable {N : ℕ} {a : ℝ} {p v : ℂ}

/-- Unwrapped coordinate after `n` choices. -/
def lift (a : ℝ) (n : ℕ) : ℝ := n * a + n.sqrt * (a ^ 2 - a)

/-- The marked points on the segment from `p` to `p + v`. -/
def mark (a : ℝ) (p v : ℂ) (n : ℕ) : ℂ := p + Int.fract (lift a n) • v

/-- Displacements between successive selected marks, ignoring the initial prefix. -/
def jumps (x : ℕ → ℂ) (f : ℕ → ℕ) : Set ℂ := range fun i ↦ x (f (i + 1)) - x (f i)

/-- Every infinite subsequence has rational displacement rank three. -/
def Full (x : ℕ → ℂ) : Prop :=
  Function.Injective x ∧ ∀ f, StrictMono f → Module.finrank ℚ (span ℚ (jumps x f)) = 3

theorem Full.no_pair {x : ℕ → ℂ} (h : Full x) {f : ℕ → ℕ} (hf : StrictMono f) (d e : ℂ) :
    ¬ jumps x f ⊆ {d, e} := by
  classical
  intro hs
  let : Module.Finite ℚ (span ℚ ({d, e} : Set ℂ)) := Module.Finite.span_of_finite ℚ (by simp)
  have hle := (Submodule.finrank_mono (span_mono (R := ℚ) hs)).trans
    (finrank_span_le_ncard _ (by simp))
  rw [h.2 f hf] at hle
  exact (by decide : ¬ 3 ≤ 2) (hle.trans (by simpa using Set.ncard_insert_le d ({e} : Set ℂ)))

private theorem growth {b c : ℝ} {f : ℕ → ℕ} (hf : StrictMono f)
    (h : ∀ i, |(f i : ℝ) * a + (f i).sqrt * b| ≤ c) : a = 0 ∧ b = 0 := by
  have large (x : ℝ) : ∃ i, x < ((f i).sqrt : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt x
    exact ⟨m * m, hm.trans_le (by exact_mod_cast Nat.le_sqrt.mpr (hf.id_le (m * m)))⟩
  have hc := (abs_nonneg _).trans (h 0)
  have ha : a = 0 := by
    by_contra hn
    have hp := abs_pos.mpr hn
    obtain ⟨i, hi⟩ := large (max 1 ((c + |b|) / |a|))
    obtain ⟨hi₁, hi₂⟩ := max_lt_iff.mp hi
    let t : ℝ := (f i).sqrt
    have ht : 0 < t := one_pos.trans hi₁
    have hle : t * t ≤ f i := by unfold t; exact_mod_cast Nat.sqrt_le (f i)
    have hb := abs_sub ((f i : ℝ) * a + t * b) (t * b)
    rw [add_sub_cancel_right, abs_mul, Nat.abs_cast, abs_mul t,
      abs_of_pos ht] at hb
    have hl : t * (c + |b|) < t * t * |a| := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hi₂) ht
    have hu : |(f i : ℝ) * a + t * b| ≤ c := h i
    linarith [mul_le_mul_of_nonneg_right hle hp.le, mul_le_mul_of_nonneg_right hi₁.le hc]
  refine ⟨ha, ?_⟩
  by_contra hn
  obtain ⟨i, hi⟩ := large (c / |b|)
  have hu := h i
  rw [ha, mul_zero, zero_add, abs_mul, Nat.abs_cast] at hu
  exact ((div_lt_iff₀ (abs_pos.mpr hn)).mp hi).not_ge hu

private def basisSet (a : ℝ) (v : ℂ) : Set ℂ := {v, a • v, (a ^ 2 - a) • v}

private theorem rank (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (hk : (a : ℂ) ∈ cyclotomicField N) (hv : v ≠ 0) :
    Module.finrank ℚ (span ℚ (basisSet a v)) = 3 := by
  let L := LinearMap.mulRight ℚ v
  have hi : Function.Injective L := mul_left_injective₀ hv
  have hr : Module.finrank ℚ (realField N).toSubmodule = 3 := finrank_realField hN hd
  rw [← hr, ((realField N).toSubmodule.equivMapOfInjective L hi).finrank_eq,
    realField_eq_span hN hd ha hk, map_span]
  have he : L '' ({1, (a : ℂ), (a : ℂ) ^ 2} : Set ℂ) = {v, a • v, (a ^ 2) • v} := by
    simp [L, Complex.real_smul]
  rw [he]
  apply congrArg (fun V : Submodule ℚ ℂ ↦ Module.finrank ℚ V)
  unfold basisSet
  apply le_antisymm <;> apply span_le.mpr <;> rintro _ (rfl | rfl | rfl)
  · exact subset_span (by simp)
  · exact subset_span (by simp)
  · rw [sub_smul]
    exact sub_mem (subset_span (by simp)) (subset_span (by simp))
  · exact subset_span (by simp)
  · exact subset_span (by simp)
  · rw [show a ^ 2 = (a ^ 2 - a) + a by ring, add_smul]
    exact add_mem (subset_span (by simp)) (subset_span (by simp))

private theorem expand (a : ℝ) (p v : ℂ) (i : ℕ) :
    mark a p v i = p + (i • (a • v) + i.sqrt • ((a ^ 2 - a) • v) - ⌊lift a i⌋ • v) := by
  rw [mark, Int.fract, sub_smul, lift, add_smul, mul_smul, mul_smul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]

private theorem injective (hr : Module.finrank ℚ (span ℚ (basisSet a v)) = 3) (p : ℂ) :
    Function.Injective (mark a p v) := by
  let y : Fin 3 → ℂ := ![v, a • v, (a ^ 2 - a) • v]
  have hy : LinearIndependent ℚ y := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      show range y = basisSet a v by ext; simp [y, basisSet]; tauto, hr]
  intro i j he
  rw [expand, expand, add_right_inj] at he
  let g : Fin 3 → ℚ := ![⌊lift a j⌋ - (⌊lift a i⌋ : ℚ), (i : ℚ) - j, (i.sqrt : ℚ) - j.sqrt]
  have hz : ∑ k, g k • y k = 0 := by
    rw [Fin.sum_univ_three]
    change (↑⌊lift a j⌋ - (⌊lift a i⌋ : ℚ)) • v + ((i : ℚ) - j) • (a • v) +
      ((i.sqrt : ℚ) - j.sqrt) • ((a ^ 2 - a) • v) = 0
    simp only [sub_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
    rw [← sub_eq_zero.mpr he]
    simp only [sub_smul]
    abel
  have h : (i : ℚ) - j = 0 := Fintype.linearIndependent_iff.mp hy g hz 1
  exact_mod_cast sub_eq_zero.mp h

private theorem annihilate {f : ℕ → ℕ} (hf : StrictMono f) (ha : Irrational a)
    (P : ℂ →ₗ[ℚ] ℚ) (hp : ∀ d ∈ jumps (mark a p v) f, P d = 0) :
    ∀ d ∈ basisSet a v, P d = 0 := by
  let c := P (mark a p v (f 0)) - P p
  have hc (i : ℕ) : P (mark a p v (f i)) - P p = c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := hp _ ⟨i, rfl⟩
      rw [map_sub, sub_eq_zero] at he
      rw [he, ih]
  let A := P (a • v)
  let B := P ((a ^ 2 - a) • v)
  let C := P v
  have bound (i : ℕ) :
      |(f i : ℝ) * ((A : ℝ) - a * C) + (f i).sqrt * ((B : ℝ) - (a ^ 2 - a) * C)| ≤
        |(c : ℝ)| + |(C : ℝ)| := by
    have he := hc i
    rw [expand, map_add, map_sub, map_add, map_nsmul, map_nsmul, map_zsmul,
      add_sub_cancel_left, nsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul] at he
    change (f i : ℚ) * A + ((f i).sqrt : ℚ) * B - ⌊lift a (f i)⌋ * C = c at he
    have he' := congrArg (fun q : ℚ ↦ (q : ℝ)) he
    push_cast at he'
    have hu : |Int.fract (lift a (f i))| ≤ 1 := by
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    convert (abs_sub (c : ℝ) (Int.fract (lift a (f i)) * C)).trans
      (add_le_add le_rfl (show |Int.fract (lift a (f i)) * C| ≤ |(C : ℝ)| by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hu)) using 2
    rw [Int.fract]
    unfold lift at *
    linarith
  obtain ⟨hA, hB⟩ := growth hf bound
  have hz : C = 0 := by
    by_contra hn
    apply ha.ne_rat (A / C)
    rw [Rat.cast_div, eq_div_iff (by exact_mod_cast hn : (C : ℝ) ≠ 0)]
    exact (sub_eq_zero.mp hA).symm
  rw [hz, Rat.cast_zero, mul_zero, sub_zero] at hA hB
  rintro _ (rfl | rfl | rfl)
  · exact hz
  · exact_mod_cast (show (A : ℝ) = 0 from hA)
  · exact_mod_cast (show (B : ℝ) = 0 from hB)

/-- Sampling can skip arbitrarily many marks at each step and still recovers the entire
rational span of the three generators. -/
theorem span_jumps (ha : Irrational a) (p v : ℂ) {f : ℕ → ℕ} (hf : StrictMono f) :
    span ℚ (jumps (mark a p v) f) = span ℚ {v, a • v, (a ^ 2 - a) • v} := by
  let S := span ℚ (basisSet a v)
  have hm (i : ℕ) : mark a p v i - p ∈ S := by
    rw [expand, add_sub_cancel_left]
    exact sub_mem (add_mem (nsmul_mem (subset_span (by simp [basisSet])) _)
      (nsmul_mem (subset_span (by simp [basisSet])) _))
      (zsmul_mem (subset_span (by simp [basisSet])) _)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa [S, basisSet] using sub_mem (hm (f (i + 1))) (hm (f i))
  let V := span ℚ (jumps (mark a p v) f)
  apply span_le.mpr
  intro d hd
  by_contra hn
  have hne : V.mkQ d ≠ 0 := by rwa [mkQ_apply, Ne, Quotient.mk_eq_zero]
  obtain ⟨L, hl⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  have hp (x) (hx : x ∈ jumps (mark a p v) f) : (L.comp V.mkQ) x = 0 := by
    rw [LinearMap.comp_apply, show V.mkQ x = 0 from
      (Quotient.mk_eq_zero _).mpr (subset_span hx), map_zero]
  exact one_ne_zero (hl.symm.trans (annihilate hf ha _ hp d hd))

/-- Real irrational slopes in sextic rotation fields have the required cubic rank. -/
theorem full (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (hk : (a : ℂ) ∈ cyclotomicField N) (hv : v ≠ 0) (p : ℂ) :
    Full (mark a p v) := by
  have hr := rank hN hd ha hk hv
  exact ⟨injective hr p, fun _ hf ↦ (congrArg (fun V : Submodule ℚ ℂ ↦ Module.finrank ℚ V)
    (span_jumps ha p v hf)).trans hr⟩

end TDCSG.CriticalRadius.Sturmian.CubicItinerary
