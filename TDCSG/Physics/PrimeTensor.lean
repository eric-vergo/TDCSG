/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimeTensorPair
public import TDCSG.Physics.BlindSpectrumMatrix

/-!
# Rank-one cuts and geometric Fourier bands

A nontrivial rank-one cut of a Hermitian prime circulant is equivalent to
a geometric progression on the nonzero bands after multiplication by a unit.
The diagonal stays free.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.PrimeTensor

open Finset Matrix
open scoped ComplexConjugate

variable {n : ℕ} [Fact n.Prime] {F : ZMod n → ℂ} {a : ZMod n}

/-- The off-diagonal bands in cyclic order of step `a`. -/
def Geometric (F : ZMod n → ℂ) (a : ZMod n) (b c : ℂ) : Prop :=
  a ≠ 0 ∧ ‖b‖ = 1 ∧ c ≠ 0 ∧ c * b ^ n = conj c ∧
    ∀ k : ZMod n, k ≠ 0 → F (k * a) = c * b ^ k.val

private theorem reflect (hF : ∀ i, F (-i) = conj (F i)) {i : ZMod n}
    (hi : i ∉ ({0, a} : Finset (ZMod n))) :
    a - i ∉ ({0, a} : Finset (ZMod n)) ∧
      F (a - i) = conj (F (i - a)) ∧ F (a - i - a) = conj (F i) := by
  simp only [mem_insert, mem_singleton, not_or] at hi ⊢
  exact ⟨⟨sub_ne_zero.mpr (Ne.symm hi.2), by simpa using hi.1⟩,
    by simpa using hF (i - a), by simpa using hF i⟩

/-- The two columns are nonzero and proportional by a phase. -/
theorem phase_of_pair (hF : ∀ i, F (-i) = conj (F i))
    (hr : (cut (circ F) {0, a}).rank = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∀ i ∉ ({0, a} : Finset (ZMod n)), F i = b * F (i - a) := by
  let M := cut (circ F) {0, a}
  have hn : ∃ i ∉ ({0, a} : Finset (ZMod n)), F (i - a) ≠ 0 := by
    by_contra! h
    have he : M = 0 := by
      ext i j
      have hi := mem_compl.mp i.property
      change F (i.val - j.val) = 0
      rcases mem_insert.mp j.property with hj | hj
      · rw [hj, sub_zero]
        obtain ⟨ht, _, _⟩ := reflect hF hi
        simpa [hF] using h _ ht
      · rw [mem_singleton.mp hj]
        exact h _ hi
    change M.rank = 1 at hr
    rw [he, rank_zero] at hr
    contradiction
  obtain ⟨i, hi, hne⟩ := hn
  let u : ↥({0, a} : Finset (ZMod n)) := ⟨a, by simp⟩
  let v : ↥({0, a} : Finset (ZMod n)) := ⟨0, by simp⟩
  have hu : M.col u ≠ 0 := fun e => hne (congrFun e ⟨i, mem_compl.mpr hi⟩)
  have hm (j) : M.col j ∈ Submodule.span ℂ (Set.range M.col) :=
    Submodule.subset_span (Set.mem_range_self _)
  have hv := hm v
  rw [eq_span_singleton_of_mem_of_finrank_eq_one
    ((rank_eq_finrank_span_cols M).symm.trans hr) (hm u) hu] at hv
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hv
  have step (k) (hk : k ∉ ({0, a} : Finset (ZMod n))) : F k = b * F (k - a) := by
    have he : F (k - 0) = b * F (k - a) := congrFun hb.symm ⟨k, mem_compl.mpr hk⟩
    simpa using he
  refine ⟨b, ?_, step⟩
  obtain ⟨ht, h₁, h₂⟩ := reflect hF hi
  have he := step _ ht
  rw [h₁, h₂, step i hi, map_mul, ← mul_assoc] at he
  have hb' : b * conj b = 1 := mul_right_cancel₀ (show conj (F (i - a)) ≠ 0 from
    (by simpa using hne)) (he.symm.trans (one_mul _).symm)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hb'
  have hsq : ‖b‖ ^ 2 = 1 := by exact_mod_cast hb'
  nlinarith [norm_nonneg b]

private theorem nat_ne_zero {k : ℕ} (hk : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := by
  rw [← ZMod.val_ne_zero, ZMod.val_natCast_of_lt hkn]
  exact hk.ne'

/-- Classify the nonzero bands from one pair of columns. -/
theorem geometric_of_pair (hF : ∀ i, F (-i) = conj (F i)) (ha : a ≠ 0)
    (hr : (cut (circ F) {0, a}).rank = 1) : ∃ b c, Geometric F a b c := by
  obtain ⟨b, hb, step⟩ := phase_of_pair hF hr
  have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by simp [hb])
  let c := F a / b
  have hnat (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : F (k * a) = c * b ^ k := by
    induction k, hk using Nat.le_induction with
    | base => simp [c, div_mul_cancel₀ _ hb']
    | succ m hm ih =>
      have he : ((m + 1 : ℕ) : ZMod n) * a ∉ ({0, a} : Finset (ZMod n)) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨mul_ne_zero (nat_ne_zero (by omega) hkn) ha, ?_⟩
        rw [Nat.cast_add_one, add_mul, one_mul]
        exact fun h => mul_ne_zero (nat_ne_zero (by omega : 0 < m) (by omega)) ha
          (add_right_cancel (h.trans (zero_add _).symm))
      rw [step _ he, Nat.cast_add_one, add_mul, one_mul, add_sub_cancel_right,
        ih (by omega), pow_succ]
      ring
  have hform (k : ZMod n) (hk : k ≠ 0) : F (k * a) = c * b ^ k.val := by
    simpa using hnat k.val (Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)) k.val_lt
  refine ⟨b, c, ha, hb, ?_, ?_, hform⟩
  · obtain ⟨k, hk, hfk⟩ := nonzero_band hr
    have he := hform (k / a) (div_ne_zero hk ha)
    rw [div_mul_cancel₀ _ ha] at he
    intro hc
    exact hfk (by rw [he, hc, zero_mul])
  · have hn : 1 < n := (Fact.out : n.Prime).one_lt
    have he := hnat (n - 1) (by omega) (by omega)
    rw [Nat.cast_sub hn.le, ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_mul, hF] at he
    have h₁ := hnat 1 le_rfl hn
    rw [Nat.cast_one, one_mul, pow_one] at h₁
    rw [h₁, map_mul, ← Complex.inv_eq_conj hb] at he
    calc
      c * b ^ n = c * b ^ (n - 1) * b := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn.le]
      _ = conj c := by rw [← he, inv_mul_cancel_right₀ hb']

variable {b c : ℂ}

private theorem lower (h : Geometric F a b c) {i j : ZMod n} (hij : (j / a).val < (i / a).val) :
    F (i - j) = b ^ (i / a).val * c * (b ^ (j / a).val)⁻¹ := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by simp [h.2.1])
  let m := (i / a).val - (j / a).val
  have hm : m < n := lt_of_le_of_lt (Nat.sub_le ..) (i / a).val_lt
  have he := h.2.2.2.2 (m : ZMod n) (nat_ne_zero (Nat.sub_pos_of_lt hij) hm)
  rw [ZMod.val_natCast_of_lt hm, show (m : ZMod n) = i / a - j / a by
    simp [m, Nat.cast_sub hij.le], sub_mul, div_mul_cancel₀ _ h.1, div_mul_cancel₀ _ h.1] at he
  rw [he, show (i / a).val = m + (j / a).val from (Nat.sub_add_cancel hij.le).symm,
    pow_add]
  field_simp

open BlindSpectrum in
/-- Diagonal conjugation exposes the two constant strict triangles. -/
theorem Geometric.triangle_eq (h : Geometric F a b c) (hF : ∀ i, F (-i) = conj (F i)) :
    circ F = weight (fun i => b ^ (i / a).val) (fun i => (b ^ (i / a).val)⁻¹)
      ((triangle (F 0) c (conj c)).submatrix (fun i => (i / a).val) (fun i => (i / a).val)) := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by simp [h.2.1])
  ext i j
  simp only [weight, circ, submatrix_apply, triangle]
  rcases lt_trichotomy (j / a).val (i / a).val with hlt | he | hlt
  · rw [ite_eq_right hlt.ne', ite_eq_left hlt]
    exact lower h hlt
  · have hji := (div_left_inj₀ h.1).mp (ZMod.val_injective n he)
    subst j
    simp only [sub_self, ite_true]
    field_simp
  · rw [ite_eq_right hlt.ne, ite_eq_right hlt.not_gt, ← neg_sub j i, hF, lower h hlt,
      map_mul, map_mul, map_inv₀, map_pow, map_pow, ← Complex.inv_eq_conj h.2.1,
      inv_pow, inv_pow, inv_inv]
    ring

/-- Every progression gives the predicted cut. -/
theorem Geometric.pair (h : Geometric F a b c) (hn : 4 ≤ n) :
    (cut (circ F) {0, a}).rank = 1 := by
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by simp [h.2.1])
  have ha := h.1
  let s : Finset (ZMod n) := {0, a}
  have hs : s.card = 2 := card_pair ha.symm
  have hnz : F a ≠ 0 := by
    simpa [h.2.2.1, hb] using (h.2.2.2.2 1 one_ne_zero).trans_ne
      (mul_ne_zero h.2.2.1 (pow_ne_zero _ hb))
  have hp := cut_pos (s := s) ⟨a, ha, hnz⟩ (by omega) (by rw [card_compl, ZMod.card]; omega)
  have hlt (i : ↥(sᶜ : Finset (ZMod n))) (j : s) : (j.val / a).val < (i.val / a).val := by
    have hi := mem_compl.mp i.property
    have hi₀ : (i.val / a).val ≠ 0 := by
      rw [ZMod.val_ne_zero]
      exact div_ne_zero (fun e => hi (mem_insert.mpr (.inl e))) ha
    have hi₁ : (i.val / a).val ≠ 1 := by
      intro he
      have he' := congrArg (fun k : ℕ => (k : ZMod n)) he
      simp only [ZMod.natCast_zmod_val, Nat.cast_one, div_eq_one_iff_eq ha] at he'
      exact hi (mem_insert.mpr (.inr (mem_singleton.mpr he')))
    rcases mem_insert.mp j.property with hj | hj
    · rw [hj, zero_div, ZMod.val_zero]
      omega
    · rw [mem_singleton.mp hj, div_self ha, ZMod.val_one]
      omega
  have he : cut (circ F) s = vecMulVec
      (fun i => b ^ (i.val / a).val * c) (fun j => (b ^ (j.val / a).val)⁻¹) := by
    ext i j
    exact lower h (hlt i j)
  exact (he ▸ rank_vecMulVec_le _ _ : (cut (circ F) s).rank ≤ 1).antisymm hp

/-- Criterion for any nontrivial rank-one cut of a prime Hermitian circulant. -/
theorem cut_iff (hF : ∀ i, F (-i) = conj (F i)) (hn : 4 ≤ n) :
    (∃ s, 2 ≤ s.card ∧ 2 ≤ sᶜ.card ∧ (cut (circ F) s).rank = 1) ↔
    ∃ a b c, Geometric F a b c := by
  constructor
  · rintro ⟨_, hs, hc, hr⟩
    obtain ⟨a, ha, hp⟩ := pair_of_cut hF hs hc hr
    exact ⟨a, geometric_of_pair hF ha hp⟩
  · rintro ⟨a, _, _, h⟩
    refine ⟨{0, a}, (card_pair h.1.symm).ge, ?_, h.pair hn⟩
    rw [card_compl, card_pair h.1.symm, ZMod.card]
    omega

open BlindSpectrum in
/-- Matching diagonal and triangle value imply the same spectrum under arbitrary
common diagonal weights, even for different steps and phases. -/
theorem weighted_charpoly_eq {G : ZMod n → ℂ} {d : ZMod n} {e : ℂ}
    (h : Geometric F a b c) (h' : Geometric G d e c)
    (hF : ∀ i, F (-i) = conj (F i)) (hG : ∀ i, G (-i) = conj (G i)) (h₀ : F 0 = G 0)
    (x y : ZMod n → ℂ) :
    (weight x y (circ F)).charpoly = (weight x y (circ G)).charpoly := by
  rw [h.triangle_eq hF, h'.triangle_eq hG, h₀]
  apply BlindSpectrum.weighted_charpoly_eq
  · exact fun _ _ he => (div_left_inj₀ h.1).mp (ZMod.val_injective n he)
  · exact fun _ _ he => (div_left_inj₀ h'.1).mp (ZMod.val_injective n he)
  · exact fun _ => pow_ne_zero _ (norm_ne_zero_iff.mp (by simp [h.2.1]))
  · exact fun _ => pow_ne_zero _ (norm_ne_zero_iff.mp (by simp [h'.2.1]))

end TDCSG.Physics.PrimeTensor
