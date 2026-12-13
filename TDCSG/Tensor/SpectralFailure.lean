/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SpectralSum

/-!
# Integrated log rank violates the sum rule

Place the endpoints of two adjacent wires at 0, 1 and 2. Pad each summand in
its own blocks. The two summands have disjoint rank profiles on nontrivial
threshold cuts, but their sum has rank `q + 1` on every such cut.
-/

@[expose] public section

open Real Function

namespace TDCSG.Tensor

noncomputable section

variable {K : Type*} [Field K] {P : Type} [Fintype P]
  {D E : P → Type} [∀ p, Fintype (D p)] [∀ p, Fintype (E p)]

/-- Even two terms on a line can violate the spectral sum bound. -/
def LineFailure (K : Type*) [Field K] (q : ℕ) : Prop :=
  ∃ (z : Fin 3 → ℂ) (D : Fin 3 → Type) (_ : ∀ p, Fintype (D p))
    (A B : (∀ p, D p) → K),
    delta (Finset.univ.image z) = 2 ∧
    cutValue z A = logb 2 q ∧ cutValue z B = logb 2 q ∧
    cutValue z (A + B) = 2 * logb 2 (q + 1 : ℝ) ∧
    max (cutValue z A) (cutValue z B) + delta (Finset.univ.image z) <
      cutValue z (A + B)

open Classical in
theorem logRank_trivial (T : (∀ p, D p) → K) (U : Set P) (h : ¬ (U.Nonempty ∧ Uᶜ.Nonempty)) :
    logRank T U = 0 := by
  have hr : (flatten T U).rank ≤ 1 := by
    by_cases hu : U.Nonempty
    · have : IsEmpty ↥Uᶜ := ⟨fun x ↦ h ⟨hu,x,x.2⟩⟩
      simpa using (flatten T U).rank_le_card_width
    · have : IsEmpty U := ⟨fun x ↦ hu ⟨x,x.2⟩⟩
      simpa using (flatten T U).rank_le_card_height
  unfold logRank
  interval_cases (flatten T U).rank <;> simp

open Classical in
theorem logRank_directSum (T : (∀ p, D p) → K) (V : (∀ p, E p) → K) (U : Set P) :
    logRank (directSum T V) U =
      if U.Nonempty ∧ Uᶜ.Nonempty then logb 2 ((flatten T U).rank + (flatten V U).rank : ℝ)
        else 0 := by
  split
  next h =>
    have : Nonempty U := h.1.to_subtype
    have : Nonempty ↥Uᶜ := h.2.to_subtype
    rw [logRank, rank_directSum, Nat.cast_add]
  next h => exact logRank_trivial _ _ h

omit [Fintype P] [∀ p, Fintype (D p)] [∀ p, Fintype (E p)] in
theorem directSum_add [Nonempty P] (T : (∀ p, D p) → K) (V : (∀ p, E p) → K) :
    directSum T (0 : (∀ p, E p) → K) + directSum (0 : (∀ p, D p) → K) V = directSum T V := by
  funext x
  by_cases hx : ∃ a, tag a = x
  · obtain ⟨a,rfl⟩ := hx
    simp only [Pi.add_apply, directSum, tag_injective.extend_apply]
    cases a <;> simp
  · simp [directSum, extend_apply' _ _ _ hx]

theorem cutValue_pad (z : P → ℂ) (T : (∀ p, D p) → K) (V : (∀ p, E p) → K) :
    cutValue z (directSum T (0 : (∀ p, E p) → K)) = cutValue z T ∧
    cutValue z (directSum (0 : (∀ p, D p) → K) V) = cutValue z V := by
  classical
  have h (U : Set P) : logRank (directSum T (0 : (∀ p, E p) → K)) U = logRank T U ∧
      logRank (directSum (0 : (∀ p, D p) → K) V) U = logRank V U := by
    have he : flatten (0 : (∀ p, E p) → K) U = 0 := rfl
    have hd : flatten (0 : (∀ p, D p) → K) U = 0 := rfl
    rw [logRank_directSum, logRank_directSum, he, hd]
    by_cases hu : U.Nonempty ∧ Uᶜ.Nonempty
    · simp [hu, logRank]
    · simp [hu, logRank_trivial _ _ hu]
  simp_rw [cutValue, fun U ↦ (h U).1, fun U ↦ (h U).2]
  exact ⟨trivial,trivial⟩

theorem cutValue_label (K : Type*) [Field K] (z : P → ℂ) (s : Finset P) {q : ℕ} (hq : 0 < q) :
    cutValue z (label K s q) = delta (s.image z) * logb 2 q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let : ∀ b : Bool, Nonempty (Fin (if b then q else 1)) := by
    intro b
    cases b
    · exact ⟨⟨0, Nat.zero_lt_one⟩⟩
    · exact ⟨⟨0, hq⟩⟩
  let a (p : P) := @decide (p ∈ (s : Set P)) (Classical.propDecidable _)
  rw [label, cutValue_shared (z := z) (p := a) K (fun b ↦ Fin (if b then q else 1)),
    Fintype.sum_bool]
  simp [sites, a]

namespace Line

private def z : Fin 3 → ℂ := ![0,1,2]

private theorem span : delta (Finset.univ.image z) = 2 := by
  have he : Finset.univ.image z = {0,1,2} := by
    ext x
    simp [Fin.exists_fin_succ, z, eq_comm]
  have hw : width {0,1,2} = width {0,2} := by
    funext t
    simp only [width, Finset.insert_nonempty, ↓reduceDIte, proj, Finset.sup'_insert,
      Complex.zero_re, zero_mul, Complex.zero_im, add_zero, Finset.singleton_nonempty,
      Complex.one_re, one_mul, Complex.one_im, Finset.sup'_singleton, Complex.re_ofNat,
      Complex.im_ofNat, Finset.inf'_insert, Finset.inf'_singleton]
    rcases le_total (cos t) 0 with h|h <;> grind
  rw [he, delta, hw]
  change delta {0,2} = 2
  simp

private theorem partition (t h : ℝ) (U : Set (Fin 3)) (hu : U = above z t h)
    (hn : U.Nonempty ∧ Uᶜ.Nonempty) :
    (0 ∈ U ↔ 1 ∈ U) ↔ ¬(1 ∈ U ↔ 2 ∈ U) := by
  subst U
  simp [Set.Nonempty, Fin.exists_fin_succ, above, proj, z] at hn ⊢
  grind

open Classical in
private theorem value_sum (K : Type*) [Field K] {q : ℕ} (hq : 0 < q) :
    cutValue z (directSum (label K {0,1} q) (label K {1,2} q)) =
      2 * logb 2 (q + 1 : ℝ) := by
  have he (t h : ℝ) :
      logRank (directSum (label K {0,1} q) (label K {1,2} q)) (above z t h) =
        logRank (label K (Finset.univ : Finset (Fin 3)) (q + 1)) (above z t h) := by
    let U := above z t h
    rw [logRank_directSum]
    split
    next hn =>
      have hp := partition t h U rfl hn
      have hs : (∃ p ∈ (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)), p ∈ U) ∧
          (∃ p ∈ (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)), p ∉ U) := by
        simpa [Set.Nonempty] using hn
      rw [logRank, rank_label K _ U hq, rank_label K _ U hq,
        rank_label K _ U (Nat.succ_pos q), ite_eq_left hs]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_and_right, exists_or,
        exists_eq_left]
      congr 1
      split_ifs <;> push_cast <;> grind
    next hn => exact (logRank_trivial _ _ hn).symm
  simp_rw [cutValue, he]
  rw [← cutValue, cutValue_label _ _ _ (Nat.succ_pos q), span, Nat.cast_succ]

private theorem gap {q : ℕ} (hq : 1 < q) :
    logb 2 q + 2 < 2 * logb 2 (q + 1 : ℝ) := by
  have hx : (1 : ℝ) < q := by exact_mod_cast hq
  have h := Real.logb_lt_logb (b := 2) (by norm_num)
    (show (0 : ℝ) < q * (2 * 2) by positivity)
    (show (q : ℝ) * (2 * 2) < (q + 1) * (q + 1) by nlinarith [sq_pos_of_pos (sub_pos.mpr hx)])
  rw [logb_mul (by positivity) (by positivity), logb_mul (by norm_num) (by norm_num),
    logb_mul (by positivity) (by positivity), logb_self_eq_one (by norm_num)] at h
  linarith

end Line

open Line in
/-- Two adjacent wires violate the integrated sum rule for every nontrivial alphabet. -/
theorem lineFailure (K : Type*) [Field K] {q : ℕ} (hq : 1 < q) : LineFailure K q := by
  have hq' := Nat.zero_lt_of_lt hq
  let A := label K (P := Fin 3) {0,1} q
  let B := label K (P := Fin 3) {1,2} q
  have ha : cutValue z A = logb 2 q := by
    have he := cutValue_label K z {0,1} hq'
    rw [Finset.coe_insert, Finset.coe_singleton] at he
    rw [he]
    simp [z]
  have hb : cutValue z B = logb 2 q := by
    have he := cutValue_label K z {1,2} hq'
    rw [Finset.coe_insert, Finset.coe_singleton] at he
    rw [he]
    simp [z, dist_eq_norm, show (1 : ℂ) - 2 = -1 by norm_num]
  obtain ⟨hA,hB⟩ := cutValue_pad z A B
  refine ⟨z, _, _, _, _, span, hA.trans ha, hB.trans hb, ?_⟩
  rw [directSum_add, hA, hB, ha, hb, max_self, span]
  have he : cutValue z (directSum A B) = 2 * logb 2 (q + 1 : ℝ) := by
    exact value_sum K hq'
  rw [he]
  exact ⟨rfl, gap hq⟩

end

end TDCSG.Tensor
