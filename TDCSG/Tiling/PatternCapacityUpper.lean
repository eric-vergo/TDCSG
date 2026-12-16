/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternCapacityBasic

/-! # Antipodal rigidity and the cycle bound -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.PatternCapacity

variable {m : ℕ} {L : Type} [DecidableEq L] {V : L → (Fin m → Bool) → ℂ}

private theorem self_mul (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private theorem equal_forms [Nontrivial L] (x y : L → ℂ)
    (h : Scalar fun i j ↦ conj (x i) * x j - conj (y i) * y j) :
    ∀ i j, conj (x i) * x j = conj (y i) * y j := by
  obtain ⟨c, hc⟩ := h
  have diag (i : L) : ((Complex.normSq (x i) - Complex.normSq (y i) : ℝ) : ℂ) = c := by
    simpa only [self_mul, Complex.ofReal_sub, ite_true] using hc i i
  have off (i j : L) (hij : i ≠ j) : conj (x i) * x j = conj (y i) * y j :=
    sub_eq_zero.mp (by simpa [hij] using hc i j)
  intro i j
  by_cases hij : i = j
  · subst j
    obtain ⟨k, hk⟩ := exists_ne i
    have he := Complex.ofReal_injective ((diag i).trans (diag k).symm)
    have hp := congrArg Complex.normSq (off k i hk)
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_conj] at hp
    rw [self_mul, self_mul]
    rw [Complex.ofReal_inj]
    rcases lt_trichotomy (Complex.normSq (x i)) (Complex.normSq (y i)) with hlt | h | hgt
    · have hxy : Complex.normSq (x k) < Complex.normSq (y k) := by linarith
      exact ((mul_lt_mul' hxy.le hlt (Complex.normSq_nonneg _)
        ((Complex.normSq_nonneg _).trans_lt hxy)).ne hp).elim
    · exact h
    · have hyx : Complex.normSq (y k) < Complex.normSq (x k) := by linarith
      exact ((mul_lt_mul' hyx.le hgt (Complex.normSq_nonneg _)
        ((Complex.normSq_nonneg _).trans_lt hyx)).ne hp.symm).elim
  exact off i j hij

omit [DecidableEq L] in
private theorem phase (x y : L → ℂ)
    (h : ∀ i j, conj (x i) * x j = conj (y i) * y j) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ y = z • x := by
  by_cases hx : x = 0
  · refine ⟨1, norm_one, ?_⟩
    funext i
    have hi := h i i
    simp [hx, self_mul] at hi
    simpa [hx] using hi.symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have he := h i i
  rw [self_mul, self_mul, Complex.ofReal_inj, ← Complex.sq_norm, ← Complex.sq_norm] at he
  have hn : ‖x i‖ = ‖y i‖ := by nlinarith [norm_nonneg (x i), norm_nonneg (y i)]
  have hy : y i ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hi)
  refine ⟨conj (x i) / conj (y i), by simp [hn, hy], ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by simp [hy])]
  exact (mul_comm _ _).trans (h i j).symm

/-- The two vectors of amplitudes in a complementary pair agree up to phase,
even if some columns or all columns vanish on the pair. -/
theorem Supported.antipodal [Nontrivial L] (h : Supported V) (hd : ∀ t, Detects V {t})
    (t : Fin m) (b : Bool) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (fun i ↦ V i (cut m t.val (!b))) =
      z • (fun i ↦ V i (cut m t.val b)) := by
  have hf := equal_forms (fun i ↦ V i (cut m t.val false))
    (fun i ↦ V i (cut m t.val true)) (h.difference hd t)
  apply phase
  cases b
  · exact hf
  · exact fun i j ↦ (hf i j).symm

/-- If the second summand has right factor `x`, scalarity forces the first
right factor into the same line whenever `x` is nonzero. -/
private theorem adjacent_line (x y u : L → ℂ) (hx : x ≠ 0)
    (h : Scalar fun i j ↦ conj (x i) * y j + u i * x j) :
    ∃ z : ℂ, y = z • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  obtain ⟨c, hc⟩ := h
  refine ⟨y i / x i, ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  by_cases hij : i = j
  · rw [hij]
  have hne : conj (x i) * x i + conj (x j) * x j ≠ 0 := by
    rw [self_mul, self_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hi) (Complex.normSq_nonneg _)).ne'
  apply mul_left_cancel₀ hne
  have a := hc i i
  have b := hc j j
  have d := hc i j
  have e := hc j i
  simp only [hij, Ne.symm hij, ite_false, ite_true] at a b d e
  linear_combination (x i)^2 * d - (x j)^2 * e + x i * x j * (b - a)

/-- Amplitudes on the first row of an antipodal pair. -/
def amplitudes (V : L → (Fin m → Bool) → ℂ) (t : Fin m) (i : L) : ℂ :=
  V i (cut m t.val false)

/-- Next antipodal class in the cycle, including the seam. -/
def step (t : Fin m) : Fin m :=
  ⟨if t.val + 1 < m then t.val + 1 else 0, by split <;> omega⟩

/-- Each nonzero run in the cycle lies in a single line. -/
theorem Supported.adjacent [Nontrivial L] (h : Supported V) (hm : 2 ≤ m)
    (hd : ∀ t, Detects V {t}) (t : Fin m) (ht : amplitudes V t ≠ 0) :
    ∃ z : ℂ, amplitudes V (step t) = z • amplitudes V t := by
  obtain ⟨z, -, hz⟩ := h.antipodal hd t false
  obtain ⟨c, hc⟩ := detects_iff.mp (hd t) (fun _ ↦ false) (fun _ ↦ true)
  have hl : Scalar fun i j ↦
      conj (amplitudes V t i) * V j (cut m (t.val + 1) false) +
      conj (V i (cut m (t.val + 1) true)) * z * amplitudes V t j := by
    refine ⟨c, fun i j ↦ ?_⟩
    rw [← hc, h.raising hm]
    have he : V j (cut m t.val true) = z * amplitudes V t j := congrFun hz j
    rw [he, ← mul_assoc]
    rfl
  obtain ⟨a, ha⟩ := adjacent_line _ (fun i ↦ V i (cut m (t.val + 1) false))
    (fun i ↦ conj (V i (cut m (t.val + 1) true)) * z) ht hl
  by_cases he : t.val + 1 < m
  · refine ⟨a, ?_⟩
    rw [show (step t) = ⟨t.val + 1, he⟩ by simp [step, he]]
    exact ha
  have hw : (step t).val = 0 := by simp [step, he]
  obtain ⟨b, -, hb⟩ := h.antipodal hd (step t) true
  have hx : (fun i ↦ V i (cut m (step t).val true)) = a • amplitudes V t := by
    rw [show t.val + 1 = m by omega, cut_end] at ha
    rwa [hw]
  rw [hx, smul_smul] at hb
  exact ⟨_, hb⟩

/-- The first rows span the logical coordinate space by orthonormality and antipodal pairing. -/
theorem Supported.span_all [Finite L] [Nontrivial L] (h : Supported V) (hc : IsCode V)
    (hd : ∀ t, Detects V {t}) : Submodule.span ℂ (Set.range (amplitudes V)) = ⊤ := by
  let := Fintype.ofFinite L
  let S := Submodule.span ℂ (Set.range (amplitudes V))
  have mem (w : Fin m → Bool) : (fun i ↦ V i w) ∈ S := by
    by_cases hw : ∃ i, V i w ≠ 0
    · obtain ⟨i, hi⟩ := hw
      obtain ⟨r, rfl⟩ := h i _ hi
      obtain ⟨t, b, he⟩ := row_cut r
      rw [he]
      have ht : amplitudes V t ∈ S := Submodule.subset_span (Set.mem_range_self _)
      cases b
      · exact ht
      · obtain ⟨z, -, hz⟩ := h.antipodal hd t false
        exact hz.symm ▸ S.smul_mem z ht
    push Not at hw
    rw [show (fun i ↦ V i w) = 0 by exact funext hw]
    exact S.zero_mem
  have basis (i : L) : ket i ∈ S := by
    have he : ket i = ∑ w, conj (V i w) • (fun j ↦ V j w) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket]
      simpa only [overlap, eq_comm (a := i)] using (hc i j).symm
    rw [he]
    exact S.sum_mem fun w _ ↦ S.smul_mem _ (mem w)
  apply Submodule.eq_top_iff'.mpr
  intro x
  have he : x = ∑ i, x i • ket i := by
    funext j
    simp [ket]
  rw [he]
  exact S.sum_mem fun i _ ↦ S.smul_mem _ (basis i)

/-- A family of independent amplitude vectors occupies disjoint two-site arcs
of the class cycle. -/
theorem Supported.disjoint [Nontrivial L] (h : Supported V) (hm : 2 ≤ m)
    (hd : ∀ t, Detects V {t}) {ι : Type} {f : ι → Fin m}
    (hf : LinearIndependent ℂ (amplitudes V ∘ f)) (i j : ι) : step (f i) ≠ f j := by
  intro he
  have hij : i ≠ j := by
    rintro rfl
    have he' := congrArg Fin.val he
    simp only [step] at he'
    split at he' <;> omega
  obtain ⟨z, hz⟩ := h.adjacent hm hd (f i) (hf.ne_zero i)
  rw [he] at hz
  have hl := (LinearIndepOn.pair_iff _ hij).mp (hf.linearIndepOn _) z (-1) (by
    simp only [Function.comp_apply, hz, neg_smul, one_smul, add_neg_cancel])
  exact neg_ne_zero.mpr one_ne_zero hl.2

/-- The span of the supported amplitude rows has a basis on pairwise nonadjacent
classes. Assigning each chosen class and its successor to it costs two classes. -/
theorem Supported.card_le [Fintype L] (h : Supported V) (hm : 2 ≤ m)
    (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) : Fintype.card L ≤ m / 2 := by
  by_cases hn : 1 < Fintype.card L
  · have := Fintype.one_lt_card_iff_nontrivial.mp hn
    have hd := fun t ↦ (hr t).detects
    obtain ⟨ι, f, hf, he, hl⟩ := exists_linearIndependent' ℂ (amplitudes V)
    have := Finite.of_injective f hf
    let := Fintype.ofFinite ι
    have hdim : Fintype.card L ≤ Fintype.card ι := by
      have hle := finrank_range_le_card (R := ℂ) (amplitudes V ∘ f)
      rw [Set.finrank, he, h.span_all hc hd] at hle
      simpa using hle
    have hs := h.disjoint hm hd hl
    let g : ι × Bool → Fin m := fun p ↦ if p.2 then step (f p.1) else f p.1
    have hg : Function.Injective g := by
      rintro ⟨i, a⟩ ⟨j, b⟩ hij
      cases a <;> cases b <;>
        simp only [g, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq, and_true] at hij ⊢
      · exact hf hij
      · exact (hs j i hij.symm).elim
      · exact (hs i j hij).elim
      · apply hf
        apply Fin.ext
        have he' := congrArg Fin.val hij
        simp only [step] at he'
        split_ifs at he' <;> omega
    have hb := Fintype.card_le_of_injective g hg
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hb
    omega
  omega

end TDCSG.Tiling.PatternCapacity
