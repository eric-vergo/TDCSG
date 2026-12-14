/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusSeries

/-!
# Exact joint capacity of the signed square in nine slots

One unknown signed word acts in parallel on all nine slots. The
logical columns can be arbitrary complex superpositions. The action
label keeps the entire action up to a common scalar.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

/-- Every nine-slot extension contains at least 6300 free strings. -/
theorem nine_free (B : Erasure) (x : Slots 9) (ψ : Frequency B) :
    6300 ≤ (freeSector B x ψ).card := by
  obtain ⟨r, hr⟩ := Census.phase_bijective.surjective (Census.extended B x ψ)
  have hc := Census.nine_counts (r := r) hr
  split at hc <;> omega

/-- Exact projective joint capacity, with no census assumption. -/
theorem projective_nine : IsGreatest {b | Achievable projective 9 b} 52 :=
  projective_optimum (nine_free projective Nine.origin)

/-- Restrict a readout to any injectively relabelled family of columns. -/
theorem Readout.reindex {I K : Type*} {k : ℕ} {B : Erasure} {J : I → Space (Slots k)}
    (h : Readout B J) (e : K ↪ I) : Readout B (J ∘ e) := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨c, h1, h2, fun u v i j ↦ ?_⟩
  simpa only [Function.comp_apply, e.injective.eq_iff] using h3 u v (e i) (e j)

/-- All finite logical alphabets up to the sharp bound, with all matrix-unit tests. -/
theorem projective_nine_iff (I : Type*) [Fintype I] :
    (∃ J : I → Space (Slots 9), Readout projective J) ↔ Fintype.card I ≤ 52 := by
  classical
  constructor
  · rintro ⟨J, h⟩
    exact Nine.upper h
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card I ≤ Fintype.card (Fin 52) by simpa using h)
    obtain ⟨J, hJ⟩ := projective_nine.1
    exact ⟨_, hJ.reindex e⟩

/-- Five complete qubits and the projective label on the same nine slots. -/
theorem projective_five_qubits :
    ∃ J : (Fin 5 → Fin 2) → Space (Slots 9), Readout projective J := by
  rw [projective_nine_iff, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  decide

private theorem head_frequency (u s : Site) : ∃ φ : Frequency projective, ∀ d : diagonal,
    root (d.val u) = root (d.val s) * φ (d : Residual projective) := by
  obtain ⟨φ, hφ⟩ := Census.exists_projective_frequency (fun _ : Fin 1 ↦ s)
    (Census.occ (fun _ : Fin 1 ↦ u)) (by rw [Census.sum_occ])
  refine ⟨φ, fun d ↦ ?_⟩
  have he : Census.phase (Census.occ (fun _ : Fin 1 ↦ u)) d =
      extension projective (fun _ : Fin 1 ↦ s) φ d := DFunLike.congr_fun hφ d
  simpa [Census.phase_occ, extension, character] using he

/-- Every additional slot multiplies a uniform free rank bound by six. -/
theorem free_succ {k q : ℕ} (h : ∀ ψ : Frequency projective,
    q ≤ (freeSector projective (fun _ : Fin k ↦ 0) ψ).card) (ψ : Frequency projective) :
    q * 6 ≤ (freeSector projective (fun _ : Fin (k + 1) ↦ 0) ψ).card := by
  classical
  choose φ hφ using head_frequency 0
  let x : Slots k := fun _ ↦ 0
  let S (s : Site) := freeSector projective x (φ s * ψ)
  let T := freeSector projective (fun _ : Fin (k + 1) ↦ 0) ψ
  have hc (s : Site) (v : S s) : (Fin.cons s v.val : Slots (k + 1)) ∈ T := by
    obtain ⟨hv, hf⟩ := Finset.mem_filter.mp v.property
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d ↦ ?_⟩, ?_⟩
    · have he := (Finset.mem_filter.mp hv).2 d
      simp only [character, extension, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [character, extension, x, mul_apply] at he
      rw [he, hφ s d]
      ac_rfl
    · intro p r he
      apply hf
      funext i
      simpa only [Function.comp_apply, Fin.cons_succ] using congrFun he i.succ
  let f : (Σ s, ↥(S s)) → T := fun v ↦ ⟨_, hc v.1 v.2⟩
  have hi : Function.Injective f := by
    rintro ⟨s, v⟩ ⟨r, w⟩ he
    have he' : (Fin.cons s v.val : Slots (k + 1)) = Fin.cons r w.val := congrArg Subtype.val he
    obtain ⟨rfl, h'⟩ := Fin.cons_inj.mp he'
    exact congrArg (Sigma.mk s) (Subtype.ext h')
  have he := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_sigma, Fintype.card_coe] at he
  have hu : ∑ _ : Site, q = q * 6 := by simp [Site, mul_comm]
  rw [← hu]
  exact (Finset.sum_le_sum fun s _ ↦ h (φ s * ψ)).trans he

/-- A uniform achievable dimension at all longer block lengths. -/
theorem projective_growth (n : ℕ) :
    Achievable projective (9 + n) (6300 * 6 ^ n / 120) := by
  have h (m : ℕ) (ψ : Frequency projective) :
      6300 * 6 ^ m ≤ (freeSector projective (fun _ : Fin (9 + m) ↦ 0) ψ).card := by
    induction m generalizing ψ with
    | zero => simpa using nine_free projective (fun _ : Fin 9 ↦ 0) ψ
    | succ m ih =>
      rw [pow_succ, ← mul_assoc]
      exact free_succ ih ψ
  exact (projective_iff_free (fun _ : Fin (9 + n) ↦ 0) _).mpr fun ψ ↦
    (Nat.mul_div_le _ _).trans (h _ ψ)

/-- Exact threshold for identifying the entire projective action in parallel. -/
theorem projective_identification (k : ℕ) : Achievable projective k 1 ↔ 9 ≤ k := by
  constructor
  · exact fun h ↦ by_contra fun hk ↦ Census.no_short (by omega) h
  · intro hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    apply (achievable_iff_le _ _ _).mpr
    apply le_trans _ ((achievable_iff_le _ _ _).mp (projective_growth n))
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 120)).mpr
      ((by decide : 1 * 120 ≤ 6300).trans (Nat.le_mul_of_pos_right _ (by positivity)))

end TDCSG.Physics.ActionReadout.Square
