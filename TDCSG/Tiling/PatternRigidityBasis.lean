/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternRigidityParity

/-! # Logical basis changes and arbitrary phases on the two alternating supports -/

@[expose] public noncomputable section

open scoped ComplexConjugate Matrix
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis
open TDCSG.Tiling.PatternCapacity

namespace TDCSG.Tiling.PatternRigidity

variable {m : ℕ}

variable {L : Type} [Fintype L] [DecidableEq L]
    {V : L → (Fin m → Bool) → ℂ} {U : Matrix L L ℂ}

/-- Mix the logical columns by right multiplication. -/
def mix (V : L → (Fin m → Bool) → ℂ) (U : Matrix L L ℂ)
    (j : L) (w : Fin m → Bool) : ℂ := ∑ i, V i w * U i j

private def mat {X : Type} (v : L → X → ℂ) : Matrix X L ℂ := Matrix.of fun x i ↦ v i x

omit [Fintype L] in
private theorem isCode_mat : IsCode V ↔ (mat V)ᴴ * mat V = 1 := by
  constructor
  · intro h
    exact Matrix.ext fun i j ↦ h i j
  · intro h i j
    exact congrArg (fun M : Matrix L L ℂ ↦ M i j) h

/-- For an isometry, the mixed columns are isometric exactly for a unitary matrix. -/
theorem mix_isCode_iff (h : IsCode V) : IsCode (mix V U) ↔ Uᴴ * U = 1 := by
  rw [isCode_mat, show mat (mix V U) = mat V * U from rfl,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat V)ᴴ,
    isCode_mat.mp h, Matrix.one_mul]

omit [Fintype L] in
private theorem scalar_mat (M : Matrix L L ℂ) : Scalar M ↔ ∃ c : ℂ, M = c • 1 := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, Matrix.ext fun i j ↦ by simp [hc, Matrix.one_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun i j ↦ by simp [Matrix.one_apply]⟩

private theorem scalar_conj (hU : Uᴴ * U = 1) (M : Matrix L L ℂ) :
    Scalar (Uᴴ * M * U) ↔ Scalar M := by
  rw [scalar_mat, scalar_mat]
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have e := congrArg (fun A ↦ U * A * Uᴴ) hc
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul,
      Matrix.mul_assoc, hU', Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, hU'] at e
    exact e
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]⟩

omit [DecidableEq L] in
/-- The full erased matrix in the supplied basis. -/
theorem gram_mix (V : L → (Fin m → Bool) → ℂ) (U : Matrix L L ℂ)
    (s : Finset (Fin m)) (e f : s → Bool) :
    Matrix.of (unitGram (mix V U) s e f) = Uᴴ * Matrix.of (unitGram V s e f) * U := by
  let M := fun a : s → Bool ↦ mat (fun i ↦ branch V s i a)
  change (M e * U)ᴴ * (M f * U) = Uᴴ * ((M e)ᴴ * M f) * U
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem mix_detects_iff (hU : Uᴴ * U = 1) (s : Finset (Fin m)) :
    Detects (mix V U) s ↔ Detects V s := by
  rw [detects_iff, detects_iff]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro f
  change Scalar (Matrix.of (unitGram (mix V U) s e f)) ↔
    Scalar (Matrix.of (unitGram V s e f))
  rw [gram_mix, scalar_conj hU]

/-- The cut positions of parity `p`. -/
def pos (p : Fin 2) (i : Fin (m / 2)) : Fin m := ⟨2 * i.val + p.val, by omega⟩

/-- A complementary pair in the chosen parity. -/
def pair (p : Fin 2) (i : Fin (m / 2)) (b : Bool) := cut m (pos p i).val b

/-- Balanced coefficients with a freely chosen relative phase. -/
def coeff (z : ℂ) (b : Bool) : ℂ := if b then z * uniform Bool else uniform Bool

/-- One complementary pair per logical letter. -/
def cat (p : Fin 2) (z : Fin (m / 2) → ℂ) (i : Fin (m / 2)) (w : Fin m → Bool) : ℂ :=
  if w = pair p i false then coeff (z i) false else
    if w = pair p i true then coeff (z i) true else 0

variable {p : Fin 2} {z : Fin (m / 2) → ℂ} {i j : Fin (m / 2)} {a b : Bool}

theorem pair_inj (h : pair p i a = pair p j b) : i = j ∧ a = b := by
  unfold pair at h
  rw [cut_row, cut_row, (row_injective m).eq_iff, Fin.ext_iff] at h
  simp only [pos] at h
  cases a <;> cases b <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem cat_pair (p : Fin 2) (z : Fin (m / 2) → ℂ) (i j : Fin (m / 2)) (b : Bool) :
    cat p z i (pair p j b) = if j = i then coeff (z i) b else 0 := by
  by_cases h : j = i
  · subst j
    have hn : pair p i true ≠ pair p i false := fun e ↦ Ne.symm Bool.false_ne_true (pair_inj e).2
    cases b <;> simp [cat, hn]
  have hn (a : Bool) : pair p j b ≠ pair p i a := fun e ↦ h (pair_inj e).1
  simp [cat, hn, h]

theorem coeff_half {c : ℂ} (hc : ‖c‖ = 1) (b : Bool) :
    conj (coeff c b) * coeff c b = 1 / 2 := by
  have hu : conj (uniform Bool) * uniform Bool = 1 / 2 := by
    have e := uniform_normalized Bool
    norm_num at e
    linear_combination e / 2
  cases b
  · exact hu
  simp only [coeff, ite_true, map_mul]
  rw [mul_mul_mul_comm, hu, mul_comm (conj c), Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  simp

theorem cat_isCode (p : Fin 2) (hz : ∀ i, ‖z i‖ = 1) : IsCode (cat p z) := by
  intro i j
  have hn : pair p i false ≠ pair p i true := fun e ↦ Bool.false_ne_true (pair_inj e).2
  rw [overlap, ← Finset.sum_subset (Finset.subset_univ {pair p i false, pair p i true}),
    Finset.sum_pair hn]
  · by_cases h : i = j
    · subst j
      simp only [cat_pair, ite_true, coeff_half (hz i)]
      ring
    simp [cat_pair, h]
  intro w _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  simp [cat, hw]

theorem cat_supported (p : Fin 2) (z : Fin (m / 2) → ℂ) : Supported (cat p z) := by
  intro i w hw
  by_cases e : w = pair p i false
  · exact ⟨_, (cut_row (pos p i) false).symm.trans e.symm⟩
  by_cases f : w = pair p i true
  · exact ⟨_, (cut_row (pos p i) true).symm.trans f.symm⟩
  simp [cat, e, f] at hw

omit [DecidableEq L] in
theorem mix_supported (h : Supported V) (U : Matrix L L ℂ) : Supported (mix V U) := by
  intro j w hw
  by_contra hn
  have he (i : L) : V i w = 0 := by_contra fun hi ↦ hn (h i w hi)
  simp [mix, he] at hw

theorem mix_pair (p : Fin 2) (z : Fin (m / 2) → ℂ)
    (U : Matrix (Fin (m / 2)) (Fin (m / 2)) ℂ) (i j : Fin (m / 2)) (b : Bool) :
    mix (cat p z) U j (pair p i b) = coeff (z i) b * U i j := by
  simp [mix, cat_pair, ite_mul]

private theorem cut_pair_parity {t : Fin m} (h : cut m t.val a = pair p i b) :
    t.val % 2 = p.val := by
  unfold pair at h
  rw [cut_row, cut_row, (row_injective m).eq_iff, Fin.ext_iff] at h
  simp only [pos] at h
  cases a <;> cases b <;> simp at h <;> omega

/-- Every optimal isometry factors through the complementary pairs on one parity. -/
theorem factor {W : Fin (m / 2) → (Fin m → Bool) → ℂ}
    (hm : 4 ≤ m) (he : m % 2 = 0) (hc : IsCode W) (hs : Supported W)
    (hr : ∀ t, Recoverable W {t}) :
    ∃ (p : Fin 2) (z : Fin (m / 2) → ℂ) (U : Matrix (Fin (m / 2)) (Fin (m / 2)) ℂ),
      (∀ i, ‖z i‖ = 1) ∧ Uᴴ * U = 1 ∧ W = mix (cat p z) U := by
  have : Nontrivial (Fin (m / 2)) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  obtain ⟨p, hp⟩ := parity hm he hc hs hr
  have hd := fun t ↦ (hr t).detects
  choose z hz ez using fun i : Fin (m / 2) ↦ hs.antipodal hd (pos p i) false
  let U := Matrix.of fun i j ↦ W j (pair p i false) / uniform Bool
  have hu : uniform Bool ≠ 0 := by
    intro e
    have h := uniform_normalized Bool
    simp [e] at h
  have eq : W = mix (cat p z) U := by
    funext j w
    by_cases hw : ∃ r, row (m := m) r = w
    · obtain ⟨r, rfl⟩ := hw
      obtain ⟨t, b, ht⟩ := row_cut r
      rw [ht]
      by_cases ht' : t.val % 2 = p.val
      · let i : Fin (m / 2) := ⟨t.val / 2, by omega⟩
        have hi : t = pos p i := Fin.ext (by dsimp [pos, i]; omega)
        rw [hi]
        change W j (pair p i b) = mix _ _ j (pair p i b)
        rw [mix_pair]
        have ej : W j (pair p i true) = z i * W j (pair p i false) := congrFun (ez i) j
        cases b <;> simp [coeff, ej, U, mul_assoc, mul_div_cancel₀ _ hu]
      have hz' : amplitudes W t = 0 := by_contra fun hne ↦ ht' ((hp t).mp hne)
      have hv : W j (cut m t.val b) = 0 := by
        cases b
        · exact congrFun hz' j
        obtain ⟨c, -, ec⟩ := hs.antipodal hd t false
        exact (congrFun ec j).trans (by
          change c * amplitudes W t j = 0
          simp [hz'])
      have hn (i : Fin (m / 2)) (a : Bool) : cut m t.val b ≠ pair p i a :=
        fun h ↦ ht' (cut_pair_parity h)
      simp [hv, mix, cat, hn]
    have h₁ : W j w = 0 := by_contra fun e ↦ hw (hs j w e)
    have h₂ : mix (cat p z) U j w = 0 :=
      by_contra fun e ↦ hw (mix_supported (cat_supported p z) U j w e)
    exact h₁.trans h₂.symm
  exact ⟨p, z, U, hz, (mix_isCode_iff (cat_isCode p hz)).mp (eq ▸ hc), eq⟩

end TDCSG.Tiling.PatternRigidity
