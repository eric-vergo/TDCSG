/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.SpinFlipBasic

/-! # A six-word code for known loss of one qubit -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower

namespace TDCSG.Tiling.SpinFlip

/-- The width-three double occurrence walk whose switch order is `0, 1, 2, 0, 1, 2`. -/
def standardThreeSwitch : Fin 6 → Word 3 :=
  ![![false, false, false], ![true, false, false], ![true, true, false],
    ![true, true, true], ![false, true, true], ![false, false, true]]

/-- Reverse the middle bit on every row of the standard walk. -/
def sixWordTable (a : Fin 6) (t : Fin 3) : Bool :=
  standardThreeSwitch a t ^^ (t == 1)

private def phaseRoot : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private theorem phaseRoot_sq : phaseRoot ^ 2 = conj phaseRoot := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> simp [phaseRoot, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

private theorem normSq_phaseRoot : Complex.normSq phaseRoot = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [Complex.normSq_apply]
  change (-1 / 2 : ℝ) * (-1 / 2) + (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 1
  nlinarith

private def phase (t : Fin 3) : ℂ := ![1, phaseRoot, phaseRoot ^ 2] t

private theorem phase_norm (t : Fin 3) : Complex.normSq (phase t) = 1 := by
  fin_cases t <;> simp [phase, phaseRoot_sq, normSq_phaseRoot]

private theorem phase_sum : phase 0 + phase 1 + phase 2 = 0 := by
  change 1 + phaseRoot + phaseRoot ^ 2 = 0
  rw [phaseRoot_sq]
  apply Complex.ext <;> norm_num [phaseRoot, Complex.add_re, Complex.add_im]

private def q : ℂ := ((Real.sqrt 3 / 3 : ℝ) : ℂ)

private theorem q_conj : conj q = q := by
  exact Complex.conj_ofReal _

private theorem q_mul_q : q * q = 1 / 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h : (Real.sqrt 3 / 3) * (Real.sqrt 3 / 3) = (1 : ℝ) / 3 := by nlinarith
  rw [q, ← Complex.ofReal_mul, h]
  norm_num [Complex.ofReal_div]

private theorem q_ne_zero : q ≠ 0 := by
  intro h
  simpa [h] using q_mul_q

private def codeWith (p : Fin 3 → ℂ) (i : Fin 2) (w : Word 3) : ℂ :=
  if i = 0 then
    match w 0, w 1, w 2 with
    | true, false, false | false, true, false | false, false, true => q
    | _, _, _ => 0
  else
    match w 0, w 1, w 2 with
    | false, true, true => q * p 0
    | true, false, true => q * p 1
    | true, true, false => q * p 2
    | _, _, _ => 0

/-- Uniform amplitudes on the single excitations and phases `1, ω, ω²`
on their complements, where `ω = (-1 + i√3)/2`. -/
@[no_expose] def sixWordCode : Fin 2 → Word 3 → ℂ := codeWith phase

private def wordEquiv : Word 3 ≃ Bool × Bool × Bool where
  toFun w := (w 0, w 1, w 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv w := by funext t; fin_cases t <;> rfl
  right_inv p := rfl


private abbrev Survivors (t : Fin 3) := {j : Fin 3 // j ∉ ({t} : Finset _)}

private def leftSite (t : Fin 3) : Fin 3 := ![1, 0, 0] t

private def rightSite (t : Fin 3) : Fin 3 := ![2, 2, 1] t

private theorem leftSite_ne (t : Fin 3) : leftSite t ≠ t :=
  (by decide : ∀ t, leftSite t ≠ t) t

private theorem rightSite_ne (t : Fin 3) : rightSite t ≠ t :=
  (by decide : ∀ t, rightSite t ≠ t) t

private def survivorsEquiv (t : Fin 3) : Bool × Bool ≃ (Survivors t → Bool) where
  toFun p j := if j.val = leftSite t then p.1 else p.2
  invFun r := (r ⟨leftSite t, by simpa using leftSite_ne t⟩,
    r ⟨rightSite t, by simpa using rightSite_ne t⟩)
  left_inv p := by
    have h : rightSite t ≠ leftSite t :=
      (by decide : ∀ t, rightSite t ≠ leftSite t) t
    change (if leftSite t = leftSite t then p.1 else p.2,
      if rightSite t = leftSite t then p.1 else p.2) = p
    simp [h]
  right_inv r := by
    funext j
    have h : j.val = leftSite t ∨ j.val = rightSite t :=
      (by decide : ∀ (t j : Fin 3), j ≠ t → j = leftSite t ∨ j = rightSite t)
        t j.val (by simpa using j.property)
    rcases h with h | h
    · simp [h, show (⟨leftSite t, _⟩ : Survivors t) = j from Subtype.ext h.symm]
    · have h' : rightSite t ≠ leftSite t :=
        (by decide : ∀ t, rightSite t ≠ leftSite t) t
      simp [h, h', show (⟨rightSite t, _⟩ : Survivors t) = j from Subtype.ext h.symm]


private theorem branch_at (p : Fin 3 → ℂ) (t : Fin 3) (i : Fin 2) (a b c : Bool) :
    branch (codeWith p) {t} i (fun _ ↦ a) (survivorsEquiv t (b, c)) =
      codeWith p i (![![a, b, c], ![b, a, c], ![b, c, a]] t) := by
  unfold branch
  congr 1
  funext j
  fin_cases t <;> fin_cases j <;> rfl

private theorem conj_mul_phase (p : Fin 3 → ℂ) (hp : ∀ t, Complex.normSq (p t) = 1)
    (t : Fin 3) : conj (p t) * p t = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, hp, Complex.ofReal_one]

private def branchGram (p : ℂ) (i j : Fin 2) (a b : Bool) : ℂ :=
  if i = j then
    if a = b then if a = (i == 1) then 2 / 3 else 1 / 3 else 0
  else if a = (i == 1) ∧ b = (j == 1) then
    if i = 0 then -p / 3 else -conj p / 3
  else 0

set_option linter.flexible false in
private theorem gram_codeWith (p : Fin 3 → ℂ) (hp : ∀ t, Complex.normSq (p t) = 1)
    (hs : p 0 + p 1 + p 2 = 0) (t : Fin 3) (i j : Fin 2) (a b : Bool) :
    gram (codeWith p) t i j a b = branchGram (p t) i j a b := by
  unfold gram unitGram overlap
  rw [← (survivorsEquiv t).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, branch_at]
  have h₀ := conj_mul_phase p hp 0
  have h₁ := conj_mul_phase p hp 1
  have h₂ := conj_mul_phase p hp 2
  have hs' : conj (p 0) + conj (p 1) + conj (p 2) = 0 := by
    simpa only [map_add, map_zero] using congrArg (starRingEnd ℂ) hs
  have hLeaf (z w : ℂ) : conj (q * z) * (q * w) = conj z * w / 3 := by
    rw [map_mul, q_conj, mul_mul_mul_comm, q_mul_q]
    ring
  have hLeft (z : ℂ) : conj (q * z) * q = conj z / 3 := by
    simpa using hLeaf z 1
  have hRight (z : ℂ) : q * (q * z) = z / 3 := by
    simpa [q_conj] using hLeaf 1 z
  fin_cases t <;> fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [codeWith, branchGram, -map_mul, hLeaf, hLeft, hRight, h₀, h₁, h₂, q_conj, q_mul_q] <;>
    first | linear_combination hs / 3 | linear_combination hs' / 3 | ring

private theorem gram_sixWordCode (t : Fin 3) (i j : Fin 2) (a b : Bool) :
    gram sixWordCode t i j a b = branchGram (phase t) i j a b :=
  gram_codeWith phase phase_norm phase_sum t i j a b

private def lostBit (t : Fin 3) : Bool ≃ (({t} : Finset (Fin 3)) → Bool) where
  toFun a _ := a
  invFun e := e ⟨t, Finset.mem_singleton_self t⟩
  left_inv _ := rfl
  right_inv e := by
    funext j
    change e ⟨t, _⟩ = e j
    exact congrArg e (Subtype.ext (Finset.mem_singleton.mp j.property).symm)

/-- The six-word encoder has orthonormal columns. -/
theorem sixWordCode_isCode : IsCode sixWordCode := by
  intro i j
  have h := sum_unitGram sixWordCode {0} i j
  rw [← (lostBit 0).sum_comp, Fintype.sum_bool] at h
  rw [← h]
  change gram sixWordCode 0 i j true true + gram sixWordCode 0 i j false false = _
  rw [gram_sixWordCode, gram_sixWordCode]
  fin_cases i <;> fin_cases j <;> norm_num [branchGram]

set_option linter.flexible false in
/-- Exactly the six rows of the masked switch table are used by the code. -/
theorem sixWordCode_support (w : Word 3) :
    (∃ i, sixWordCode i w ≠ 0) ↔ w ∈ Set.range sixWordTable := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := wordEquiv.symm.surjective w
  change (∃ i, sixWordCode i ![a, b, c] ≠ 0) ↔ ![a, b, c] ∈ Set.range sixWordTable
  have hp (t : Fin 3) : phase t ≠ 0 := by
    intro he
    simpa [he] using phase_norm t
  cases a <;> cases b <;> cases c <;>
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_zero] <;>
    simp [sixWordCode, codeWith, q_ne_zero, hp] <;> decide

/-- Each known single-bit erasure saturates the squared leakage lower bound. -/
theorem sixWordCode_leak (t : Fin 3) : leak sixWordCode t = 1 / 6 := by
  unfold leak
  simp only [gram_sixWordCode, Fintype.sum_bool]
  have h : Complex.normSq (-phase t / 3) = 1 / 9 := by
    rw [div_eq_mul_inv, Complex.normSq_mul, Complex.normSq_neg, phase_norm,
      Complex.normSq_inv]
    norm_num [Complex.normSq_apply]
  norm_num [branchGram, h, Complex.normSq_apply, Complex.div_re, Complex.div_im]

private def upperMix : ℂ := (1 + q) / 2

private def lowerMix : ℂ := (1 - q) / 2

private theorem conj_upperMix : conj upperMix = upperMix := by
  simp [upperMix, q_conj, map_ofNat]

private theorem conj_lowerMix : conj lowerMix = lowerMix := by
  simp [lowerMix, q_conj, map_ofNat]

private theorem mix_diagonal : upperMix * upperMix + lowerMix * lowerMix = 2 / 3 := by
  unfold upperMix lowerMix
  linear_combination q_mul_q / 2

private theorem mix_cross : upperMix * lowerMix + lowerMix * upperMix = 1 / 3 := by
  unfold upperMix lowerMix
  linear_combination -q_mul_q / 2

private def targetCoeff (p : ℂ) (i : Fin 2) (a : Bool) (z : Fin 2 × Bool) : ℂ :=
  if i = z.1 ∧ a = z.2 then
    if a = (i == 1) then upperMix else q
  else if i ≠ z.1 ∧ !a = z.2 ∧ a = (i == 1) then
    if i = 0 then -conj p * lowerMix else -p * lowerMix
  else 0

private def target (p : ℂ) (z : Fin 2 × Bool) : EuclideanSpace ℂ (Fin 2 × Bool) :=
  WithLp.toLp 2 (targetCoeff p z.1 z.2)

set_option linter.flexible false in
private theorem target_gram (p : ℂ) (hp : Complex.normSq p = 1)
    (i j : Fin 2) (a b : Bool) :
    ⟪target p (i, a), target p (j, b)⟫_ℂ = branchGram p i j a b := by
  have h₀ : conj p * p = 1 := by rw [← Complex.normSq_eq_conj_mul_self, hp, Complex.ofReal_one]
  have h₁ : p * conj p = 1 := by rw [mul_comm, h₀]
  have hmul (z w : ℂ) (h : z * w = 1) :
      (-(z * lowerMix)) * (-(w * lowerMix)) = lowerMix * lowerMix := by
    calc
      _ = (z * w) * (lowerMix * lowerMix) := by ring
      _ = _ := by simp [h]
  unfold target
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_bool, RCLike.inner_apply]
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [targetCoeff, branchGram, conj_upperMix, conj_lowerMix, q_conj, q_mul_q,
      hmul _ _ h₀, hmul _ _ h₁, mix_diagonal, add_comm (lowerMix * lowerMix)] <;>
    first | linear_combination -p * mix_cross | linear_combination -conj p * mix_cross

private theorem inner_toLp_overlap {R : Type} [Fintype R] (x y : R → ℂ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℂ R), WithLp.toLp 2 y⟫_ℂ = overlap x y := by
  simp [PiLp.inner_apply, RCLike.inner_apply, overlap, mul_comm]

/-- The Bell overlap is attained with a binary decoder environment and zero failure
amplitude on every reachable branch. -/
theorem sixWordCode_bell_no_failure (t : Fin 3) :
    ∃ D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) Bool,
      (∀ i e, (D (WithLp.toLp 2 (branch sixWordCode {t} i e))).fst = 0) ∧
      bell sixWordCode t D = (2 + Real.sqrt 3) / 4 := by
  let f (z : Fin 2 × Bool) : EuclideanSpace ℂ (Survivors t → Bool) :=
    WithLp.toLp 2 (branch sixWordCode {t} z.1 (lostBit t z.2))
  have hg (z w : Fin 2 × Bool) : ⟪f z, f w⟫_ℂ = ⟪target (phase t) z, target (phase t) w⟫_ℂ := by
    dsimp only [f]
    rw [inner_toLp_overlap, target_gram _ (phase_norm t)]
    exact gram_sixWordCode t z.1 w.1 z.2 w.2
  obtain ⟨D, hD⟩ := (TDCSG.Physics.SiteDecoder.gram_iff_isometry f (target (phase t))).mp hg
  refine ⟨D, ?_, ?_⟩
  · intro i e
    obtain ⟨a, rfl⟩ := (lostBit t).surjective e
    exact congrArg (fun z ↦ z.fst) (hD (i, a))
  have he (i : Fin 2) (a b : Bool) :
      (env D (branch sixWordCode {t}) i i).ofLp (lostBit t a, b) =
        targetCoeff (phase t) i a (i, b) :=
    congrArg (fun z ↦ z.snd.ofLp (i, b)) (hD (i, a))
  unfold bell
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, ← (lostBit t).sum_comp]
  simp only [Fintype.sum_bool, WithLp.ofLp_add, Pi.add_apply, he, targetCoeff]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp_rw [Complex.sq_norm]
  norm_num [upperMix, q, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.div_re, Complex.div_im]
  nlinarith

/-- For each disclosed loss the surviving two bits admit a decoder with Bell overlap
`(2 + √3) / 4`. -/
theorem sixWordCode_bell (t : Fin 3) :
    ∃ D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) Bool,
      bell sixWordCode t D = (2 + Real.sqrt 3) / 4 := by
  obtain ⟨D, -, h⟩ := sixWordCode_bell_no_failure t
  exact ⟨D, h⟩

/-- One isometric qubit encoder uses exactly the six masked switch rows and
attains the same leakage and Bell overlap for every disclosed singleton loss. -/
theorem exists_sixWordCode :
    ∃ V : Fin 2 → Word 3 → ℂ, IsCode V ∧
      (∀ w, (∃ i, V i w ≠ 0) ↔ w ∈ Set.range sixWordTable) ∧
      ∀ t, leak V t = 1 / 6 ∧
        ∃ D : Decoder (Fin 2) ({j : Fin 3 // j ∉ ({t} : Finset _)} → Bool) Bool,
          bell V t D = (2 + Real.sqrt 3) / 4 :=
  ⟨sixWordCode, sixWordCode_isCode, sixWordCode_support, fun t ↦
    ⟨sixWordCode_leak t, sixWordCode_bell t⟩⟩

end TDCSG.Tiling.SpinFlip
