/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Eight
public import TDCSG.CriticalRadius.Twelve
public import TDCSG.Family.SplitChordCertificate

/-!
# Irrational rotations selected from partial chord maps

Target: for every phase in $[0,1)$, a word in a fixed finite list acts validly
on the corresponding point and rotates the phase by $2-√2$ at order eight,
or $√3/3$ at order twelve. Both parametrizations are injective and start at
the respective critical point. The radius may equal the explicit threshold.
-/

@[expose] public section

namespace TDCSG.Suspension.Partial

open CycQ
open scoped Real

variable {m n : ℕ} {ζ : ℂ} {R c : Quad m} {p V : CycQ m} {r : ℝ}

private theorem segment_mem {a b x : ℝ} (P D : ℂ) (hx : x ∈ Set.Icc a b) :
    P + (x : ℂ) * D ∈ segment ℝ (P + (a : ℂ) * D) (P + (b : ℂ) * D) := by
  let f : ℝ →ᵃ[ℝ] ℂ :=
    { toFun := fun t ↦ P + t • D
      linear := LinearMap.toSpanSingleton ℝ ℂ D
      map_vadd' := by
        intro u t
        change P + (t + u) • D = t • D + (P + u • D)
        rw [add_smul, add_left_comm] }
  simp only [← Complex.real_smul]
  change f x ∈ segment ℝ (f a) (f b)
  rw [← image_segment, segment_eq_Icc (hx.1.trans hx.2)]
  exact Set.mem_image_of_mem f hx

def endpoint (q : Quad m) : Lin m := ⟨q, 0, 0⟩

private theorem cover (hζ : IsRoot n m ζ) (hr : √R.toReal ≤ r)
    {x y : Lin m} {ws : List (List Letter × Lin m)}
    (h : translationCoverOK R 0 0 p V c y x ws = true)
    {s : ℝ} (hs : s ∈ Set.Icc (x.val 0 0) (y.val 0 0)) :
    ∃ w ∈ ws.map Prod.fst,
      WordValid n r w (embed ζ p + s * embed ζ V) (embed ζ p + s * embed ζ V) ∧
      applyWord n r w (embed ζ p + s * embed ζ V) =
        embed ζ p + ((s + c.toReal / 2 : ℝ) : ℂ) * embed ζ V := by
  induction ws generalizing x with
  | nil => simp [translationCoverOK] at h
  | cons head ws ih =>
    obtain ⟨w, z⟩ := head
    simp only [translationCoverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨_, _⟩, hx⟩, hz⟩, tail⟩ := h
    by_cases hsz : s ≤ z.val 0 0
    · have h0 : 0 ≤ (0 : Quad m).toReal := by simp
      obtain ⟨vx, gx⟩ := of_endOK hζ h0 h0 hr hx
      obtain ⟨vz, gz⟩ := of_endOK hζ h0 h0 hr hz
      have valid := wordValid_of_ptValid vx vz
      have hin : s ∈ Set.Icc (x.val 0 0) (z.val 0 0) := ⟨hs.1, hsz⟩
      exact ⟨w, List.mem_cons_self, Family.wordValid_self_of_mem_segment valid
        (segment_mem _ _ hin), applyWord_ract valid gx gz hin⟩
    · cases ws with
      | nil =>
        have he : z = y := of_decide_eq_true tail
        exact (hsz (he.symm ▸ hs.2)).elim
      | cons next rest =>
        obtain ⟨v, hv, H⟩ := ih tail ⟨le_of_not_ge hsz, hs.2⟩
        exact ⟨v, List.mem_cons_of_mem _ hv, H⟩

private theorem rotate (hζ : IsRoot n m ζ) (hr : √R.toReal ≤ r)
    {a b d : Quad m} {A B : List (List Letter × Lin m)}
    (hA : translationCoverOK R 0 0 p V a (endpoint b) (endpoint 0) A = true)
    (hB : translationCoverOK R 0 0 p V (-b) (endpoint d) (endpoint b) B = true)
    {τ L : ℝ} (hL : 0 < L) (hτ : τ ∈ Set.Ioo 0 1)
    (ha : a.toReal / 2 = L * τ) (hb : b.toReal / 2 = L - L * τ) (hd : d.toReal / 2 = L)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    let P := fun u : ℝ ↦ embed ζ p + ((L * u : ℝ) : ℂ) * embed ζ V
    ∃ w ∈ A.map Prod.fst ++ B.map Prod.fst,
      WordValid n r w (P t) (P t) ∧ applyWord n r w (P t) = P (Int.fract (t + τ)) := by
  dsimp only
  have he (q : Quad m) : (endpoint q).val 0 0 = q.toReal / 2 := by simp [endpoint, Lin.val]
  by_cases h : t + τ < 1
  · have hs : L * t ∈ Set.Icc ((endpoint (0 : Quad m)).val 0 0) ((endpoint b).val 0 0) := by
      rw [he, he, hb]
      exact ⟨by simpa using mul_nonneg hL.le ht.1, by nlinarith⟩
    obtain ⟨w, hw, hv, hw'⟩ := cover hζ hr hA hs
    refine ⟨w, List.mem_append_left _ hw, hv, ?_⟩
    rw [hw', ha, Int.fract_eq_self.mpr ⟨add_nonneg ht.1 hτ.1.le, h⟩, mul_add]
  · have hs : L * t ∈ Set.Icc ((endpoint b).val 0 0) ((endpoint d).val 0 0) := by
      rw [he, he, hb, hd]
      exact ⟨by nlinarith, by nlinarith [ht.2]⟩
    obtain ⟨w, hw, hv, hw'⟩ := cover hζ hr hB hs
    refine ⟨w, List.mem_append_right _ hw, hv, ?_⟩
    rw [hw', Quad.toReal_neg, neg_div, hb, ← Int.fract_sub_one,
      Int.fract_eq_self.mpr ⟨by linarith, by linarith [ht.2, hτ.2]⟩,
      show L * t + -(L - L * τ) = L * (t + τ - 1) by ring]

-- One-based indices, as in Appendix A of each certificate.
def row (F : List (Entry m)) (i : ℕ) := (F.getD (i - 1) default).word

def advance8 : List (List Letter × Lin 2) :=
  [(row Eight.family 6 ++ row Eight.family 8, endpoint ⟨-8, 6⟩),
   (row Eight.family 14 ++ row Eight.family 8, endpoint ⟨-16, 12⟩)]

def wrap8 : List (List Letter × Lin 2) :=
  [(row Eight.family 2 ++ row Eight.family 18, endpoint ⟨-4, 4⟩),
   (row Eight.family 20, endpoint ⟨-12, 10⟩),
   (row Eight.family 21 ++ row Eight.family 8, endpoint ⟨8, -4⟩)]

def advance12 : List (List Letter × Lin 3) :=
  [(row Twelve.family 16 ++ row Twelve.family 4, endpoint ⟨-38, 22⟩),
   (row Twelve.family 18 ++ row Twelve.family 10, endpoint ⟨-76, 44⟩)]

def wrap12 : List (List Letter × Lin 3) :=
  [(row Twelve.family 21, endpoint ⟨-10, 6⟩),
   (row Twelve.family 26 ++ row Twelve.family 6, endpoint ⟨-48, 28⟩)]

private theorem advance8_checked :
    translationCoverOK Eight.radiusSq 0 0 Eight.pModel Eight.dirModel
      ⟨24, -16⟩ (endpoint ⟨-16, 12⟩) (endpoint 0) advance8 = true := by
  decide +kernel

private theorem wrap8_checked :
    translationCoverOK Eight.radiusSq 0 0 Eight.pModel Eight.dirModel
      (-⟨-16, 12⟩) (endpoint ⟨8, -4⟩) (endpoint ⟨-16, 12⟩) wrap8 = true := by
  decide +kernel

private theorem advance12_checked :
    translationCoverOK Twelve.radiusSq 0 0 Twelve.pModel Twelve.dirModel
      ⟨28, -16⟩ (endpoint ⟨-76, 44⟩) (endpoint 0) advance12 = true := by
  decide +kernel

private theorem wrap12_checked :
    translationCoverOK Twelve.radiusSq 0 0 Twelve.pModel Twelve.dirModel
      (-⟨-76, 44⟩) (endpoint ⟨-48, 28⟩) (endpoint ⟨-76, 44⟩) wrap12 = true := by
  decide +kernel

/-- The five order-eight disk words, in order of increasing phase. -/
def eightWords := advance8.map Prod.fst ++ wrap8.map Prod.fst

/-- The four order-twelve disk words, in order of increasing phase. -/
def twelveWords := advance12.map Prod.fst ++ wrap12.map Prod.fst

/-- Normalized phase coordinate on the order-eight chart. -/
noncomputable def eightPoint (t : ℝ) :=
  Eight.pStar + (((4 - 2 * √2) * t : ℝ) : ℂ) * Complex.I

/-- Normalized phase coordinate on the order-twelve chart. -/
noncomputable def twelvePoint (t : ℝ) :=
  Twelve.pStar + (((-24 + 14 * √3) * t : ℝ) : ℂ) * Twelve.chordDir

theorem eightPoint_injective : Function.Injective eightPoint := by
  have hL : 0 < 4 - 2 * √2 := by linarith [Eight.sqrt_two_bounds.2]
  intro x y h
  exact mul_left_cancel₀ hL.ne' (Complex.ofReal_injective
    (mul_right_cancel₀ Complex.I_ne_zero (add_left_cancel h)))

theorem twelvePoint_injective : Function.Injective twelvePoint := by
  have hL : 0 < -24 + 14 * √3 := by linarith [Twelve.sqrt_three_bounds.1]
  have hd : Twelve.chordDir ≠ 0 := by
    intro h
    have he := congrArg Complex.im h
    norm_num [Twelve.chordDir] at he
  intro x y h
  exact mul_left_cancel₀ hL.ne' (Complex.ofReal_injective
    (mul_right_cancel₀ hd (add_left_cancel h)))

theorem eight_irrational : Irrational (2 - √2) := by
  simpa using irrational_sqrt_two.natCast_sub 2

theorem twelve_irrational : Irrational (√3 / 3) := by
  simpa using Nat.prime_three.irrational_sqrt.div_ratCast (q := 3) (by norm_num)

/-- Every order-eight phase admits a valid word realizing the prescribed rotation. -/
theorem eight_rotation {r : ℝ} (hr : √(10 - 5 * √2) ≤ r)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ w ∈ eightWords, WordValid 8 r w (eightPoint t) (eightPoint t) ∧
      applyWord 8 r w (eightPoint t) = eightPoint (Int.fract (t + (2 - √2))) := by
  rw [← Eight.toReal_radiusSq] at hr
  obtain ⟨hl, hu⟩ := Eight.sqrt_two_bounds
  have H := rotate Eight.isRoot_zeta hr advance8_checked wrap8_checked
    (L := 4 - 2 * √2) (τ := 2 - √2) (by linarith) ⟨by linarith, by linarith⟩
    (by norm_num [Quad.toReal]; nlinarith [Eight.sqrt_two_sq])
    (by norm_num [Quad.toReal]; nlinarith [Eight.sqrt_two_sq])
    (by norm_num [Quad.toReal]; ring) t ht
  rw [Eight.embed_pModel, Eight.embed_dirModel] at H
  exact H

/-- Every order-twelve phase admits a valid word realizing the prescribed rotation. -/
theorem twelve_rotation {r : ℝ} (hr : √(40 - 22 * √3) ≤ r)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ w ∈ twelveWords, WordValid 12 r w (twelvePoint t) (twelvePoint t) ∧
      applyWord 12 r w (twelvePoint t) = twelvePoint (Int.fract (t + √3 / 3)) := by
  rw [← Twelve.toReal_radiusSq] at hr
  obtain ⟨hl, hu⟩ := Twelve.sqrt_three_bounds
  have H := rotate Twelve.isRoot_zeta hr advance12_checked wrap12_checked
    (L := -24 + 14 * √3) (τ := √3 / 3) (by linarith) ⟨by linarith, by linarith⟩
    (by norm_num [Quad.toReal]; nlinarith [Twelve.sqrt_three_sq])
    (by norm_num [Quad.toReal]; nlinarith [Twelve.sqrt_three_sq])
    (by norm_num [Quad.toReal]; ring) t ht
  rw [Twelve.embed_pModel, Twelve.embed_dirModel] at H
  exact H

/-- A function respecting every listed branch wherever it is defined. -/
def Respects (F : List (Entry m)) (h k : Quad m) (f : ℝ → ℝ) : Prop :=
  ∀ i < F.length, ∀ t ∈ Set.Icc (famLo F h k i) (famHi F h k i),
    f t = Renormalization.ract (famPos F i) (famC F i) t

private theorem conflict {F : List (Entry m)} {h k : Quad m}
    (hh : 0 ≤ h.toReal) (hk : 0 ≤ k.toReal) (i j : ℕ) (q : Quad m) (hq : 0 < q.toReal)
    (H : i < F.length ∧ j < F.length ∧ famPos F i = true ∧ famPos F j = false ∧
      inDom h k (F.getD i default) (endpoint 0) = true ∧
      inDom h k (F.getD i default) (endpoint q) = true ∧
      inDom h k (F.getD j default) (endpoint 0) = true ∧
      inDom h k (F.getD j default) (endpoint q) = true) :
    ¬ ∃ f, Respects F h k f := by
  rintro ⟨f, hf⟩
  simp only [inDom, Bool.and_eq_true] at H
  obtain ⟨hi, hj, hpi, hpj, hi₀, hiq, hj₀, hjq⟩ := H
  have h₀ := (hf i hi _ ⟨Lin.val_le_of_le hh hk hi₀.1, Lin.val_le_of_le hh hk hi₀.2⟩).symm.trans
    (hf j hj _ ⟨Lin.val_le_of_le hh hk hj₀.1, Lin.val_le_of_le hh hk hj₀.2⟩)
  have hq' := (hf i hi _ ⟨Lin.val_le_of_le hh hk hiq.1, Lin.val_le_of_le hh hk hiq.2⟩).symm.trans
    (hf j hj _ ⟨Lin.val_le_of_le hh hk hjq.1, Lin.val_le_of_le hh hk hjq.2⟩)
  simp [hpi, hpj, Renormalization.ract, endpoint, Lin.val, famC] at h₀ hq'
  linarith

/-- Rows 3 and 1 have opposite slopes on an interval of positive length. -/
theorem eight_conflict : ¬ ∃ f, Respects Eight.family Eight.radicand Eight.radicand f := by
  have hh : 0 ≤ Eight.radicand.toReal := by
    rw [Eight.toReal_radicand]
    linarith [Eight.sqrt_two_bounds.2]
  exact conflict hh hh 2 0 ⟨-8, 6⟩ (by norm_num [Quad.toReal]; linarith [Eight.sqrt_two_bounds.1])
    (by decide +kernel)

/-- Rows 16 and 15 have opposite slopes on an interval of positive length. -/
theorem twelve_conflict :
    ¬ ∃ f, Respects Twelve.family Twelve.radicand₁ Twelve.radicand₂ f := by
  have hh : 0 ≤ Twelve.radicand₁.toReal := by
    rw [Twelve.toReal_radicand₁]
    linarith [Twelve.sqrt_three_bounds.2]
  have hk : 0 ≤ Twelve.radicand₂.toReal := by
    rw [Twelve.toReal_radicand₂]
    linarith [Twelve.sqrt_three_bounds.2]
  exact conflict hh hk 15 14 ⟨-38, 22⟩
    (by norm_num [Quad.toReal]; linarith [Twelve.sqrt_three_bounds.1]) (by decide +kernel)

end TDCSG.Suspension.Partial
