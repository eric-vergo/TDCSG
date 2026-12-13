/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CyclotomicModel
public import TDCSG.Family.WordCover

/-! # Exact certificates for split chord covers -/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.CycQ

variable {m n : ℕ} {ζ : ℂ} {R h₁ h₂ : Quad m} {p V : CycQ m} {r : ℝ}

/-- Check a cover by consecutive pieces. Each pair gives a word and the right endpoint
of its piece. The checker tests the global translation and validity at both endpoints. -/
def translationCoverOK (R h₁ h₂ : Quad m) (p V : CycQ m) (c : Quad m) (last : Lin m) :
    Lin m → List (List Letter × Lin m) → Bool
  | _, [] => false
  | x, (w, y) :: ws =>
    let e : Entry m := ⟨w, true, c, x, y⟩
    decide (runP w (⟨0, 0, 0, 0⟩ : CycQ m) = V * ofQuad c) &&
      decide (runQ w (⟨1, 0, 0, 0⟩ : CycQ m) = ⟨1, 0, 0, 0⟩) &&
      endOK R h₁ h₂ p V e x && endOK R h₁ h₂ p V e y &&
      match ws with
      | [] => decide (y = last)
      | _ :: _ => translationCoverOK R h₁ h₂ p V c last y ws

private theorem globalWord_run (hζ : IsRoot n m ζ) (w : List Letter) (P Q : CycQ m) (z : ℂ) :
    globalWord n w ((embed ζ P + embed ζ Q * z) / 2) =
      (embed ζ (runP w P) + embed ζ (runQ w Q) * z) / 2 := by
  induction w generalizing P Q with
  | nil => rfl
  | cons l w ih =>
    rw [globalWord, runP, runQ, ← ih]
    congr 1
    simp only [stepP, embed_add, embed_rot hζ, embed_sub, embed_center, Letter.glob]
    ring

private theorem globalWord_eq_add_of_run (hζ : IsRoot n m ζ) {w : List Letter} {c : Quad m}
    (hP : runP w (⟨0, 0, 0, 0⟩ : CycQ m) = V * ofQuad c)
    (hQ : runQ w (⟨1, 0, 0, 0⟩ : CycQ m) = ⟨1, 0, 0, 0⟩) (z : ℂ) :
    globalWord n w z = z + (c.toReal / 2) • embed ζ V := by
  have h0 : embed ζ (⟨0, 0, 0, 0⟩ : CycQ m) = 0 := by simp [embed]
  have h1 : embed ζ (⟨1, 0, 0, 0⟩ : CycQ m) = 1 := by simp [embed]
  have hz : (embed ζ (⟨0, 0, 0, 0⟩ : CycQ m) +
      embed ζ (⟨1, 0, 0, 0⟩ : CycQ m) * (2 * z)) / 2 = z := by
    rw [h0, h1]
    ring
  conv_lhs => rw [← hz, globalWord_run hζ w]
  rw [hP, hQ, h1, embed_mul hζ, embed_ofQuad hζ, Complex.real_smul, Complex.ofReal_div]
  norm_num
  ring

private noncomputable def coverPoint (p V : ℂ) : ℝ →ᵃ[ℝ] ℂ where
  toFun t := p + t • V
  linear := LinearMap.toSpanSingleton ℝ ℂ V
  map_vadd' t a := by
    change p + (a + t) • V = a • V + (p + t • V)
    rw [add_smul, add_left_comm]

private theorem exists_word_of_translationCoverOK (hζ : IsRoot n m ζ) (hh₁ : 0 ≤ h₁.toReal)
    (hh₂ : 0 ≤ h₂.toReal) (hr : √R.toReal ≤ r) (c : Quad m) (last : Lin m)
    (pieces : List (List Letter × Lin m)) {x : Lin m}
    (h : translationCoverOK R h₁ h₂ p V c last x pieces = true)
    {t : ℝ} (ht : t ∈ Icc (x.val h₁ h₂) (last.val h₁ h₂)) :
    ∃ w ∈ pieces.map Prod.fst, (∀ z, globalWord n w z = z + (c.toReal / 2) • embed ζ V) ∧
      WordValid n r w (coverPoint (embed ζ p) (embed ζ V) t)
        (coverPoint (embed ζ p) (embed ζ V) t) := by
  induction pieces generalizing x with
  | nil => simp [translationCoverOK] at h
  | cons head pieces ih =>
    obtain ⟨w, y⟩ := head
    simp only [translationCoverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hP, hQ⟩, hx⟩, hy⟩, hrest⟩ := h
    have hhead (ht' : t ∈ Icc (x.val h₁ h₂) (y.val h₁ h₂)) :
        WordValid n r w (coverPoint (embed ζ p) (embed ζ V) t)
          (coverPoint (embed ζ p) (embed ζ V) t) := by
      have hvalid := wordValid_of_ptValid (of_endOK hζ hh₁ hh₂ hr hx).1
        (of_endOK hζ hh₁ hh₂ hr hy).1
      apply Family.wordValid_self_of_mem_segment hvalid
      rw [← Complex.real_smul, ← Complex.real_smul]
      let f := coverPoint (embed ζ p) (embed ζ V)
      change f t ∈ segment ℝ (f (x.val h₁ h₂)) (f (y.val h₁ h₂))
      rw [← image_segment, segment_eq_Icc (ht'.1.trans ht'.2)]
      exact mem_image_of_mem f ht'
    have hword (ht' : t ∈ Icc (x.val h₁ h₂) (y.val h₁ h₂)) :
        ∃ v ∈ ((w, y) :: pieces).map Prod.fst,
          (∀ z, globalWord n v z = z + (c.toReal / 2) • embed ζ V) ∧
            WordValid n r v (coverPoint (embed ζ p) (embed ζ V) t)
              (coverPoint (embed ζ p) (embed ζ V) t) :=
      ⟨w, List.mem_cons_self, globalWord_eq_add_of_run hζ hP hQ, hhead ht'⟩
    cases pieces with
    | nil =>
      have he : y = last := of_decide_eq_true hrest
      exact hword (he ▸ ht)
    | cons next rest =>
      rcases le_or_gt t (y.val h₁ h₂) with hty | hty
      · exact hword ⟨ht.1, hty⟩
      · obtain ⟨v, hv, hglob, hvalid⟩ := ih hrest ⟨hty.le, ht.2⟩
        exact ⟨v, List.mem_cons_of_mem _ hv, hglob, hvalid⟩

/-- Accepted consecutive pieces supply a translation cover on the whole chord. -/
theorem hasWordCover_of_translationCoverOK (hζ : IsRoot n m ζ) (hh₁ : 0 ≤ h₁.toReal)
    (hh₂ : 0 ≤ h₂.toReal) (hr : √R.toReal ≤ r) {c : Quad m} {x y : Lin m}
    {pieces : List (List Letter × Lin m)} (hxy : x.val h₁ h₂ ≤ y.val h₁ h₂)
    (h : translationCoverOK R h₁ h₂ p V c y x pieces = true) :
    Family.HasWordCover n r pieces.length
      (segment ℝ (embed ζ p + x.val h₁ h₂ • embed ζ V) (embed ζ p + y.val h₁ h₂ • embed ζ V))
      ((c.toReal / 2) • embed ζ V) := by
  classical
  refine ⟨(pieces.map Prod.fst).toFinset,
    (List.toFinset_card_le _).trans_eq (List.length_map _), fun z hz ↦ ?_⟩
  let f := coverPoint (embed ζ p) (embed ζ V)
  change z ∈ segment ℝ (f (x.val h₁ h₂)) (f (y.val h₁ h₂)) at hz
  rw [← image_segment, segment_eq_Icc hxy] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨w, hw, hglob, hvalid⟩ := exists_word_of_translationCoverOK hζ hh₁ hh₂ hr c y pieces h ht
  exact ⟨w, List.mem_toFinset.2 hw, hglob, hvalid⟩

/-- A pair of accepted covers for positive displacements with irrational ratio
gives a split chord, with the larger piece count bounding both covers. -/
theorem hasSplitChord_of_translationCoverOK (hζ : IsRoot n m ζ) (hh₁ : 0 ≤ h₁.toReal)
    (hh₂ : 0 ≤ h₂.toReal) (hr : √R.toReal ≤ r) (hV : embed ζ V ≠ 0)
    {x : Lin m} {u v : Quad m} {a : ℝ} (hu : 0 < u.toReal / 2)
    (ha : 0 < a) (hirr : Irrational a) (hvu : v.toReal / 2 = a * (u.toReal / 2))
    {U W : List (List Letter × Lin m)}
    (hU : translationCoverOK R h₁ h₂ p V u (Lin.act true v x) x U = true)
    (hW : translationCoverOK R h₁ h₂ p V v (Lin.act true u x) x W = true) :
    ∃ ε > 0, Family.HasSplitChord n r (max U.length W.length) ε := by
  let seed := embed ζ p + x.val h₁ h₂ • embed ζ V
  let du := (u.toReal / 2) • embed ζ V
  let dv := (v.toReal / 2) • embed ζ V
  have hd : du ≠ 0 := smul_ne_zero hu.ne' hV
  have he : dv = a • du := by dsimp only [du, dv]; rw [hvu, mul_smul]
  have hpos : 0 < v.toReal / 2 := hvu ▸ mul_pos ha hu
  have hplus (c : Quad m) :
      embed ζ p + (Lin.act true c x).val h₁ h₂ • embed ζ V =
        seed + (c.toReal / 2) • embed ζ V := by
    simp [Lin.val_act, Renormalization.ract, seed, add_smul, add_assoc]
  have hle (c : Quad m) (hc : 0 ≤ c.toReal / 2) : x.val h₁ h₂ ≤ (Lin.act true c x).val h₁ h₂ := by
    rw [Lin.val_act]
    exact le_add_of_nonneg_right hc
  obtain ⟨F, hF, hcoverU⟩ := hasWordCover_of_translationCoverOK hζ hh₁ hh₂ hr (hle v hpos.le) hU
  obtain ⟨G, hG, hcoverV⟩ := hasWordCover_of_translationCoverOK hζ hh₁ hh₂ hr (hle u hu.le) hW
  rw [hplus] at hcoverU hcoverV
  exact ⟨‖du‖, norm_pos_iff.2 hd, seed, du, dv, hd, ⟨a, ha, hirr, he⟩,
    le_add_of_nonneg_right (norm_nonneg _),
    ⟨F, hF.trans (le_max_left _ _), hcoverU⟩, ⟨G, hG.trans (le_max_right _ _), hcoverV⟩⟩

end TDCSG.CycQ

end
