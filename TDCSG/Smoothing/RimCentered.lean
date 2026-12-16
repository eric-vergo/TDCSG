/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimCenteredLanguage
public import TDCSG.Smoothing.RimCenteredSurvivor

/-!
# Closed rim records with quadratic packing loss
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

open Deletion

noncomputable section

variable {α : Type} [DecidableEq α]

private def score (a b x : α) : ℚ :=
  if x = a then 1 else if x = b then -1 else 0

private theorem abs_score_le (a b x : α) : |score a b x| ≤ 1 := by
  unfold score
  split_ifs <;> norm_num

omit [DecidableEq α] in
private theorem two_totals (s t : α → ℚ) (h : ∀ x, |s x| + |t x| ≤ 1) (w : List α) :
    |total s w| + |total t w| ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [total_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [abs_add_le (s a) (total s w), abs_add_le (t a) (total t w), h a]

private def Loops (R : α → α → Prop) (a b : α) : Prop := a ≠ b ∧ R a a ∧ R b b ∧ R b a

private theorem balance {R : α → α → Prop} {a b c d : α}
    (hab : Loops R a b) (hcd : Loops R c d)
    (hdis : ∀ x, x = a ∨ x = b → x ≠ c ∧ x ≠ d) (D : Finset (List α)) :
    ∃ a' b' B, Loops R a' b' ∧ B ⊆ D ∧ D.card ≤ 2 * B.card ∧
      ∀ w ∈ B, |total (score a' b') w| ≤ (w.length : ℚ) / 2 := by
  let P (w : List α) : Prop := |total (score a b) w| ≤ (w.length : ℚ) / 2
  have hsum := Finset.card_filter_add_card_filter_not (s := D) P
  have hpt (x : α) : |score a b x| + |score c d x| ≤ 1 := by
    by_cases h : x = a ∨ x = b
    · obtain ⟨hc, hd⟩ := hdis x h
      simpa [score, hc, hd] using abs_score_le a b x
    · obtain ⟨ha, hb⟩ := not_or.mp h
      simpa [score, ha, hb] using abs_score_le c d x
  by_cases h : D.card ≤ 2 * (D.filter P).card
  · exact ⟨a, b, D.filter P, hab, Finset.filter_subset _ _, h,
      fun w hw ↦ (Finset.mem_filter.mp hw).2⟩
  · refine ⟨c, d, D.filter (fun w ↦ ¬ P w), hcd, Finset.filter_subset _ _, by omega, ?_⟩
    intro w hw
    have hh := not_le.mp (Finset.mem_filter.mp hw).2
    change (w.length : ℚ) / 2 < |total (score a b) w| at hh
    linarith [two_totals _ _ hpt w]

omit [DecidableEq α] in
private theorem closed_mean (s : α → ℚ) {w : List α} {c : α}
    (hc : |s c| ≤ 1) (hw : w ≠ []) (ht : |total s w| ≤ (w.length : ℚ) / 2) :
    |mean s (w ++ [c])| ≤ 3 / 4 := by
  have hlen : (1 : ℚ) ≤ (w.length : ℚ) := by
    exact_mod_cast List.length_pos_iff.mpr hw
  have hb : |total s (w ++ [c])| ≤ ((w.length : ℚ) + 1) * (3 / 4) := by
    simp only [total_append, total_cons, total_nil, add_zero]
    linarith [abs_add_le (total s w) (s c)]
  have hp : 0 < ((w ++ [c]).length : ℚ) := by
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    positivity
  rwa [mean, abs_div, abs_of_nonneg hp.le, div_le_iff₀ hp, mul_comm (3 / 4 : ℚ),
    List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]

omit [DecidableEq α] in
private theorem normalized {R : α → α → Prop} (bridge : ∀ a b, ∃ c, R a c ∧ R c b)
    (s : α → ℚ) (hs : ∀ x, |s x| ≤ 1) (B : Finset (List α)) (m : ℕ)
    (hB : ∀ x ∈ B, x.length = m + 1 ∧ x.IsChain R ∧ |total s x| ≤ (x.length : ℚ) / 2) :
    ∃ D : Finset (List α), B.card ≤ (m + 2) * D.card ∧
      ∀ x ∈ D, x.length = m + 2 ∧ (∀ t, (x.rotate t).IsChain R) ∧
        |mean s x| ≤ 3 / 4 ∧ ∀ j, 0 ≤ centered s (mean s x) (x.take j) := by
  classical
  have hn (x : B) : x.val ≠ [] := by
    intro h
    have hh := (hB x x.property).1
    simp [h] at hh
  choose c hc using fun x : B ↦ close_word bridge (hn x) (hB x x.property).2.1
  let w (x : B) := x.val ++ [c x]
  have hlen (x : B) : (w x).length = m + 2 := by simp [w, (hB x x.property).1]
  have hn' (x : B) : w x ≠ [] := by simp [w]
  choose k hk hmin using fun x : B ↦ exists_nonnegative_rotate s (w x) (hn' x)
  let g (x : B) := (w x).rotate (k x)
  let D := Finset.univ.image g
  let e (x : B) : Fin (m + 2) × D :=
    (⟨k x, hlen x ▸ hk x⟩, ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
  have he : Function.Injective e := by
    intro x y h
    have h₁ : k x = k y := congrArg (fun t : Fin (m + 2) × D ↦ t.1.val) h
    have h₂ : g x = g y := congrArg (fun t : Fin (m + 2) × D ↦ t.2.val) h
    change (w x).rotate (k x) = (w y).rotate (k y) at h₂
    rw [h₁, List.rotate_eq_rotate] at h₂
    exact Subtype.ext (List.append_inj_left h₂
      ((hB x x.property).1.trans (hB y y.property).1.symm))
  refine ⟨D, by simpa using Fintype.card_le_of_injective e he, ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨by simpa [g] using hlen y, fun t ↦ ?_, ?_, hmin y⟩
  · simpa [g, w] using hc y (k y + t)
  · simpa only [g, mean_rotate, w] using closed_mean s (hs (c y)) (hn y)
      (hB y y.property).2.2

omit [DecidableEq α] in
private theorem take_padded (a b u v : α) (w : List α) :
    ((padded a b u v w).drop 33).take w.length = w := by
  let p := List.replicate 32 a ++ [u]
  have hp : p.length = 33 := by simp [p]
  rw [show padded a b u v w = p ++ (w ++ ([v] ++ List.replicate 32 b)) by
    simp only [padded, p, List.append_assoc], ← hp, List.drop_left, List.take_left]

variable [Fintype α] [Nonempty α]

omit [DecidableEq α] in
private theorem checksum_code (s : α → ℚ) (D : Finset (List α)) (m : ℕ)
    (hlen : ∀ x ∈ D, x.length = m + 1)
    (hp : ∀ x ∈ D, ∀ i < x.length, Positive s (x.eraseIdx i)) :
    ∃ C ⊆ D, Code C ∧ D.card ≤ C.card * (Fintype.card α * (m + 1)) := by
  classical
  let e := Fintype.equivFin α
  let g := checksum e m
  let F := fun c ↦ D.filter fun x ↦ g x = c
  obtain ⟨c, _, hc⟩ := Finset.univ.exists_max_image (fun c ↦ (F c).card) Finset.univ_nonempty
  have hs : F c ⊆ D := Finset.filter_subset _ _
  refine ⟨F c, hs, ?_, ?_⟩
  · rintro x hx y hy hne ⟨i, hi, j, hj, hr⟩
    have ht := ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
    exact hne (checksum_unique e (hlen _ (hs hx)) (hlen _ (hs hy)) ht
      ⟨i, hi, j, hj, (hp _ (hs hx) _ hi).eq_of_isRotated (hp _ (hs hy) _ hj) hr⟩)
  · calc
      D.card = ∑ t, (F t).card := by simpa using (D.sum_fiberwise g (fun _ ↦ (1 : ℕ))).symm
      _ ≤ ∑ _ : Fin (Fintype.card α) × Fin (m + 1), (F c).card := Finset.sum_le_sum hc
      _ = _ := by simp [mul_comm]

variable {h ε : ℝ} {n : ℕ} {f : Option Bool → α} {e : Itinerary ≃ₜ layer h}

omit [Nonempty α] in
private theorem lower (hc : Calibrated f ε n e) (hf : Full f h ε n)
    (bridge : ∀ a b, ∃ c, Next f a c ∧ Next f c b)
    {a b c d : Deletion.Letter α} (hab : Loops (Next f) a b) (hcd : Loops (Next f) c d)
    (hdis : ∀ x, x = a ∨ x = b → x ≠ c ∧ x ≠ d) (m : ℕ) :
    ∃ A, Separated h ε n (m + 67) A ∧ Closed f h ε n (m + 67) A ∧
      (links f false).card ^ m ≤ A.card * (2 * (m + 2) * (m + 68)) := by
  classical
  have : Nonempty α := ⟨f none⟩
  obtain ⟨E, hE, hleg, _⟩ := all_records hc hf m
  obtain ⟨a', b', B, ⟨hne, ha, hb, hba⟩, hB, hbalance, ht⟩ := balance hab hcd hdis E
  let s := score a' b'
  obtain ⟨D, hD, hd⟩ := normalized bridge s (abs_score_le _ _) B m (fun x hx ↦
    ⟨((hleg x).mp (hB hx)).1, ((hleg x).mp (hB hx)).2, ht x hx⟩)
  have hn (x : D) : x.val ≠ [] := by
    intro h
    have hh := (hd x x.property).1
    simp [h] at hh
  choose u v hv using fun x : D ↦
    pad_word bridge ha hb hba (hn x) (by simpa using (hd x x.property).2.1 0)
  let g (x : D) := padded a' b' (u x) (v x) x.val
  let P := Finset.univ.image g
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have htake (z : D) : ((g z).drop 33).take (m + 2) = z.val := by
      rw [← (hd z z.property).1]
      exact take_padded _ _ _ _ _
    rw [← htake x, ← htake y, hxy]
  have hcard : P.card = D.card := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe]
  have hlen (x) (hx : x ∈ P) : x.length = m + 67 + 1 := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    simp [g, (hd y y.property).1, Nat.add_assoc]
  have hclose (x) (hx : x ∈ P) (t : ℕ) : (x.rotate t).IsChain (Next f) := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hv y t
  obtain ⟨C, hC, hcode, hcount⟩ := checksum_code s P (m + 67) hlen (by
    intro x hx i hi
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact positive_erase_padded (abs_score_le _ _) (by simp [score])
      (by simp [score, hne.symm]) (hd y y.property).2.2.1 (hd y y.property).2.2.2 hi)
  obtain ⟨A, hA, hAc, hclosed⟩ := realize hc hf C hcode (fun x hx ↦
    ⟨hlen x (hC hx), by simpa using hclose x (hC hx) 0⟩)
  refine ⟨A, hA, hclosed (fun x hx t ↦ hclose x (hC hx) t), ?_⟩
  have htot := hbalance.trans ((Nat.mul_le_mul_left 2 hD).trans
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (m + 2) (hcard ▸ hcount))))
  rw [hE, ← hAc] at htot
  have hrew : 2 * ((m + 2) * (A.card * (Fintype.card (Deletion.Letter α) * (m + 67 + 1)))) =
      Fintype.card (Deletion.Letter α) * (A.card * (2 * (m + 2) * (m + 68))) := by ring
  rw [hrew] at htot
  exact Nat.le_of_mul_le_mul_left htot Fintype.card_pos

omit [DecidableEq α] [Fintype α] [Nonempty α] in
private theorem disjoint_pairs {a b c d : Deletion.Letter α}
    (ha : a.1 = false) (hb : b.1 = false) (hc : c.1 = true) (hd : d.1 = true) :
    ∀ x, x = a ∨ x = b → x ≠ c ∧ x ≠ d := by
  intro x hx
  have hx' : x.1 = false := hx.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
  exact ⟨fun h ↦ Bool.false_ne_true (hx'.symm.trans ((congrArg Prod.fst h).trans hc)),
    fun h ↦ Bool.false_ne_true (hx'.symm.trans ((congrArg Prod.fst h).trans hd))⟩

omit [DecidableEq α] [Fintype α] [Nonempty α] in
/-- A closed intermediate-scale code of length `m + 68` with quadratic loss. -/
theorem intermediate_lower (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) (m : ℕ) :
    ∃ A, Separated h ε n (m + 67) A ∧ Closed largeStay h ε n (m + 67) A ∧
      7 ^ m ≤ A.card * (2 * (m + 2) * (m + 68)) := by
  obtain ⟨e, hc⟩ := calibrated_intermediate hh hs hl hu hn
  obtain ⟨a, b, c, d, hnab, hncd, ha, hb, hc', hd, haa, hbb, hba, hcc, hdd, hdc⟩ :=
    loops_intermediate
  simpa only [show (links largeStay false).card = 7 by decide] using
    lower hc (full_intermediate hh hs hl hu hn) guards_intermediate.1
      ⟨hnab, haa, hbb, hba⟩ ⟨hncd, hcc, hdd, hdc⟩ (disjoint_pairs ha hb hc' hd) m

omit [DecidableEq α] [Fintype α] [Nonempty α] in
/-- A closed fine-scale code of length `m + 68` with quadratic loss. -/
theorem fine_lower (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) (m : ℕ) :
    ∃ A, Separated h ε n (m + 67) A ∧ Closed id h ε n (m + 67) A ∧
      9 ^ m ≤ A.card * (2 * (m + 2) * (m + 68)) := by
  obtain ⟨e, hc⟩ := calibrated_fine hh hs hl hu hn
  obtain ⟨a, b, c, d, hnab, hncd, ha, hb, hc', hd, haa, hbb, hba, hcc, hdd, hdc⟩ := loops_fine
  simpa only [show (links id false).card = 9 by decide] using
    lower hc (full_fine hh hs hl hu hn) guards_fine.1
      ⟨hnab, haa, hbb, hba⟩ ⟨hncd, hcc, hdd, hdc⟩ (disjoint_pairs ha hb hc' hd) m

end

end TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered
