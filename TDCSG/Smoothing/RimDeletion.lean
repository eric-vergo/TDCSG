/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimDeletionLanguage

/-!
# Zero-error codes on the logistic rim with a single unlocated deletion
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.Deletion

noncomputable section

variable {α : Type} {m n r k s : ℕ} {h ε : ℝ} {A : Finset ℂ}

/-- Start with `m + 1` consecutive word times and retain `m`. Each seed may
lose a different time. Only surviving positions of the same rank are compared. -/
def Separated (h ε : ℝ) (n m : ℕ) (A : Finset ℂ) : Prop :=
  ↑A ⊆ layer h ∧ (A : Set ℂ).Pairwise fun x y ↦
    ∀ i j : Fin (m + 1), ∃ k : Fin m, ε <
      dist ((word 1 n h)^[(i.succAbove k).val] x) ((word 1 n h)^[(j.succAbove k).val] y)

/-- The alphabet at this tolerance compares points even at different times. -/
def Calibrated (f : Option Bool → α) (ε : ℝ) (n : ℕ) (e : Itinerary ≃ₜ layer h) : Prop :=
  ∀ (p q : Itinerary) (i j : ℕ),
    dist ((word 1 n h)^[i] (e p)) ((word 1 n h)^[j] (e q)) ≤ ε ↔
      letter f p i = letter f q j

variable {f : Option Bool → α} {e : Itinerary ≃ₜ layer h}

private theorem calibrate (f : Option Bool → α) (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hn : n ≠ 0)
    (hr : ∀ {p q : Itinerary} {z w : ℤ → ℂ}, Orbit h z → Orbit h w →
      Reads h p z → Reads h q w → (dist (z 0) (w 0) ≤ ε ↔ upper p 0 = upper q 0 ∧
        f (mark p (0 - 1)) = f (mark q (0 - 1)) ∧ f (mark p 0) = f (mark q 0))) :
    ∃ e : Itinerary ≃ₜ layer h, Calibrated f ε n e := by
  obtain ⟨e, he⟩ := conjugacy hh hs
  have hw (p : Itinerary) (i : ℕ) :
      (word 1 n h)^[i] (e p) = (e (shift^[2 * i] p)).val := by
    rw [word_eq_cycle hn, cycle_iterate]
    generalize 2 * i = t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', (he _).2]
  refine ⟨e, ?_⟩
  intro p q i j
  obtain ⟨z, hz, hp, hzp⟩ := (he (shift^[2 * i] p)).1
  obtain ⟨w, ht, hq, hwq⟩ := (he (shift^[2 * j] q)).1
  rw [hw, hw, ← hzp, ← hwq, hr hz ht hp hq]
  simp only [upper, shift_apply, zero_add, mark_shift, letter, Prod.mk.injEq,
    show ∀ i : ℕ, (0 - 1 : ℤ) + ↑(2 * i) = ↑(2 * i) - 1 by intro; omega]

theorem calibrated_intermediate (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    ∃ e : Itinerary ≃ₜ layer h, Calibrated largeStay ε n e :=
  calibrate _ hh (by linarith) hn fun hz hw hr ht ↦
    dist_le_iff_largeStay hh hs hl hu hz hw hr ht 0

theorem calibrated_fine (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) :
    ∃ e : Itinerary ≃ₜ layer h, Calibrated id ε n e := by
  apply calibrate _ hh hs hn
  intro p q z w hz hw hr ht
  constructor
  · exact fun hd ↦ read_of_dist_lt hh hs hz hw hr ht 0 (hd.trans_lt hu)
  · rintro ⟨ha, hb, hc⟩
    exact (dist_same_read hh hs hz hw hr ht 0 ha hb hc).trans hl.le

private theorem erase_record (f : Option Bool → α) (p : Itinerary) (i : Fin (m + 1)) :
    (record f p (m + 1)).eraseIdx i.val =
      List.ofFn (fun k : Fin m ↦ letter f p (i.succAbove k).val) := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by rw [length_record]; exact i.isLt), length_record,
      List.length_ofFn, Nat.succ_sub_one]
  intro k _ hk
  have h : k < m := by simpa using hk
  rw [List.getElem_eraseIdx, List.getElem_ofFn]
  split
  · rename_i hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨k, h⟩ : Fin m).castSucc < i from hlt)]
    simp only [record, List.getElem_ofFn, Fin.val_castSucc]
  · rename_i hge
    rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ (⟨k, h⟩ : Fin m).castSucc from
      Nat.le_of_not_lt hge)]
    simp only [record, List.getElem_ofFn, Fin.val_succ]

/-- The two hidden clock positions are independent existential witnesses. -/
theorem Calibrated.collision_iff (hc : Calibrated f ε n e) (p q : Itinerary) (m : ℕ) :
    Collision (record f p (m + 1)) (record f q (m + 1)) ↔
      ∃ i j : Fin (m + 1), ∀ k : Fin m,
        dist ((word 1 n h)^[(i.succAbove k).val] (e p))
          ((word 1 n h)^[(j.succAbove k).val] (e q)) ≤ ε := by
  simp only [Collision, length_record, hc _ _ _ _]
  constructor
  · rintro ⟨i, hi, j, hj, he⟩
    rw [erase_record f p ⟨i, hi⟩, erase_record f q ⟨j, hj⟩] at he
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, congrFun (List.ofFn_injective he)⟩
  · rintro ⟨i, j, he⟩
    refine ⟨i, i.isLt, j, j.isLt, ?_⟩
    rw [erase_record, erase_record]
    exact congrArg List.ofFn (funext he)

/-- A physical family corrects the loss precisely when its indexed readings do. -/
theorem Calibrated.separated_iff (hc : Calibrated f ε n e) (ha : ↑A ⊆ layer h) (m : ℕ) :
    Separated h ε n m A ↔
      Corrects (fun a : A ↦ record f (e.symm ⟨a.val, ha a.property⟩) (m + 1)) := by
  constructor
  · rintro ⟨_, hsep⟩ x y hcol
    by_contra hne
    obtain ⟨i, j, hk⟩ := (hc.collision_iff _ _ m).mp hcol
    obtain ⟨k, hlt⟩ := hsep x.property y.property (fun he ↦ hne (Subtype.ext he)) i j
    exact hlt.not_ge (by simpa using hk k)
  · intro hcor
    refine ⟨ha, ?_⟩
    intro x hx y hy hne i j
    by_contra! hno
    exact hne (congrArg Subtype.val (hcor ⟨x, hx⟩ ⟨y, hy⟩
      ((hc.collision_iff _ _ m).mpr ⟨i, j, fun k ↦ by simpa using hno k⟩)))

private theorem pigeonhole {β : Type} [Fintype β] [Nonempty β]
    (A : Finset ℂ) (g : ℂ → β) :
    ∃ B : Finset ℂ, B ⊆ A ∧ A.card ≤ B.card * Fintype.card β ∧
      ∀ x ∈ B, ∀ y ∈ B, g x = g y := by
  classical
  let F := fun b ↦ A.filter fun x ↦ g x = b
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image (fun b ↦ (F b).card) Finset.univ_nonempty
  refine ⟨F b, Finset.filter_subset _ _, ?_, fun x hx y hy ↦
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩
  calc
    A.card = ∑ c, (F c).card := by
      simpa using (A.sum_fiberwise g (fun _ ↦ (1 : ℕ))).symm
    _ ≤ ∑ _ : β, (F b).card := Finset.sum_le_sum hb
    _ = _ := by simp [mul_comm]

variable [Fintype α] [Nonempty α]

/-- Restrict an arbitrary intact separated family to one checksum class. -/
theorem Calibrated.extract (hc : Calibrated f ε n e) (ha : WordSeparated h ε n (m + 1) A) :
    ∃ B ⊆ A, Separated h ε n m B ∧ A.card ≤ B.card * (Fintype.card (Letter α) * (m + 1)) := by
  classical
  let g (x : ℂ) := if hx : x ∈ layer h then record f (e.symm ⟨x, hx⟩) (m + 1) else []
  let u := Fintype.equivFin (Letter α)
  obtain ⟨B, hB, hb, hsame⟩ := pigeonhole A (fun x ↦ checksum u m (g x))
  have hl : ↑B ⊆ layer h := fun _ hx ↦ ha.1 (hB hx)
  refine ⟨B, hB, (hc.separated_iff hl m).mpr ?_, by simpa using hb⟩
  intro x y hxy
  have he := hsame x x.property y y.property
  simp only [g, dite_eq_left (hl x.property), dite_eq_left (hl y.property)] at he
  have hrec := checksum_unique u (length_record _ _ _) (length_record _ _ _) he hxy
  by_contra hne
  obtain ⟨i, hi, hd⟩ := ha.2 (hB x.property) (hB y.property) (fun h ↦ hne (Subtype.ext h))
  have ht := (hc _ _ i i).mpr (congrFun (List.ofFn_injective hrec) ⟨i, hi⟩)
  exact hd.not_ge (by simpa using ht)

omit [Nonempty α] in
/-- Bound a physical code by disjoint insertion families of the observation language. -/
theorem Calibrated.upper [DecidableEq α] (hc : Calibrated f ε n e)
    (hch : Choices (Next f) r k s) (ha : Separated h ε n m A) :
    A.card * (r + (m * k + s)) ≤ Fintype.card (Letter α) * (links f false).card ^ (m + 1) := by
  obtain ⟨B, hB, hb⟩ := packing (Next f) hch _ ((hc.separated_iff ha.1 m).mp ha)
    (fun _ ↦ length_record _ _ _) (fun _ ↦ record_chain _ _ _)
  rw [Fintype.card_coe] at hB
  exact hB.trans (chain_bound f B hb)

/-- A sandwich for the largest physical code after one arbitrary loss.
The intact language has size `q * d ^ m`, with initial alphabet size `q`. -/
def Bounds (h ε : ℝ) (n m q d b : ℕ) : Prop :=
  (∃ A, Separated h ε n m A ∧ d ^ m ≤ A.card * (m + 1)) ∧
  ∀ A, Separated h ε n m A → A.card * b ≤ q * d ^ (m + 1)

private theorem lower (hc : Calibrated f ε n e) {d : ℕ}
    (ha : SampleMaximum h ε n (Finset.range (m + 1)) (Fintype.card (Letter α) * d ^ m)) :
    ∃ A, Separated h ε n m A ∧ d ^ m ≤ A.card * (m + 1) := by
  obtain ⟨A, hA, hs⟩ := ha.1
  obtain ⟨B, _, hb, hcard⟩ := hc.extract (A := A) (m := m) (by
    simpa only [WordSeparated, SampleSeparated, Finset.mem_range] using hs)
  rw [hA, mul_left_comm B.card] at hcard
  exact ⟨B, hb, Nat.le_of_mul_le_mul_left hcard Fintype.card_pos⟩

/-- The intermediate code size is of order `7 ^ m / (m + 1)` at both closed endpoints. -/
theorem intermediate_bounds (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) (m : ℕ) :
    Bounds h ε n m 8 7 (4 * m + 11) := by
  obtain ⟨e, hc⟩ := calibrated_intermediate hh hs hl hu hn
  have hq : Fintype.card (Letter Bool) = 8 := by decide
  constructor
  · apply lower hc
    rw [hq]
    simpa only [runs_range_succ, pow_one, Finset.card_range, Nat.succ_sub_one] using
      sampled_intermediate hh hs hl hu hn (Finset.nonempty_range_iff.mpr m.succ_ne_zero)
  · intro A ha
    have ht := hc.upper choices_middle ha
    rwa [hq, show (links largeStay false).card = 7 by decide,
      show 5 + (m * 4 + 6) = 4 * m + 11 by omega] at ht

/-- The fine code size is of order `9 ^ m / (m + 1)` in the open tolerance interval. -/
theorem fine_bounds (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) (m : ℕ) :
    Bounds h ε n m 18 9 (4 * m + 17) := by
  obtain ⟨e, hc⟩ := calibrated_fine hh hs hl hu hn
  have hq : Fintype.card (Letter (Option Bool)) = 18 := by decide
  constructor
  · apply lower hc
    rw [hq, show 18 * 9 ^ m = 2 * 9 ^ (m + 1) by ring]
    simpa only [runs_range_succ, pow_one, Finset.card_range] using
      sampled_fine hh hs hl hu hn (Finset.nonempty_range_iff.mpr m.succ_ne_zero)
  · intro A ha
    have ht := hc.upper choices_fine ha
    rwa [hq, show (links id false).card = 9 by decide,
      show 8 + (m * 4 + 9) = 4 * m + 17 by omega] at ht

end

end TDCSG.Smoothing.Horseshoe.Rim.Deletion
