/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Sharp checks for two readings with one loss
-/

open TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim
open TDCSG.Smoothing.Horseshoe.Rim.Deletion

namespace RimDeletionChecks

noncomputable section

variable {α : Type} {h ε : ℝ} {n : ℕ} {f : Option Bool → α} {e : Itinerary ≃ₜ layer h}

private theorem collision {a b c d : α} :
    Collision [a, b] [c, d] ↔ a = c ∨ a = d ∨ b = c ∨ b = d := by
  constructor
  · rintro ⟨i, hi, j, hj, he⟩
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp at he <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp, 1, by simp, rfl⟩
    · exact ⟨1, by simp, 0, by simp, rfl⟩
    · exact ⟨0, by simp, 1, by simp, rfl⟩
    · exact ⟨0, by simp, 0, by simp, rfl⟩

private theorem two (p : Itinerary) : record f p 2 = [letter f p 0, letter f p 1] := by
  simp [record, List.ofFn_succ]

variable [DecidableEq α] [Fintype α]

private theorem realize (hc : Calibrated f ε n e)
    (ha : SampleMaximum h ε n (Finset.range 2) (Fintype.card (Letter α) * (links f false).card))
    {a b : Letter α} (hab : Next f a b) : ∃ p, record f p 2 = [a, b] := by
  classical
  obtain ⟨A, hA, hs, hsep⟩ := ha.1
  let p := fun x : A ↦ e.symm ⟨x.val, hs x.property⟩
  let g := fun x : A ↦ record f (p x) 2
  have hinj : Function.Injective g := by
    intro x y he
    by_contra hne
    obtain ⟨i, hi, hd⟩ := hsep x.property y.property (fun h ↦ hne (Subtype.ext h))
    have ht := (hc (p x) (p y) i i).mpr
      (congrFun (List.ofFn_injective he) ⟨i, Finset.mem_range.mp hi⟩)
    exact hd.not_ge (by simpa [p] using ht)
  by_contra! hno
  have hn : [a, b] ∉ Finset.univ.image g := by
    intro ht
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ht
    exact hno (p x) hx
  have hu := chain_bound f (m := 1) (insert [a, b] (Finset.univ.image g)) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨rfl, List.isChain_cons_cons.mpr ⟨hab, by simp⟩⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨length_record _ _ _, record_chain _ _ _⟩)
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_coe, hA, pow_one] at hu
  omega

private theorem attain (hc : Calibrated f ε n e)
    (ha : SampleMaximum h ε n (Finset.range 2) (Fintype.card (Letter α) * (links f false).card))
    (S : Finset (Letter α)) (g : Letter α → Letter α) (hv : ∀ a ∈ S, Next f a (g a))
    (hd : ∀ a ∈ S, ∀ b ∈ S, (a = b ∨ a = g b ∨ g a = b ∨ g a = g b) → a = b) :
    ∃ A, Separated h ε n 1 A ∧ A.card = S.card := by
  classical
  choose p hp using fun a : S ↦ realize hc ha (hv _ a.property)
  let u (a : S) := (e (p a)).val
  have hi : Function.Injective u := by
    intro a b he
    have he' : p a = p b := e.injective (Subtype.ext he)
    have h := hp a
    rw [he', hp] at h
    exact Subtype.ext (List.cons.inj h.symm).1
  refine ⟨Finset.univ.image u, ⟨?_, ?_⟩, by rw [Finset.card_image_of_injective _ hi]; simp⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e (p a)).property
  · intro x hx y hy hne i j
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    by_contra! hno
    have h := (hc.collision_iff (p a) (p b) 1).mpr ⟨i, j, hno⟩
    rw [hp, hp, collision] at h
    exact hne (congrArg u (Subtype.ext (hd _ a.property _ b.property h)))

private def slots (f : Option Bool → α) : Finset (Letter α × Bool) :=
  Finset.univ.filter fun z ↦ z.2 = true → Next f z.1 z.1

private theorem upper_bound (hc : Calibrated f ε n e) {A : Finset ℂ} (hs : Separated h ε n 1 A) :
    A.card * 2 ≤ (slots f).card := by
  classical
  let p := fun x : A ↦ e.symm ⟨x.val, hs.1 x.property⟩
  let a := fun x ↦ letter f (p x) 0
  let b := fun x ↦ letter f (p x) 1
  let g (z : A × Bool) : ↥(slots f) :=
    if z.2 then ⟨(b z.1, decide (a z.1 = b z.1)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun he ↦ by
        have ht : a z.1 = b z.1 := of_decide_eq_true he
        have hv : Next f (a z.1) (b z.1) := next_letter f (p z.1) 0
        rwa [ht] at hv⟩⟩
    else ⟨(a z.1, false), by simp [slots]⟩
  have hi : Function.Injective g := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have he' := congrArg Subtype.val he
    have hxy : x = y := by
      apply (hc.separated_iff hs.1 1).mp hs
      change Collision (record f (p x) 2) (record f (p y) 2)
      rw [two, two, collision]
      change a x = a y ∨ a x = b y ∨ b x = a y ∨ b x = b y
      cases i <;> cases j <;> simp [g] at he' <;> tauto
    subst y
    cases i <;> cases j <;> simp [g] at he' ⊢; grind
  simpa using Fintype.card_le_of_injective _ hi

private theorem middle_count (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    SampleMaximum h ε n (Finset.range 2)
      (Fintype.card (Letter Bool) * (links largeStay false).card) := by
  rw [show Fintype.card (Letter Bool) * (links largeStay false).card =
    8 ^ runs (Finset.range 2) * 7 ^ ((Finset.range 2).card - runs (Finset.range 2)) by decide]
  exact sampled_intermediate hh hs hl hu hn (by decide)

private theorem fine_count (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) :
    SampleMaximum h ε n (Finset.range 2)
      (Fintype.card (Letter (Option Bool)) * (links id false).card) := by
  rw [show Fintype.card (Letter (Option Bool)) * (links id false).card =
    2 ^ runs (Finset.range 2) * 9 ^ (Finset.range 2).card by decide]
  exact sampled_fine hh hs hl hu hn (by decide)

/-- Every intermediate letter admits a loop. -/
theorem intermediate_two (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    IsGreatest {c | ∃ A, Separated h ε n 1 A ∧ A.card = c} 8 := by
  obtain ⟨e, hc⟩ := calibrated_intermediate hh hs hl hu hn
  constructor
  · exact attain hc (middle_count hh hs hl hu hn) Finset.univ id (by decide)
      (by simp)
  · rintro c ⟨A, ha, rfl⟩
    have h := upper_bound hc ha
    rw [show (slots largeStay).card = 16 by decide] at h
    omega

abbrev FineLetter := Letter (Option Bool)

private def starts : Finset FineLetter :=
  Finset.univ.filter fun a ↦ a.1 = true ∨ Next id a a

private def partner (a : FineLetter) : FineLetter :=
  if Next id a a then a else (!a.1, a.2)

/-- Ten loops, with the eight remaining symbols grouped in pairs of opposite sides. -/
theorem fine_two (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) :
    IsGreatest {c | ∃ A, Separated h ε n 1 A ∧ A.card = c} 14 := by
  obtain ⟨e, hc⟩ := calibrated_fine hh hs hl hu hn
  constructor
  · rw [show 14 = starts.card by decide]
    exact attain hc (fine_count hh hs hl hu hn) starts partner (by decide) (by decide)
  · rintro c ⟨A, ha, rfl⟩
    have h := upper_bound hc ha
    rw [show (slots id).card = 28 by decide] at h
    omega

/-- Different loss locations can hide a pair that any one common loss separates. -/
theorem shifted_collision (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) :
    ∃ x ∈ layer h, ∃ y ∈ layer h,
      ε < dist x y ∧ ε < dist (word 1 n h x) (word 1 n h y) ∧
      dist x (word 1 n h y) ≤ ε ∧ dist (word 1 n h x) y ≤ ε := by
  obtain ⟨e, hc⟩ := calibrated_fine hh hs hl hu hn
  have ht := fine_count hh hs hl hu hn
  let a : FineLetter := (true, none, some true)
  let b : FineLetter := (false, none, some true)
  obtain ⟨p, hp⟩ := realize hc ht (a := a) (b := b) (by unfold a b; decide)
  obtain ⟨q, hq⟩ := realize hc ht (a := b) (b := a) (by unfold a b; decide)
  rw [two] at hp hq
  simp only [List.cons.injEq] at hp hq
  have hne : a ≠ b := by unfold a b; decide
  refine ⟨e p, (e p).property, e q, (e q).property, ?_, ?_, ?_, ?_⟩
  · exact lt_of_not_ge fun h ↦ hne (hp.1.symm.trans (((hc p q 0 0).mp h).trans hq.1))
  · exact lt_of_not_ge fun h ↦ hne.symm (hp.2.1.symm.trans (((hc p q 1 1).mp h).trans hq.2.1))
  · exact (hc p q 0 1).mpr (hp.1.trans hq.2.1.symm)
  · exact (hc p q 1 0).mpr (hp.2.1.trans hq.1.symm)

theorem intermediate_endpoints :
    (∃ A, Separated (1 / 10000) (73 / 1000000) 7 3 A ∧ 86 ≤ A.card) ∧
    (∀ A, Separated (1 / 10000) (76 / 1000000) 7 3 A → A.card ≤ 835) := by
  constructor
  · obtain ⟨A, ha, hc⟩ := (intermediate_bounds (h := 1 / 10000) (ε := 73 / 1000000)
      (n := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 3).1
    exact ⟨A, ha, by norm_num at hc; omega⟩
  · intro A ha
    have hc := (intermediate_bounds (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) 3).2 A ha
    norm_num at hc
    omega

theorem fine_four :
    (∃ A, Separated (1 / 10000) (1 / 80000) 7 3 A ∧ 183 ≤ A.card) ∧
    (∀ A, Separated (1 / 10000) (1 / 80000) 7 3 A → A.card ≤ 4072) := by
  have h := fine_bounds (h := 1 / 10000) (ε := 1 / 80000) (n := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) 3
  constructor
  · obtain ⟨A, ha, hc⟩ := h.1
    exact ⟨A, ha, by norm_num at hc; omega⟩
  · intro A ha
    have hc := h.2 A ha
    norm_num at hc
    omega

#print axioms checksum_unique
#print axioms packing
#print axioms choices_middle
#print axioms choices_fine
#print axioms record_chain
#print axioms chain_bound
#print axioms calibrated_intermediate
#print axioms calibrated_fine
#print axioms Calibrated.collision_iff
#print axioms Calibrated.separated_iff
#print axioms Calibrated.extract
#print axioms Calibrated.upper
#print axioms intermediate_bounds
#print axioms fine_bounds
#print axioms intermediate_two
#print axioms fine_two
#print axioms shifted_collision
#print axioms intermediate_endpoints
#print axioms fine_four

end

end RimDeletionChecks
