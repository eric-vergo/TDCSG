/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimShiftRealize

/-!
# Rim codes with one deletion followed by arbitrary cyclic rotation
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

noncomputable section

variable {h ε : ℝ} {n m : ℕ}

theorem full_intermediate (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    Full largeStay h ε n := by
  intro m
  rw [show Fintype.card (Deletion.Letter Bool) = 8 by decide,
    show (links largeStay false).card = 7 by decide]
  simpa only [runs_range_succ, pow_one, Finset.card_range, Nat.succ_sub_one] using
    sampled_intermediate hh hs hl hu hn (Finset.nonempty_range_iff.mpr m.succ_ne_zero)

theorem full_fine (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) :
    Full id h ε n := by
  intro m
  rw [show Fintype.card (Deletion.Letter (Option Bool)) = 18 by decide,
    show (links id false).card = 9 by decide, show 18 * 9 ^ m = 2 * 9 ^ (m + 1) by ring]
  simpa only [runs_range_succ, pow_one, Finset.card_range] using
    sampled_fine hh hs hl hu hn (Finset.nonempty_range_iff.mpr m.succ_ne_zero)

theorem guards_intermediate : Guards (Next largeStay) := by
  refine ⟨fun a b ↦ ⟨(true, false, false), ?_⟩,
    (false, true, true), (true, true, true), by decide⟩
  revert a b
  decide

theorem guards_fine : Guards (Next id) := by
  let bridge (a b : Deletion.Letter (Option Bool)) : Deletion.Letter (Option Bool) :=
    (false, if a.1 ^^ a.2.2.isNone then none else some false,
      if b.1 ^^ b.2.1.isNone then none else some false)
  refine ⟨fun a b ↦ ⟨bridge a b, ?_⟩,
    (false, none, none), (true, none, none), by decide⟩
  revert a b
  decide +revert

variable {α : Type} {R : α → α → Prop}

private theorem pad (hg : Guards R) {a b : α} (ha : R a a) (hb : R b b)
    (x : List α) (hl : x.length = m + 1) (hx : x.IsChain R) :
    ∃ p q, (a :: a :: p :: (x ++ [q, b, b])).IsChain R := by
  have hn : x ≠ [] := by intro he; simp [he] at hl
  obtain ⟨p, hp, hp'⟩ := hg.1 a (x.head hn)
  obtain ⟨q, hq, hq'⟩ := hg.1 (x.getLast hn) b
  refine ⟨p, q, List.isChain_cons_cons.mpr ⟨ha, List.isChain_cons_cons.mpr
    ⟨hp, List.isChain_cons.mpr ⟨?_, ?_⟩⟩⟩⟩
  · simpa [List.head?_append_of_ne_nil _ hn, List.head?_eq_some_head hn] using hp'
  · exact hx.append (by simp [hq', hb]) (by simpa [List.getLast?_eq_some_getLast hn] using hq)

variable [DecidableEq α] [Fintype α] [Nonempty α]
  {f : Option Bool → α} {e : Itinerary ≃ₜ layer h}

/-- Any admissible payload admits an open extension at a cost of six letters. -/
theorem lower (hc : Calibrated f ε n e) (hf : Full f h ε n) (hg : Guards (Next f)) (m : ℕ) :
    ∃ A, Separated h ε n (m + 6) A ∧
      (links f false).card ^ m ≤ A.card * ((m + 8) * (m + 8 - (m + 8).totient)) := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := hg.2
  obtain ⟨B, hB, hl, _⟩ := all_records hc hf m
  choose p q hp using fun x : B ↦
    pad hg ha hb x ((hl x).mp x.property).1 ((hl x).mp x.property).2
  let g := fun x : B ↦ a :: a :: p x :: (x.val ++ [q x, b, b])
  have hinj : Function.Injective g := by
    intro x y he
    simp only [g, List.cons.injEq] at he
    exact Subtype.ext (List.append_inj_left he.2.2.2
      (((hl x).mp x.property).1.trans ((hl y).mp y.property).1.symm))
  let D := Finset.univ.image g
  have hd (x) (hx : x ∈ D) :
      Guard a b x ∧ x.IsChain (Next f) ∧ x.length = m + 6 + 1 := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨p y :: (y.val ++ [q y]), by simp [g]⟩, hp y,
      by simp [g, ((hl y).mp y.property).1]⟩
  obtain ⟨C, hs, hcode, hcount⟩ := guarded D hab hd
  obtain ⟨A, hA, he, _⟩ := realize hc hf C hcode fun z hz ↦ (hd z (hs hz)).2.symm
  refine ⟨A, hA, ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hB] at hcount
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Deletion.Letter α))
  convert hcount using 1
  ring

omit [DecidableEq α] [Fintype α] [Nonempty α] in
private theorem close (hg : Guards R) (x : List α)
    (hl : x.length = m + 1) (hx : x.IsChain R) :
    ∃ p, ∀ t, ((x ++ [p]).rotate t).IsChain R := by
  have hn : x ≠ [] := by intro he; simp [he] at hl
  obtain ⟨p, hp, hp'⟩ := hg.1 (x.getLast hn) (x.head hn)
  have hs : (x ++ [p]).IsChain R :=
    hx.append (by simp) (by simpa [List.getLast?_eq_some_getLast hn] using hp)
  have ht : ((x ++ [p]) ++ (x ++ [p])).IsChain R := hs.append hs
    (by simpa [List.head?_append_of_ne_nil _ hn, List.head?_eq_some_head hn] using hp')
  refine ⟨p, fun t ↦ ?_⟩
  rw [List.rotate_eq_drop_append_take_mod]
  generalize t % (x ++ [p]).length = j
  rw [← List.take_append_drop j (x ++ [p])] at ht
  rw [List.append_assoc, ← List.append_assoc _ ((x ++ [p]).take j)] at ht
  exact ht.right_of_append.left_of_append

omit [Nonempty α] in
/-- A cubic cost bound valid even for the shortest closed extensions. -/
theorem closed_lower (hc : Calibrated f ε n e) (hf : Full f h ε n)
    (hg : Guards (Next f)) (m : ℕ) :
    ∃ A, Separated h ε n (m + 1) A ∧ Closed f h ε n (m + 1) A ∧
      (links f false).card ^ m ≤ A.card * (m + 2) ^ 3 := by
  classical
  obtain ⟨B, hB, hl, _⟩ := all_records hc hf m
  choose p hp using fun x : B ↦
    close hg x ((hl x).mp x.property).1 ((hl x).mp x.property).2
  let g := fun x : B ↦ x.val ++ [p x]
  have hinj : Function.Injective g := by
    intro x y he
    exact Subtype.ext (List.append_inj_left he
      (((hl x).mp x.property).1.trans ((hl y).mp y.property).1.symm))
  let D := Finset.univ.image g
  have hd (x) (hx : x ∈ D) :
      x.length = m + 1 + 1 ∧ ∀ t, (x.rotate t).IsChain (Next f) := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨by simp [g, ((hl y).mp y.property).1], hp y⟩
  obtain ⟨C, hs, hcode, hcount⟩ := greedy D fun x hx ↦ (hd x hx).1
  obtain ⟨A, hA, he, hcl⟩ := realize hc hf C hcode fun z hz ↦
    ⟨(hd z (hs hz)).1, by simpa using (hd z (hs hz)).2 0⟩
  refine ⟨A, hA, hcl (fun z hz ↦ (hd z (hs hz)).2), ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe, hB] at hcount
  rw [he]
  have : Nonempty α := ⟨f none⟩
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Deletion.Letter α))
  rwa [mul_left_comm C.card] at hcount

/-- Bounds indexed by payload length. The physical record has six extra guard and bridge
letters for the open lower bound, and one extra bridge for the closed lower bound. -/
def Bounds (f : Option Bool → α) (h ε : ℝ) (n q d b : ℕ) : Prop :=
  (∀ m, ∃ A, Separated h ε n (m + 6) A ∧
    d ^ m ≤ A.card * ((m + 8) * (m + 8 - (m + 8).totient))) ∧
  (∀ m, ∃ A, Separated h ε n (m + 1) A ∧ Closed f h ε n (m + 1) A ∧
    d ^ m ≤ A.card * (m + 2) ^ 3) ∧
  ∀ m A, Separated h ε n m A → A.card * (4 * m + b) ≤ q * d ^ (m + 1)

omit [Nonempty α] [Fintype α] in
theorem Bounds.prime {q d b : ℕ} (hb : Bounds f h ε n q d b) (hp : Nat.Prime (m + 8)) :
    ∃ A, Separated h ε n (m + 6) A ∧ d ^ m ≤ A.card * (m + 8) := by
  obtain ⟨A, hA, ha⟩ := hb.1 m
  rw [Nat.totient_prime hp, show m+8 - (m+8-1) = 1 by omega, mul_one] at ha
  exact ⟨A, hA, ha⟩

theorem intermediate_bounds (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    Bounds largeStay h ε n 8 7 11 := by
  obtain ⟨e, hc⟩ := calibrated_intermediate hh hs hl hu hn
  have hf := full_intermediate hh hs hl hu hn
  have hd : (links largeStay false).card = 7 := by decide
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m A ha ↦
    (Deletion.intermediate_bounds hh hs hl hu hn m).2 A (ordered ha)⟩
  · simpa only [hd] using lower hc hf guards_intermediate m
  · simpa only [hd] using closed_lower hc hf guards_intermediate m

theorem fine_bounds (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hl : 134 * h ^ 2 < ε) (hu : ε < h / 4) (hn : n ≠ 0) :
    Bounds id h ε n 18 9 17 := by
  obtain ⟨e, hc⟩ := calibrated_fine hh hs hl hu hn
  have hf := full_fine hh hs hl hu hn
  have hd : (links id false).card = 9 := by decide
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m A ha ↦
    (Deletion.fine_bounds hh hs hl hu hn m).2 A (ordered ha)⟩
  · simpa only [hd] using lower hc hf guards_fine m
  · simpa only [hd] using closed_lower hc hf guards_fine m

end

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
