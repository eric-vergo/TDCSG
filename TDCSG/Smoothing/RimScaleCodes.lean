/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimScaleGeometry

/-!
# Reading two incident marks at prescribed times
-/

@[expose] public section

open Set Dynamics

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

/-- Number of maximal runs of consecutive word times, counted by their right endpoints. -/
def runs (I : Finset ℕ) := (I.filter fun i ↦ i + 1 ∉ I).card

variable {α : Type} [DecidableEq α] (f : Option Bool → α)

/-- Joint choices of two readings and change of side across a pair of observations. -/
def links (gap : Bool) : Finset (α × α × Bool) :=
  Finset.univ.image fun x : Option Bool × Option Bool × Bool ↦
    (f x.1, f x.2.1, (x.1.isNone ^^ x.2.1.isNone) ^^ (gap && x.2.2))

private theorem next_upper (p : Itinerary) (j : ℤ) :
    upper p (j + 1) = (upper p j ^^ (mark p j).isNone) := by
  rcases p.property j with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;>
    norm_num [upper, mark, a, b]

private theorem at_mark (j : ℤ) (b : Bool) (c : ℤ → Option Bool) :
    ∃ p : Itinerary, upper p j = b ∧ mark p = c := by
  obtain ⟨q, hq, hc⟩ := exists_mark (s := if b then 1 else -1)
    (by cases b <;> norm_num) (fun k ↦ c (k + j))
  let p : Path := fun k ↦ q.val (k - j)
  have hp : Legal p := by
    intro k
    unfold p
    rw [show k + 1 - j = k - j + 1 by omega]
    exact q.property _
  refine ⟨⟨p, hp⟩, ?_, ?_⟩
  · cases b <;> norm_num [upper, p, hq]
  · funext k
    have e : mark ⟨p, hp⟩ k = mark q (k - j) := by
      simp only [mark, p, show k + 1 - j = k - j + 1 by omega]
    simp [e, hc]

private def joinRead (p : Itinerary) (j k : ℤ) :=
  (f (mark p j), f (mark p (k - 1)), upper p j ^^ upper p k)

private theorem joinRead_mem (p : Itinerary) (j k : ℤ) (hjk : j + 2 ≤ k) :
    joinRead f p j k ∈ links f (decide (j + 2 < k)) := by
  refine Finset.mem_image.mpr ⟨(mark p j, mark p (k - 1),
    ((mark p j).isNone ^^ (mark p (k - 1)).isNone) ^^ (upper p j ^^ upper p k)),
    Finset.mem_univ _, ?_⟩
  by_cases e : j + 2 < k
  · simp [joinRead, e]
    grind
  · have hk : k = j + 1 + 1 := by omega
    subst k
    simp [joinRead, e, next_upper]

private theorem constant_upper {p : Itinerary} {j k : ℤ} (h : j ≤ k)
    (hc : ∀ i, j ≤ i → i < k → mark p i = some true) : upper p k = upper p j := by
  induction k, h using Int.leInduction with
  | base => rfl
  | succ k hk ih =>
    rw [next_upper, hc k hk (by omega), ih (by intros; apply hc <;> omega)]
    simp

private theorem extend_link (p : Itinerary) (j k : ℤ) (hjk : j + 2 ≤ k)
    (a : ↥(links f (decide (j + 2 < k)))) :
    ∃ q : Itinerary, joinRead f q j k = a.val ∧
      (∀ i, i ≤ j → upper q i = upper p i) ∧ (∀ i, i < j → mark q i = mark p i) := by
  obtain ⟨⟨x, y, b⟩, _, e⟩ := Finset.mem_image.mp a.property
  let c (i : ℤ) := if i < j then mark p i else if i = j then x else if i = k - 1 then y
    else if i = j + 1 ∧ b then none else some true
  obtain ⟨q, hq, hc⟩ := at_mark j (upper p j) c
  have hm (i : ℤ) (hi : i < j) : mark q i = mark p i := by simp [hc, c, hi]
  refine ⟨q, ?_, ?_, hm⟩
  · have h₁ : mark q j = x := by simp [hc, c]
    have h₂ : mark q (k - 1) = y := by
      simp [hc, c, show ¬ k - 1 < j by omega, show k - 1 ≠ j by omega]
    have h₃ : upper q k = (upper q (k - 1) ^^ y.isNone) := by
      rw [← h₂, ← next_upper, sub_add_cancel]
    rw [← e, joinRead, h₁, h₂, h₃]
    simp only [Prod.mk.injEq, true_and]
    by_cases h : j + 2 < k
    · have ht : upper q (k - 1) = upper q (j + 1 + 1) := by
        apply constant_upper (by omega)
        intro i hi hi'
        simp only [hc, c]
        split_ifs <;> first | rfl | omega
      have hx : mark q (j + 1) = if b then none else some true := by
        simp [hc, c, show j + 1 ≠ k - 1 by omega]
      rw [ht, next_upper, next_upper, h₁, hx]
      cases b <;> simp [h]
    · rw [show k - 1 = j + 1 by omega, next_upper, h₁]
      simp [h]
  · intro i hi
    induction i, hi using Int.leInductionDown with
    | base => exact hq
    | pred i hi ih =>
      have hiq := next_upper q (i - 1)
      have hip := next_upper p (i - 1)
      rw [sub_add_cancel, hm _ (by omega), ih] at hiq
      rw [sub_add_cancel] at hip
      rw [hip] at hiq
      simpa using hiq.symm


private theorem runs_insert {I : Finset ℕ} {t : ℕ} (hI : I.Nonempty) (ht : ∀ i ∈ I, i < t) :
    runs (insert t I) = runs I + if I.max' hI + 1 < t then 1 else 0 := by
  let s := I.max' hI
  have hs : s ∈ I := I.max'_mem _
  have hlt := ht s hs
  have hub : ∀ i ∈ I, i ≤ s := fun i hi ↦ Finset.le_max' _ _ hi
  have hnot : t ∉ I := fun h ↦ lt_irrefl _ (ht t h)
  have ht' : t + 1 ∉ I := fun h ↦ by have := ht _ h; omega
  unfold runs
  rw [Finset.filter_insert, ite_eq_left (by simp [ht']), Finset.card_insert_of_notMem
    (by simp [hnot])]
  split
  · rename_i hg
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    grind
  · have he : (I.filter fun i ↦ i + 1 ∉ insert t I) =
        (I.filter fun i ↦ i + 1 ∉ I).erase s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      grind
    have hm : s ∈ I.filter fun i ↦ i + 1 ∉ I :=
      Finset.mem_filter.mpr ⟨hs, fun h ↦ by have := hub _ h; omega⟩
    rw [he, Finset.card_erase_add_one hm, add_zero]


private def tick (i : ℕ) : ℤ := ↑(2 * i)

/-- Equality of the readings at one full-word time, excluding the outgoing mark. -/
private def leftRead (p : Itinerary) (i : ℕ) :=
  (upper p (tick i), f (mark p (tick i - 1)))

private def prefixEq (I : Finset ℕ) (t : ℕ) (p q : Itinerary) :=
  ∀ i ∈ I, leftRead f p i = leftRead f q i ∧
    (i < t → f (mark p (tick i)) = f (mark q (tick i)))

omit [DecidableEq α] in
private theorem prefix_insert {I : Finset ℕ} {s t : ℕ} (hs : s ∈ I)
    (hub : ∀ i ∈ I, i ≤ s) (hlt : s < t) (p q : Itinerary) :
    prefixEq f (insert t I) t p q ↔ prefixEq f I s p q ∧
      joinRead f p (tick s) (tick t) = joinRead f q (tick s) (tick t) := by
  constructor
  · intro he
    have a := he s (Finset.mem_insert_of_mem hs)
    have b := he t (Finset.mem_insert_self _ _)
    refine ⟨fun i hi ↦ ⟨(he i (Finset.mem_insert_of_mem hi)).1,
      fun h ↦ (he i (Finset.mem_insert_of_mem hi)).2 (h.trans hlt)⟩, ?_⟩
    simp only [leftRead, Prod.mk.injEq] at a b
    rw [joinRead, joinRead, a.1.1, a.2 hlt, b.1.1, b.1.2]
  · rintro ⟨he, hj⟩ i hi
    have a := (he s hs).1
    simp only [joinRead, leftRead, Prod.mk.injEq] at a hj
    rw [a.1] at hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨Prod.ext ?_ hj.2.1, by omega⟩
      exact Bool.xor_right_inj.mp hj.2.2
    · refine ⟨(he i hi).1, fun _ ↦ ?_⟩
      rcases (hub i hi).eq_or_lt with rfl | h
      · exact hj.1
      · exact (he i hi).2 h

variable [Fintype α]

private theorem prefixes (hf : Function.Surjective f)
    (hc : 2 * Fintype.card α * Fintype.card α = (links f true).card)
    (I : Finset ℕ) (hI : I.Nonempty) :
    ∃ (B : Type) (_ : Fintype B) (u : Itinerary → B), Function.Surjective u ∧
      (∀ p q, u p = u q ↔ prefixEq f I (I.max' hI) p q) ∧
      Fintype.card B * Fintype.card α =
        (links f true).card ^ runs I * (links f false).card ^ (I.card - runs I) := by
  induction I using Finset.induction_on_max with
  | empty => simp at hI
  | insert t I ht ih =>
    have hm : (insert t I).max' hI = t := by
      apply le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (ht i hi).le
    rw [hm]
    rcases I.eq_empty_or_nonempty with rfl | h
    · refine ⟨Bool × α, inferInstance, fun p ↦ leftRead f p t, ?_, ?_, ?_⟩
      · rintro ⟨b, a⟩
        obtain ⟨x, hx⟩ := hf a
        obtain ⟨p, hp, he⟩ := at_mark (tick t) b (fun _ ↦ x)
        exact ⟨p, by simp [leftRead, hp, he, hx]⟩
      · simp [prefixEq]
      · have hrun : runs (insert t ∅) = 1 := by
          unfold runs
          rw [Finset.filter_insert, ite_eq_left (by simp), Finset.filter_empty]
          rfl
        rw [hrun]
        simp only [Fintype.card_prod, Fintype.card_bool, Finset.card_insert_of_notMem
          (Finset.notMem_empty _), Finset.card_empty, zero_add, tsub_self, pow_zero, pow_one,
          mul_one]
        exact hc
    let s := I.max' h
    have hs : s ∈ I := I.max'_mem _
    have hlt := ht s hs
    have hub : ∀ i ∈ I, i ≤ s := fun i hi ↦ Finset.le_max' _ _ hi
    have hst : tick s + 2 ≤ tick t := by unfold tick; omega
    let L := links f (decide (tick s + 2 < tick t))
    obtain ⟨B, inst, u, hu, he, hcard⟩ := ih h
    refine ⟨B × ↥L, inferInstance,
      fun p ↦ (u p, ⟨joinRead f p (tick s) (tick t), joinRead_mem f p _ _ hst⟩), ?_, ?_, ?_⟩
    · rintro ⟨b, a⟩
      obtain ⟨p, hp⟩ := hu b
      obtain ⟨q, hq, hside, hmark⟩ := extend_link f p _ _ hst a
      refine ⟨q, Prod.ext ?_ (Subtype.ext hq)⟩
      change u q = b
      rw [← hp, he]
      intro i hi
      have hi' : tick i ≤ tick s := by have := hub i hi; unfold tick; omega
      refine ⟨by rw [leftRead, leftRead, hside _ hi', hmark _ (by omega)], ?_⟩
      intro hlt'
      rw [hmark _ (by unfold tick s; omega)]
    · intro p q
      rw [prefix_insert f hs hub hlt, Prod.mk.injEq, he, Subtype.mk.injEq]
    · rw [Fintype.card_prod, Fintype.card_coe, mul_right_comm, hcard, runs_insert h ht,
        Finset.card_insert_of_notMem (fun h ↦ lt_irrefl _ (ht t h))]
      have hn : runs I ≤ I.card := Finset.card_filter_le _ _
      by_cases hg : s + 1 < t
      · have heq : tick s + 2 < tick t := by unfold tick; omega
        simp only [L, heq, decide_true, show I.max' h + 1 < t from hg, ↓reduceIte,
          Nat.add_sub_add_right, pow_succ]
        ring
      · have heq : ¬ tick s + 2 < tick t := by unfold tick; omega
        simp only [L, heq, decide_false, show ¬ I.max' h + 1 < t from hg, ↓reduceIte,
          add_zero, show I.card + 1 - runs I = I.card - runs I + 1 by omega, pow_succ]
        ring


/-- A finite alphabet for all readings on a nonempty set of times. A gap admits
an extra free change of side, irrespective of its length. -/
theorem sampled_codes (hf : Function.Surjective f)
    (hc : 2 * Fintype.card α * Fintype.card α = (links f true).card)
    (I : Finset ℕ) (hI : I.Nonempty) :
    ∃ (B : Type) (_ : Fintype B) (u : Itinerary → B), Function.Surjective u ∧
      (∀ p q, u p = u q ↔ ∀ i ∈ I, upper p ↑(2 * i) = upper q ↑(2 * i) ∧
        f (mark p (↑(2 * i) - 1)) = f (mark q (↑(2 * i) - 1)) ∧
        f (mark p ↑(2 * i)) = f (mark q ↑(2 * i))) ∧
      Fintype.card B =
        (links f true).card ^ runs I * (links f false).card ^ (I.card - runs I) := by
  obtain ⟨B, inst, u, hu, he, hcard⟩ := prefixes f hf hc I hI
  let s := I.max' hI
  refine ⟨B × α, inferInstance, fun p ↦ (u p, f (mark p (tick s))), ?_, ?_,
    by rw [Fintype.card_prod, hcard]⟩
  · rintro ⟨b, a⟩
    obtain ⟨x, hx⟩ := hf a
    obtain ⟨p, hp⟩ := hu b
    let j := tick s
    let l : ↥(links f (decide (j + 2 < j + 2))) :=
      ⟨(f x, f none, (x.isNone ^^ (none : Option Bool).isNone) ^^
        (decide (j + 2 < j + 2) && false)),
        Finset.mem_image.mpr ⟨(x, none, false), Finset.mem_univ _, rfl⟩⟩
    obtain ⟨q, hq, hside, hmark⟩ := extend_link f p j (j + 2) le_rfl l
    refine ⟨q, Prod.ext ?_ ((congrArg Prod.fst hq).trans hx)⟩
    change u q = b
    rw [← hp, he]
    intro i hi
    have hle : i ≤ s := Finset.le_max' _ _ hi
    have ht : tick i ≤ j := by unfold j tick; omega
    refine ⟨by rw [leftRead, leftRead, hside _ ht, hmark _ (by omega)], ?_⟩
    intro hlt
    rw [hmark _ (by unfold j tick s; omega)]
  · intro p q
    rw [Prod.mk.injEq, he]
    constructor
    · rintro ⟨ha, hb⟩ i hi
      obtain ⟨h₁, h₂⟩ := ha i hi
      refine ⟨congrArg Prod.fst h₁, congrArg Prod.snd h₁, ?_⟩
      rcases (show i ≤ s from Finset.le_max' _ _ hi).eq_or_lt with rfl | h
      · exact hb
      · exact h₂ h
    · intro h
      exact ⟨fun i hi ↦ ⟨Prod.ext (h i hi).1 (h i hi).2.1, fun _ ↦ (h i hi).2.2⟩,
        (h s (I.max'_mem _)).2.2⟩


/-- Possible missing marks for a gap of `g` words, given all exterior marks and
the two sides adjoining the gap. Witnesses are actual two-sided trajectories. -/
def gapWords (h : ℝ) (j : ℤ) (g : ℕ) (a b : Bool) (c : ℤ → Option Bool) :
    Set (Block (2 * g)) :=
  {w | ∃ (p : Itinerary) (z : ℤ → ℂ), Orbit h z ∧ Reads h p z ∧ upper p j = a ∧
    upper p (j + ↑(2 * g)) = b ∧ block p j (2 * g) = w ∧
    ∀ i, i < j ∨ j + ↑(2 * g) ≤ i → mark p i = c i}

theorem card_gapWords {h : ℝ} (hh : 0 < h) (hs : h ≤ 1 / 100) (j : ℤ) (g : ℕ)
    (a b : Bool) (c : ℤ → Option Bool) :
    Nat.card ↥(gapWords h j g a b c) =
      if a = b then (9 ^ g + 1) / 2 else (9 ^ g - 1) / 2 := by
  classical
  have parity (p : Itinerary) :
      decide (Even (switches (block p j (2 * g)))) =
        decide (upper p j = upper p (j + ↑(2 * g))) := by
    apply decide_eq_decide.mpr
    rw [← same_side_iff, sign_of_upper, sign_of_upper p j]
    cases upper p j <;> cases upper p (j + ↑(2 * g)) <;> norm_num
  have he : gapWords h j g a b c =
      {w : Block (2 * g) | decide (Even (switches w)) = decide (a = b)} := by
    ext w
    constructor
    · rintro ⟨p, z, _, _, ha, hb, rfl, _⟩
      simp only [mem_ofPred_eq, parity, ha, hb]
    · intro hw
      let d (i : ℤ) := if hd : j ≤ i ∧ i < j + ↑(2 * g) then
        w ⟨(i - j).toNat, by omega⟩ else c i
      obtain ⟨p, ha, hm⟩ := at_mark j a d
      obtain ⟨z, ⟨hz, hr⟩, _⟩ := unique_orbit hh hs p.property
      have hb : block p j (2 * g) = w := by
        funext k
        simp only [block, hm, d, dite_eq_left (by omega :
          j ≤ j + k.val ∧ j + k.val < j + ↑(2 * g))]
        congr 1
        exact Fin.ext (by simp)
      refine ⟨p, z, hz, hr, ha, ?_, hb, ?_⟩
      · have hpar := parity p
        rw [hb, ha, show decide (Even (switches w)) = decide (a = b) from hw] at hpar
        revert hpar
        cases a <;> cases b <;> cases upper p (j + ↑(2 * g)) <;> decide
      · intro i hi
        rw [hm]
        exact dite_eq_right (by omega)
  have hcard : Nat.card ↥(gapWords h j g a b c) = countParity (2 * g) (decide (a = b)) := by
    rw [he, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    rfl
  have hp := parity_counts (2 * g)
  rw [pow_mul, show (3 : ℕ) ^ 2 = 9 by rfl] at hp
  rw [hcard]
  split <;> rename_i hab <;> simp only [hab, decide_true, decide_false] <;> omega

end

end TDCSG.Smoothing.Horseshoe.Rim
