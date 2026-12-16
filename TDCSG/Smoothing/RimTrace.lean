/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimPeriodic

/-!
# Switch parity and the full rim trace

The symbol `none` changes side. On a constant side the two symbols record
whether the winding is one. All three choices are available from either side.
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

abbrev Itinerary := {p // Legal p}
abbrev Block (k : ℕ) := Fin k → Option Bool

variable {k m n : ℕ} {h s : ℝ}

/-- Count switches among the half steps. -/
def switches (w : Block k) := ∑ i, if w i = none then 1 else 0

/-- The two classes of blocks, indexed by whether the number of switches is even. -/
def countParity (k : ℕ) (b : Bool) :=
  ∑ w : Block k, if decide (Even (switches w)) = b then 1 else 0

theorem countParity_succ (k : ℕ) (b : Bool) :
    countParity (k + 1) b = 2 * countParity k b + countParity k (!b) := by
  unfold countParity
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Option Bool)),
    Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool]
  have he (w : Block k) (c : Option Bool) :
      switches (Fin.snoc w c) = switches w + if c = none then 1 else 0 := by
    simp only [switches, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  cases b <;> simp only [Fin.snocEquiv_apply, he, ↓reduceIte, reduceCtorEq, Nat.even_add_one,
    add_zero, Bool.not_true, Bool.not_false, decide_eq_true_eq, decide_eq_false_iff_not,
    not_not] <;> ring

theorem parity_counts (k : ℕ) :
    countParity k true + countParity k false = 3 ^ k ∧
    countParity k true = countParity k false + 1 := by
  induction k with
  | zero => simp [countParity, switches]
  | succ k ih =>
    rw [countParity_succ, countParity_succ k false, pow_succ]
    simp only [Bool.not_true, Bool.not_false]
    omega

/-- Unambiguous three-way label including the transition to the next sign. -/
def mark (p : Itinerary) (j : ℤ) : Option Bool :=
  if (p.val j).1 = (p.val (j + 1)).1 then some (decide ((p.val j).2 = 1)) else none

def block (p : Itinerary) (j : ℤ) (k : ℕ) : Block k := fun i ↦ mark p (j + i.val)

private def nextSide (s : ℝ) (c : Option Bool) := if c = none then -s else s

private def edgeWinding (s : ℝ) (c : Option Bool) : ℤ :=
  if c = some false then if s = 1 then 2 else 0 else 1

private theorem next_next (s : ℝ) (c : Option Bool) :
    nextSide (nextSide s c) c = s := by cases c <;> simp [nextSide]

private theorem read_mark (p : Itinerary) (j : ℤ) :
    (p.val (j + 1)).1 = nextSide (p.val j).1 (mark p j) ∧
    (p.val j).2 = edgeWinding (p.val j).1 (mark p j) := by
  rcases p.property j with ⟨e, f, g | g⟩ | ⟨e, f, g | g⟩ | ⟨e, f, g⟩ | ⟨e, f, g⟩ <;>
    norm_num [mark, e, f, g, nextSide, edgeWinding]

/-- No restrictions on the unsigned code. One initial sign gives a unique past and future. -/
theorem exists_mark (hs : |s| = 1) (c : ℤ → Option Bool) :
    ∃ p : Itinerary, (p.val 0).1 = s ∧ mark p = c := by
  let f (j : ℤ) := Int.inductionOn' (motive := fun _ ↦ ℝ) j 0 s
    (fun i _ t ↦ nextSide t (c i)) (fun i _ t ↦ nextSide t (c (i - 1)))
  have hz : f 0 = s := Int.inductionOn'_self
  have he (j : ℤ) : f (j + 1) = nextSide (f j) (c j) := by
    by_cases hj : 0 ≤ j
    · exact Int.inductionOn'_add_one hj
    have hpred : f (j + 1 - 1) = nextSide (f (j + 1)) (c (j + 1 - 1)) :=
      Int.inductionOn'_sub_one (by omega : j + 1 ≤ 0)
    rw [add_sub_cancel_right] at hpred
    rw [hpred, next_next]
  have hf (j : ℤ) : |f j| = 1 := by
    have ha (t : ℝ) (a : Option Bool) : |nextSide t a| = |t| := by
      cases a <;> simp [nextSide]
    induction j using Int.induction_on with
    | zero => rwa [hz]
    | succ i ih => rw [he, ha, ih]
    | pred i ih =>
      have h := he (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      rwa [h, ha] at ih
  let p : Path := fun j ↦ (f j, edgeWinding (f j) (c j))
  have hp : Legal p := by
    intro j
    simp only [p, he j]
    rcases (abs_eq (by norm_num)).mp (hf j) with e | e <;>
      rcases c j with _ | _ | _ <;> norm_num [e, Edge, nextSide, edgeWinding]
  refine ⟨⟨p, hp⟩, hz, ?_⟩
  funext j
  simp only [mark, p, he j]
  have aux (r : ℝ) (a : Option Bool) (hr : |r| = 1) :
      (if r = nextSide r a then some (decide (edgeWinding r a = 1)) else none) = a := by
    rcases (abs_eq (by norm_num)).mp hr with e | e <;>
      rcases a with _ | _ | _ <;> norm_num [e, nextSide, edgeWinding]
  exact aux _ _ (hf j)

theorem side_after (p : Itinerary) (j : ℤ) (k : ℕ) :
    (p.val (j + k)).1 = (-1) ^ switches (block p j k) * (p.val j).1 := by
  induction k with
  | zero => simp [switches]
  | succ k ih =>
    have he : switches (block p j (k + 1)) =
        switches (block p j k) + if mark p (j + k) = none then 1 else 0 := by
      rw [switches, Fin.sum_univ_castSucc]
      rfl
    rw [Nat.cast_succ, ← add_assoc, (read_mark _ _).1, ih, he, pow_add]
    cases mark p (j + k) <;> simp [nextSide]

theorem same_side_iff (p : Itinerary) (j : ℤ) (k : ℕ) :
    (p.val (j + k)).1 = (p.val j).1 ↔ Even (switches (block p j k)) := by
  rw [side_after]
  by_cases he : Even (switches (block p j k))
  · simp [he, he.neg_one_pow]
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]
  rcases (abs_eq (by norm_num)).mp (p.property j).abs_sign with e | e <;> norm_num [e, he]

theorem itinerary_ext {p q : Itinerary} (h₀ : (p.val 0).1 = (q.val 0).1)
    (he : mark p = mark q) : p = q := by
  have hs (j : ℤ) : (p.val j).1 = (q.val j).1 := by
    induction j using Int.induction_on with
    | zero => exact h₀
    | succ i ih => rw [(read_mark p _).1, (read_mark q _).1, ih, he]
    | pred i ih =>
      have hp := (read_mark p (-(i : ℤ) - 1)).1
      have hq := (read_mark q (-(i : ℤ) - 1)).1
      rw [sub_add_cancel, ih, he] at hp
      rw [sub_add_cancel] at hq
      rw [hq] at hp
      simpa only [next_next] using congrArg (fun t ↦ nextSide t (mark q (-(i : ℤ) - 1))) hp.symm
  apply Subtype.ext
  funext j
  exact Prod.ext (hs j) (by rw [(read_mark p _).2, (read_mark q _).2, hs, he])

/-- A sign and a block fix all sign and winding readings in that interval. -/
theorem eq_on_block {p q : Itinerary} {j : ℤ}
    (hs : (p.val j).1 = (q.val j).1) (hb : block p j k = block q j k)
    (i : ℕ) (hi : i < k) : p.val (j + i) = q.val (j + i) := by
  have hm (l : ℕ) (hl : l < k) : mark p (j + l) = mark q (j + l) :=
    congrFun hb ⟨l, hl⟩
  have h : (p.val (j + i)).1 = (q.val (j + i)).1 := by
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      rw [Nat.cast_succ, ← add_assoc, (read_mark p _).1, (read_mark q _).1,
        ih (by omega), hm i (by omega)]
  exact Prod.ext h (by rw [(read_mark p _).2, (read_mark q _).2, h, hm i hi])

theorem shift_apply (p : Itinerary) (k : ℕ) (j : ℤ) :
    (shift^[k] p).val j = p.val (j + k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[k] p).val (1 + j) = _
    rw [ih, show 1 + j + k = j + ↑(k + 1) by omega]

theorem mark_shift (p : Itinerary) (k : ℕ) (j : ℤ) :
    mark (shift^[k] p) j = mark p (j + k) := by
  simp only [mark, shift_apply, add_right_comm j 1]

theorem shift_fixed_iff (p : Itinerary) (k : ℕ) :
    shift^[k] p = p ↔ Function.Periodic (mark p) (k : ℤ) ∧ Even (switches (block p 0 k)) := by
  rw [← same_side_iff, ← shift_apply]
  constructor
  · intro he
    exact ⟨fun j ↦ by rw [← mark_shift, he], by rw [he]⟩
  · rintro ⟨hp, hs⟩
    exact itinerary_ext hs (funext fun j ↦ (mark_shift p k j).trans (hp j))

def upper (p : Itinerary) (j : ℤ) : Bool := decide (0 < (p.val j).1)

theorem sign_of_upper (p : Itinerary) (j : ℤ) :
    (p.val j).1 = if upper p j then 1 else -1 := by
  rcases (abs_eq (by norm_num)).mp (p.property j).abs_sign with e | e <;> norm_num [upper, e]

private theorem periodic_mark_eq {p q : Itinerary} (hk : 0 < k)
    (hp : Function.Periodic (mark p) (k : ℤ)) (hq : Function.Periodic (mark q) (k : ℤ))
    (he : block p 0 k = block q 0 k) : mark p = mark q := by
  funext j
  let i : Fin k := ⟨(j % k).toNat, by
    have := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < k)
    omega⟩
  have hi : (0 : ℤ) + i.val + (j / k) • (k : ℤ) = j := by
    simp only [i, Int.toNat_of_nonneg (Int.emod_nonneg j (by omega : (k : ℤ) ≠ 0)),
      zero_add, zsmul_eq_mul, Int.cast_id, mul_comm (j / k), Int.emod_add_mul_ediv]
  rw [← hi, hp.zsmul, hq.zsmul]
  exact congrFun he i

theorem card_shift_fixed (hk : 0 < k) :
    Nat.card {p : Itinerary // shift^[k] p = p} = 3 ^ k + 1 := by
  let X := {p : Itinerary // shift^[k] p = p}
  let Y := {w : Block k // Even (switches w)}
  let f : X → Bool × Y := fun p ↦
    (upper p.val 0, ⟨block p.val 0 k, ((shift_fixed_iff _ _).mp p.property).2⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have eq : upper p.val 0 = upper q.val 0 := congrArg Prod.fst he
      refine Subtype.ext (itinerary_ext ?_ (periodic_mark_eq hk
        ((shift_fixed_iff _ _).mp p.property).1 ((shift_fixed_iff _ _).mp q.property).1
        (congrArg Subtype.val (congrArg Prod.snd he))))
      rw [sign_of_upper p.val, sign_of_upper q.val, eq]
    · rintro ⟨b, w⟩
      let u (i : ℕ) := w.val ⟨i % k, Nat.mod_lt i hk⟩
      obtain ⟨c, hc, hu⟩ := extend_periodic (f := u) (m := k) (fun i ↦ by simp [u])
      obtain ⟨p, hs, he⟩ := exists_mark
        (show |(if b then (1 : ℝ) else -1)| = 1 by cases b <;> norm_num) c
      have hw : block p 0 k = w.val := by
        funext i
        simp [block, he, hu, u, Nat.mod_eq_of_lt i.isLt]
      have hp : shift^[k] p = p := (shift_fixed_iff _ _).mpr
        ⟨he.symm ▸ hc, by rw [hw]; exact w.property⟩
      refine ⟨⟨p, hp⟩, Prod.ext ?_ (Subtype.ext hw)⟩
      change upper p 0 = b
      cases b <;> norm_num [upper, hs]
  have hy : Nat.card Y = countParity k true := by
    simp [Y, Nat.card_eq_fintype_card, Fintype.card_subtype, countParity]
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, hy,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  have := parity_counts k
  omega

/-- The conjugacy carries iterates to the original disk word. -/
theorem conjugacy_word (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) :
    ∃ e : Itinerary ≃ₜ layer h, ∀ (p : Itinerary) (m : ℕ),
      (word 1 n h)^[m] (e p) = (e (shift^[2 * m] p)).val := by
  obtain ⟨e, he⟩ := conjugacy hh hs
  refine ⟨e, fun p m ↦ ?_⟩
  rw [word_eq_cycle hn, cycle_iterate]
  generalize 2 * m = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', (he _).2]

/-- Full-layer fixed points of the actual word iterate, counting starting sites. -/
theorem card_layer_fixed (hh : 0 < h) (hs : h ≤ 1 / 100) (hn : n ≠ 0) (hm : 0 < m) :
    Nat.card {a : ℂ // a ∈ layer h ∧ (word 1 n h)^[m] a = a} = 9 ^ m + 1 := by
  obtain ⟨e, he⟩ := conjugacy_word hh hs hn
  let X := {a : ℂ // a ∈ layer h ∧ (word 1 n h)^[m] a = a}
  let f : {p : Itinerary // shift^[2 * m] p = p} → X :=
    fun p ↦ ⟨e p.val, (e p.val).property, by rw [he, p.property]⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h ↦ Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : X ↦ z.val) h)))
    · rintro ⟨a, ha, hw⟩
      obtain ⟨p, hp⟩ := e.surjective ⟨a, ha⟩
      refine ⟨⟨p, e.injective (Subtype.ext ?_)⟩,
        Subtype.ext (congrArg (fun z : layer h ↦ z.val) hp)⟩
      rw [← he, hp]
      exact hw
  rw [← Nat.card_congr (Equiv.ofBijective f hf), card_shift_fixed (by omega : 0 < 2 * m),
    pow_mul]
  norm_num

variable {c : ℤ → Option Bool} {a : ℂ}

/-- The physical point with a prescribed initial side and bi-infinite ternary code. -/
def SignedCode (h s : ℝ) (c : ℤ → Option Bool) (a : ℂ) : Prop :=
  ∃ (p : Itinerary) (z : ℤ → ℂ), Orbit h z ∧ Reads h p z ∧ z 0 = a ∧
    (p.val 0).1 = s ∧ mark p = c

theorem unique_signedCode (hh : 0 < h) (hs : h ≤ 1 / 100) (hsig : |s| = 1)
    (c : ℤ → Option Bool) : ∃! a, SignedCode h s c a := by
  obtain ⟨p, hp, he⟩ := exists_mark hsig c
  obtain ⟨z, ⟨hz, hr⟩, hu⟩ := unique_orbit hh hs p.property
  refine ⟨z 0, ⟨p, z, hz, hr, rfl, hp, he⟩, ?_⟩
  rintro _ ⟨q, y, hy, hq, rfl, hi, hc⟩
  have eq : q = p := itinerary_ext (hi.trans hp.symm) (hc.trans he.symm)
  subst q
  exact congrFun (hu y ⟨hy, hq⟩) 0

theorem SignedCode.mem_side (ha : SignedCode h s c a) :
    a ∈ layer h ∧ 0 < s * a.im := by
  obtain ⟨p, z, hz, hr, rfl, rfl, _⟩ := ha
  exact ⟨⟨z, hz, rfl⟩, (hr 0).1⟩

/-- The multiplier for transport of the imaginary side over a block of half steps. -/
def sideFactor (c : ℤ → Option Bool) (k : ℕ) : ℝ :=
  (-1) ^ switches (fun i : Fin k ↦ c i.val)

theorem SignedCode.transport (ha : SignedCode h s c a) (hn : n ≠ 0)
    (hc : Function.Periodic c ((2 * m : ℕ) : ℤ)) :
    SignedCode h (sideFactor c (2 * m) * s) c ((word 1 n h)^[m] a) := by
  obtain ⟨p, z, hz, hr, rfl, rfl, rfl⟩ := ha
  let k : ℤ := (2 * m : ℕ)
  refine ⟨⟨_, p.property.translate k⟩, _, hz.translate k, hr.translate k, ?_, ?_, ?_⟩
  · rw [word_eq_cycle hn, cycle_iterate, hz.iterate, add_zero]
  · have hb : block p 0 (2 * m) = fun i ↦ mark p i.val := by
      funext i
      simp [block]
    simpa [k, hb, sideFactor] using side_after p 0 (2 * m)
  · funext j
    rw [← hc j]
    simp only [mark, k, add_comm j, add_assoc]

/-- Forgetting the initial side can hide a doubling of the return time.
A block with negative multiplier exchanges the two physical lifts. -/
theorem SignedCode.return_iff (ha : SignedCode h s c a) (hh : 0 < h) (hs : h ≤ 1 / 100)
    (hn : n ≠ 0) (hc : Function.Periodic c ((2 * m : ℕ) : ℤ)) :
    (word 1 n h)^[2 * m] a = a ∧ ((word 1 n h)^[m] a = a ↔ sideFactor c (2 * m) = 1) := by
  have hsig : |s| = 1 := by
    obtain ⟨p, _, _, _, _, rfl, _⟩ := ha
    exact (p.property 0).abs_sign
  have he := ha.transport hn hc
  have hu := unique_signedCode hh hs hsig c
  have hd : sideFactor c (2 * m) = 1 ∨ sideFactor c (2 * m) = -1 := by
    unfold sideFactor
    exact (Nat.even_or_odd _).imp Even.neg_one_pow Odd.neg_one_pow
  constructor
  · have hf := he.transport hn hc
    rw [two_mul m, Function.iterate_add_apply]
    apply hu.unique _ ha
    rcases hd with h | h <;> simpa only [h, one_mul, neg_one_mul, neg_neg] using hf
  · constructor
    · intro hw
      rw [hw] at he
      rcases hd with hf | hf
      · exact hf
      have hpos := he.mem_side.2
      rw [hf, neg_one_mul, neg_mul] at hpos
      linarith [ha.mem_side.2]
    · intro hf
      rw [hf, one_mul] at he
      exact hu.unique he ha

end

end TDCSG.Smoothing.Horseshoe.Rim
