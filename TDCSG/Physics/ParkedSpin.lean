/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinMask

/-! # Spin masks on the entire strict half-turn register -/

@[expose] public section

open Equiv Metric Set Filter TDCSG.Family

namespace TDCSG.Physics.ParkedSpin

open SpinMask

noncomputable section

variable {N : ℕ} [NeZero N] {R : ℝ}

/-- A proper marked arc with strict half-turn exits. The unique entering edge
expresses contiguity in the cyclic left order. -/
structure Register (N : ℕ) [NeZero N] (R : ℝ) extends SpinMask.Register N R where
  entry : ZMod N
  last : ZMod N
  edge : ∀ i, (¬ dist (site i) rightCenter < R ∧ dist (site (i + 1)) rightCenter < R)
    ↔ i = entry
  edge_out : ∀ i, (dist (site i) rightCenter < R ∧ ¬ dist (site (i + 1)) rightCenter < R)
    ↔ i = last
  exit_left : ∀ i, dist (site i) rightCenter < R →
    R < dist (rightPower 2 R (site i)) leftCenter

/-- The labels include a separate parked copy of every marked site. -/
abbrev Label (P : Register N R) :=
  ZMod N ⊕ {i : ZMod N // dist (P.site i) rightCenter < R}

/-- The actual location of each main or parked label. -/
def location (P : Register N R) : Label P → ℂ
  | .inl i => P.site i
  | .inr i => rightPower 2 R (P.site i)

/-- The plane action is globally trivial, with the requested sign on every
spin fibre over the enlarged register. -/
def Realizes (P : Register N R) (w : Word) (S : Finset (Label P)) : Prop := by
  classical
  exact (eval N 2 R w).1 = 1 ∧ ∀ i (v : SpinFiber),
    (eval N 2 R w).2 (location P i, v) =
      (location P i, if i ∈ S then -v else v)

/-- The predicted supports of signs of planar identity words. -/
def Classification (P : Register N R) : Prop := by
  classical
  exact ∀ S : Finset (Label P), (∃ w, Realizes P w S) ↔ Odd N ∨ Even S.card

/-- Radius two has genuine strict registers with a prescribed arc width. -/
theorem exists_at_two {k : ℕ} (hk : 0 < k) (hN : 2 * k ≤ N) (hN' : N ≤ 2 * (k + 1)) :
    ∃ P : Register N 2, ∀ i, dist (P.site i) rightCenter < 2 ↔ i.val < k := by
  obtain ⟨P, hm, he⟩ := two_exit_register hk hN hN' (M := 2) (by decide)
  refine ⟨⟨P, -1, (k - 1 : ℕ), ?_, ?_, fun i hi ↦ (he i ((hm i).mp hi)).1⟩, hm⟩
  · intro i
    simp only [hm]
    by_cases hv : i.val + 1 = N
    · have hi : i + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hv, ZMod.natCast_self]
      have hi' : i = -1 := eq_neg_of_add_eq_zero_left hi
      have hnot : ¬ i.val < k := by omega
      exact ⟨fun _ ↦ hi', fun _ ↦ ⟨hnot, by simpa [hi] using hk⟩⟩
    · have hlt := ZMod.val_lt i
      have ha : (i + 1).val = i.val + 1 := by
        calc
          _ = ((↑(i.val + 1) : ZMod N)).val := by simp
          _ = _ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      refine ⟨fun h ↦ False.elim (by rw [ha] at h; omega), fun h ↦ False.elim ?_⟩
      have hz : i + 1 = 0 := by simp [h]
      simp [hz] at ha
  · intro i
    simp only [hm]
    have hi := ZMod.val_lt i
    have hlast : ((↑(k - 1) : ZMod N)).val = k - 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    by_cases hv : i.val + 1 = N
    · have hn : ¬ i.val < k := by omega
      simp only [hn, false_and, false_iff]
      intro he
      have := congrArg ZMod.val he
      rw [hlast] at this
      omega
    · have ha : (i + 1).val = i.val + 1 := by
        calc
          _ = ((↑(i.val + 1) : ZMod N)).val := by simp
          _ = _ := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [ha]
      constructor
      · intro h
        apply ZMod.val_injective N
        rw [hlast]
        omega
      · intro h
        have := congrArg ZMod.val h
        rw [hlast] at this
        omega

private theorem radius_pos (P : Register N R) : 0 < R :=
  (dist_nonneg (x := P.site 0) (y := leftCenter)).trans_lt (P.left 0)

private theorem rightPower_two : rightPower 2 R = permB 2 R := by simp [rightPower]

private theorem rightPower_two_inv : (rightPower 2 R)⁻¹ = rightPower 2 R := by
  rw [rightPower_inv (by decide), rightPower]

private theorem location_injective (P : Register N R) : Function.Injective (location P) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (P.injective h)
    | inr j => exact False.elim ((P.exit_left j j.property).not_gt (by
        change dist (location P (.inr j)) leftCenter < R
        rw [← h]
        exact P.left i))
  | inr i =>
    cases y with
    | inl j => exact False.elim ((P.exit_left i i.property).not_gt (by
        change dist (location P (.inr i)) leftCenter < R
        rw [h]
        exact P.left j))
    | inr j => exact congrArg Sum.inr (Subtype.ext (P.injective ((rightPower 2 R).injective h)))

private theorem gate_eval_left (P : Register N R) (k : ℕ) :
    (eval N 2 R [(false, (k : ℤ))]).1 = permA N R ^ k := by
  rw [eval_single, gate_zpow_fst (radius_pos P).le, zpow_natCast]
  rfl

private theorem gate_eval_right (P : Register N R) :
    (eval N 2 R [(true, 1)]).1 = permB 2 R := by
  rw [eval_single, zpow_one, gate_fst (radius_pos P).le]
  rfl

private theorem right_apply_main (P : Register N R) (i : ZMod N) :
    permB 2 R (location P (.inl i)) =
      if h : dist (P.site i) rightCenter < R then location P (.inr ⟨i, h⟩)
      else location P (.inl i) := by
  classical
  split_ifs with h
  · simp [location, rightPower_two]
  · exact diskRotation_of_notMem (mem_closedBall.not.mpr
      (lt_of_le_of_ne (le_of_not_gt h) (P.clear i).symm).not_ge)

private theorem right_apply_parked (P : Register N R) (i : {i // dist (P.site i) rightCenter < R}) :
    permB 2 R (location P (.inr i)) = location P (.inl i) := by
  change permB 2 R (rightPower 2 R (P.site i)) = P.site i
  rw [← rightPower_two]
  calc
    _ = (rightPower 2 R)⁻¹ (rightPower 2 R (P.site i)) := by
      rw [rightPower_two_inv]
    _ = _ := (rightPower 2 R).symm_apply_apply _

/-- The monoid generated by access-word conjugates of the left full turn. -/
def leftTests (N : ℕ) (R : ℝ) : Submonoid Lift :=
  Submonoid.closure (Set.range fun u : Word ↦ eval N 2 R (test false N u))

omit [NeZero N] in
private theorem conjugate_leftTests (u : Word) {g : Lift} (hg : g ∈ leftTests N R) :
    (eval N 2 R u)⁻¹ * g * eval N 2 R u ∈ leftTests N R := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨v, rfl⟩ := hg
    apply Submonoid.subset_closure
    exact ⟨v ++ u, by simp only [test, eval_append, eval_single, eval_undo, mul_inv_rev, mul_assoc]⟩
  | one => simp
  | mul g h _ _ hg hh =>
    convert (leftTests N R).mul_mem hg hh using 1
    simp [mul_assoc]

private def Has (P : Register N R) (s : Label P → Prop) : Prop := by
  classical
  exact ∃ w : Word, eval N 2 R w ∈ leftTests N R ∧
    (eval N 2 R w).1 = 1 ∧ ∀ i (v : SpinFiber),
    (eval N 2 R w).2 (location P i, v) = (location P i, if s i then -v else v)

private theorem Has.congr {P : Register N R} {s t : Label P → Prop} (h : Has P s)
    (he : ∀ i, s i ↔ t i) : Has P t := by
  rwa [show s = t from funext fun i ↦ propext (he i)] at h

private theorem Has.xor {P : Register N R} {s t : Label P → Prop} (hs : Has P s)
    (ht : Has P t) : Has P (fun i ↦ (s i ↔ ¬t i)) := by
  obtain ⟨u, hmul, hu, hsu⟩ := hs
  obtain ⟨w, hmem, hw, htw⟩ := ht
  refine ⟨u ++ w, by simpa using (leftTests N R).mul_mem hmul hmem,
    by simp [hu, hw], fun i v ↦ ?_⟩
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, htw, hsu]
  by_cases h : s i <;> by_cases h' : t i <;> simp [h, h']

omit [NeZero N] in
private theorem word_neg (w : Word) :
    Commute (eval N 2 R w).2 (signPerm univ) := by
  induction w with
  | nil => exact Commute.one_left _
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    have hg : Commute (gate N 2 R b).2 (signPerm univ) := by
      change (gate N 2 R b).2 * signPerm univ = signPerm univ * (gate N 2 R b).2
      apply Perm.ext
      rintro ⟨z, v⟩
      simp [Perm.mul_apply, gate, spinLiftGenerator, Matrix.mulVec_neg]
    rw [eval, Prod.snd_mul, gate_zpow_snd]
    exact (hg.zpow_left k).mul_left ih

private theorem Has.pull {P : Register N R} {s : Label P → Prop} (hs : Has P s)
    (u : Word) (f : Label P → Label P)
    (hf : ∀ i, (eval N 2 R u).1 (location P i) = location P (f i)) :
    Has P (fun i ↦ s (f i)) := by
  classical
  obtain ⟨w, hmem, hw, hsw⟩ := hs
  let g := (eval N 2 R u).2
  refine ⟨undo u ++ w ++ u, by simpa [mul_assoc] using conjugate_leftTests u hmem,
    by simp [hw], fun i v ↦ ?_⟩
  have hbase : (g (location P i, v)).1 = location P (f i) :=
    (eval_fst u _).trans (hf i)
  simp only [eval_append, eval_undo, Prod.snd_mul, Prod.snd_inv, Perm.mul_apply]
  change g⁻¹ ((eval N 2 R w).2 (g (location P i, v))) = _
  apply g.injective
  change g (g.symm _) = _
  rw [g.apply_symm_apply]
  have hpair : g (location P i, v) = (location P (f i), (g (location P i, v)).2) :=
    Prod.ext hbase rfl
  rw [hpair, hsw]
  by_cases h : s (f i)
  · have hn := congrArg (fun G : Perm SpinBundle ↦ G (location P i, v))
      (word_neg (N := N) (R := R) u).eq
    simp only [h, ite_true]
    change (location P (f i), -(g (location P i, v)).2) = g (location P i, -v)
    have hn' : g (location P i, -v) = ((g (location P i, v)).1, -(g (location P i, v)).2) := by
      simpa only [Perm.mul_apply, signPerm_apply, mem_univ, ite_true] using hn
    rw [hbase] at hn'
    exact hn'.symm
  · simp only [h, ite_false]
    exact hpair.symm

private theorem Has.testLeft (P : Register N R) (u : Word) :
    Has P (fun i ↦ (eval N 2 R u).1 (location P i) ∈ closedBall leftCenter R) := by
  classical
  have ht := eval_test (M := 2) (radius_pos P) false (NeZero.ne N) u
  simp only [Bool.false_eq_true, ite_false, SpinMask.center] at ht
  refine ⟨test false N u, Submonoid.subset_closure ⟨u, rfl⟩, ?_, ?_⟩
  · rw [ht]
  · intro i v
    rw [ht]
    rfl

private def Main {P : Register N R} : Label P → Prop
  | .inl _ => True
  | .inr _ => False

private theorem main_mask (P : Register N R) : Has P Main :=
  (Has.testLeft P []).congr (by
    rintro (i | i)
    · exact iff_true_intro (mem_closedBall.mpr (P.left i).le)
    · exact iff_false_intro (mem_closedBall.not.mpr (P.exit_left i i.property).not_ge))

private def shift (P : Register N R) (a : ZMod N) : Label P → Label P
  | .inl i => .inl (i + a)
  | .inr i => .inr i

private theorem eval_shift (P : Register N R) (a : ZMod N) (i : Label P) :
    (eval N 2 R [(false, (a.val : ℤ))]).1 (location P i) = location P (shift P a i) := by
  rw [gate_eval_left P]
  cases i with
  | inl j =>
    change (permA N R ^ a.val) (P.site j) = P.site (j + a)
    rw [P.toRegister.pow, ZMod.natCast_zmod_val]
  | inr j =>
    exact Perm.pow_apply_eq_self_of_apply_eq_self
      (P.toRegister.exited_image (P.exit_left j j.property)).2 _

private def exchange (P : Register N R) : Label P → Label P := by
  classical
  exact Sum.elim (fun i ↦ if h : dist (P.site i) rightCenter < R then .inr ⟨i, h⟩ else .inl i)
    (fun i ↦ .inl i)

private theorem exchange_involutive (P : Register N R) : Function.Involutive (exchange P) := by
  classical
  rintro (i | i)
  · by_cases h : dist (P.site i) rightCenter < R <;> simp [exchange, h]
  · simp [exchange, i.property]

private theorem eval_exchange (P : Register N R) (i : Label P) :
    (eval N 2 R [(true, 1)]).1 (location P i) = location P (exchange P i) := by
  classical
  rw [gate_eval_right P]
  cases i with
  | inl i =>
    rw [right_apply_main]
    by_cases h : dist (P.site i) rightCenter < R <;> simp [exchange, h]
  | inr i => exact right_apply_parked P i

private def Pair {P : Register N R} (a b : Label P) (i : Label P) : Prop :=
  i = a ∨ i = b

private theorem crossing_pair (P : Register N R) :
    ∃ j : {i // dist (P.site i) rightCenter < R},
      Has P (Pair (.inl P.entry) (.inr j)) := by
  classical
  let j : {i // dist (P.site i) rightCenter < R} := ⟨P.last, ((P.edge_out _).mpr rfl).1⟩
  refine ⟨j, ((main_mask P).xor (Has.testLeft P (conjugated 2))).congr ?_⟩
  have ex : ∀ i, dist (P.site i) rightCenter < R →
      R < dist ((rightPower 2 R)⁻¹ (P.site i)) leftCenter := by
    simpa only [rightPower_two_inv] using P.exit_left
  rintro (i | i)
  · simp only [Pair, Sum.inl.injEq, Sum.inl_ne_inr, or_false, Main, location]
    rw [conjugated_apply (radius_pos P) P.toRegister ex]
    have hedge := P.edge i
    by_cases hi : dist (P.site i) rightCenter < R
    · simpa [hi, mem_closedBall, (P.left i).le] using hedge
    · by_cases hi' : dist (P.site (i + 1)) rightCenter < R
      · simpa [hi, hi', mem_closedBall, (P.exit_left _ hi').not_ge] using hedge
      · have hfixed := (rightPower_fixed (M := 2)
          (lt_of_le_of_ne (le_of_not_gt hi') (P.clear (i + 1)).symm)).1
        simpa [hi, hi', hfixed, mem_closedBall, (P.left (i + 1)).le] using hedge
  · simp only [Pair, Sum.inr.injEq, Sum.inr_ne_inl, false_or, Main, location]
    rw [conjugated_apply_image (radius_pos P).le P.toRegister]
    have hedge : ¬ dist (P.site ((i : ZMod N) + 1)) rightCenter < R ↔ i = j := by
      simpa [i.property, j, Subtype.ext_iff] using P.edge_out i
    by_cases hi : dist (P.site ((i : ZMod N) + 1)) rightCenter < R
    · simpa [hi, mem_closedBall, (P.exit_left _ hi).not_ge] using hedge
    · have hfixed := (rightPower_fixed (M := 2)
        (lt_of_le_of_ne (le_of_not_gt hi) (P.clear ((i : ZMod N) + 1)).symm)).1
      simpa [hi, hfixed, mem_closedBall, (P.left ((i : ZMod N) + 1)).le] using hedge

private theorem all_pairs (P : Register N R) (a b : Label P) (hab : a ≠ b) :
    Has P (Pair a b) := by
  obtain ⟨j, hj⟩ := crossing_pair P
  have hshift (i : ZMod N) : Has P (Pair (.inl i) (.inr j)) :=
    (hj.pull _ (shift P (P.entry - i)) (eval_shift P _)).congr (by
      rintro (x | x)
      · simp only [Pair, shift, Sum.inl.injEq, Sum.inl_ne_inr, or_false]
        constructor <;> intro h <;> linear_combination h
      · simp [Pair, shift])
  have hmain (i k : ZMod N) (h : i ≠ k) : Has P (Pair (.inl i) (.inl k)) :=
    ((hshift i).xor (hshift k)).congr (by
      rintro (x | x)
      · by_cases hi : x = i <;> by_cases hk : x = k <;> simp_all [Pair]
      · simp [Pair])
  have hentry := ((P.edge P.entry).mpr rfl).1
  have hcross (i : ZMod N) (k : {i // dist (P.site i) rightCenter < R}) :
      Has P (Pair (.inl i) (.inr k)) := by
    have hbase : Has P (Pair (.inl P.entry) (.inr k)) :=
      ((hmain P.entry k (fun h ↦ hentry (h ▸ k.property))).pull _
        (exchange P) (eval_exchange P)).congr (fun x ↦ by
          have ha : exchange P (.inl P.entry) = .inl P.entry := by simp [exchange, hentry]
          have hb : exchange P (.inr k) = .inl (k : ZMod N) := rfl
          simp only [Pair, ← hb]
          nth_rw 1 [← ha]
          simp [(exchange_involutive P).injective.eq_iff])
    exact (hbase.pull _ (shift P (P.entry - i)) (eval_shift P _)).congr (by
      rintro (x | x)
      · simp only [Pair, shift, Sum.inl.injEq, Sum.inl_ne_inr, or_false]
        constructor <;> intro h <;> linear_combination h
      · simp [Pair, shift])
  rcases a with (a | a) <;> rcases b with (b | b)
  · exact hmain a b (fun h ↦ hab (congrArg Sum.inl h))
  · exact hcross a b
  · exact (hcross b a).congr (fun _ ↦ or_comm)
  · exact ((hcross P.entry a).xor (hcross P.entry b)).congr (by
      rintro (x | x)
      · simp [Pair]
      · by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [Pair])

private noncomputable def witnesses (P : Register N R) : Finset (Label P) := by
  classical
  exact Finset.univ.filter Main

private theorem card_witnesses (P : Register N R) : (witnesses P).card = N := by
  classical
  have he : witnesses P = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext i
    cases i <;> simp [witnesses, Main]
  rw [he, Finset.card_map, Finset.card_univ, ZMod.card]

private theorem even_masks (P : Register N R) (S : Finset (Label P)) (h : Even S.card) :
    Has P (fun i ↦ i ∈ S) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha⟩ := hS
      have hc := Finset.card_erase_of_mem ha
      have hab : (S.erase a).Nonempty := Finset.card_pos.mp (by
        obtain ⟨m, hm⟩ := h
        have hap := Finset.card_pos.mpr ⟨a, ha⟩
        omega)
      obtain ⟨b, hb⟩ := hab
      have hb' := Finset.mem_of_mem_erase hb
      have hne := Finset.ne_of_mem_erase hb
      have hc' := Finset.card_erase_of_mem hb
      have he : Even ((S.erase a).erase b).card := by
        obtain ⟨m, hm⟩ := h
        refine ⟨m - 1, by omega⟩
      have hlt : ((S.erase a).erase b).card < n := by
        have hap := Finset.card_pos.mpr ⟨a, ha⟩
        have hbp := Finset.card_pos.mpr ⟨b, hb⟩
        omega
      have hr := ih _ hlt _ he rfl
      refine ((all_pairs P a b hne.symm).xor hr).congr (fun i ↦ ?_)
      by_cases hi : i = a <;> by_cases hj : i = b <;> simp_all [Pair, Finset.mem_erase]
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨[], (leftTests N R).one_mem, rfl, by simp⟩

/-- Every even mask is realized, and odd left order allows every mask.
The exhibited words only use products of transported full-turn signs. -/
theorem realizes_by_left_tests (P : Register N R) (S : Finset (Label P))
    (h : Odd N ∨ Even S.card) : ∃ w, eval N 2 R w ∈ leftTests N R ∧ Realizes P w S := by
  classical
  suffices hhas : Has P (fun i ↦ i ∈ S) by
    obtain ⟨w, hg, hw, hv⟩ := hhas
    refine ⟨w, hg, hw, fun i v ↦ ?_⟩
    by_cases hi : i ∈ S <;> simpa [hi] using hv i v
  by_cases he : Even S.card
  · exact even_masks P S he
  · have hn := h.resolve_right he
    let a : Label P := .inl 0
    have ham : a ∈ witnesses P := by simp [a, witnesses, Main]
    have hcard : Even ((witnesses P).erase a).card := by
      rw [Finset.card_erase_of_mem ham, card_witnesses]
      obtain ⟨m, hm⟩ := hn
      exact ⟨m, by omega⟩
    have hsingle : Has P (fun i ↦ i = a) :=
      ((main_mask P).xor (even_masks P _ hcard)).congr (fun i ↦ by
        by_cases hi : i = a
        · subst i
          simp [a, Main]
        · simp [Finset.mem_erase, hi, witnesses])
    have hsingles (b : Label P) : Has P (fun i ↦ i = b) := by
      by_cases hb : a = b
      · simpa [hb] using hsingle
      · refine (hsingle.xor (all_pairs P a b hb)).congr (fun i ↦ ?_)
        by_cases hi : i = a <;> by_cases hj : i = b <;> simp_all [Pair]
    clear he h
    induction S using Finset.induction_on with
    | empty => exact ⟨[], (leftTests N R).one_mem, rfl, by simp⟩
    | insert b S hb ih =>
      refine ((hsingles b).xor ih).congr (fun i ↦ ?_)
      by_cases hi : i = b <;> simp_all

private def leftPerm (P : Register N R) : Perm (Label P) :=
  (Equiv.addRight 1).sumCongr (1 : Perm {i // dist (P.site i) rightCenter < R})

private def rightPerm (P : Register N R) : Perm (Label P) :=
  (exchange_involutive P).toPerm (exchange P)

private theorem leftPerm_sign (P : Register N R) (he : Even N) :
    Perm.sign (leftPerm P) = -1 := by
  classical
  rw [leftPerm, Perm.sign_sumCongr, map_one, mul_one]
  have hN : 1 < N := by
    have hn := NeZero.ne N
    obtain ⟨m, hm⟩ := he
    omega
  have h1 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨hN⟩
    exact one_ne_zero
  let a : Perm (ZMod N) := Equiv.addRight 1
  have hc : a.IsCycle := by
    refine ⟨0, by simpa [a] using h1, fun i _ ↦ ?_⟩
    refine ⟨(i.val : ℤ), ?_⟩
    have hp (k : ℕ) : (a ^ k) (0 : ZMod N) = (k : ZMod N) := by
      induction k with
      | zero => simp
      | succ k hk => rw [pow_succ', Perm.mul_apply, hk, Nat.cast_succ]; rfl
    rw [zpow_natCast, hp, ZMod.natCast_zmod_val]
  change Perm.sign a = -1
  have hs : a.support = Finset.univ := by
    ext i
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    intro h
    exact h1 (add_left_cancel (h.trans (add_zero i).symm))
  rw [Perm.sign_of_cycleType, hc.cycleType, hs, Multiset.sum_singleton, Multiset.card_singleton,
    Finset.card_univ, ZMod.card, pow_succ, he.neg_one_pow, one_mul]

private theorem rightPerm_sign (P : Register N R) :
    Perm.sign (rightPerm P) = (-1) ^ Fintype.card {i // dist (P.site i) rightCenter < R} := by
  classical
  have hsq : rightPerm P ^ 2 = 1 := by
    ext i
    exact exchange_involutive P i
  rw [Perm.sign_of_pow_two_eq_one hsq]
  let f : Function.fixedPoints (rightPerm P) ≃
      {i : ZMod N // ¬ dist (P.site i) rightCenter < R} := {
    toFun := fun ⟨i, hi⟩ ↦ by
      change exchange P i = i at hi
      cases i with
      | inl j =>
        refine ⟨j, fun h ↦ ?_⟩
        simp [exchange, h] at hi
      | inr j => simp [exchange] at hi
    invFun := fun ⟨i, hi⟩ ↦ ⟨.inl i, by
      change exchange P (.inl i) = .inl i
      simp [exchange, hi]⟩
    left_inv := by
      rintro ⟨i, hi⟩
      change exchange P i = i at hi
      cases i with
      | inl i => rfl
      | inr i => simp [exchange] at hi
    right_inv := by rintro ⟨i, hi⟩; rfl }
  rw [Fintype.card_congr f, Fintype.card_subtype_compl, Fintype.card_sum]
  have hk : Fintype.card {i // dist (P.site i) rightCenter < R} ≤ Fintype.card (ZMod N) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  congr 1
  omega

private def unitVector : SpinFiber := ![1, 0]

private theorem gate_line (n : ℕ) (c : ℂ) (z t : ℂ) :
    (spinLiftGenerator n R c).2 (z, t • unitVector) =
      ((spinLiftGenerator n R c).1 z, (spinGatePhase c (encode n R) z * t) • unitVector) := by
  simp only [spinLiftGenerator, spinBundlePerm_apply, Matrix.mulVec_smul]
  congr 1
  simp only [spinMatrix, spinPhaseMatrix, unitVector]
  ext i
  fin_cases i <;> simp [mul_comm]

private def signature {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) : ℂ :=
  (↑(Perm.sign p) : ℤ)

private theorem signature_mul {α : Type*} [Fintype α] [DecidableEq α] (p q : Perm α) :
    signature (p * q) = signature p * signature q := by simp [signature]

private def Valid (P : Register N R) (g : Lift) : Prop := by
  classical
  exact ∃ (p : Perm (Label P)) (s : Label P → ℂ),
    (∀ i t : _, g.2 (location P i, (t : ℂ) • unitVector) =
      (location P (p i), (s i * t) • unitVector)) ∧ (∏ i, s i) = signature p

private def parityGroup (P : Register N R) : Subgroup Lift where
  carrier := {g | Valid P g}
  one_mem' := by
    classical
    refine ⟨1, fun _ ↦ 1, ?_, by simp [signature]⟩
    intro i t
    simp
  mul_mem' := by
    classical
    rintro g h ⟨p, s, hs, hps⟩ ⟨q, t, ht, hqt⟩
    refine ⟨p * q, fun i ↦ s (q i) * t i, ?_, ?_⟩
    · intro i a
      simp [Perm.mul_apply, ht, hs, mul_assoc]
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp q s, hps, hqt, signature_mul]
  inv_mem' := by
    classical
    rintro g ⟨p, s, hs, hps⟩
    have hn : ∀ i, s i ≠ 0 := by
      intro i h
      have hsame : g.2 (location P i, (0 : ℂ) • unitVector) =
          g.2 (location P i, (1 : ℂ) • unitVector) := by simp only [hs, h, zero_mul]
      have hh := g.2.injective hsame
      have hz := congrArg (fun x : SpinBundle ↦ x.2 0) hh
      simp [unitVector] at hz
    refine ⟨p⁻¹, fun i ↦ (s (p.symm i))⁻¹, ?_, ?_⟩
    · intro i t
      apply g.2.injective
      change g.2 (g.2.symm _) = g.2 (location P (p.symm i), ((s (p.symm i))⁻¹ * t) • unitVector)
      rw [g.2.apply_symm_apply, hs, p.apply_symm_apply, ← mul_assoc,
        mul_inv_cancel₀ (hn _), one_mul]
    · simp only [Finset.prod_inv_distrib, Equiv.prod_comp p.symm s, hps]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← signature_mul, inv_mul_cancel]
      simp [signature]

open Classical in
private theorem gate_phase (n : ℕ) (hR : 0 ≤ R) (c z : ℂ) :
    spinGatePhase c (encode n R) z = if z ∈ closedBall c R then phase (encode n R) else 1 := by
  classical
  rw [spinGatePhase, norm_encode_sq n hR]

private theorem phase_pow_full (n : ℕ) (hn : n ≠ 0) (hR : 0 < R) :
    phase (encode n R) ^ n = -1 := by
  rw [phase_encode n hR, ← Complex.exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Complex.exp_neg_pi_mul_I]

private theorem valid_left (P : Register N R) (he : Even N) :
    Valid P (gate N 2 R false) := by
  classical
  let s (i : Label P) := spinGatePhase leftCenter (encode N R) (location P i)
  refine ⟨leftPerm P, s, ?_, ?_⟩
  · intro i t
    rw [gate_false, gate_line N leftCenter]
    congr 1
    rw [← gate_false N 2 R, gate_fst (radius_pos P).le false]
    cases i with
    | inl i => exact P.step i
    | inr i => exact (P.toRegister.exited_image (P.exit_left i i.property)).2
  · rw [signature, leftPerm_sign P he]
    have ha (i : ZMod N) : s (.inl i) = phase (encode N R) := by
      simp [s, gate_phase N (radius_pos P).le, location, mem_closedBall, (P.left i).le]
    have hb (i : {i // dist (P.site i) rightCenter < R}) : s (.inr i) = 1 := by
      simp [s, gate_phase N (radius_pos P).le, location, mem_closedBall,
        (P.exit_left i i.property).not_ge]
    rw [Fintype.prod_sum_type]
    simp only [ha, hb, Finset.prod_const, Finset.card_univ, ZMod.card, one_pow, mul_one,
      phase_pow_full N (NeZero.ne N) (radius_pos P)]
    norm_num

private theorem valid_right (P : Register N R) : Valid P (gate N 2 R true) := by
  classical
  let s (i : Label P) := spinGatePhase rightCenter (encode 2 R) (location P i)
  let d := phase (encode 2 R)
  refine ⟨rightPerm P, s, ?_, ?_⟩
  · intro i t
    rw [gate_true, gate_line 2 rightCenter]
    congr 1
    change (spinLiftGenerator 2 R rightCenter).1 (location P i) = location P (exchange P i)
    simpa only [eval_single, zpow_one, gate_true] using eval_exchange P i
  · have ha (i : ZMod N) : s (.inl i) = if dist (P.site i) rightCenter < R then d else 1 := by
      have hiff : dist (P.site i) rightCenter ≤ R ↔ dist (P.site i) rightCenter < R :=
        ⟨fun h ↦ lt_of_le_of_ne h (P.clear i), le_of_lt⟩
      simp [s, d, gate_phase 2 (radius_pos P).le, location, mem_closedBall, hiff]
    have hb (i : {i // dist (P.site i) rightCenter < R}) : s (.inr i) = d := by
      dsimp [s, location]
      rw [gate_phase 2 (radius_pos P).le]
      simp [d, mem_closedBall, (rightPower_dist (M := 2) (by decide) (P.site i)).1,
        i.property.le]
    rw [Fintype.prod_sum_type]
    simp only [ha, hb]
    simp only [← Finset.prod_filter, Finset.prod_const, Finset.card_univ]
    rw [← Fintype.card_subtype, ← pow_add, ← two_mul, pow_mul,
      show d ^ 2 = -1 from phase_pow_full 2 (by decide) (radius_pos P), signature,
      rightPerm_sign]
    norm_num

private theorem eval_valid (P : Register N R) (he : Even N) (w : Word) :
    Valid P (eval N 2 R w) := by
  change eval N 2 R w ∈ parityGroup P
  induction w with
  | nil => exact (parityGroup P).one_mem
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    apply (parityGroup P).mul_mem _ ih
    apply (parityGroup P).zpow_mem _ k
    cases b
    · exact valid_left P he
    · exact valid_right P

/-- At even left order, any word fixing the plane and realizing a mask on the
whole register has even support. This applies to all signed disk words. -/
theorem even_of_realizes (P : Register N R) (he : Even N) {w : Word}
    {S : Finset (Label P)} (hw : Realizes P w S) : Even S.card := by
  classical
  obtain ⟨p, s, hs, hp⟩ := eval_valid P he w
  have hp1 : p = 1 := by
    ext i
    apply location_injective P
    have := congrArg Prod.fst (hs i 1)
    rw [eval_fst, hw.1, Perm.one_apply] at this
    exact this.symm
  have hphase (i : Label P) : s i = if i ∈ S then -1 else 1 := by
    have hh := (hs i 1).symm.trans (hw.2 i (1 • unitVector))
    have h0 := congrArg (fun z : SpinBundle ↦ z.2 0) hh
    by_cases hi : i ∈ S <;> simpa [hi, unitVector] using h0
  have hprod : (∏ i, s i) = (-1 : ℂ) ^ S.card := by
    simp only [hphase, ← Finset.prod_filter, Finset.prod_const]
    congr 1
    congr 1
    ext i
    simp
  rw [hprod, hp1] at hp
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
    (by simpa [signature] using hp)

/-- An even left order gives precisely the even masks on the enlarged register.
An odd left order gives every mask. All realizing words fix the entire plane. -/
theorem classification (P : Register N R) : Classification P := by
  intro S
  constructor
  · rintro ⟨w, hw⟩
    rcases Nat.even_or_odd N with h | h
    · exact Or.inr (even_of_realizes P h hw)
    · exact Or.inl h
  · intro h
    obtain ⟨w, _, hw⟩ := realizes_by_left_tests P S h
    exact ⟨w, hw⟩

end
end TDCSG.Physics.ParkedSpin
