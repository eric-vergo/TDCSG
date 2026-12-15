/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinSymmetricLocal
public import TDCSG.Physics.SpinSymmetricMasks

/-! # Splitting for full symmetric position groups -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {p : Perm ι} {s : ι → ℂˣ}

private theorem odd_product (S : Finset ℕ) (h : ∀ j ∈ S, Odd j) : Odd (∏ j ∈ S, j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- If every even turn moves every site, a common even power of every local phase
reads the sign of the permutation, in even register size. -/
theorem exists_even_phase_power (he : Even (Fintype.card ι))
    (hfull : ∀ a ∈ T, Even a.p.support.card → a.p.support = Finset.univ) :
    ∃ N : ℕ, Even N ∧ ∀ {p s}, Reach T p s → ∀ i, s i ^ N = signature p := by
  let n := Fintype.card ι
  let S := (Finset.range (n + 1)).filter Odd
  let P := ∏ j ∈ S, j
  have hP : Odd P := odd_product S fun j hj ↦ (Finset.mem_filter.mp hj).2
  refine ⟨n * P, he.mul_right _, fun {p s} h i ↦ ?_⟩
  induction h generalizing i with
  | one => simp
  | @step a ha =>
    rcases Nat.even_or_odd a.p.support.card with ha' | ha'
    · have hS := hfull a ha ha'
      rw [Turn.phase, ite_eq_left (hS ▸ Finset.mem_univ i), ← show a.p.support.card = n from
        hS ▸ Finset.card_univ, pow_mul, a.lap, hP.neg_one_pow,
        signature_neg (by rw [a.cycle.sign, ha'.neg_one_pow])]
    · have hm : a.p.support.card ∈ S :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le a.p.support.card_le_univ), ha'⟩
      have hd : a.p.support.card ∣ P := Finset.dvd_prod_of_mem id hm
      obtain ⟨k, hk⟩ := hd
      have hsign : signature a.p = 1 := by
        simp [signature, a.cycle.sign, ha'.neg_one_pow]
      rw [hsign, Turn.phase]
      split
      · rw [hk, mul_left_comm, pow_mul, a.lap, (he.mul_right k).neg_one_pow]
      · exact one_pow _
  | mul _ _ ih ik => rw [mul_pow, ih, ik, map_mul]
  | inv _ ih => rw [inv_pow, ih, map_inv]

private theorem exists_even_turn (hn : 2 ≤ Fintype.card ι) (hpos : position T = ⊤) :
    ∃ a ∈ T, Even a.p.support.card := by
  by_contra! hnone
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨s, hs⟩ : swap x y ∈ position T := by simp [hpos]
  have hsign {p s} (h : Reach T p s) : Perm.sign p = 1 := by
    induction h with
    | one => simp
    | @step a ha =>
      rw [a.cycle.sign, (hnone a ha).neg_one_pow, neg_neg]
    | mul _ _ ih ik => rw [map_mul, ih, ik, one_mul]
    | inv _ ih => rw [map_inv, ih, inv_one]
  exact (by decide : (-1 : ℤˣ) ≠ 1) ((Perm.sign_swap hxy).symm.trans (hsign hs))

private theorem proper_even_of_splits (hn : 2 ≤ Fintype.card ι) (hpos : position T = ⊤)
    (hs : Splits T) : ∃ a ∈ T, Even a.p.support.card ∧ a.p.support ≠ Finset.univ := by
  by_contra! hfull
  obtain ⟨a, ha, he⟩ := exists_even_turn hn hpos
  have heven : Even (Fintype.card ι) := by simpa only [hfull a ha he, Finset.card_univ] using he
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  by_cases hsmall : Fintype.card ι = 2
  · have ho : ¬ oddTurn T := by
      rintro ⟨b, _, hb⟩
      have hmin := b.cycle.two_le_card_support
      have hmax := b.p.support.card_le_univ
      rw [Nat.odd_iff] at hb
      omega
    exact not_splits (fun p ↦ by simp [hpos]) heven ho hxy hs
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {x, y}) (t := Finset.univ)
    (by rw [Finset.card_pair hxy, Finset.card_univ]; omega)
  have hkfix : swap x y k = k := Perm.notMem_support.mp (by rwa [Perm.support_swap hxy])
  obtain ⟨N, ⟨j, hj⟩, hN⟩ := exists_even_phase_power heven hfull
  obtain ⟨f, hmem, hf⟩ := hs
  let g : position T := ⟨swap x y, by simp [hpos]⟩
  have hf1 : f 1 k = 1 := by
    have h := hf 1 1 k
    rw [one_mul, one_smul] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  have hgg : g * g = 1 := Subtype.ext (swap_mul_self x y)
  have hsq : f g k ^ 2 = 1 := by
    have h := hf g g k
    rw [hgg, hf1] at h
    change 1 = f g (swap x y k) * f g k at h
    rwa [hkfix, ← pow_two, eq_comm] at h
  have hread := hN (hmem g) k
  change f g k ^ N = signature (swap x y) at hread
  rw [hj, ← two_mul, pow_mul, hsq, one_pow, signature_neg (Perm.sign_swap hxy)] at hread
  exact (show (1 : ℂ) ≠ -1 by norm_num) (congrArg Units.val hread)

private theorem section_of_stars (o : ι) (χ : Perm ι →* ℂˣ)
    (hstar : ∀ y, y ≠ o → ∃ s, Reach T (swap o y) s ∧
      (∀ i, swap o y i = i → s i = χ (swap o y)) ∧
      ∏ i, s i = χ (swap o y) ^ Fintype.card ι) : Splits T := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : ι → ι → ℂˣ, ∀ y, y ≠ o → Reach T (swap o y) (s y) ∧
      (∀ i, swap o y i = i → s y i = χ (swap o y)) ∧
      ∏ i, s y i = χ (swap o y) ^ Fintype.card ι := by
    choose s hs using fun y ↦ show ∃ s : ι → ℂˣ, y ≠ o → _ from by
      by_cases hy : y = o
      · exact ⟨1, fun h ↦ (h hy).elim⟩
      · obtain ⟨s, hs⟩ := hstar y hy
        exact ⟨s, fun _ ↦ hs⟩
    exact ⟨s, hs⟩
  let d (i : ι) := if i = o then 1 else s i o / χ (swap o i)
  let r (p : Perm ι) (i : ι) := χ p * (d (p i) / d i)
  have hmul (p q : Perm ι) (i : ι) : r (p * q) i = r p (q i) * r q i := by
    simp only [r, Perm.mul_apply, map_mul]
    rw [mul_mul_mul_comm (χ p) _ (χ q), div_mul_div_cancel]
  have hone : Reach T 1 (r 1) := by
    rw [show r 1 = 1 from funext fun i ↦ by simp [r]]
    exact .one
  have hcomp {p q : Perm ι} (hp : Reach T p (r p)) (hq : Reach T q (r q)) :
      Reach T (p * q) (r (p * q)) :=
    (show r (p * q) = _ from funext (hmul p q)) ▸ hp.mul hq
  have hstars (y : ι) : Reach T (swap o y) (r (swap o y)) := by
    by_cases hy : y = o
    · subst y
      simpa [swap_self, Equiv.Perm.one_def] using hone
    obtain ⟨hreach, hfix, hprod⟩ := hs y hy
    let p := swap o y
    let u (i : ι) := s y i / χ p
    have hu : ∏ i, u i = 1 := by
      change (∏ i, s y i / χ p) = 1
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hprod, div_self']
    have hup : u o * u y = 1 := by
      rw [← Finset.prod_mul_prod_compl ({o, y} : Finset ι),
        Finset.prod_pair (Ne.symm hy), Finset.prod_eq_one (f := u), mul_one] at hu
      · exact hu
      · intro i hi
        have hpi : p i = i := Perm.notMem_support.mp (by
          simpa only [p, Perm.support_swap (Ne.symm hy), Finset.mem_compl] using hi)
        simp [u, p, hfix i hpi]
    convert hreach using 1
    funext i
    by_cases hio : i = o
    · subst i
      simp [r, d, hy]
    by_cases hiy : i = y
    · subst i
      have hui : (u o)⁻¹ = u y := by
        rw [inv_eq_iff_mul_eq_one]
        exact hup
      have hdo : d o = 1 := ite_eq_left rfl
      have hdy : d y = u o := ite_eq_right hy
      calc
        r p y = χ p * (1 / u o) := by rw [show r p y = χ p * (d (p y) / d y) from rfl,
          show p y = o from swap_apply_right o y, hdo, hdy]
        _ = s y y := by rw [one_div, hui]; simp [u]
    simp [r, swap_apply_of_ne_of_ne hio hiy, hfix i (swap_apply_of_ne_of_ne hio hiy)]
  have hswap (x y : ι) (hxy : x ≠ y) : Reach T (swap x y) (r (swap x y)) := by
    by_cases hx : x = o
    · exact hx ▸ hstars y
    by_cases hy : y = o
    · rw [hy, swap_comm]
      exact hstars x
    have e : swap x y = swap o x * swap o y * swap o x := by
      simpa only [swap_apply_left, swap_apply_of_ne_of_ne hy (Ne.symm hxy), swap_inv]
        using swap_apply_apply (swap o x) o y
    rw [e]
    exact hcomp (hcomp (hstars x) (hstars y)) (hstars x)
  refine ⟨fun p ↦ r p.val, fun p ↦ ?_, fun p q i ↦ hmul p.val q.val i⟩
  change Reach T p.val (r p.val)
  exact Perm.swap_induction_on (motive := fun q ↦ Reach T q (r q)) p.val hone
    (fun q x y hxy hq ↦ hcomp (hswap x y hxy) hq)

private theorem splits_of_proper_even (hpos : position T = ⊤) {a : Turn ι}
    (ha : a ∈ T) (he : Even a.p.support.card) (hproper : a.p.support ≠ Finset.univ)
    (hparity : oddTurn T ∨ Odd (Fintype.card ι)) : Splits T := by
  obtain ⟨o, _, _⟩ := a.cycle
  by_cases ho : oddTurn T
  · apply section_of_stars o 1
    intro y hy
    obtain ⟨s, hs, hfix⟩ := reach_swap_fixed_one hpos ha he hproper hy.symm
    let u (i : ι) := if i = o then ∏ j, s j else 1
    have hu : Reach T 1 u := reach_sign_row hpos ha hproper
      (fun i ↦ by by_cases hi : i = o <;> simp [u, hi, hs.product_sq]) (.inl ho)
    refine ⟨fun i ↦ s i * u i, ?_, ?_, ?_⟩
    · simpa only [mul_one, Perm.one_apply] using hs.mul hu
    · intro i hi
      have hio : i ≠ o := fun h ↦ hy (by simpa [h] using hi)
      simp [hfix i hi, u, hio]
    · simpa only [Finset.prod_mul_distrib, u, Fintype.prod_ite_eq', MonoidHom.one_apply, one_pow,
        ← pow_two] using hs.product_sq
  · have hodd := hparity.resolve_left ho
    apply section_of_stars o signature
    intro y hy
    obtain ⟨s, hs, hfix⟩ := reach_swap_fixed_one hpos ha he hproper hy.symm
    let u (i : ι) : ℂˣ := if i = y then 1 else -1
    have hp : ∏ i, u i = 1 := by
      rw [← Finset.prod_mul_prod_compl {y}, Finset.prod_singleton,
        show u y = 1 from ite_eq_left rfl, one_mul,
        Finset.prod_congr rfl (g := fun _ ↦ -1) (by
          intro i hi
          exact ite_eq_right (by simpa using hi)), Finset.prod_const, Finset.card_compl,
        Finset.card_singleton]
      exact (Nat.not_odd_iff_even.mp (by rw [Nat.odd_iff] at hodd ⊢; omega)).neg_one_pow
    have hu : Reach T 1 u := reach_sign_row hpos ha hproper
      (fun i ↦ by by_cases hi : i = y <;> simp [u, hi]) (.inr hp)
    have hsign := signature_neg (Perm.sign_swap hy.symm)
    refine ⟨fun i ↦ s i * u i, ?_, ?_, ?_⟩
    · simpa only [mul_one, Perm.one_apply] using hs.mul hu
    · intro i hi
      have hiy : i ≠ y := fun h ↦ hy.symm (by simpa [h] using hi)
      simp [hfix i hi, u, hiy, hsign]
    · rw [Finset.prod_mul_distrib, hp, mul_one, hs.product ho, hsign, hodd.neg_one_pow]

/-- A full symmetric position group on at least two sites splits exactly when
an even turn has a fixed site, and either a turn or the register has odd size. -/
theorem splits_iff_of_position_eq_top (hn : 2 ≤ Fintype.card ι) (hpos : position T = ⊤) :
    Splits T ↔ (∃ a ∈ T, Even a.p.support.card ∧ a.p.support ≠ Finset.univ) ∧
      (oddTurn T ∨ Odd (Fintype.card ι)) := by
  refine ⟨fun hs ↦ ⟨proper_even_of_splits hn hpos hs, ?_⟩, ?_⟩
  · by_contra! h
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    exact not_splits (fun p ↦ by simp [hpos]) h.2 h.1 hxy hs
  · rintro ⟨⟨a, ha, he, hp⟩, h⟩
    exact splits_of_proper_even hpos ha he hp h

/-- In degree four a proper even turn is exactly a transposition, and an odd turn is
required as well. -/
theorem splits_iff_four {T : Set (Turn (Fin 4))} (hpos : position T = ⊤) :
    Splits T ↔ (∃ a ∈ T, a.p.support.card = 2) ∧ oddTurn T := by
  rw [splits_iff_of_position_eq_top (by decide) hpos, or_iff_left (by decide)]
  constructor
  · rintro ⟨⟨a, ha, he, hp⟩, ho⟩
    have hlt : a.p.support.card < 4 := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hp)
    have hmin := a.cycle.two_le_card_support
    rw [Nat.even_iff] at he
    exact ⟨⟨a, ha, by omega⟩, ho⟩
  · rintro ⟨⟨a, ha, hcard⟩, ho⟩
    exact ⟨⟨a, ha, hcard ▸ (by decide : Even 2), fun h ↦ by
      rw [h, Finset.card_univ] at hcard
      contradiction⟩, ho⟩

end TDCSG.Physics.SpinSection
