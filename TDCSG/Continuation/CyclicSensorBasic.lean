/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Cyclic transfer detectors

A marked cyclic detector compares the chosen step in each fibre with the chosen step
in its image fibre. The phase calibration acts on the product of these deck differences.
-/

@[expose] public section

namespace TDCSG.Continuation.CyclicSensor

open scoped BigOperators

variable {G : Type*} [CommGroup G] [Finite G]

/-- A cyclic deck subgroup with a phase budget and a marked lift in every fibre. -/
structure Detector (G : Type*) [CommGroup G] (M : ℕ) where
  deck : Subgroup G
  cyclic : IsCyclic deck
  budget : Nat.card deck ∣ M
  mark : G ⧸ deck → G
  mark_spec (B : G ⧸ deck) : (QuotientGroup.mk' deck) (mark B) = B

namespace Detector

variable {M : ℕ} (D : Detector G M)

/-- The measured shift between the image of a marked step and the next fibre's mark. -/
def difference (g : G) (B : G ⧸ D.deck) : D.deck :=
  ⟨g * D.mark B * (D.mark (QuotientGroup.mk' D.deck g * B))⁻¹, by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' D.deck) (g * D.mark B *
      (D.mark ((QuotientGroup.mk' D.deck) g * B))⁻¹) = 1
    simp only [map_mul, map_inv, D.mark_spec, mul_inv_cancel]⟩

/-- The product of the measured deck shifts. -/
noncomputable def output (g : G) : D.deck := by
  classical
  letI := Fintype.ofFinite (G ⧸ D.deck)
  exact ∏ B, D.difference g B

/-- The marked product depends only on the group index of the cyclic deck. -/
theorem coe_output (g : G) : (D.output g : G) = g ^ D.deck.index := by
  classical
  let := Fintype.ofFinite (G ⧸ D.deck)
  let e : G ⧸ D.deck ≃ G ⧸ D.deck := Equiv.mulLeft (QuotientGroup.mk' D.deck g)
  change (↑(∏ B : G ⧸ D.deck, D.difference g B) : G) = _
  change D.deck.subtype (∏ B : G ⧸ D.deck, D.difference g B) = _
  rw [map_prod]
  change (∏ B, g * D.mark B * (D.mark (e B))⁻¹) = _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_inv_distrib, Subgroup.index, Nat.card_eq_fintype_card]
  have h := Fintype.prod_equiv e (D.mark ∘ e) D.mark (fun B ↦ rfl)
  change (g ^ Fintype.card (G ⧸ D.deck) * ∏ B, D.mark B) *
      (∏ B, D.mark (e B))⁻¹ = _
  rw [← h]
  exact mul_inv_cancel_right _ _

/-- Read the marked product as a homomorphism into the measured deck. -/
noncomputable def reading : G →* D.deck where
  toFun := D.output
  map_one' := Subtype.ext (by simp [coe_output])
  map_mul' g h := Subtype.ext (by simp [coe_output, mul_pow])

/-- For a deck element of order dividing the budget, its ambient value has the same bound. -/
theorem output_pow_budget (g : G) : (D.output g : G) ^ M = 1 := by
  have h := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard (D.output g)).trans D.budget)
  exact congrArg D.deck.subtype h

/-- Supply quotient representatives for a cyclic deck subgroup. -/
noncomputable def ofDeck (H : Subgroup G) (hH : IsCyclic H) (hM : Nat.card H ∣ M) :
    Detector G M where
  deck := H
  cyclic := hH
  budget := hM
  mark := Quotient.out
  mark_spec := Quotient.out_eq

/-- A cyclic deck has size dividing both the phase budget and the group exponent. -/
theorem card_dvd_gcd : Nat.card D.deck ∣ M.gcd (Monoid.exponent G) := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp D.cyclic
  have he := Monoid.order_dvd_exponent (g : G)
  rw [Subgroup.orderOf_coe, hg] at he
  exact Nat.dvd_gcd D.budget he

/-- All deck outputs factor through the power at the largest admissible cyclic order. -/
theorem coe_output_eq_pow_max (g : G) :
    (D.output g : G) =
      (g ^ (Nat.card G / M.gcd (Monoid.exponent G))) ^
        (M.gcd (Monoid.exponent G) / Nat.card D.deck) := by
  rw [D.coe_output, ← pow_mul]
  have h := D.card_dvd_gcd
  have hg : M.gcd (Monoid.exponent G) ∣ Nat.card G :=
    (Nat.gcd_dvd_right _ _).trans Group.exponent_dvd_nat_card
  apply congrArg (g ^ ·)
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := D.deck))
  calc
    Nat.card D.deck * D.deck.index = Nat.card G := D.deck.card_mul_index
    _ = (Nat.card G / M.gcd (Monoid.exponent G)) * M.gcd (Monoid.exponent G) :=
      (Nat.div_mul_cancel hg).symm
    _ = Nat.card D.deck * ((Nat.card G / M.gcd (Monoid.exponent G)) *
        (M.gcd (Monoid.exponent G) / Nat.card D.deck)) := by
      calc
        _ = (Nat.card G / M.gcd (Monoid.exponent G)) *
            ((M.gcd (Monoid.exponent G) / Nat.card D.deck) * Nat.card D.deck) :=
          congrArg (_ * ·) (Nat.div_mul_cancel h).symm
        _ = _ := by ac_rfl

/-- An incidence with at least two copies of a prime in the group order is invisible
on prime torsion when the budget has only one copy of that prime. -/
theorem output_eq_one_of_sq_dvd_card {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hM : ¬ ℓ ^ 2 ∣ M) (hG : ℓ ^ 2 ∣ Nat.card G) {g : G} (hg : g ^ ℓ = 1) :
    D.output g = 1 := by
  have hi : ℓ ∣ D.deck.index := by
    by_contra hi
    rw [← D.deck.card_mul_index] at hG
    have hp : (ℓ ^ 2).Coprime D.deck.index := (hℓ.coprime_iff_not_dvd.mpr hi).pow_left _
    exact hM ((hp.dvd_of_dvd_mul_right hG).trans D.budget)
  obtain ⟨k, hk⟩ := hi
  apply Subtype.ext
  rw [D.coe_output, hk, pow_mul, hg, one_pow]
  rfl

/-- Every divisor of the exponent of a finite abelian group is the order of a cyclic deck. -/
theorem exists_deck_card {k : ℕ} (hk : k ∣ Monoid.exponent G) :
    ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = k := by
  obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent
    (Monoid.ExponentExists.of_finite : Monoid.ExponentExists G)
  have hk' : k ∣ orderOf g := hg.symm ▸ hk
  refine ⟨Subgroup.zpowers (g ^ (orderOf g / k)), inferInstance, ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_orderOf_div (orderOf_pos g).ne' hk']

/-- Choose a cyclic deck of a specified admissible order. -/
noncomputable def ofOrder {k : ℕ} (hk : k ∣ Monoid.exponent G) (hM : k ∣ M) :
    Detector G M :=
  ofDeck (exists_deck_card hk).choose (exists_deck_card hk).choose_spec.1
    ((exists_deck_card hk).choose_spec.2.symm ▸ hM)

@[simp]
theorem ofOrder_card {k : ℕ} (hk : k ∣ Monoid.exponent G) (hM : k ∣ M) :
    Nat.card (ofOrder hk hM).deck = k :=
  (exists_deck_card hk).choose_spec.2

theorem ofOrder_index {k : ℕ} (hk : k ∣ Monoid.exponent G) (hM : k ∣ M) :
    (ofOrder hk hM).deck.index = Nat.card G / k := by
  let H := (ofOrder hk hM).deck
  calc
    H.index = (Nat.card H * H.index) / Nat.card H :=
      (Nat.mul_div_cancel_left _ Nat.card_pos).symm
    _ = Nat.card G / k := by
      rw [H.card_mul_index]
      exact congrArg (Nat.card G / ·) (ofOrder_card hk hM)

/-- The maximum-budget cyclic deck in a finite abelian group. -/
noncomputable def maximal (G : Type*) [CommGroup G] [Finite G] (M : ℕ) : Detector G M :=
  ofOrder (Nat.gcd_dvd_right M (Monoid.exponent G)) (Nat.gcd_dvd_left M (Monoid.exponent G))

/-- The order surviving a transfer is the initial order divided by its common factor
with the block count. -/
theorem orderOf_output (g : G) :
    orderOf (D.output g) = orderOf g / (orderOf g).gcd D.deck.index := by
  rw [← Subgroup.orderOf_coe, D.coe_output, orderOf_pow]

/-- A cyclic ambient step group reaches every deck phase. -/
theorem reading_surjective_of_cyclic [IsCyclic G] : Function.Surjective D.reading := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hi : D.deck.index ∣ Nat.card G := D.deck.index_dvd_card
  have ho : orderOf (D.output g) = Nat.card D.deck := by
    rw [D.orderOf_output, hg, Nat.gcd_eq_right hi, ← D.deck.card_mul_index,
      Nat.mul_div_cancel _ D.deck.index_pos]
  have htop : Subgroup.zpowers (D.output g) = ⊤ :=
    (Subgroup.card_eq_iff_eq_top _).mp ((Nat.card_zpowers _).trans ho)
  intro y
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (htop.ge (Subgroup.mem_top y))
  exact ⟨g ^ n, (D.reading.map_zpow g n).trans hn⟩

/-- The index carries the prime factors of the step group left over after
selecting the deck. -/
theorem index_factorization (p : ℕ) :
    D.deck.index.factorization p = (Nat.card G).factorization p -
      (Nat.card D.deck).factorization p := by
  have hcard : Nat.card G / Nat.card D.deck = D.deck.index := by
    rw [← D.deck.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
  rw [← hcard, Nat.factorization_div D.deck.card_subgroup_dvd_card, Finsupp.tsub_apply]

/-- On every order coordinate the transfer subtracts the index valuation, truncated
at zero. This gives the local arithmetic of competing prime incidences. -/
theorem orderOf_output_factorization (g : G) (p : ℕ) :
    (orderOf (D.output g)).factorization p =
      (orderOf g).factorization p - D.deck.index.factorization p := by
  rw [D.orderOf_output, Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (orderOf_pos g).ne' D.deck.index_ne_zero, Finsupp.inf_apply]
  exact tsub_min

/-- At a maximal deck, the surviving exponent is the order exponent less the
total group exponent at that prime, with the admissible phase exponent restored. -/
theorem maximal_primary_order (g : G) (p : ℕ) (hM : M ≠ 0) :
    (orderOf ((maximal G M).output g)).factorization p =
      (orderOf g).factorization p -
        ((Nat.card G).factorization p -
          min (M.factorization p) ((Monoid.exponent G).factorization p)) := by
  rw [orderOf_output_factorization, index_factorization, maximal, ofOrder_card,
    Nat.factorization_gcd hM Monoid.exponent_ne_zero_of_finite, Finsupp.inf_apply]

/-- If both the input order and the deck order have strictly fewer copies of a
prime than the step group, a positive allowed input exponent is observed only
at a strictly smaller exponent. -/
theorem primary_order_lt_of_collision {g : G} {p : ℕ} (hp : p.Prime)
    (hM : M ≠ 0) (hm : p ∣ M) (hg : p ∣ orderOf g)
    (hg' : (orderOf g).factorization p < (Nat.card G).factorization p)
    (hD : (Nat.card D.deck).factorization p < (Nat.card G).factorization p) :
    (orderOf (D.output g)).factorization p <
      min ((orderOf g).factorization p) (M.factorization p) := by
  have hm' := (hp.pow_dvd_iff_le_factorization hM (k := 1)).mp (by simpa using hm)
  have hv := (hp.pow_dvd_iff_le_factorization (orderOf_pos g).ne' (k := 1)).mp
    (by simpa using hg)
  have hb := ((Nat.factorization_le_iff_dvd Nat.card_pos.ne' hM).mpr D.budget) p
  rw [D.orderOf_output_factorization, D.index_factorization]
  omega

/-- Torsion dividing the excess of group order over exponent is lost in every cyclic deck. -/
theorem output_eq_one_of_dvd_card_div_exponent {m : ℕ}
    (hm : m ∣ Nat.card G / Monoid.exponent G) {g : G} (hg : g ^ m = 1) :
    D.output g = 1 := by
  have hcard : Nat.card D.deck ∣ Monoid.exponent G :=
    D.card_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
  have he : Monoid.exponent G ∣ Nat.card G := Group.exponent_dvd_nat_card
  have hindex : D.deck.index = Nat.card G / Nat.card D.deck := by
    rw [← D.deck.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
  obtain ⟨r, hr⟩ := hm.trans (show Nat.card G / Monoid.exponent G ∣ D.deck.index by
    rw [hindex]
    exact Nat.div_dvd_div_left he hcard)
  exact Subtype.ext (by rw [D.coe_output, hr, pow_mul, hg, one_pow]; rfl)

end Detector

/-- The reversal subgroup in the group of generator steps. -/
abbrev reversal (d : ℕ) : Subgroup (ZMod d)ˣ := Subgroup.zpowers (-1 : (ZMod d)ˣ)

/-- Generator steps identified with their reverses. -/
abbrev Chord (d : ℕ) := (ZMod d)ˣ ⧸ reversal d

/-- Resampling on the chord register is reduction followed by identifying reverse steps. -/
def chordMap {d N : ℕ} (hd : d ∣ N) : (ZMod N)ˣ →* Chord d :=
  (QuotientGroup.mk' (reversal d)).comp (ZMod.unitsMap hd)

/-- Extend a calibrated detector to the Dirichlet row at the original level. -/
noncomputable def row {N M : ℕ} (project : (ZMod N)ˣ →* G) (D : Detector G M)
    (calibration : D.deck →* ℂˣ) : DirichletCharacter ℂ N :=
  MulChar.ofUnitHom (calibration.comp (D.reading.comp project))

theorem row_nonunit {N M : ℕ} (project : (ZMod N)ˣ →* G) (D : Detector G M)
    (calibration : D.deck →* ℂˣ) {n : ZMod N} (hn : ¬ IsUnit n) :
    row project D calibration n = 0 :=
  MulChar.map_nonunit _ hn

end TDCSG.Continuation.CyclicSensor
