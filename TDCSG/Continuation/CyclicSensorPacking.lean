/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.CyclicSensorTriangle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Calibrations and coprime packing for the triangle
-/

@[expose] public section

namespace TDCSG.Continuation.CyclicSensor

/-- A finite readout admits a complex calibration for each character trivial on its kernel. -/
theorem exists_calibration {A B : Type*} [Group A] [CommGroup B] [Finite B]
    (readout : A →* B) (χ : A →* ℂˣ) (h : readout.ker ≤ χ.ker) :
    ∃ cal : B →* ℂˣ, cal.comp readout = χ := by
  let : Fintype B := Fintype.ofFinite B
  let lift := QuotientGroup.lift readout.ker χ h
  let calib := lift.comp (QuotientGroup.quotientKerEquivRange readout).symm.toMonoidHom
  obtain ⟨cal, hcal⟩ := MonoidHom.domRestrict_surjective (M := ℂ) readout.range calib
  refine ⟨cal, MonoidHom.ext fun x ↦ ?_⟩
  have hx := congrArg (fun f : readout.range →* ℂˣ ↦ f (readout.rangeRestrict x)) hcal
  have he : (QuotientGroup.quotientKerEquivRange readout) (QuotientGroup.mk' readout.ker x) =
      readout.rangeRestrict x := rfl
  change cal (readout x) = χ x
  rw [show cal (readout x) = calib (readout.rangeRestrict x) from hx, ← he]
  change lift ((QuotientGroup.quotientKerEquivRange readout).symm
    ((QuotientGroup.quotientKerEquivRange readout) (QuotientGroup.mk' readout.ker x))) = χ x
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- A maximal deck on a cyclic step group generates every character allowed by
the phase budget. -/
theorem maximal_generate_cyclic {G : Type*} [CommGroup G] [Finite G] [IsCyclic G]
    {M : ℕ} (χ : G →* ℂˣ) (hχ : χ ^ M = 1) :
    ∃ cal : (Detector.maximal G M).deck →* ℂˣ,
      cal.comp (Detector.maximal G M).reading = χ := by
  let D := Detector.maximal G M
  let k := M.gcd (Monoid.exponent G)
  have hcard : Nat.card D.deck = k := Detector.ofOrder_card _ _
  apply exists_calibration
  intro x hx
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff x g).mp
    (mem_powers_iff_mem_zpowers.mpr (hg.ge (Subgroup.mem_top x)))
  have hpow := congrArg D.deck.subtype (MonoidHom.mem_ker.mp hx)
  change (↑(D.output (g ^ n)) : G) = 1 at hpow
  rw [D.coe_output, ← pow_mul] at hpow
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  rw [orderOf_eq_card_of_zpowers_eq_top hg, ← D.deck.card_mul_index, hcard] at hdiv
  have hk : k ∣ n := Nat.dvd_of_mul_dvd_mul_right D.deck.index_pos hdiv
  have h₁ : χ g ^ M = 1 := congrArg (fun f : G →* ℂˣ ↦ f g) hχ
  have h₂ : χ g ^ Monoid.exponent G = 1 := by
    rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have h₃ : orderOf (χ g) ∣ k :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁) (orderOf_dvd_of_pow_eq_one h₂)
  exact MonoidHom.mem_ker.mpr (by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp (h₃.trans hk))

namespace Triangle

private theorem exponent31 : Monoid.exponent (ZMod 31)ˣ = 30 := by
  rw [(ZMod.isCyclic_units_prime (by decide : Nat.Prime 31)).exponent_eq_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (by decide)]

private theorem exponent43 : Monoid.exponent (ZMod 43)ˣ = 42 := by
  rw [(ZMod.isCyclic_units_prime (by decide : Nat.Prime 43)).exponent_eq_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (by decide)]

private theorem exponent71 : Monoid.exponent (ZMod 71)ˣ = 70 := by
  rw [(ZMod.isCyclic_units_prime (by decide : Nat.Prime 71)).exponent_eq_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (by decide)]

/-- The physical 15-phase deck at 31. -/
noncomputable def deck31 : Detector (ZMod 31)ˣ budget :=
  Detector.ofOrder (k := 15) (by rw [exponent31]; decide) (by decide)

/-- The physical 21-phase deck at 43. -/
noncomputable def deck43 : Detector (ZMod 43)ˣ budget :=
  Detector.ofOrder (k := 21) (by rw [exponent43]; decide) (by decide)

/-- The physical 35-phase deck at 71. -/
noncomputable def deck71 : Detector (ZMod 71)ˣ budget :=
  Detector.ofOrder (k := 35) (by rw [exponent71]; decide) (by decide)

/-- The cubic part of the output at 43. -/
noncomputable def deck43Three : Detector (ZMod 43)ˣ budget :=
  Detector.ofOrder (k := 3) (by rw [exponent43]; decide) (by decide)

/-- The septic part of the output at 43. -/
noncomputable def deck43Seven : Detector (ZMod 43)ˣ budget :=
  Detector.ofOrder (k := 7) (by rw [exponent43]; decide) (by decide)

private theorem index31 : deck31.deck.index = 2 := by
  rw [deck31, Detector.ofOrder_index, ←
    (ZMod.isCyclic_units_prime (by decide : Nat.Prime 31)).exponent_eq_card, exponent31]

private theorem index43 : deck43.deck.index = 2 := by
  rw [deck43, Detector.ofOrder_index, ←
    (ZMod.isCyclic_units_prime (by decide : Nat.Prime 43)).exponent_eq_card, exponent43]

private theorem index71 : deck71.deck.index = 2 := by
  rw [deck71, Detector.ofOrder_index, ←
    (ZMod.isCyclic_units_prime (by decide : Nat.Prime 71)).exponent_eq_card, exponent71]

private theorem index43Three : deck43Three.deck.index = 14 := by
  rw [deck43Three, Detector.ofOrder_index, ←
    (ZMod.isCyclic_units_prime (by decide : Nat.Prime 43)).exponent_eq_card, exponent43]

private theorem index43Seven : deck43Seven.deck.index = 6 := by
  rw [deck43Seven, Detector.ofOrder_index, ←
    (ZMod.isCyclic_units_prime (by decide : Nat.Prime 43)).exponent_eq_card, exponent43]

/-- The joint output of the three prime-level physical acquisitions. -/
noncomputable def physical :
    (ZMod level)ˣ →* deck31.deck × deck43.deck × deck71.deck :=
  (deck31.reading.comp (ZMod.unitsMap (by decide))).prod
    ((deck43.reading.comp (ZMod.unitsMap (by decide))).prod
      (deck71.reading.comp (ZMod.unitsMap (by decide))))

/-- The first packed slot combines the 15-phase output at 31 and the septic part at 43. -/
noncomputable def packed₁ : (ZMod level)ˣ →* deck31.deck × deck43Seven.deck :=
  (deck31.reading.comp (ZMod.unitsMap (by decide))).prod
    (deck43Seven.reading.comp (ZMod.unitsMap (by decide)))

/-- The second packed slot combines the cubic part at 43 and the 35-phase output at 71. -/
noncomputable def packed₂ : (ZMod level)ˣ →* deck43Three.deck × deck71.deck :=
  (deck43Three.reading.comp (ZMod.unitsMap (by decide))).prod
    (deck71.reading.comp (ZMod.unitsMap (by decide)))

/-- Each slot is cyclic with exactly 105 phases. -/
theorem packed_sizes :
    IsCyclic (deck31.deck × deck43Seven.deck) ∧
    Nat.card (deck31.deck × deck43Seven.deck) = budget ∧
    IsCyclic (deck43Three.deck × deck71.deck) ∧
    Nat.card (deck43Three.deck × deck71.deck) = budget := by
  have h₁ : Nat.card deck31.deck = 15 := Detector.ofOrder_card _ _
  have h₂ : Nat.card deck43Seven.deck = 7 := Detector.ofOrder_card _ _
  have h₃ : Nat.card deck43Three.deck = 3 := Detector.ofOrder_card _ _
  have h₄ : Nat.card deck71.deck = 35 := Detector.ofOrder_card _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Group.isCyclic_prod_iff]
    exact ⟨deck31.cyclic, deck43Seven.cyclic, by rw [h₁, h₂]; decide⟩
  · rw [Nat.card_prod, h₁, h₂]
  · rw [Group.isCyclic_prod_iff]
    exact ⟨deck43Three.cyclic, deck71.cyclic, by rw [h₃, h₄]; decide⟩
  · rw [Nat.card_prod, h₃, h₄]

/-- Packing uses only the acquired readings. The two parts at 43 are powers of
the same acquired deck value. -/
theorem packed_from_physical (x : (ZMod level)ˣ) :
    (↑(packed₁ x).1 : (ZMod 31)ˣ) = (physical x).1 ∧
    (↑(packed₁ x).2 : (ZMod 43)ˣ) = (↑(physical x).2.1 : (ZMod 43)ˣ) ^ 3 ∧
    (↑(packed₂ x).1 : (ZMod 43)ˣ) = (↑(physical x).2.1 : (ZMod 43)ˣ) ^ 7 ∧
    (↑(packed₂ x).2 : (ZMod 71)ˣ) = (physical x).2.2 := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · change (↑(deck43Seven.output _) : (ZMod 43)ˣ) = (↑(deck43.output _) : (ZMod 43)ˣ) ^ 3
    rw [Detector.coe_output, Detector.coe_output, index43Seven, index43, ← pow_mul]
  · change (↑(deck43Three.output _) : (ZMod 43)ˣ) = (↑(deck43.output _) : (ZMod 43)ˣ) ^ 7
    rw [Detector.coe_output, Detector.coe_output, index43Three, index43, ← pow_mul]

theorem packed_ker : (packed₁.prod packed₂).ker = physical.ker := by
  ext x
  obtain ⟨h₁, h₂, h₃, h₄⟩ := packed_from_physical x
  constructor
  · intro hx
    have h := MonoidHom.mem_ker.mp hx
    have ha := congrArg (fun p ↦ (p.1.1 : (ZMod 31)ˣ)) h
    have hb := congrArg (fun p ↦ (p.1.2 : (ZMod 43)ˣ)) h
    have hc := congrArg (fun p ↦ (p.2.1 : (ZMod 43)ˣ)) h
    have hd := congrArg (fun p ↦ (p.2.2 : (ZMod 71)ˣ)) h
    change (↑(packed₁ x).1 : (ZMod 31)ˣ) = 1 at ha
    change (↑(packed₁ x).2 : (ZMod 43)ˣ) = 1 at hb
    change (↑(packed₂ x).1 : (ZMod 43)ˣ) = 1 at hc
    change (↑(packed₂ x).2 : (ZMod 71)ˣ) = 1 at hd
    rw [h₁] at ha
    rw [h₂] at hb
    rw [h₃] at hc
    rw [h₄] at hd
    have hm : (↑(physical x).2.1 : (ZMod 43)ˣ) = 1 := by
      have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hb) (orderOf_dvd_of_pow_eq_one hc)
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp this)
    exact MonoidHom.mem_ker.mpr
      (Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hm) (Subtype.ext hd)))
  · intro hx
    have h := MonoidHom.mem_ker.mp hx
    rw [h] at h₁ h₂ h₃ h₄
    exact MonoidHom.mem_ker.mpr (Prod.ext
      (Prod.ext (Subtype.ext h₁) (Subtype.ext (h₂.trans (one_pow _))))
      (Prod.ext (Subtype.ext (h₃.trans (one_pow _))) (Subtype.ext h₄)))

private def unitsCRT {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits

private theorem unitsCRT_fst {m n : ℕ} [NeZero (m * n)]
    (h : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (unitsCRT h x).1 = ZMod.unitsMap (dvd_mul_right m n) x := by
  apply Units.ext
  change (ZMod.chineseRemainder h (x : ZMod (m * n))).1 =
    (ZMod.castHom (dvd_mul_right m n) (ZMod m)) (x : ZMod (m * n))
  rw [← ZMod.natCast_zmod_val (x : ZMod (m * n)), map_natCast, map_natCast]
  rfl

private theorem unitsCRT_snd {m n : ℕ} [NeZero (m * n)]
    (h : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (unitsCRT h x).2 = ZMod.unitsMap (dvd_mul_left n m) x := by
  apply Units.ext
  change (ZMod.chineseRemainder h (x : ZMod (m * n))).2 =
    (ZMod.castHom (dvd_mul_left n m) (ZMod n)) (x : ZMod (m * n))
  rw [← ZMod.natCast_zmod_val (x : ZMod (m * n)), map_natCast, map_natCast]
  rfl

private theorem units_injective {x y : (ZMod level)ˣ}
    (h₁ : ZMod.unitsMap (by decide : 31 ∣ level) x = ZMod.unitsMap (by decide) y)
    (h₂ : ZMod.unitsMap (by decide : 43 ∣ level) x = ZMod.unitsMap (by decide) y)
    (h₃ : ZMod.unitsMap (by decide : 71 ∣ level) x = ZMod.unitsMap (by decide) y) : x = y := by
  apply (unitsCRT (by decide : (31 * 43).Coprime 71)).injective
  refine Prod.ext ?_ ((unitsCRT_snd _ _).trans (h₃.trans (unitsCRT_snd _ _).symm))
  apply (unitsCRT (by decide : Nat.Coprime 31 43)).injective
  apply Prod.ext
  · simp only [unitsCRT_fst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    exact h₁
  · simp only [unitsCRT_fst, unitsCRT_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    exact h₂

private theorem physical_ker_pow_two {x : (ZMod level)ˣ} (hx : x ∈ physical.ker) : x ^ 2 = 1 := by
  have h := MonoidHom.mem_ker.mp hx
  have h₁ := congrArg (fun p ↦ (p.1 : (ZMod 31)ˣ)) h
  have h₂ := congrArg (fun p ↦ (p.2.1 : (ZMod 43)ˣ)) h
  have h₃ := congrArg (fun p ↦ (p.2.2 : (ZMod 71)ˣ)) h
  change (↑(deck31.output _) : (ZMod 31)ˣ) = 1 at h₁
  change (↑(deck43.output _) : (ZMod 43)ˣ) = 1 at h₂
  change (↑(deck71.output _) : (ZMod 71)ˣ) = 1 at h₃
  simp only [Detector.coe_output, index31, index43, index71] at h₁ h₂ h₃
  exact units_injective (by simpa only [map_pow, map_one] using h₁)
    (by simpa only [map_pow, map_one] using h₂) (by simpa only [map_pow, map_one] using h₃)

private theorem pow_210 (x : (ZMod level)ˣ) : x ^ 210 = 1 := by
  apply units_injective <;> rw [map_pow, map_one] <;>
    apply orderOf_dvd_iff_pow_eq_one.mp <;>
    apply (Monoid.order_dvd_exponent _).trans
  · rw [exponent31]; decide
  · rw [exponent43]; decide
  · rw [exponent71]; decide

private theorem physical_ker_le (χ : (ZMod level)ˣ →* ℂˣ) (hχ : χ ^ budget = 1) :
    physical.ker ≤ χ.ker := by
  intro x hx
  have h₂ : χ x ^ 2 = 1 := by rw [← map_pow, physical_ker_pow_two hx, map_one]
  have h₁ : χ x ^ budget = 1 := congrArg (fun f : (ZMod level)ˣ →* ℂˣ ↦ f x) hχ
  exact orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₂) (orderOf_dvd_of_pow_eq_one h₁)))

/-- The three physical acquisitions generate the full family, using one complex
calibration of each acquired deck. -/
theorem physical_generate (χ : (ZMod level)ˣ →* ℂˣ) (hχ : χ ^ budget = 1) :
    ∃ c₁ : deck31.deck →* ℂˣ, ∃ c₂ : deck43.deck →* ℂˣ, ∃ c₃ : deck71.deck →* ℂˣ,
      χ = c₁.comp (deck31.reading.comp (ZMod.unitsMap (by decide))) *
        c₂.comp (deck43.reading.comp (ZMod.unitsMap (by decide))) *
        c₃.comp (deck71.reading.comp (ZMod.unitsMap (by decide))) := by
  obtain ⟨cal, hcal⟩ := exists_calibration physical χ (physical_ker_le χ hχ)
  refine ⟨cal.comp (MonoidHom.inl _ _),
    cal.comp ((MonoidHom.inr _ _).comp (MonoidHom.inl _ _)),
    cal.comp ((MonoidHom.inr _ _).comp (MonoidHom.inr _ _)), ?_⟩
  apply MonoidHom.ext
  intro x
  rw [← hcal]
  change cal (physical x) =
    cal ((physical x).1, 1, 1) * cal (1, (physical x).2.1, 1) * cal (1, 1, (physical x).2.2)
  rw [← map_mul, ← map_mul]
  simp

/-- Every complex character of order dividing 105 is a product of calibrations of the
two packed slots. The same output on units extends by zero at level `31 * 43 * 71`. -/
theorem packed_generate (χ : (ZMod level)ˣ →* ℂˣ) (hχ : χ ^ budget = 1) :
    ∃ c₁ : (deck31.deck × deck43Seven.deck) →* ℂˣ,
    ∃ c₂ : (deck43Three.deck × deck71.deck) →* ℂˣ,
      χ = c₁.comp packed₁ * c₂.comp packed₂ := by
  have hk : (packed₁.prod packed₂).ker ≤ χ.ker := packed_ker ▸ physical_ker_le χ hχ
  obtain ⟨cal, hcal⟩ := exists_calibration _ χ hk
  refine ⟨cal.comp (MonoidHom.inl _ _), cal.comp (MonoidHom.inr _ _), ?_⟩
  apply MonoidHom.ext
  intro x
  rw [← hcal]
  change cal (packed₁ x, packed₂ x) = cal (packed₁ x, 1) * cal (1, packed₂ x)
  rw [← map_mul]
  simp

private theorem bounded_character_separates {x : (ZMod level)ˣ} (hx : x ≠ 1)
    (hm : x ^ budget = 1) :
    ∃ χ : (ZMod level)ˣ →* ℂˣ, χ ^ budget = 1 ∧ χ x ≠ 1 := by
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod level)ˣ ℂ hx
  refine ⟨χ ^ 2, ?_, ?_⟩
  · apply MonoidHom.ext
    intro y
    change (χ y ^ 2) ^ budget = 1
    rw [← pow_mul, ← map_pow]
    change χ (y ^ 210) = 1
    rw [pow_210, map_one]
  · intro he
    change χ x ^ 2 = 1 at he
    have h₁ : χ x ^ budget = 1 := by rw [← map_pow, hm, map_one]
    exact hχ (orderOf_eq_one_iff.mp
      (Nat.dvd_one.mp (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he) (orderOf_dvd_of_pow_eq_one h₁))))

/-- Two physical acquisitions cannot generate all complex characters of order dividing 105. -/
theorem two_acquisitions_fail_characters (D E : Acquisition level budget) :
    ∃ χ : (ZMod level)ˣ →* ℂˣ, χ ^ budget = 1 ∧
      ∀ (c : D.Output →* ℂˣ) (e : E.Output →* ℂˣ), χ ≠ c.comp D.reading * e.comp E.reading := by
  obtain ⟨x, hx, hm, hD, hE⟩ := two_acquisitions_miss D E
  obtain ⟨χ, hχ, hχx⟩ := bounded_character_separates hx hm
  refine ⟨χ, hχ, fun c e h ↦ hχx ?_⟩
  have he := congrArg (fun f : (ZMod level)ˣ →* ℂˣ ↦ f x) h
  change χ x = c (D.reading x) * e (E.reading x) at he
  simpa only [hD, hE, map_one, mul_one] using he

private def cubicTorsion : Subgroup (ZMod level)ˣ := (powMonoidHom 3).ker

private theorem cubicTorsion_not_cyclic : ¬ IsCyclic cubicTorsion := by
  intro hcyc
  let u : cubicTorsion := ⟨witness 0, witness_pow_prime 0⟩
  let v : cubicTorsion := ⟨witness 1, witness_pow_prime 1⟩
  have h₁ : u ^ 3 = 1 := Subtype.ext (witness_pow_prime 0)
  have hu : orderOf u = 3 := orderOf_eq_prime h₁
    (fun he ↦ witness_ne_one 0 (congrArg Subtype.val he))
  have hcard₁ : Nat.card cubicTorsion ∣ 3 := by
    rw [← hcyc.exponent_eq_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext x.prop
  have hcard₂ : 3 ∣ Nat.card cubicTorsion := hu ▸ orderOf_dvd_natCard u
  have htop : Subgroup.zpowers u = ⊤ := by
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rw [Nat.card_zpowers, hu]
    exact Nat.dvd_antisymm hcard₂ hcard₁
  have hv : v ∈ Subgroup.zpowers u := htop.ge (Subgroup.mem_top _)
  obtain ⟨n, hn⟩ := hv
  let f : cubicTorsion →* (ZMod 43)ˣ :=
    (ZMod.unitsMap (by decide : 43 ∣ level)).comp cubicTorsion.subtype
  have hfu : f u = 1 := by decide
  have hfv : f v ≠ 1 := by decide
  apply hfv
  change u ^ n = v at hn
  rw [← hn, map_zpow, hfu, one_zpow]

/-- Even an arbitrary cyclic packing into one slot misses a character of order dividing 105. -/
theorem one_packed_fails_characters {C : Type*} [CommGroup C] [IsCyclic C]
    (f : (ZMod level)ˣ →* C) :
    ∃ χ : (ZMod level)ˣ →* ℂˣ, χ ^ budget = 1 ∧ ∀ c : C →* ℂˣ, χ ≠ c.comp f := by
  have he : ∃ x : cubicTorsion, x ≠ 1 ∧ (f.comp cubicTorsion.subtype) x = 1 := by
    by_contra! hn
    apply cubicTorsion_not_cyclic
    refine isCyclic_of_injective (f.comp cubicTorsion.subtype)
      ((MonoidHom.ker_eq_bot_iff _).mp (le_antisymm ?_ bot_le))
    intro x hx
    exact (Subgroup.mem_bot).mpr (by simpa [MonoidHom.mem_ker.mp hx] using hn x)
  obtain ⟨x, hx, hfx⟩ := he
  have hm : (x : (ZMod level)ˣ) ^ budget = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_of_pow_eq_one x.prop).trans (by decide : 3 ∣ budget))
  obtain ⟨χ, hχ, hχx⟩ := bounded_character_separates
    (fun h ↦ hx (Subtype.ext h)) hm
  refine ⟨χ, hχ, fun c h ↦ hχx ?_⟩
  have hval := congrArg (fun g : (ZMod level)ˣ →* ℂˣ ↦ g x) h
  change χ x = c (f x) at hval
  change f x = 1 at hfx
  simpa only [hfx, map_one] using hval

end Triangle

end TDCSG.Continuation.CyclicSensor
