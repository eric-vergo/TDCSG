/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseCodeCapacity
public import TDCSG.Physics.PhaseCodeWidth

/-!
# Sharp dimension at maximal control rank

Every nonzero vector must have full phase rank. Exactly at twice an odd
level a qubit fits. The first two positive markers then give a uniform
control state, with a common decoder for their entire span.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCode

variable {q K : ℕ} [NeZero q] {J : Fin K → Register q} {p : Label q → ℝ}

/-- All nonzero superpositions in the code have maximal phase rank. -/
def Full (J : Fin K → Register q) : Prop :=
  ∀ a ∈ Submodule.span ℂ (Set.range J), a ≠ 0 → (phase a.ofLp).rank = q.totient

/-- A physical code of dimension K with no missing character in any pure input. -/
def FullCode (q K : ℕ) [NeZero q] : Prop :=
  ∃ J : Fin K → Register q, Orthonormal ℂ J ∧ Correctable J ∧ Full J

/-- Equal Schmidt weights on all unit characters. -/
def uniform (q : ℕ) (_ : Label q) : ℝ := (q.totient : ℝ)⁻¹

theorem uniform_pos (ψ : Label q) : 0 < uniform q ψ :=
  inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

theorem uniform_law (q : ℕ) [NeZero q] : Law (uniform q) := by
  refine ⟨fun ψ ↦ (uniform_pos ψ).le, ?_⟩
  have hn := (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp [uniform, card_labels, hn]

theorem Weights.full (hw : Weights J p) (hp : ∀ ψ, 0 < p ψ) : Full J := by
  classical
  intro a ha hn
  rw [hw.rank ha hn, Fintype.card_congr (Equiv.subtypeUnivEquiv hp), card_labels]

theorem Weights.positive [NeZero K] (hw : Weights J p) (hJ : Orthonormal ℂ J)
    (hf : Full J) (ψ : Label q) : 0 < p ψ := by
  classical
  have hm : J 0 ∈ Submodule.span ℂ (Set.range J) := Submodule.subset_span (Set.mem_range_self _)
  have he := hf _ hm (hJ.ne_zero 0)
  rw [hw.rank hm (hJ.ne_zero 0), ← card_labels] at he
  exact by_contra fun hn ↦ (Fintype.card_subtype_lt (p := fun φ ↦ 0 < p φ) (x := ψ) hn).ne he

theorem achievable_full_iff [NeZero K] (hp : Law p) (h : ∀ ψ, 0 < p ψ) :
    Achievable p K ↔ K ≤ if q % 4 = 2 then 2 else 1 := by
  rw [achievable_iff hp]
  obtain ⟨⟨ψ, he⟩, hl⟩ := minimum_width q
  exact ⟨fun hk ↦ (hk ψ (h ψ)).trans he.le,
    fun hk φ _ ↦ hk.trans (hl (Set.mem_range_self φ))⟩

/-- Maximum logical dimension under the full rank requirement alone. -/
theorem fullCode_iff (q K : ℕ) [NeZero q] [NeZero K] :
    FullCode q K ↔ K ≤ if q % 4 = 2 then 2 else 1 := by
  constructor
  · rintro ⟨J, hJ, hc, hf⟩
    obtain ⟨p, hp, hg⟩ := hc.gram hJ
    have hw := hg.weights hp
    exact (achievable_full_iff hp (hw.positive hJ hf)).mp ⟨J, hJ, hc, hw⟩
  · intro hk
    obtain ⟨J, hJ, hc, hw⟩ := (achievable_full_iff (uniform_law q) uniform_pos).mpr hk
    exact ⟨J, hJ, hc, hw.full uniform_pos⟩

theorem not_fullCode_three : ¬FullCode 3 2 := by rw [fullCode_iff]; decide

/-- No smaller modulus can carry a full-rank qubit with at least two control values. -/
theorem six_le_of_qubit (h : FullCode q 2) (hr : 2 ≤ q.totient) : 6 ≤ q := by
  rw [fullCode_iff] at h
  split_ifs at h with he
  · by_contra! hn
    have : q = 2 := by omega
    rw [this, Nat.totient_two] at hr
    omega
  · omega

/-- Rank r for every nonzero vector in an exactly correctable code. -/
def RankCode (q K r : ℕ) [NeZero q] : Prop :=
  ∃ J : Fin K → Register q, Orthonormal ℂ J ∧ Correctable J ∧
    ∀ a ∈ Submodule.span ℂ (Set.range J), a ≠ 0 → (phase a.ofLp).rank = r

/-- The maximum dimension at positive rank r is the r-th largest sector
multiplicity, counted with repetitions. -/
theorem rankCode_iff [NeZero K] {r : ℕ} (hr : 0 < r) :
    RankCode q K r ↔ r ≤ Finset.card {ψ : Label q | K ≤ width ψ} := by
  classical
  constructor
  · rintro ⟨J, hJ, hc, h⟩
    obtain ⟨p, hp, hg⟩ := hc.gram hJ
    have hm : J 0 ∈ Submodule.span ℂ (Set.range J) := Submodule.subset_span (Set.mem_range_self _)
    rw [← h _ hm (hJ.ne_zero 0), (hg.weights hp).rank hm (hJ.ne_zero 0), Fintype.card_subtype]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun ψ _ ↦ hg.bound hp ψ)
  · intro h
    obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq h
    let p : Label q → ℝ := fun ψ ↦ if ψ ∈ S then (r : ℝ)⁻¹ else 0
    have hpos (ψ : Label q) : 0 < p ψ ↔ ψ ∈ S := by
      by_cases he : ψ ∈ S <;> simp [p, he, hr]
    have hp : Law p := by
      constructor
      · intro ψ
        unfold p
        split <;> positivity
      · simp [p, hs, hr.ne']
    have hb (ψ : Label q) (he : 0 < p ψ) : K ≤ width ψ :=
      (Finset.mem_filter.mp (hS ((hpos ψ).mp he))).2
    obtain ⟨J, hJ, hc, hw⟩ := (achievable_iff hp).mpr hb
    refine ⟨J, hJ, hc, fun a ha hn ↦ ?_⟩
    rw [hw.rank ha hn, Fintype.card_subtype]
    simpa [hpos, Finset.filter_mem_eq_inter] using hs

/-- Without a rank constraint the trivial character suffices. -/
theorem unrestricted_iff (q K : ℕ) [NeZero q] [NeZero K] :
    (∃ J : Fin K → Register q, Orthonormal ℂ J ∧ Correctable J) ↔ K ≤ q.divisors.card := by
  constructor
  · rintro ⟨J, hJ, hc⟩
    obtain ⟨p, hp, hg⟩ := hc.gram hJ
    have hne : ∃ ψ, 0 < p ψ := by
      by_contra! h
      have he := Finset.sum_nonpos (s := Finset.univ) (fun ψ _ ↦ h ψ)
      rw [hp.total] at he
      exact one_pos.not_ge he
    obtain ⟨ψ, hψ⟩ := hne
    exact (hg.bound hp ψ hψ).trans (Finset.card_le_card (Nat.divisors_subset_of_dvd
      (NeZero.ne q) (Nat.div_dvd_of_dvd ψ.conductor_dvd_level)))
  · intro h
    have he : RankCode q K 1 := by
      rw [rankCode_iff (by decide : 0 < 1)]
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [width, DirichletCharacter.conductor_one] using h
    obtain ⟨J, hJ, hc, -⟩ := he
    exact ⟨J, hJ, hc⟩

/-- Computational inputs at residues one and two. -/
def pair (q : ℕ) [NeZero q] (i : Fin 2) : Register q :=
  EuclideanSpace.single (if i = 0 then 1 else 2) 1

private theorem two_free {m : ℕ} [NeZero m] (hm : Odd m) (u : (ZMod (2 * m))ˣ)
    (hu : (u : ZMod (2 * m)) * 2 = 2) : u = 1 := by
  let h := dvd_mul_left m 2
  have hc : Fintype.card (ZMod (2 * m))ˣ = Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_mul (Nat.coprime_two_left.mpr hm), Nat.totient_two, one_mul]
  apply ((Fintype.bijective_iff_surjective_and_card (ZMod.unitsMap h)).mpr
    ⟨ZMod.unitsMap_surjective h, hc⟩).1
  apply Units.ext
  have h2 : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  apply h2.mul_right_cancel
  have he := congrArg (ZMod.castHom h (ZMod m)) hu
  rw [map_mul, map_ofNat] at he
  simpa [ZMod.unitsMap_val, ZMod.castHom_apply] using he

/-- The two orbits are disjoint and free at twice every odd modulus. -/
theorem pair_collision {m : ℕ} [NeZero m] (hm : Odd m) (u : (ZMod (2 * m))ˣ)
    (i j : Fin 2) :
    (u : ZMod (2 * m)) * (if i = 0 then 1 else 2) = (if j = 0 then 1 else 2) ↔
      u = 1 ∧ i = j := by
  have h2 : ¬ IsUnit (2 : ZMod (2 * m)) := by
    have h : ¬ Nat.Coprime 2 (2 * m) := fun hc ↦ by
      have := hc.eq_one_of_dvd (dvd_mul_right 2 m)
      omega
    simpa using mt (ZMod.isUnit_iff_coprime 2 (2 * m)).mp h
  have hne : (u : ZMod (2 * m)) ≠ 2 := fun h ↦ h2 (h ▸ u.isUnit)
  have hn : (u : ZMod (2 * m)) * 2 ≠ 1 :=
    fun h ↦ h2 ⟨⟨2, u, (mul_comm ..).trans h, h⟩, rfl⟩
  have he : (u : ZMod (2 * m)) * 2 = 2 ↔ u = 1 :=
    ⟨two_free hm u, fun h ↦ by simp [h]⟩
  fin_cases i <;> fin_cases j <;> simp [he, hne, hn, Units.val_eq_one]

theorem pair_gram {m : ℕ} [NeZero m] (hm : Odd m) :
    Gram (pair (2 * m)) (uniform (2 * m)) := by
  intro ψ i j
  rw [inner_part_of_mem (part_mem _ _), part_eq_sum, inner_smul_left, sum_inner]
  have he (u : (ZMod (2 * m))ˣ) :
      ⟪rotate u⁻¹ (pair (2 * m) i), pair (2 * m) j⟫_ℂ =
        if u = 1 ∧ j = i then 1 else 0 := by
    rw [pair, pair, EuclideanSpace.inner_single_right]
    simp only [rotate, Matrix.row, phase, Matrix.of_apply, WithLp.ofLp_toLp,
      EuclideanSpace.single, PiLp.single_apply, pair_collision hm]
    simp
  simp only [inner_smul_left, he]
  by_cases hij : i = j <;> simp [uniform, hij, Ne.symm]

/-- A recoverable full-rank qubit with uniform weights, without preparing
superpositions to encode its two basis states. -/
theorem pair_code {m : ℕ} [NeZero m] (hm : Odd m) :
    Orthonormal ℂ (pair (2 * m)) ∧ Correctable (pair (2 * m)) ∧
      Weights (pair (2 * m)) (uniform (2 * m)) ∧ Full (pair (2 * m)) := by
  have hg := pair_gram hm
  have hp := uniform_law (2 * m)
  exact ⟨hg.orthonormal hp, hg.correctable hp, hg.weights hp, (hg.weights hp).full uniform_pos⟩

end TDCSG.Physics.PhaseCode
