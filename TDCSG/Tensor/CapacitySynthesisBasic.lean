/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.MovableCut
public import TDCSG.Tiling.PatternCapacity
public import TDCSG.Tiling.SpinFlipShadow

/-! # Exact singleton recovery with arbitrary affine support -/

@[expose] public section

open Set TDCSG.Tiling TDCSG.Tiling.Distance

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {S : Set ℂ} {r : ℝ}

/-- A single encoder on the binary register. Every word occurring in a column
is realizable. The recovery operation may depend on the disclosed site. -/
def Encodes (z : Fin m × Site → ℂ) (k : ℕ) : Prop :=
  ∃ V : Fin k → Word m → ℂ, IsCode V ∧
    (∀ i w, V i w ≠ 0 → Realizable z w) ∧ ∀ t, Recoverable V {t}

/-- The sites may be selected and grouped arbitrarily before encoding. -/
def Fits (S : Set ℂ) (m k : ℕ) : Prop :=
  ∃ z : Fin m × Site → ℂ, Function.Injective z ∧ (∀ x, z x ∈ S) ∧ Encodes z k

/-- Any register width is allowed, with a fresh choice of sites. -/
def Carries (S : Set ℂ) (k : ℕ) : Prop := ∃ m, Fits S m k

/-- Choose the endpoints before specifying the grouping and initial mask. -/
def Bank (S : Set ℂ) (m : ℕ) : Prop :=
  ∃ p : Fin (2 * m) × Bool → ℂ, (∀ x, p x ∈ S) ∧
    ∀ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
      MovableTable (p ∘ linkLabel e v) (fun i ↦ walk e v i.val)

/-- Even the empty register is excluded by orthogonality alone. -/
private theorem pos_of_code {V : Fin k → Word m → ℂ} (hc : IsCode V) (hk : 2 ≤ k) :
    0 < m := by
  by_contra! h
  obtain rfl : m = 0 := by omega
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hi := hc i i
  have hj := hc j j
  have he := hc i j
  simp only [Physics.Code.overlap, Fintype.sum_unique, hij, ↓reduceIte] at hi hj he
  rcases mul_eq_zero.mp he with h | h
  · simp [h] at hi
  · simp [h] at hj

/-- No injectivity, chosen order or full-support assumption enters this bound. -/
theorem Encodes.width {z : Fin m × Site → ℂ} (h : Encodes z k) (hk : 2 ≤ k) :
    2 * k ≤ m := by
  obtain ⟨V, hc, hs, hr⟩ := h
  obtain ⟨e, v, hw⟩ := exists_covering_walk (pos_of_code hc hk) z
  obtain ⟨_, hd⟩ := SwitchCode.walk_directed e v
  apply SwitchCode.dimension_le_of_two_le hd _ hc hr hk
  intro i w hi
  obtain ⟨j, hj⟩ := hw w (hs i w hi)
  exact ⟨j, hj.symm⟩

theorem Fits.width (h : Fits S m k) (hk : 2 ≤ k) : 2 * k ≤ m := by
  obtain ⟨_, _, _, he⟩ := h
  exact he.width hk

/-- Eight distinct planar points per logical dimension are necessary. -/
theorem Fits.sites (h : Fits S m k) (hk : 2 ≤ k) :
    ((8 * k : ℕ) : ℕ∞) ≤ S.encard := by
  obtain ⟨z, hi, hz, he⟩ := h
  have hb : (range z).encard ≤ S.encard := encard_mono (range_subset_iff.mpr hz)
  rw [hi.encard_range, ENat.card_eq_coe_fintype_card] at hb
  refine le_trans (ENat.natCast_le_natCast.mpr ?_) hb
  simp only [Site, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have := he.width hk
  omega

/-- Visiting each coordinate in order twice supplies the interval table. -/
theorem Bank.fits (h : Bank S m) (hk : 0 < k) (hm : 2 * k ≤ m) : Fits S m k := by
  obtain ⟨p, hp, ht⟩ := h
  obtain ⟨hi, hw⟩ := (ht (FiniteSwitch.twice m) (fun _ ↦ false)).at_center
  obtain ⟨V, hc, hs, hr⟩ := (PatternCapacity.exists_iff (m := m) (by omega) hk).mpr (by omega)
  refine ⟨_, hi, fun _ ↦ hp _, V, hc, ?_, hr⟩
  intro i w hi
  obtain ⟨j, rfl⟩ := hs i w hi
  exact (hw _).mpr ⟨j, (FiniteSwitch.twice_walk j).symm⟩

theorem Bank.fits_iff (h : Bank S m) (hk : 2 ≤ k) : Fits S m k ↔ 2 * k ≤ m :=
  ⟨fun hf ↦ hf.width hk, h.fits (by omega)⟩

/-- The exact first radius at zero for dimensions two through eight.
The minimum number of sites already suffices. -/
theorem zero_minimal_iff (hk : 2 ≤ k) (hu : k ≤ 8) :
    Fits (orbit 5 5 r r 0) (2 * k) k ↔ FiniteSwitch.radius ≤ r := by
  constructor
  · rintro ⟨_, hi, hz, _⟩
    exact FiniteSwitch.necessary (by omega) hi hz
  · intro hr
    have hb : Bank (orbit 5 5 r r 0) (2 * k) := by
      have hl : 2 * k ≤ 16 := by omega
      exact ⟨FiniteSwitch.movablePlate hl, fun _ ↦
        orbit_mono 5 5 hr hr 0 (FiniteSwitch.linkSite_mem _),
        fun e v ↦ (FiniteSwitch.movable_menu (by omega) hl e v).2⟩
    exact hb.fits (by omega) le_rfl

theorem zero_iff (hk : 2 ≤ k) (hu : k ≤ 8) :
    Carries (orbit 5 5 r r 0) k ↔ FiniteSwitch.radius ≤ r := by
  constructor
  · rintro ⟨m, z, hi, hz, he⟩
    have := he.width hk
    exact FiniteSwitch.necessary (by omega) hi hz
  · exact fun hr ↦ ⟨_, (zero_minimal_iff hk hu).mpr hr⟩

/-- At the switch even allowing all placements and all widths gives exactly eight. -/
theorem zero_at_iff (hk : 2 ≤ k) :
    Carries (orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0) k ↔ k ≤ 8 := by
  constructor
  · rintro ⟨m, z, hi, hz, he⟩
    have := he.width hk
    have := FiniteSwitch.sites_at_iff.mp ⟨z, hi, hz⟩
    omega
  · exact fun hu ↦ (zero_iff hk hu).mpr le_rfl

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
