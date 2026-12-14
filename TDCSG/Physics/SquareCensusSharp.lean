/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SquareCensusSigned

/-!
# Exact capacity for every length and every erased phase subgroup

Use one coordinate per orbit of the subgroup fixing the phase reference.
An injection of the signed blocks into those orbits expands to an injection
of all the projected translates into free strings.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset
open TDCSG.Physics.ActionReadout.Square.Nine (perm_append perm_undo)

namespace TDCSG.Physics.ActionReadout.Square

variable {t k : ℕ} {z : Slots t} {B : Erasure} {x y : Slots k} {ψ : Frequency B}
variable {I : Type*} {J : I → Space (Slots k)}

namespace Census

private def orbit (z : Slots t) (y : Slots k) : Set (Slots k) :=
  {v | ∃ w, perm w ∘ z = z ∧ perm w ∘ y = v}

private theorem orbit_move (y : Slots k) (w : Word) (hw : perm w ∘ z = z) :
    orbit z (perm w ∘ y) = orbit z y := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨w ++ u, by rw [perm_append, Equiv.Perm.coe_mul, Function.comp_assoc, hw, hu],
      by rw [perm_append]; rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hi : perm (undo w) ∘ z = z := source_fixed w hw
    refine ⟨undo w ++ u, by rw [perm_append, Equiv.Perm.coe_mul, Function.comp_assoc, hi, hu], ?_⟩
    rw [perm_append, perm_undo]
    funext i
    simp

private theorem free_move (hy : Free y) (w : Word) : Free (perm w ∘ y) := by
  intro p q he
  have hh : label (w ++ lift p) = label (w ++ lift q) := by
    apply hy
    dsimp only
    rw [(label_eq_iff _ _).mp (label_lift _), (label_eq_iff _ _).mp (label_lift _),
      perm_append, perm_append]
    exact he
  rw [label_eq_iff, perm_append, perm_append] at hh
  exact lift_injective (mul_right_cancel hh)

private theorem Marker.move_free (hz : Marker B x ψ z) (hy : y ∈ freeSector B x ψ)
    (w : Word) (hw : perm w ∘ z = z) : perm w ∘ y ∈ freeSector B x ψ := by
  classical
  obtain ⟨hs, hf⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(hz.mem _).mpr (((hz.mem _).mp hs).move w hw), free_move hf w⟩

open scoped Classical in
private abbrev Orbits (B : Erasure) (x : Slots k) (ψ : Frequency B) (z : Slots t) :=
  (freeSector B x ψ).image (orbit z)

private theorem representatives (B : Erasure) (x : Slots k) (ψ : Frequency B) (z : Slots t) :
    ∃ a : Orbits B x ψ z → Slots k, ∀ o, a o ∈ freeSector B x ψ ∧ orbit z (a o) = o.val := by
  classical
  choose a ha using fun o : Orbits B x ψ z ↦ mem_image.mp o.property
  exact ⟨a, ha⟩

variable [Fintype I]

private theorem Marker.orbit_bound (hz : Marker B x ψ z) (h : Readout B J) (hp : Pure B J x) :
    Fintype.card (Sources B x z × I) ≤ Fintype.card (Orbits B x ψ z) := by
  classical
  obtain ⟨a, ha⟩ := representatives B x ψ z
  apply coordinate_bound _ (hz.independent h hp) a
  intro v
  by_cases hv : v ∈ sector B x ψ
  · by_cases hf : Free v
    · let o : Orbits B x ψ z := ⟨orbit z v, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hf⟩, rfl⟩⟩
      have hm : v ∈ orbit z (a o) := by
        rw [(ha o).2]
        exact ⟨[], rfl, rfl⟩
      obtain ⟨w, hw, he⟩ := hm
      refine Or.inr ⟨o, weight z w * gain w (a o), fun r ↦ ?_⟩
      exact (congrArg (fun v ↦ signed (J r.2) r.1 v) he.symm).trans
        (hz.signed_move _ _ w hw ((hz.mem _).mp (mem_filter.mp (ha o).1).1))
    · exact Or.inl fun _ ↦ hz.signed_short _ _ hv hf
  · exact Or.inl fun _ ↦ signed_zero _ _ (mt (hz.mem _).mpr hv)

/-- Expand each chosen orbit into distinct free strings, one for each
permutation in its block. No stabilizer order computation is needed. -/
theorem Marker.bound (hz : Marker B x ψ z) (h : Readout B J) (hp : Pure B J x) :
    (stabilizer B x).card * Fintype.card I ≤ (freeSector B x ψ).card := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hz.orbit_bound h hp)
  obtain ⟨a, ha⟩ := representatives B x ψ z
  choose rep hr using block_surjective B x z
  let w (p : stabilizer B x) := undo (lift (rep (block z p)).val) ++ lift p.val
  have hw (p : stabilizer B x) : perm (w p) ∘ z = z := by
    have he : source z (lift (rep (block z p)).val) = source z (lift p.val) :=
      congrArg Subtype.val (hr (block z p))
    rw [show w p = _ by rfl, perm_append, perm_undo]
    change perm (lift p.val) ∘ source z (lift (rep (block z p)).val) = z
    rw [he, target]
  let o (v : (stabilizer B x) × I) := e (block z v.1, v.2)
  let f (v : (stabilizer B x) × I) : freeSector B x ψ :=
    ⟨_, hz.move_free (ha (o v)).1 _ (hw v.1)⟩
  have hf (v : (stabilizer B x) × I) : orbit z (f v).val = (o v).val :=
    (orbit_move _ _ (hw v.1)).trans (ha _).2
  have hi : Function.Injective f := by
    rintro ⟨p, i⟩ ⟨q, j⟩ he
    have ho : o (p, i) = o (q, j) :=
      Subtype.ext ((hf _).symm.trans ((congrArg (fun r ↦ orbit z r.val) he).trans (hf _)))
    obtain ⟨hs, rfl⟩ := Prod.mk.inj (e.injective ho)
    have hm : perm (w p) ∘ a (o (p, i)) = perm (w q) ∘ a (o (q, i)) :=
      congrArg Subtype.val he
    rw [ho] at hm
    have hg : label (w p) = label (w q) := by
      apply (mem_filter.mp (ha (o (q, i))).1).2
      dsimp only
      rwa [(label_eq_iff _ _).mp (label_lift _), (label_eq_iff _ _).mp (label_lift _)]
    simp only [label_eq_iff, w, perm_append, hs] at hg
    exact Prod.ext (Subtype.ext (lift_injective (mul_right_cancel hg))) rfl
  simpa using Fintype.card_le_of_injective f hi

end Census

/-- Nonfree strings make no contribution to the rank bound for joint readout. -/
theorem upper_free_pure [Fintype I] (h : Readout B J) (hp : Pure B J x) (ψ : Frequency B) :
    (stabilizer B x).card * Fintype.card I ≤ (freeSector B x ψ).card := by
  classical
  by_cases hf : ∀ y ∈ sector B x ψ, Free y
  · rw [freeSector, filter_true_of_mem hf]
    exact upper_pure h hp ψ
  push Not at hf
  obtain ⟨v, hv, hs⟩ := hf
  obtain ⟨_, _, hz⟩ := Census.exists_marker hv hs
  exact hz.bound h hp

/-- Exact joint readout test for every permitted erased subgroup, including
zero slots and zero logical dimension. -/
theorem achievable_iff_free (B : Erasure) (k b : ℕ) :
    Achievable B k b ↔ ∃ x : Slots k, ∀ ψ : Frequency B,
      (stabilizer B x).card * b ≤ (freeSector B x ψ).card := by
  constructor
  · rintro ⟨J, hJ⟩
    cases b with
    | zero => exact ⟨fun _ ↦ 0, by simp⟩
    | succ b =>
      obtain ⟨_, x, h, hp⟩ := hJ.restrict
      exact ⟨x, fun ψ ↦ by simpa using upper_free_pure h hp ψ⟩
  · rintro ⟨x, hx⟩
    obtain ⟨J, h, _⟩ := lower hx
    exact ⟨J, h⟩

/-- For a full projective label any fixed reference string suffices. -/
theorem projective_iff_free (x : Slots k) (b : ℕ) :
    Achievable projective k b ↔ ∀ ψ : Frequency projective,
      120 * b ≤ (freeSector projective x ψ).card := by
  constructor
  · rintro ⟨J, h⟩ ψ
    simpa only [projective_stabilizer, Fintype.card_fin] using
      upper_free_pure h (pure_projective J x) ψ
  · intro h
    exact (achievable_iff_free _ _ _).mpr ⟨x, by simpa only [projective_stabilizer]⟩

end TDCSG.Physics.ActionReadout.Square
