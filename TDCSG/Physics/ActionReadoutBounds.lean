/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutLabels
public import TDCSG.Physics.ActionReadoutSector
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Bounds for joint readout on the six-site action

Fix a restricted character by choosing a reference string. Its extensions
are indexed by the dual of the surviving phase group. The factor multiplying
the logical dimension in both inequalities is the order of the planar
stabilizer of the restricted character.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

variable (B : Erasure) {k : ℕ}

/-- Fourier frequencies of the surviving phases. -/
abbrev Frequency := AddChar (Residual B) ℂ

/-- The diagonal character extending that of x by a quotient frequency. -/
def extension (x : Slots k) (ψ : Frequency B) (d : diagonal) : ℂ :=
  character x d.val * ψ (d : Residual B)

open scoped Classical in
/-- The full string sector of this extension. -/
def sector (x : Slots k) (ψ : Frequency B) : Finset (Slots k) :=
  Finset.univ.filter fun y ↦ ∀ d : diagonal, character y d.val = extension B x ψ d

/-- The free strings have distinct images under all 120 permutations. -/
def Free (y : Slots k) : Prop := Function.Injective fun p ↦ perm (lift p) ∘ y

open scoped Classical in
/-- Strings usable in the direct orbit construction. -/
def freeSector (x : Slots k) (ψ : Frequency B) : Finset (Slots k) :=
  (sector B x ψ).filter Free

open scoped Classical in
/-- Planar lifts preserving the restriction to the erased subgroup. -/
def stabilizer (x : Slots k) : Finset Planar :=
  Finset.univ.filter fun p ↦ ∀ b : B.group,
    character x (b.val ∘ perm (lift p)) = character x b.val

theorem stabilizer_pos (x : Slots k) : 0 < (stabilizer B x).card := by
  classical
  have he : perm (lift (label [])) = perm [] := (label_eq_iff _ _).mp (label_lift _)
  exact Finset.card_pos.mpr ⟨label [], Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun b ↦ by rw [he]; rfl⟩⟩

theorem lift_injective : Function.Injective (perm ∘ lift) := by
  intro p q e
  simpa using (label_eq_iff _ _).mpr (show perm (lift p) = perm (lift q) from e)

variable {B} {x : Slots k} {ψ : Frequency B} {y : Slots k}

theorem sector_restrict (h : y ∈ sector B x ψ) (b : B.group) :
    character y b = character x b := by
  let d : diagonal := ⟨_, erased_le B b.property⟩
  classical
  have he : (d : Residual B) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr b.property
  have hd := (Finset.mem_filter.mp h).2 d
  simpa only [extension, he, AddChar.map_zero_eq_one, mul_one] using hd

theorem sector_disjoint {φ : Frequency B} (hne : ψ ≠ φ) (x : Slots k) :
    Disjoint (freeSector B x ψ) (freeSector B x φ) := by
  classical
  refine Finset.disjoint_left.mpr fun y hy hy' ↦ hne (AddChar.ext _ _ fun r ↦ ?_)
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2 r.out
  have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp hy').1).2 r.out
  have he : (r.out : Residual B) = r := r.out_eq
  have hn : character x r.out.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply mul_left_cancel₀ hn
  simpa only [extension, he] using h.symm.trans h'

/-- An upper bound for every frequency, including a missing frequency. -/
theorem upper_pure {I : Type*} [Fintype I] {J : I → Space (Slots k)}
    (h : Readout B J) (hp : Pure B J x) (ψ : Frequency B) :
    (stabilizer B x).card * Fintype.card I ≤ (sector B x ψ).card := by
  classical
  let w : (stabilizer B x) → Word := fun p ↦ lift p.val
  suffices Fintype.card (stabilizer B x) * Fintype.card I ≤ (sector B x ψ).card by simpa
  refine extension_bound (D := planar) h hp (χ := extension B x ψ) ?_ ?_ w
    (lift_injective.comp Subtype.val_injective) ?_ _ (fun _ he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
  · have hm (a b : diagonal) : extension B x ψ (a + b) =
        extension B x ψ a * extension B x ψ b := by
      simp only [extension, AddSubgroup.coe_add, character_add,
        show (↑(a + b) : Residual B) = ↑a + ↑b by rfl, AddChar.map_add_eq_mul]
      ac_rfl
    exact hm
  · intro a
    simp [extension, AddChar.norm_apply]
  · intro p
    change ∀ d : diagonal, d.val ∈ B.group → _
    intro d hd
    have he : (d : Residual B) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hd
    rw [extension, he, AddChar.map_zero_eq_one, mul_one]
    exact (Finset.mem_filter.mp p.property).2 ⟨_, hd⟩

/-- Every code obeys the sector inequalities for some single restriction. -/
theorem upper {I : Type*} [Fintype I] [Nonempty I] {J : I → Space (Slots k)}
    (h : Readout B J) :
    ∃ x : Slots k, ∀ ψ : Frequency B,
      (stabilizer B x).card * Fintype.card I ≤ (sector B x ψ).card := by
  obtain ⟨_, x, hr, hp⟩ := h.restrict
  exact ⟨x, upper_pure hr hp⟩

private def orbit (y : Slots k) := Set.range fun u : Word ↦ perm u ∘ y

private theorem orbit_mem (y : Slots k) : y ∈ orbit y := ⟨[], rfl⟩

private theorem orbit_move (u : Word) (y : Slots k) : orbit (perm u ∘ y) = orbit y := by
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨u ++ v, funext fun i ↦ dest_append u v (y i)⟩
  · rintro ⟨v, rfl⟩
    refine ⟨undo u ++ v, funext fun i ↦ ?_⟩
    change dest (undo u ++ v) (dest u (y i)) = dest v (y i)
    rw [dest_append, dest_undo]

open scoped Classical in
private def bucket (B : Erasure) (x : Slots k) (o : Set (Slots k)) :=
  Finset.univ.filter fun y ↦ orbit y = o ∧ ∀ b : B.group, character y b = character x b

private theorem bucket_bound (B : Erasure) (x : Slots k) (o : Set (Slots k)) :
    (bucket B x o).card ≤ (stabilizer B x).card := by
  classical
  rcases (bucket B x o).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simp [he]
  obtain ⟨hoa, hca⟩ := (Finset.mem_filter.mp ha).2
  apply Finset.card_le_card_of_surjOn (fun p ↦ perm (lift p) ∘ a)
  intro y hy
  obtain ⟨hoy, hcy⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨w, hw⟩ := (show y ∈ orbit a by rw [hoa, ← hoy]; exact orbit_mem y)
  have he : perm (lift (label w)) = perm w := (label_eq_iff _ _).mp (label_lift _)
  refine ⟨label w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b ↦ ?_⟩,
    by dsimp; rw [he]; exact hw⟩
  rw [he, ← hca ⟨_, B.normal w _ b.property⟩, ← hcy b, ← hw]
  rfl

theorem representative_gain (p : Planar) (r : Residual B) (y : Slots k) :
    gain (representative B (p, r)) y = character y r.out.val * gain (lift p) y := by
  simp only [gain, representative_ticks, Pi.add_apply, root_add, Finset.prod_mul_distrib]
  rfl

open scoped Classical in
private theorem row_orthogonality (s : Frequency B → Slots k)
    (hs : ∀ ψ, s ψ ∈ freeSector B x ψ) (p : Planar) (r t : Residual B) :
    ∑ ψ, conj (gain (representative B (p, r)) (s ψ)) * gain (representative B (p, t)) (s ψ) =
      if r = t then (Fintype.card (Frequency B) : ℂ) else 0 := by
  by_cases h : r = t
  · subst t
    simp [Complex.conj_mul']
  have hg (ψ : Frequency B) (a : Residual B) :
      gain (representative B (p, a)) (s ψ) =
        character x a.out.val * ψ a * gain (lift p) (s ψ) := by
    have he : (a.out : Residual B) = a := a.out_eq
    rw [representative_gain, (Finset.mem_filter.mp (Finset.mem_filter.mp (hs ψ)).1).2 a.out,
      extension, he]
  have he (ψ : Frequency B) :
      conj (gain (representative B (p, r)) (s ψ)) * gain (representative B (p, t)) (s ψ) =
        (conj (character x r.out.val) * character x t.out.val) * ψ (t - r) := by
    rw [hg, hg, map_mul, map_mul, mul_mul_mul_comm, Complex.conj_mul', norm_gain,
      AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    simp only [Complex.ofReal_one, one_pow, mul_one]
    ac_rfl
  simp_rw [he]
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h)),
    mul_zero, ite_eq_right h]

/-- Every sector contains enough free strings. Construct a joint encoding on
the literal word action without extra space. -/
theorem lower {b : ℕ} (he : ∀ ψ : Frequency B,
    (stabilizer B x).card * b ≤ (freeSector B x ψ).card) :
    ∃ J : Fin b → Space (Slots k), Readout B J ∧ Pure B J x := by
  classical
  let U (p : Planar) (r : Residual B) := act k (representative B (p, r))
  let move (p : Planar) (y : Slots k) := perm (lift p) ∘ y
  let phase (p : Planar) (r : Residual B) := gain (k := k) (representative B (p, r))
  have hk (ψ : Frequency B) (y : Slots k) (hy : y ∈ freeSector B x ψ) :
      y ∈ bucket B x (orbit y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, sector_restrict (Finset.mem_filter.mp hy).1⟩
  have hsize (ψ : Frequency B) :
      Fintype.card (Fin b) * (stabilizer B x).card ≤ (freeSector B x ψ).card := by
    rw [Fintype.card_fin, mul_comm]
    exact he ψ
  obtain ⟨s, hs, hj⟩ := joint_lower (freeSector B x) orbit (bucket B x)
    (fun _ _ h ↦ sector_disjoint h x) hk (stabilizer_pos B x) (bucket_bound B x) hsize
    U move phase (by intros; simp [U, move, phase, representative_perm])
    (fun _ _ _ _ _ _ p q e ↦ (orbit_move (lift p) _).symm.trans
      ((congrArg orbit e).trans (orbit_move (lift q) _)))
    (fun _ _ h ↦ (Finset.mem_filter.mp h).2) row_orthogonality
  have hp : Pure B (encode s) x := by
    intro i y hy
    by_cases h : ∃ ψ, s (ψ, i) = y
    · obtain ⟨ψ, rfl⟩ := h
      exact sector_restrict (Finset.mem_filter.mp (hs (ψ, i))).1
    push Not at h
    exact (hy (by simp [encode, ket, WithLp.ofLp_sum, fun ψ ↦ Ne.symm (h ψ)])).elim
  exact ⟨_, hp.readout_iff.mpr hj, hp⟩

theorem projective_stabilizer (x : Slots k) : (stabilizer projective x).card = 120 := by
  classical
  have he : stabilizer projective x = Finset.univ := by
    refine Finset.eq_univ_of_forall fun p ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro b
    exact Finset.prod_congr rfl fun i _ ↦
      congrArg root (b.property.2 (perm (lift p) (x i)) (x i))
  rw [he, Finset.card_univ, card_planar]

/-- Joint projective readout requires space for 120 translates in every extension. -/
theorem projective_upper {I : Type*} [Fintype I] {J : I → Space (Slots k)}
    (h : Readout projective J) (x : Slots k) (ψ : Frequency projective) :
    120 * Fintype.card I ≤ (sector projective x ψ).card := by
  simpa only [projective_stabilizer] using upper_pure h (pure_projective J x) ψ

/-- Nine-slot achievability from the minimum free-sector count alone. -/
theorem nine_lower (hc : ∀ ψ : Frequency projective,
    6300 ≤ (freeSector projective (fun _ : Fin 9 ↦ 0) ψ).card) :
    ∃ J : Fin 52 → Space (Slots 9), Readout projective J := by
  obtain ⟨J, hj, _⟩ := lower (B := projective) (x := fun _ : Fin 9 ↦ 0) (b := 52)
    fun ψ ↦ by rw [projective_stabilizer]; exact le_trans (by decide : 120 * 52 ≤ 6300) (hc ψ)
  exact ⟨J, hj⟩

end TDCSG.Physics.ActionReadout.Square
