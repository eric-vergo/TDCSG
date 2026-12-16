/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.OffLineBound
public import TDCSG.Tensor.CapacitySynthesis


/-! # The sharp number of sites off a line for exact singleton recovery -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {z : Fin m × Site → ℂ}

namespace OffLine

open Walls.SwitchTable SwitchCode Physics.Code

private theorem active (h : Encodes z k) (hk : 2 ≤ k) (l : ℂ × ℂ) :
    ∃ (n : ℕ) (y : Fin n × Site → ℂ) (W : Fin k → Word n → ℂ),
      offLine y l ≤ offLine z l ∧ Active W ∧ IsCode W ∧
      (∀ i w, W i w ≠ 0 → Realizable y w) ∧ ∀ t, Recoverable W {t} := by
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨V, hc, hs, hr⟩ := h
  let P := fun t b ↦ ∃ i w, V i w ≠ 0 ∧ w t = b
  let s := Finset.univ.filter fun t ↦ ∀ b, P t b
  let f : Fin s.card ↪ Fin m := (s.orderEmbOfFin rfl).toEmbedding
  let v := fun t ↦ decide (P t true)
  have hp (i w) (hw : V i w ≠ 0) : pad f v (w ∘ f) = w := by
    funext t
    by_cases ht : t ∈ Set.range f
    · obtain ⟨j, rfl⟩ := ht
      exact pad_apply _ _ _ _
    rw [pad, Function.extend_apply' _ _ _ ht]
    cases hwt : w t
    · have hn : ¬P t true := by
        intro he
        apply ht
        change t ∈ Set.range ⇑(s.orderEmbOfFin rfl)
        rw [Finset.range_orderEmbOfFin]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro (_ | _)
        · exact ⟨i, w, hw, hwt⟩
        · exact he
      simp [v, hn]
    · have he : P t true := ⟨i, w, hw, hwt⟩
      simp [v, he]
  obtain ⟨hc', hr'⟩ := restrict_code f v hp hc hr
  let g (x : Fin s.card × Site) := (f x.1, x.2)
  refine ⟨_, z ∘ g, _, ?_, ?_, hc', ?_, hr'⟩
  · refine Finset.card_le_card_of_injOn g (fun x hx ↦ ?_) ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ he ↦ Prod.ext (f.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · intro t b
    have ht : f t ∈ s := s.orderEmbOfFin_mem rfl t
    obtain ⟨i, w, hw, he⟩ := (Finset.mem_filter.mp ht).2 b
    exact ⟨i, w ∘ f, by simpa only [Function.comp_apply, hp i w hw] using hw, he⟩
  · intro i w hw
    obtain ⟨θ, t, b, he⟩ := hs i _ hw
    refine ⟨θ, t, b ∘ f, ?_⟩
    ext ⟨j, a, c⟩
    change (f j, a, c) ∈ above z θ t ↔ _
    rw [he, mem_oriented, mem_oriented, pad_apply]
    rfl

private theorem bound (h : Encodes z k) (hk : 2 ≤ k) (l : ℂ × ℂ) (hl : l.2 ≠ 0) :
    4 * k ≤ offLine z l + 2 := by
  by_contra! hlt
  obtain ⟨n, y, W, hu, ha, hc, hs, hr⟩ := active h hk l
  have hw : Encodes y k := ⟨W, hc, hs, hr⟩
  have hm := hw.width hk
  obtain ⟨d, T, e, hd, ht, hp, ho⟩ := ordered_prefix (z := y) l hl (by omega)
  exact Candidate.impossible (T := T) (e := e) (V := W) (d := d)
    ⟨hc, ha, hr, ht, fun i w h' ↦ hp w (hs i w h'), ho, by omega, hk⟩

end OffLine

/-- Every prescribed line misses at least four sites per logical dimension,
less two in total. This also holds for a singleton and for repeated sites
counted with their physical addresses. -/
theorem Encodes.four_mul_le_offLine (h : Encodes z k) (hk : 2 ≤ k) (l : ℂ × ℂ) :
    4 * k ≤ offLine z l + 2 := by
  classical
  by_cases hl : l.2 = 0
  · have hsub : realAffineLine l ⊆ realAffineLine (l.1, 1) := by
      rintro _ ⟨t, rfl⟩
      exact ⟨0, by simp [hl]⟩
    refine (OffLine.bound h hk (l.1, 1) one_ne_zero).trans (Nat.add_le_add_right ?_ 2)
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hn h' ↦ hn (hsub h'))
  exact OffLine.bound h hk l hl

/-- The least off-line cost over all widths and injective placements, attained
already on two rows of the integer lattice at width twice the dimension. -/
theorem offLine_minimum (hk : 2 ≤ k) :
    IsLeast {d : ℕ | ∃ (n : ℕ) (y : Fin n × Site → ℂ),
      Function.Injective y ∧ Encodes y k ∧ offLine y (0, 1) = d} (4 * k - 2) := by
  constructor
  · refine ⟨2 * k, OffLine.placement _, OffLine.strip_injective.comp
      (linkLabel _ _).injective, OffLine.strip_encodes (by omega), ?_⟩
    have := OffLine.strip_count (m := 2 * k) (by omega)
    omega
  · rintro _ ⟨n, y, _, h, rfl⟩
    have := h.four_mul_le_offLine hk (0, 1)
    omega

/-- With injective placement the cost counts distinct points of the source. -/
theorem Carries.offLine {S : Set ℂ} (h : Carries S k) (hk : 2 ≤ k) (l : ℂ × ℂ) :
    ((4 * k - 2 : ℕ) : ℕ∞) ≤ (S \ realAffineLine l).encard := by
  classical
  obtain ⟨m, z, hi, hz, he⟩ := h
  let s := Finset.univ.filter fun x ↦ z x ∉ realAffineLine l
  let f (x : s) := z x
  have hf : Function.Injective f := hi.comp Subtype.val_injective
  have hb : (Set.range f).encard ≤ (S \ realAffineLine l).encard :=
    Set.encard_mono (Set.range_subset_iff.mpr (fun x ↦
      ⟨hz x, (Finset.mem_filter.mp x.property).2⟩))
  rw [hf.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_coe] at hb
  refine le_trans (ENat.natCast_le_natCast.mpr ?_) hb
  change 4 * k - 2 ≤ Capacity.offLine z l
  have := he.four_mul_le_offLine hk l
  omega

/-- Unbounded logical dimension requires infinitely many points off every line. -/
theorem Unlimited.offLine {S : Set ℂ} (h : Unlimited S) (l : ℂ × ℂ) :
    (S \ realAffineLine l).Infinite := by
  intro hf
  obtain ⟨k, hk, hs⟩ := h ((S \ realAffineLine l).ncard + 2)
  have := ENat.natCast_le_natCast.mp ((hs.offLine (by omega) l).trans hf.cast_ncard_eq.ge)
  omega

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
