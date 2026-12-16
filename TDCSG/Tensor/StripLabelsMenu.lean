/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripLabelsGeometry

/-! # Selective exchanges of positive endpoints on the same lattice strip -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels

variable {k : ℕ}

/-- Exchange consecutive bits precisely in the indicated pairs. -/
def partner (s : Word k) (j : Fin (2 * k)) : Fin (2 * k) :=
  if s ⟨j.val / 2, by omega⟩ then
    ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by split <;> omega⟩
  else j

theorem partner_block (s : Word k) (j : Fin (2 * k)) :
    (partner s j).val / 2 = j.val / 2 := by
  unfold partner
  split_ifs <;> simp <;> omega

theorem partner_involutive (s : Word k) : Function.Involutive (partner s) := by
  intro j
  apply Fin.ext
  rw [partner, show (⟨(partner s j).val / 2, by omega⟩ : Fin k) = ⟨j.val / 2, by omega⟩ from
    Fin.ext (partner_block s j)]
  unfold partner
  split_ifs <;> dsimp only <;> first | omega | split_ifs <;> omega

/-- Apply the same permutation in both halves of the strip, on positive sites only. -/
def exchange (s : Word k) (x : Fin (2 * k) × Site) :=
  (if x.2.2 then partner s x.1 else x.1, x.2)

theorem exchange_involutive (s : Word k) : Function.Involutive (exchange s) := by
  rintro ⟨j, a, b⟩
  cases b <;> simp [exchange, partner_involutive s j]

/-- A permutation of the original placement. -/
def relabel (s : Word k) := OffLine.placement (2 * k) ∘ exchange s

/-- Exchange all consecutive positive endpoints. -/
def paired (k : ℕ) := relabel (k := k) (fun _ ↦ true)

theorem relabel_range (s : Word k) :
    Set.range (relabel s) = Set.range (OffLine.placement (2 * k)) :=
  (exchange_involutive s).surjective.range_comp _

theorem relabel_injective (s : Word k) : Function.Injective (relabel s) :=
  (OffLine.strip_injective.comp (linkLabel _ _).injective).comp
    (exchange_involutive s).injective

theorem relabel_count (s : Word k) (hk : 0 < k) : offLine (relabel s) (0, 1) = 4 * k - 2 := by
  classical
  have he : offLine (relabel s) (0, 1) = offLine (OffLine.placement (2 * k)) (0, 1) := by
    unfold offLine
    refine Finset.card_equiv (exchange_involutive s).toPerm (fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have := OffLine.strip_count (m := 2 * k) (by omega)
  omega

private theorem placement_eq {m : ℕ} (j : Fin m) (a c : Bool) :
    OffLine.placement m (j, a, c) =
      OffLine.strip (m := m) (⟨j.val + (if a then m else 0), by split <;> omega⟩, c) := by
  have he : (FiniteSwitch.twice m (j, a)).val = j.val + (if a then m else 0) := by
    cases a
    · change j.val + m * 0 = _
      simp
    · change j.val + m * 1 = _
      simp
  simp only [OffLine.placement, Function.comp_apply, linkLabel, Equiv.coe_fn_mk,
    Bool.and_false, Bool.xor_false]
  exact congrArg OffLine.strip (Prod.ext (Fin.ext he) rfl)

/-- Each exchanged pair has identical link displacements at either occurrence. -/
theorem parallel (s : Word k) (j : Fin (2 * k)) (a : Bool) :
    relabel s (partner s j, a, true) - relabel s (partner s j, a, false) =
      relabel s (j, a, true) - relabel s (j, a, false) := by
  simp only [relabel, Function.comp_apply, exchange, ↓reduceIte, Bool.false_eq_true,
    partner_involutive s j, placement_eq, OffLine.strip]
  apply Complex.ext
  · simp only [Complex.sub_re]
    ring
  · have := partner_block s j
    simp only [Complex.sub_im, sub_zero]
    split_ifs <;> first | rfl | omega

private theorem side {m : ℕ} {z : Fin m × Site → ℂ} {θ t : ℝ} {w b : Word m}
    (h : above z θ t = oriented w b) (j : Fin m) (a : Bool) :
    0 < proj θ (z (j, a, true) - z (j, a, false)) ↔ ((a && w j) ^^ b j) = true := by
  have hp (c : Bool) : t < proj θ (z (j, a, c)) ↔ c = ((a && w j) ^^ b j) := by
    change (j, a, c) ∈ above z θ t ↔ _
    rw [h, mem_oriented]
  have he : proj θ (z (j, a, true) - z (j, a, false)) =
      proj θ (z (j, a, true)) - proj θ (z (j, a, false)) := by
    simp only [proj, Complex.sub_im, Complex.sub_re]
    ring
  rw [he, sub_pos]
  cases hc : ((a && w j) ^^ b j)
  · exact iff_of_false ((le_of_not_gt (by simpa [hc] using hp true)).trans_lt
      ((hp false).2 hc.symm)).not_gt (by decide)
  · exact iff_of_true ((le_of_not_gt (by simpa [hc] using hp false)).trans_lt
      ((hp true).2 hc.symm)) rfl

private theorem mem_exchange {s : Word k} {w b : Word (2 * k)}
    (hw : ∀ j, w (partner s j) = w j) (hb : ∀ j, b (partner s j) = b j)
    (x : Fin (2 * k) × Site) : exchange s x ∈ oriented w b ↔ x ∈ oriented w b := by
  obtain ⟨j, a, c⟩ := x
  cases c <;> simp [exchange, hw, hb]

/-- The only change to the menu is to require agreement within each exchanged pair.
The forward implication also holds for cuts with unselected points on the boundary. -/
theorem relabel_menu (hk : 0 < k) (s : Word k) (w : Word (2 * k)) :
    Realizable (relabel s) w ↔
      Realizable (OffLine.placement (2 * k)) w ∧ ∀ j, w (partner s j) = w j := by
  constructor
  · rintro ⟨θ, t, b, h⟩
    have hs (j : Fin (2 * k)) (a : Bool) :
        ((a && w (partner s j)) ^^ b (partner s j)) = ((a && w j) ^^ b j) := by
      rw [Bool.eq_iff_iff, ← side h, ← side h, parallel]
    have hb (j) : b (partner s j) = b j := by simpa using hs j false
    have hw (j) : w (partner s j) = w j := by simpa [hb] using hs j true
    refine ⟨⟨θ, t, b, ?_⟩, hw⟩
    ext x
    rw [← mem_exchange hw hb x, ← h]
    simp [above, relabel, exchange_involutive s x]
  · rintro ⟨hw, hp⟩
    obtain ⟨r, hr, rfl⟩ := (strip_menu (by omega) _).mp hw
    obtain ⟨θ, t, h⟩ := strip_strict r hr
    have hb (j : Fin (2 * k)) :
        decide ((partner s j).val < r.val) = decide (j.val < r.val) := by
      have hh := hp j
      rw [Bool.eq_iff_iff, PatternSynthesis.row_true, PatternSynthesis.row_true] at hh
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      omega
    refine ⟨θ, t, fun j ↦ decide (j.val < r.val), ?_⟩
    ext x
    change exchange s x ∈ above (OffLine.placement _) θ t ↔ _
    rw [h.above_eq, mem_exchange hp hb]

/-- An odd boundary splits one consecutive pair, and every even boundary respects them all. -/
theorem row_even (r : Fin (2 * (2 * k))) :
    (∀ j, PatternSynthesis.row r (partner (fun _ ↦ true) j) = PatternSynthesis.row r j) ↔
      r.val % 2 = 0 := by
  constructor
  · intro h
    by_contra hn
    let j : Fin (2 * k) := ⟨if r.val < 2 * k then r.val - 1 else r.val - 2 * k - 1,
      by split <;> omega⟩
    specialize h j
    rw [Bool.eq_iff_iff, PatternSynthesis.row_true, PatternSynthesis.row_true] at h
    simp [partner, j] at h
    split_ifs at h <;> omega
  · intro he j
    have h := partner_block (fun _ ↦ true) j
    rw [Bool.eq_iff_iff, PatternSynthesis.row_true, PatternSynthesis.row_true]
    omega

theorem paired_menu (hk : 0 < k) (w : Word (2 * k)) :
    Realizable (paired k) w ↔ ∃ r, r.val % 2 = 0 ∧ w = PatternSynthesis.row r := by
  rw [paired, relabel_menu hk, strip_menu (by omega)]
  constructor
  · rintro ⟨⟨r, _, rfl⟩, h⟩
    exact ⟨r, (row_even r).mp h, rfl⟩
  · rintro ⟨r, he, rfl⟩
    exact ⟨⟨r, by omega, rfl⟩, (row_even r).mpr he⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels
