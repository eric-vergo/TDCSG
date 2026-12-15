/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.AnonymousGraphNine

/-!
# Local constraints on nine-vertex witnesses

Every mod-seven obstruction needs the full vertex set. A certificate
expressing a point mass as a sum of three component potentials therefore
excludes a colouring. Injective assignments also exclude triangles with
exactly two colours.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.FixedEdge

open Fintype TorsionGraph TorsionSigned DoublingMinor Tetrahedron.Colour
open Tetrahedron (Colour State projection label)

private theorem support_size {ι α β γ : Type*} [Fintype ι] [Nonempty ι]
    [Finite α] [Finite β] [Finite γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {a : ι → α} {b : ι → β} {c : ι → γ} {y : ι → ℤ}
    (h : Obstruction a b c 7 y) (ha : Function.Surjective a)
    (hb : Function.Surjective b) (hc : Function.Surjective c) : 9 ≤ card ι := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  rcases le_total (card α) (card β) with h₁ | h₁
  · rcases le_total (card β) (card γ) with h₂ | h₂
    · exact (seven_cost a b c h hc (h₁.trans h₂) h₂).1
    refine (seven_cost a c b ⟨h.first, h.third, h.second, ?_⟩ hb h₁ h₂).1
    rintro ⟨z, hz, h₁, h₂, h₃⟩
    exact h.noLift ⟨z, hz, h₁, h₃, h₂⟩
  rcases le_total (card α) (card γ) with h₂ | h₂
  · exact (seven_cost a b c h hc h₂ (h₁.trans h₂)).1
  refine (seven_cost c b a ⟨h.third, h.second, h.first, ?_⟩ ha h₂ h₁).1
  rintro ⟨z, hz, h₁, h₂, h₃⟩
  exact h.noLift ⟨z, hz, h₃, h₂, h₁⟩

private theorem orthogonal {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq α]
    {a : ι → α} {y : ι → ℤ} (h : ∀ j, (7 : ℤ) ∣ block a y j) (f : α → ZMod 7) :
    ∑ i, f (a i) * y i = 0 := by
  let := Fintype.ofFinite α
  calc
    _ = ∑ j, f j * (block a y j : ZMod 7) := by
      simp only [block, Int.cast_sum, Finset.mul_sum, Int.cast_ite, Int.cast_zero]
      rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
      simp [mul_ite]
    _ = 0 := Finset.sum_eq_zero fun j _ =>
      mul_eq_zero_of_right _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h j))

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {d : E → V × V} {H : Type*} [Fintype H] [Nonempty H] {t : E → Colour}

/-- A sum of potentials constant across the respective coloured edges
cannot isolate any vertex of a distinguishing nine-vertex colouring. -/
theorem no_point (hv : card V = 9) (ht : coeff d H t ≠ 0) (v : V)
    (f : Colour → V → ZMod 7) (he : ∀ e, f (t e) (d e).1 = f (t e) (d e).2) :
    ¬∀ i, f row i + f column i + f difference i = if i = v then 1 else 0 := by
  classical
  intro hf
  let g := colour d t
  obtain ⟨s, y, hs, hy, ho, _⟩ := support g H (p := 7) (Ne.symm (sub_ne_zero.mp ht))
  have hsize := support_size ho (onto _ _) (onto _ _) (onto _ _)
  rw [card_coe] at hsize
  have hall : s = Finset.univ :=
    Finset.eq_univ_of_card s ((Finset.card_le_univ s).antisymm (hv.le.trans hsize))
  let w : s := ⟨v, by simp [hall]⟩
  let φ (k : Colour) : Component g k → ZMod 7 := Quot.lift (f k) (by
    rintro i j ⟨e, he'⟩
    have h : f (g e).1 (g e).2.1 = f (g e).1 (g e).2.2 := he e
    simpa [he'] using h)
  have hz : ∑ i : s, (f row i + f column i + f difference i) * y i = 0 := by
    simp only [add_mul, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (orthogonal ho.first fun j => φ row j.val)
      (orthogonal ho.second fun j => φ column j.val))
      (orthogonal ho.third fun j => φ difference j.val)).trans (by simp)
  have hw (i : s) : i.val = v ↔ i = w := by
    change i.val = w.val ↔ _
    exact Subtype.val_inj
  simp only [hf, hw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hz
  exact hy w ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)

/-- At nine vertices every vertex is incident to every colour. -/
theorem incident (hv : card V = 9) (ht : coeff d H t ≠ 0) (v : V) (k : Colour) :
    ∃ e, ((d e).1 = v ∨ (d e).2 = v) ∧ t e = k := by
  by_contra! h
  apply no_point hv ht v (fun l i => if i = v ∧ l = k then 1 else 0)
  · intro e
    have h₁ : ¬ ((d e).1 = v ∧ t e = k) := fun he => h e (.inl he.1) he.2
    have h₂ : ¬ ((d e).2 = v ∧ t e = k) := fun he => h e (.inr he.1) he.2
    simp only [h₁, h₂, ↓reduceIte]
  intro i
  cases k <;> simp

omit [DecidableEq V] in
private theorem zero_distinct (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (h : ∀ q : V ↪ State A Unit, ¬Compatible (colour d t) q) :
    AnonymousGraph.distinct d (fun e => projection A Unit (t e)) = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  obtain ⟨e, he⟩ := not_forall.mp (h q)
  exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

/-- In a triangle with distinct colours at one corner, the remaining edge
must carry the third colour. Edge orientations are immaterial. -/
theorem triangle (hv : card V = 9) (ht : coeff d H t ≠ 0) {i j k : V} {x y z : E}
    (hi : i ≠ k) (hj : j ≠ k) (hx : d x = (i, k)) (hy : d y = (i, j) ∨ d y = (j, i))
    (hz : d z = (j, k)) (hxz : t x ≠ t z) : t x ≠ t y ∧ t y ≠ t z := by
  classical
  have hu : coeff d Unit t ≠ 0 := by
    intro he
    apply ht
    apply sub_eq_zero.mpr
    exact ((contraction_iff (colour d t) H 7).mpr
      ((contraction_iff (colour d t) Unit 7).mp (sub_eq_zero.mp he).symm)).symm
  by_contra h
  have ha (A : Type) [AddCommGroup A] [Fintype A] (q : V ↪ State A Unit)
      (hq : Compatible (colour d t) q) : False := by
    have h₁ : label (t x) (q i) = label (t x) (q k) := by simpa [colour, hx] using hq x
    have h₂ : label (t y) (q i) = label (t y) (q j) := by
      rcases hy with hy | hy
      · simpa [colour, hy] using hq y
      simpa [colour, hy] using (hq y).symm
    have h₃ : label (t z) (q j) = label (t z) (q k) := by simpa [colour, hz] using hq z
    have hinj := (Tetrahedron.pair_bijective A Unit _ _ hxz).injective
    by_cases he : t x = t y
    · rw [← he] at h₂
      exact hj (q.injective (hinj (Prod.ext (h₂.symm.trans h₁) (Prod.ext h₃ rfl))))
    have he' : t y = t z := Classical.byContradiction fun hn => h ⟨he, hn⟩
    rw [he'] at h₂
    exact hi (q.injective (hinj (Prod.ext h₁ (Prod.ext (h₂.trans h₃) rfl))))
  apply hu
  rw [AnonymousGraph.coeff_distinct d Unit t hv, zero_distinct _ (ha _),
    zero_distinct _ (ha _), sub_self, mul_zero]

end TDCSG.Physics.FixedEdge
