/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutQuotient

/-!
# The upper bound on each extension of an erased character

Averaging over the entire diagonal kernel permits extension sectors
of rank zero. We test the projected columns against unprojected translates.
The surviving coefficient is the number of erased diagonals.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

variable {k : ℕ} {I P : Type*} {B D : Erasure}

theorem perm_append_diagonal (v : Word) (d : D.group) :
    perm (v ++ D.word d) = perm v :=
  Equiv.ext fun i ↦ (dest_append _ _ i).trans (D.fixed d _)

theorem same_append_iff (u : Word) (d : D.group) :
    Same B u (u ++ D.word d) ↔ d.val ∈ B.group := by
  have ht : ticks (u ++ D.word d) = ticks u + d.val ∘ perm u := by
    funext i
    rw [ticks_append, D.counter]
    rfl
  rw [Same, perm_append_diagonal, ht, sub_add_eq_sub_sub, sub_self, zero_sub,
    B.group.neg_mem_iff, and_iff_right rfl]
  refine ⟨fun h ↦ ?_, B.normal u _⟩
  have hm := B.normal (undo u) _ h
  have ei : (d.val ∘ perm u) ∘ perm (undo u) = d.val :=
    funext fun i ↦ congrArg d.val ((perm u).apply_symm_apply i)
  exact ei ▸ hm

/-- The restriction after transport by a planar lift. -/
def Extends (B D : Erasure) (x : Slots k) (u : Word) (χ : D.group → ℂ) : Prop :=
  ∀ d : D.group, d.val ∈ B.group → character x (d.val ∘ perm u) = χ d

theorem Pure.append {J : I → Space (Slots k)} {x : Slots k} (h : Pure B J x)
    (u : Word) {χ : D.group → ℂ} (he : Extends B D x u χ)
    (d : D.group) (hd : d.val ∈ B.group) (i : I) :
    act k (u ++ D.word d) (J i) = χ d • act k u (J i) := by
  let b : B.group := ⟨_, B.normal u _ hd⟩
  have hg (y : Slots k) : gain (u ++ D.word d) y = gain u y * character y b := by
    simp only [gain, ticks_append, D.counter, root_add, Finset.prod_mul_distrib]
    rfl
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, perm_append_diagonal,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : J i y = 0
  · simp [hy]
  rw [hg, h i y hy b, ← he d hd, ← mul_assoc, mul_comm (_ * _)]

variable [Fintype D.group]

/-- Project one translate, without dividing by the order of the diagonal group. -/
def component (D : Erasure) [Fintype D.group] (χ : D.group → ℂ)
    (u : Word) (a : Space (Slots k)) : Space (Slots k) :=
  ∑ d : D.group, conj (χ d) • act k (u ++ D.word d) a

theorem component_support {χ : D.group → ℂ} (hm : ∀ a b, χ (a + b) = χ a * χ b)
    (hn : ∀ a, ‖χ a‖ = 1) (u : Word) (a : Space (Slots k)) (y : Slots k)
    (ha : component D χ u a y ≠ 0) (b : D.group) : character y b = χ b := by
  let f (d : D.group) := conj (χ d) * (act k u a y * character y d)
  have he : component D χ u a y = ∑ d, f d := by
    simp [component, WithLp.ofLp_sum, act_append, act_diagonal, f]
  have ht (d : D.group) : character y b * f d = χ b * f (b + d) := by
    simp only [f, AddSubgroup.coe_add, character_add, map_mul, hm]
    have h : χ b * conj (χ b) = 1 := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    conv_rhs => rw [← mul_assoc, ← mul_assoc (χ b), h, one_mul]
    ac_rfl
  apply mul_right_cancel₀ ha
  rw [he, Finset.mul_sum]
  simp_rw [ht]
  rw [← Finset.mul_sum]
  exact congrArg (χ b * ·) (Equiv.sum_comp (Equiv.addLeft b) f)

open scoped Classical in
/-- The projected translates for all planar lifts fixing the restriction
are linearly independent. This includes arbitrary superpositions in J. -/
theorem component_independent [Finite P] [Finite I]
    {J : I → Space (Slots k)} {x : Slots k} (h : Readout B J) (hp : Pure B J x)
    {χ : D.group → ℂ} (hn : ∀ a, ‖χ a‖ = 1)
    (w : P → Word) (hw : Function.Injective (perm ∘ w))
    (he : ∀ p, Extends B D x (w p) χ) :
    LinearIndependent ℂ (fun z : P × I ↦ component D χ (w z.1) (J z.2)) := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite I
  obtain ⟨c, hc, hz, hg⟩ := h
  let S := Finset.univ.filter fun d : D.group ↦ d.val ∈ B.group
  have hs : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.group.zero_mem⟩⟩
  have gram (p q : P) (i j : I) :
      ⟪act k (w p) (J i), component D χ (w q) (J j)⟫_ℂ =
        if (p, i) = (q, j) then (S.card : ℂ) else 0 := by
    unfold component
    rw [inner_sum, ← Finset.sum_subset
    (show S ⊆ Finset.univ from Finset.filter_subset _ _) (by
      intro d _ hd
      have hne : ¬Same B (w p) (w q ++ D.word d) := by
        intro h
        have e : p = q := hw (h.1.trans (perm_append_diagonal _ d))
        subst q
        exact hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (same_append_iff _ _).mp h⟩)
      rw [inner_smul_right, hg, hz _ _ hne]
      simp)]
    change ∑ d ∈ S, _ = _
    by_cases e : p = q
    · subst q
      rw [Finset.sum_congr rfl (g := fun _ ↦ if i = j then (1 : ℂ) else 0) (by
        intro d hd
        rw [hp.append _ (he p) d (Finset.mem_filter.mp hd).2, inner_smul_right,
          inner_smul_right, ← mul_assoc, Complex.conj_mul', hn, hg, hc]
        simp)]
      by_cases hij : i = j <;> simp [hij]
    · have hne (d : D.group) : ¬Same B (w p) (w q ++ D.word d) :=
        fun h' ↦ e (hw (h'.1.trans (perm_append_diagonal _ d)))
      simp [e, inner_smul_right, hg, fun d ↦ hz _ _ (hne d)]
  rw [Fintype.linearIndependent_iff]
  intro f hf z
  have ht := congrArg (fun y ↦ ⟪act k (w z.1) (J z.2), y⟫_ℂ) hf
  have hn' : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  simpa [inner_sum, inner_smul_right, gram, mul_ite, hn'] using ht

/-- Restrict independent vectors to coordinates determining all the others.
A zero row is allowed, as when the sector is absent. -/
theorem coordinate_bound {X Y S : Type*} [Finite X] [Fintype S] [Fintype Y]
    (V : S → Space X) (hi : LinearIndependent ℂ V) (a : Y → X)
    (hd : ∀ x, (∀ s, V s x = 0) ∨ ∃ y z, ∀ s, V s x = z * V s (a y)) :
    Fintype.card S ≤ Fintype.card Y := by
  let := Fintype.ofFinite X
  have h : LinearIndependent ℂ (fun s y ↦ V s (a y)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    refine Fintype.linearIndependent_iff.mp hi f ?_
    ext x
    rcases hd x with hx | ⟨y, z, hz⟩
    · simp [WithLp.ofLp_sum, hx]
    · have he : ∑ s, f s * V s (a y) = 0 := by simpa using congrFun hf y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hz,
        mul_left_comm _ z, ← Finset.mul_sum, he, mul_zero, PiLp.zero_apply]
  simpa using h.fintype_card_le_finrank

omit [Fintype D.group] in
/-- Every extension must have space for the entire family of projected
translates, including those originating outside that extension. -/
theorem extension_bound [Fintype P] [Fintype I]
    {J : I → Space (Slots k)} {x : Slots k} (h : Readout B J) (hp : Pure B J x)
    {χ : D.group → ℂ} (hm : ∀ a b, χ (a + b) = χ a * χ b) (hn : ∀ a, ‖χ a‖ = 1)
    (w : P → Word) (hw : Function.Injective (perm ∘ w))
    (he : ∀ p, Extends B D x (w p) χ) (E : Finset (Slots k))
    (hs : ∀ y : Slots k, (∀ d : D.group, character y d = χ d) → y ∈ E) :
    Fintype.card P * Fintype.card I ≤ E.card := by
  let := Fintype.ofFinite D.group
  have hi := component_independent h hp hn w hw he
  suffices Fintype.card (P × I) ≤ Fintype.card E by simpa
  apply coordinate_bound _ hi (fun y : E ↦ y.val)
  intro y
  by_cases hy : y ∈ E
  · exact Or.inr ⟨⟨y, hy⟩, 1, fun _ ↦ (one_mul _).symm⟩
  exact Or.inl fun _ ↦ by_contra fun hne ↦ hy (hs y (component_support hm hn _ _ y hne))

end TDCSG.Physics.ActionReadout.Square
