/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutSquare

/-!
# Erasing a normal subgroup of diagonal word labels

Projecting a correcting code onto an occupied restricted character preserves
its logical dimension. The test uses all pairs of literal signed words.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Smoothing.SquareLift

namespace TDCSG.Physics.ActionReadout.Square

abbrev Exponents := Site → Fin 8

/-- An allowed erased subgroup of diagonal phases, with one spelling per element. -/
structure Erasure where
  group : AddSubgroup Exponents
  scalar : (fun _ ↦ 4) ∈ group
  normal : ∀ w : Word, ∀ b ∈ group, b ∘ perm w ∈ group
  word : group → Word
  fixed : ∀ b i, dest (word b) i = i
  counter : ∀ b, ticks (word b) = b.val

variable {k : ℕ} {I : Type*}

/-- Equality of labels in the erased quotient. Exponents are read at the input. -/
def Same (B : Erasure) (u v : Word) : Prop := perm u = perm v ∧ ticks u - ticks v ∈ B.group

open scoped Classical in
/-- Scalar compression for every pair, with orthogonality across different labels. -/
def Readout (B : Erasure) (J : I → Space (Slots k)) : Prop :=
  ∃ c : Word → Word → ℂ, (∀ u, c u u = 1) ∧ (∀ u v, ¬Same B u v → c u v = 0) ∧
    ∀ u v i j, ⟪act k u (J i), act k v (J j)⟫_ℂ = if i = j then c u v else 0

/-- Action of a diagonal counter on a basis string. -/
def character (x : Slots k) (d : Exponents) : ℂ := ∏ i, root (d (x i))

@[simp] theorem norm_character (x : Slots k) (d : Exponents) : ‖character x d‖ = 1 := by
  simp [character, norm_prod]

theorem character_add (x : Slots k) (d e : Exponents) :
    character x (d + e) = character x d * character x e := by
  simp [character, root_add, Finset.prod_mul_distrib]

/-- A single B-character on every occupied coordinate of every logical column. -/
def Pure (B : Erasure) (J : I → Space (Slots k)) (x : Slots k) : Prop :=
  ∀ i y, J i y ≠ 0 → ∀ b : B.group, character y b = character x b

theorem act_at (u : Word) (v : Space (Slots k)) (x : Slots k) :
    act k u v (perm u ∘ x) = v x * gain u x := by
  have h (y : Slots k) : perm u ∘ x = perm u ∘ y ↔ x = y :=
    (Function.Injective.comp_left (perm u).injective).eq_iff
  simp [act, WithLp.ofLp_sum, ket, Pi.single_apply, h, mul_ite]

theorem act_append (u v : Word) (a : Space (Slots k)) :
    act k (u ++ v) a = act k v (act k u a) := by
  ext y
  let x := (perm u).symm ∘ (perm v).symm ∘ y
  have he : perm v ∘ (perm u ∘ x) = y := by funext i; simp [x]
  have hd : perm (u ++ v) ∘ x = y := by
    rw [← he]
    exact funext fun i ↦ dest_append u v (x i)
  have hg : gain (u ++ v) x = gain u x * gain v (perm u ∘ x) := by
    simp only [gain, ticks_append, root_add, Finset.prod_mul_distrib]
    rfl
  exact (show act k (u ++ v) a y = a x * gain (u ++ v) x by
    simpa only [hd] using act_at (u ++ v) a x).trans (by
      rw [hg, ← he, act_at, act_at, mul_assoc])

theorem act_empty (a : Space (Slots k)) : act k [] a = a := by
  ext x
  simpa only [show perm [] ∘ x = x by rfl, gain, ticks, root_zero, Finset.prod_const_one,
    mul_one] using act_at [] a x

variable (B : Erasure)

theorem act_diagonal (b : B.group) (a : Space (Slots k)) (x : Slots k) :
    act k (B.word b) a x = a x * character x b := by
  have he : perm (B.word b) ∘ x = x := funext fun i ↦ B.fixed b (x i)
  simpa only [he, gain, B.counter, character] using act_at (B.word b) a x

theorem same_prepend (b d : B.group) (u v : Word) :
    Same B (B.word b ++ u) (B.word d ++ v) ↔ Same B u v := by
  have hp (a : B.group) (w : Word) : perm (B.word a ++ w) = perm w :=
    Equiv.ext fun i ↦ (dest_append _ _ i).trans (congrArg (dest w) (B.fixed a i))
  have ht (a : B.group) (w : Word) : ticks (B.word a ++ w) = a.val + ticks w := by
    funext i
    rw [ticks_append, B.fixed, B.counter]
    rfl
  rw [Same, Same, hp, hp, ht, ht, add_sub_add_comm,
    B.group.add_mem_cancel_left (B.group.sub_mem b.property d.property)]

/-- On a fixed character, all spellings of the same quotient label act
identically up to one phase, even on superpositions. -/
theorem Pure.scalar {B : Erasure} {J : I → Space (Slots k)} {x : Slots k}
    (h : Pure B J x) {u v : Word} (e : Same B u v) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ i, act k u (J i) = z • act k v (J i) := by
  let b : B.group := ⟨_, e.2⟩
  refine ⟨character x b, norm_character _ _, fun i ↦ ?_⟩
  have hg (y : Slots k) : gain u y = character y b * gain v y := by
    change character y (ticks u) = character y (ticks u - ticks v) * character y (ticks v)
    rw [← character_add, sub_add_cancel]
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, e.1, smul_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : J i y = 0
  · simp [hy]
  rw [hg, h i y hy b, mul_left_comm]

/-- Any distinct representatives form a joint family. -/
theorem Readout.joint {B : Erasure} {J : I → Space (Slots k)} (h : Readout B J)
    {G : Type*} (w : G → Word) (hw : ∀ g f, Same B (w g) (w f) → g = f) :
    Joint (fun z : G × I ↦ act k (w z.1) (J z.2)) := by
  classical
  obtain ⟨c, hc, hz, he⟩ := h
  rw [Joint, orthonormal_iff_ite]
  rintro ⟨g, i⟩ ⟨f, j⟩
  by_cases hf : g = f
  · subst f
    simp [he, hc]
  · simp [he, hf, hz _ _ (mt (hw g f) hf)]

theorem act_inner (w : Word) (a b : Space (Slots k)) :
    ⟪act k w a, act k w b⟫_ℂ = ⟪a, b⟫_ℂ := by
  let e : Equiv.Perm (Slots k) :=
    { toFun := fun x ↦ perm w ∘ x
      invFun := fun x ↦ (perm w).symm ∘ x
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp }
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  simp only [e, Equiv.coe_fn_mk, act_at, RCLike.inner_apply, map_mul]
  rw [mul_mul_mul_comm]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

section
variable [Fintype B.group]

/-- Unnormalized projection onto the restricted character of x. -/
def isolate (x : Slots k) (a : Space (Slots k)) : Space (Slots k) :=
  ∑ b : B.group, conj (character x b) • act k (B.word b) a

theorem isolate_at (x : Slots k) (a : Space (Slots k)) :
    isolate B x a x = Fintype.card B.group * a x := by
  have he (b : B.group) : conj (character x b) * (a x * character x b) = a x := by
    rw [mul_left_comm, Complex.conj_mul']
    simp
  simp [isolate, WithLp.ofLp_sum, act_diagonal, he]

theorem isolate_support (x y : Slots k) (a : Space (Slots k))
    (ha : isolate B x a y ≠ 0) (b : B.group) : character y b = character x b := by
  let f (d : B.group) := conj (character x d) * (a y * character y d)
  have he : isolate B x a y = ∑ d, f d := by
    simp [isolate, WithLp.ofLp_sum, act_diagonal, f]
  have ht (d : B.group) : character y b * f d = character x b * f (b + d) := by
    simp only [f, AddSubgroup.coe_add, character_add, map_mul]
    have h : character x b * conj (character x b) = 1 := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    conv_rhs => rw [← mul_assoc, ← mul_assoc (character x b), h, one_mul]
    ac_rfl
  apply mul_right_cancel₀ ha
  rw [he, Finset.mul_sum]
  simp_rw [ht]
  rw [← Finset.mul_sum]
  exact congrArg (character x b * ·) (Equiv.sum_comp (Equiv.addLeft b) f)

end

variable {B}

open scoped Classical in
/-- An occupied character can be retained without any loss of logical dimensions.
No condition is imposed on which characters the initial code uses. -/
theorem Readout.restrict [Nonempty I] {J : I → Space (Slots k)}
    (h : Readout B J) :
    ∃ (K : I → Space (Slots k)) (x : Slots k), Readout B K ∧ Pure B K x := by
  obtain ⟨c, hc, hz, he⟩ := h
  let i₀ := Classical.arbitrary I
  have hn : J i₀ ≠ 0 := by
    intro e
    simpa [e, hc] using he [] [] i₀ i₀
  obtain ⟨x, hx⟩ : ∃ x, J i₀ x ≠ 0 := by
    by_contra! h
    exact hn (by ext x; exact h x)
  let : Fintype B.group := Fintype.ofFinite _
  let F (i : I) := isolate B x (J i)
  have hF : F i₀ ≠ 0 := by
    intro e
    have h₀ : F i₀ x ≠ 0 := by
      rw [show F i₀ = isolate B x (J i₀) by rfl, isolate_at]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hx
    exact h₀ (by rw [e]; rfl)
  let r := (‖F i₀‖ : ℂ)⁻¹
  let K (i : I) := r • F i
  let d (u v : Word) := ⟪act k u (K i₀), act k v (K i₀)⟫_ℂ
  refine ⟨K, x, ⟨d, ?_, ?_, ?_⟩, ?_⟩
  · intro u
    have hk : ‖K i₀‖ = 1 := by
      simp [K, r, norm_smul, inv_mul_cancel₀, hF]
    unfold d
    rw [act_inner, inner_self_eq_norm_sq_to_K, hk]
    simp
  · intro u v huv
    have hzero (b a : B.group) : c (B.word b ++ u) (B.word a ++ v) = 0 :=
      hz _ _ (mt (same_prepend B b a u v).mp huv)
    simp [d, K, F, isolate, map_sum, ← act_append, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, he, hzero]
  · intro u v i j
    by_cases hij : i = j <;>
      simp [d, K, F, isolate, map_sum, ← act_append, inner_smul_left, inner_smul_right,
        sum_inner, inner_sum, he, hij]
  · intro i y hy
    apply isolate_support B x y (J i)
    intro e
    exact hy (by simp [K, F, e])

theorem Same.symm {u v : Word} (h : Same B u v) : Same B v u :=
  ⟨h.1.symm, by simpa using B.group.neg_mem h.2⟩

theorem Same.trans {u v w : Word} (h : Same B u v) (e : Same B v w) : Same B u w :=
  ⟨h.1.trans e.1, by simpa using B.group.add_mem h.2 e.2⟩

/-- A pure code with orthogonal outputs on representatives works on every word. -/
theorem Pure.readout {J : I → Space (Slots k)} {x : Slots k} (h : Pure B J x)
    {G : Type*} (w : G → Word) (cover : ∀ u, ∃ g, Same B u (w g))
    (ho : Joint (fun z : G × I ↦ act k (w z.1) (J z.2))) : Readout B J := by
  classical
  choose g hg using cover
  choose z hz he using fun u ↦ h.scalar (hg u)
  refine ⟨fun u v ↦ if g u = g v then conj (z u) * z v else 0, ?_, ?_, ?_⟩
  · intro u
    simp [Complex.conj_mul', hz]
  · intro u v hne
    exact ite_eq_right fun e ↦ hne ((hg u).trans (by rw [e]; exact (hg v).symm))
  · intro u v i j
    rw [he u i, he v j, inner_smul_left, inner_smul_right]
    have h' := orthonormal_iff_ite.mp ho (g u, i) (g v, j)
    simp only [Prod.mk.injEq] at h'
    rw [h']
    by_cases hu : g u = g v <;> by_cases hi : i = j <;> simp [hu, hi]

end TDCSG.Physics.ActionReadout.Square
