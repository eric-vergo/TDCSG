/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeLift
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Analytic continuation is a partial algebra isomorphism

For a fixed path, all germs admitting continuation along it form a complex
subalgebra. Analytic continuation is an isomorphism onto the corresponding
subalgebra for the reversed path, and it transports polynomial relations with
simultaneously continued coefficients.
-/

@[expose] public section

open Filter Topology Polynomial

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

variable {x y z : ℂ} {γ : Path x y} {δ : Path y z}

/-- Complex constants act through the usual scalar action on germs. -/
scoped instance germAlgebra (x : ℂ) : Algebra ℂ (Germ (𝓝 x) ℂ) :=
  Algebra.ofModule' (fun r a ↦ Germ.inductionOn a fun f ↦ by
    rw [← Germ.coe_one, ← Germ.coe_smul, ← Germ.coe_mul, smul_mul_assoc, one_mul, Germ.coe_smul])
    (fun r a ↦ Germ.inductionOn a fun f ↦ by
      rw [← Germ.coe_one, ← Germ.coe_smul, ← Germ.coe_mul, mul_smul_comm, mul_one, Germ.coe_smul])

theorem constant (γ : Path x y) (r : ℂ) :
    Lift γ (algebraMap ℂ (Germ (𝓝 x) ℂ) r) (algebraMap ℂ (Germ (𝓝 y) ℂ) r) := by
  have he (w : ℂ) : algebraMap ℂ (Germ (𝓝 w) ℂ) r = (fun _ : ℂ ↦ r : Germ (𝓝 w) ℂ) := by
    change r • (1 : Germ (𝓝 w) ℂ) = _
    rw [← Germ.coe_one, ← Germ.coe_smul]
    exact congrArg Germ.ofFun (funext fun t ↦ mul_one r)
  rw [he, he]
  exact entire γ (fun _ ↦ analyticAt_const)

/-- All analytic germs at the initial point admitting continuation along this path. -/
def domain (γ : Path x y) : Subalgebra ℂ (Germ (𝓝 x) ℂ) where
  carrier := {a | ∃ b, Lift γ a b}
  mul_mem' := by
    rintro _ _ ⟨_, h⟩ ⟨_, h'⟩
    exact ⟨_, h.mul h'⟩
  add_mem' := by
    rintro _ _ ⟨_, h⟩ ⟨_, h'⟩
    exact ⟨_, h.add h'⟩
  algebraMap_mem' r := ⟨_, constant γ r⟩
  zero_mem' := ⟨0, entire γ (f := fun _ ↦ 0) (fun _ ↦ analyticAt_const)⟩
  one_mem' := ⟨1, entire γ (f := fun _ ↦ 1) (fun _ ↦ analyticAt_const)⟩

theorem mem_domain {a : Germ (𝓝 x) ℂ} : a ∈ domain γ ↔ ∃ b, Lift γ a b := Iff.rfl

/-- The endpoint belongs to the domain for the reversed path. -/
def endpoint (γ : Path x y) (a : domain γ) : domain γ.symm :=
  ⟨(mem_domain.mp a.property).choose, a.val, (mem_domain.mp a.property).choose_spec.symm⟩

theorem lift_endpoint (γ : Path x y) (a : domain γ) : Lift γ a.val (endpoint γ a).val :=
  (mem_domain.mp a.property).choose_spec

theorem reverse_endpoint (γ : Path x y) (b : domain γ.symm) :
    ∃ a : domain γ, Lift γ a.val b.val := by
  obtain ⟨a, ha⟩ := mem_domain.mp b.property
  have h : Lift γ a b.val := by simpa using ha.symm
  exact ⟨⟨a, b.val, h⟩, h⟩

/-- Analytic continuation on the entire algebra where it exists. -/
def continuation (γ : Path x y) : domain γ ≃ₐ[ℂ] domain γ.symm where
  toFun := endpoint γ
  invFun b := (reverse_endpoint γ b).choose
  left_inv a := Subtype.ext ((reverse_endpoint γ (endpoint γ a)).choose_spec.symm.unique
    (lift_endpoint γ a).symm)
  right_inv b := Subtype.ext ((lift_endpoint γ _).unique (reverse_endpoint γ b).choose_spec)
  map_add' a b := Subtype.ext ((lift_endpoint γ _).unique
    ((lift_endpoint γ a).add (lift_endpoint γ b)))
  map_mul' a b := Subtype.ext ((lift_endpoint γ _).unique
    ((lift_endpoint γ a).mul (lift_endpoint γ b)))
  commutes' r := Subtype.ext ((lift_endpoint γ _).unique (constant γ r))

theorem continuation_iff (a : domain γ) (b : domain γ.symm) :
    continuation γ a = b ↔ Lift γ a.val b.val :=
  ⟨fun h ↦ h ▸ (show Lift γ a.val (continuation γ a).val from lift_endpoint γ a),
    fun h ↦ Subtype.ext ((lift_endpoint γ a).unique h)⟩

theorem inverse_lift (γ : Path x y) (b : domain γ.symm) :
    Lift γ.symm b.val ((continuation γ).symm b).val :=
  ((reverse_endpoint γ b).choose_spec).symm

theorem continuation_entire (γ : Path x y) {f : ℂ → ℂ} (hf : ∀ w, AnalyticAt ℂ f w) :
    (continuation γ ⟨f, _, entire γ hf⟩).val = (f : Germ (𝓝 y) ℂ) :=
  (lift_endpoint γ _).unique (entire γ hf)

theorem continuation_coord (γ : Path x y) :
    (continuation γ ⟨(id : ℂ → ℂ), _, entire γ (f := id) (fun _ ↦ analyticAt_id)⟩).val =
      ((id : ℂ → ℂ) : Germ (𝓝 y) ℂ) :=
  continuation_entire γ (fun _ ↦ analyticAt_id)

/-- The algebra map of a concatenation agrees with the two successive algebra maps. -/
theorem continuation_trans (a : domain γ) (h : (continuation γ a).val ∈ domain δ) :
    ∃ ha : a.val ∈ domain (γ.trans δ),
      (continuation (γ.trans δ) ⟨a.val, ha⟩).val =
        (continuation δ ⟨(continuation γ a).val, h⟩).val := by
  have he := (lift_endpoint γ a).trans (lift_endpoint δ ⟨(continuation γ a).val, h⟩)
  exact ⟨⟨_, he⟩, (lift_endpoint _ _).unique he⟩

/-- Both the variable and all coefficients are analytically continued. -/
theorem continuation_aeval (a : domain γ) (p : (domain γ)[X]) :
    continuation γ (aeval a p) =
      aeval (continuation γ a) (p.map (continuation γ).toRingEquiv.toRingHom) :=
  map_aeval_eq_aeval_map (ψ := (continuation γ).toRingEquiv.toRingHom) rfl p a

theorem polynomial_relation (a : domain γ) (p : (domain γ)[X]) :
    aeval a p = 0 ↔
      aeval (continuation γ a) (p.map (continuation γ).toRingEquiv.toRingHom) = 0 := by
  rw [← continuation_aeval, map_eq_zero_iff _ (continuation γ).injective]

/-- There is no extra compatibility condition at the join besides equality of germs. -/
theorem lift_trans_iff {a : Germ (𝓝 x) ℂ} {c : Germ (𝓝 z) ℂ} :
    Lift (γ.trans δ) a c ↔ ∃ b, Lift γ a b ∧ Lift δ b c := by
  refine ⟨?_, fun ⟨_, h, h'⟩ ↦ h.trans h'⟩
  rintro ⟨f, g, hf, hg, rfl, rfl, s, hs⟩
  have hb (t : ℝ) (ht : t ∈ unitInterval) : (s.extend t).base = (γ.trans δ).extend t := by
    rw [Path.extend_apply _ ht, Path.extend_apply _ ht]
    exact hs _
  have hm : (s.extend (1 / 2)).base = y := by
    rw [hb _ (by constructor <;> norm_num), Path.extend_trans_of_le_half _ _ le_rfl,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Path.extend_one]
  obtain ⟨u, hu, he⟩ : ∃ (u : ℂ → ℂ) (hu : AnalyticAt ℂ u y), s.extend (1 / 2) = Element.of hu := by
    generalize s.extend (1 / 2) = d at hm ⊢
    obtain ⟨u, hu, hd⟩ := d.exists_rep
    exact ⟨u, hm ▸ hu, hd.trans (by
      generalize_proofs h
      revert h
      rw [← hm]
      intro
      rfl)⟩
  let p : Path (Element.of hf) (Element.of hu) :=
    ⟨⟨fun t ↦ s.extend (t.val / 2), s.continuous_extend.comp (by fun_prop)⟩,
      by simp, by exact he⟩
  let q : Path (Element.of hu) (Element.of hg) :=
    ⟨⟨fun t ↦ s.extend ((t.val + 1) / 2), s.continuous_extend.comp (by fun_prop)⟩,
      by simpa using he, by norm_num⟩
  refine ⟨u, ⟨f, u, hf, hu, rfl, rfl, p, ?_⟩, ⟨u, g, hu, hg, rfl, rfl, q, ?_⟩⟩
  · intro t
    obtain ⟨h₀, h₁⟩ := t.property
    change (s.extend (t.val / 2)).base = γ t
    rw [hb _ (by constructor <;> linarith), Path.extend_trans_of_le_half _ _ (by linarith),
      show 2 * (t.val / 2) = t.val by ring, Path.extend_apply _ t.property]
  · intro t
    obtain ⟨h₀, h₁⟩ := t.property
    change (s.extend ((t.val + 1) / 2)).base = δ t
    rw [hb _ (by constructor <;> linarith), Path.extend_trans_of_half_le _ _ (by linarith),
      show 2 * ((t.val + 1) / 2) - 1 = t.val by ring, Path.extend_apply _ t.property]

theorem mem_domain_trans {a : Germ (𝓝 x) ℂ} :
    a ∈ domain (γ.trans δ) ↔ ∃ h : a ∈ domain γ, (continuation γ ⟨a, h⟩).val ∈ domain δ := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_domain.mp h
    obtain ⟨b, hb, hb'⟩ := lift_trans_iff.mp hc
    have ha : a ∈ domain γ := ⟨b, hb⟩
    have he : (continuation γ ⟨a, ha⟩).val = b := (lift_endpoint γ _).unique hb
    exact ⟨ha, he.symm ▸ (show b ∈ domain δ from ⟨c, hb'⟩)⟩
  · rintro ⟨ha, hb⟩
    exact (continuation_trans ⟨a, ha⟩ hb).choose

end

end TDCSG.Continuation.AnalyticPath
