/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureDecoder
import all TDCSG.Walls.SuborbitAverage

/-!
# Infinite suborbits obstruct permutation codes

For a subgroup of permutations of a set of sites, consider a single register
with the sites as an orthonormal basis. If the stabilizer of each allowed
site has infinite orbits on all other allowed sites, even two orthonormal
logical columns cannot satisfy the Knill–Laflamme equations. Columns may
have infinite support.
-/

public noncomputable section

open scoped InnerProductSpace lp Topology
open Filter TDCSG.InfiniteErasure.Decoder

namespace TDCSG.PermutationKL

variable {X ι : Type*} {G : Subgroup (Equiv.Perm X)} {A : Set X} {q : X}
  {C : ι → ℓ²(X, ℂ)}

/-- The phase-free unitary associated to a permutation of the sites. -/
@[expose] def error (g : Equiv.Perm X) : ℓ²(X, ℂ) ≃ₗᵢ[ℂ] ℓ²(X, ℂ) where
  toFun v := ⟨v ∘ g.symm, mem_two (g.symm.hasSum_iff.mpr (hasSum_sq v)).summable⟩
  invFun v := ⟨v ∘ g, mem_two (g.hasSum_iff.mpr (hasSum_sq v)).summable⟩
  left_inv v := lp.ext (by funext x; simp)
  right_inv v := lp.ext (by funext x; simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((hasSum_sq _).unique (g.symm.hasSum_iff.mpr (hasSum_sq v)))

theorem error_apply (g : Equiv.Perm X) (v : ℓ²(X, ℂ)) (x : X) :
    error g v x = v (g.symm x) := rfl

@[simp] theorem error_one (v : ℓ²(X, ℂ)) : error 1 v = v := rfl

theorem error_mul (g h : Equiv.Perm X) (v : ℓ²(X, ℂ)) :
    error (g * h) v = error g (error h v) := rfl

theorem error_single [DecidableEq X] (g : Equiv.Perm X) (x : X) (z : ℂ) :
    error g (lp.single 2 x z) = lp.single 2 (g x) z := by
  apply lp.ext
  funext y
  rw [error_apply]
  by_cases hy : y = g x
  · rw [hy, Equiv.symm_apply_apply, lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ hy, lp.single_apply_ne _ _ _ (mt g.symm_apply_eq.mp hy)]

theorem inner_error_error (g h : Equiv.Perm X) (v w : ℓ²(X, ℂ)) :
    ⟪error g v, error h w⟫_ℂ = ⟪v, error (g⁻¹ * h) w⟫_ℂ := by
  have he := (error g).inner_map_map v (error (g⁻¹ * h) w)
  rwa [← error_mul, mul_inv_cancel_left] at he

/-- Orthonormal columns with scalar compression of every relative permutation. -/
@[expose] def KL (G : Subgroup (Equiv.Perm X)) (C : ι → ℓ²(X, ℂ)) : Prop :=
  Orthonormal ℂ C ∧ ∀ g : G, ∃ z : ℂ, ∀ i j,
    ⟪C i, error g.val (C j)⟫_ℂ = z * ⟪C i, C j⟫_ℂ

theorem kl_iff_pairwise : KL G C ↔ Orthonormal ℂ C ∧ ∀ g h : G, ∃ z : ℂ, ∀ i j,
    ⟪error g.val (C i), error h.val (C j)⟫_ℂ = z * ⟪C i, C j⟫_ℂ := by
  simp only [inner_error_error]
  exact and_congr_right' ⟨fun he g h ↦ he (g⁻¹ * h), fun he g ↦ by simpa using he 1 g⟩

/-- Fixing the site `q` still permits infinitely many images of every other
allowed input site. Images can leave the allowed set. -/
@[expose] def InfiniteSuborbitsAt (G : Subgroup (Equiv.Perm X)) (A : Set X) (q : X) : Prop :=
  ∀ p ∈ A, p ≠ q → {x | ∃ g : G, g.val q = q ∧ g.val p = x}.Infinite

/-- One element of the stabilizer sends all other allowed sites in a
prescribed finite set outside that set. -/
theorem InfiniteSuborbitsAt.avoid (h : InfiniteSuborbitsAt G A q) (F : Finset X) :
    ∃ g : G, g.val q = q ∧ ∀ p ∈ F, p ∈ A → p ≠ q → g.val p ∉ F := by
  classical
  let H := G ⊓ MulAction.stabilizer (Equiv.Perm X) q
  let I := {p : F // p.val ∈ A ∧ p.val ≠ q}
  have ho (p : I) : (MulAction.orbit H p.val.val).Infinite := by
    refine (h _ p.property.1 p.property.2).mono ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨g.val, g.property, MulAction.mem_stabilizer_iff.mpr hg⟩, rfl⟩
  obtain ⟨g, hg⟩ := Suborbit.exists_smul_ne (M := H)
    (fun i : I × F ↦ i.1.val.val) (fun i ↦ i.2.val) (fun i ↦ ho i.1)
  exact ⟨⟨g.val, g.property.1⟩, MulAction.mem_stabilizer_iff.mp g.property.2,
    fun p hp ha hne hy ↦ hg (⟨⟨p, hp⟩, ha, hne⟩, ⟨g.val p, hy⟩) rfl⟩

section Truncation

variable [DecidableEq X]

private def trunc (F : Finset X) (v : ℓ²(X, ℂ)) : ℓ²(X, ℂ) := ∑ x ∈ F, lp.single 2 x (v x)

private theorem trunc_tendsto (v : ℓ²(X, ℂ)) :
    Tendsto (fun F ↦ trunc F v) atTop (𝓝 v) := lp.hasSum_single (by simp) v

private theorem trunc_mem {F : Finset X} (v : ℓ²(X, ℂ)) {x : X} (hx : x ∈ F) :
    trunc F v x = v x := by
  rw [trunc, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem x hx]
  · exact lp.single_apply_self _ _ _
  · exact fun _ _ h ↦ lp.single_apply_ne _ _ _ h.symm

private theorem trunc_notMem {F : Finset X} (v : ℓ²(X, ℂ)) {x : X} (hx : x ∉ F) :
    trunc F v x = 0 := by
  rw [trunc, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ hy ↦ lp.single_apply_ne _ _ _ (fun he ↦ hx (he.symm ▸ hy))

private theorem trunc_inner {F : Finset X} (hq : q ∈ F) {g : Equiv.Perm X}
    (hg : g q = q) (ha : ∀ p ∈ F, p ∈ A → p ≠ q → g p ∉ F)
    (v w : ℓ²(X, ℂ)) (hw : ∀ x, x ∉ A → w x = 0) :
    ⟪trunc F v, error g (trunc F w)⟫_ℂ = ⟪v q, w q⟫_ℂ := by
  rw [show trunc F w = ∑ x ∈ F, lp.single 2 x (w x) by rfl, map_sum, inner_sum,
    Finset.sum_eq_single_of_mem q hq]
  · rw [error_single, hg, lp.inner_single_right, trunc_mem v hq]
  · intro x hx hne
    rw [error_single, lp.inner_single_right]
    by_cases h : x ∈ A
    · rw [trunc_notMem v (ha x hx h hne), inner_zero_left]
    · rw [hw x h, inner_zero_right]

private theorem trunc_error_tendsto (g : Finset X → G) (v w : ℓ²(X, ℂ)) :
    Tendsto (fun F ↦ ⟪v, error (g F).val w⟫_ℂ -
      ⟪trunc F v, error (g F).val (trunc F w)⟫_ℂ) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun F ↦
    ‖v - trunc F v‖ * ‖w‖ + ‖trunc F v‖ * ‖w - trunc F w‖)
  · intro F
    let U := error (g F).val
    have he : ⟪v, U w⟫_ℂ - ⟪trunc F v, U (trunc F w)⟫_ℂ =
        ⟪v - trunc F v, U w⟫_ℂ + ⟪trunc F v, U (w - trunc F w)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa using norm_inner_le_norm (𝕜 := ℂ) (v - trunc F v) (U w)
    · simpa only [LinearIsometryEquiv.norm_map] using
        norm_inner_le_norm (𝕜 := ℂ) (trunc F v) (U (w - trunc F w))
  · simpa using ((((tendsto_const_nhds (x := v)).sub (trunc_tendsto v)).norm.mul
      (tendsto_const_nhds (x := ‖w‖))).add ((trunc_tendsto v).norm.mul
      ((tendsto_const_nhds (x := w)).sub (trunc_tendsto w)).norm))

end Truncation

/-- A single net of permutations fixing `q` converges in all matrix elements
to the site projection, for every input supported on `A`. The testing vector
`v` is unrestricted. -/
theorem InfiniteSuborbitsAt.tendsto_projection (h : InfiniteSuborbitsAt G A q) :
    ∃ g : Finset X → G, (∀ F, (g F).val q = q) ∧
      ∀ v w : ℓ²(X, ℂ), (∀ x, x ∉ A → w x = 0) →
        Tendsto (fun F ↦ ⟪v, error (g F).val w⟫_ℂ) atTop (𝓝 ⟪v q, w q⟫_ℂ) := by
  classical
  choose g hg ha using h.avoid
  refine ⟨g, hg, fun v w hw ↦ ?_⟩
  have ht : Tendsto (fun F ↦ ⟪trunc F v, error (g F).val (trunc F w)⟫_ℂ)
      atTop (𝓝 ⟪v q, w q⟫_ℂ) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop ({q} : Finset X)] with F hF
    exact trunc_inner (hF (Finset.mem_singleton_self q)) (hg F) (ha F) v w hw
  simpa only [sub_add_cancel, zero_add] using (trunc_error_tendsto g v w).add ht

/-- The site projection has scalar compression because it is a limit of
relative errors on the allowed support. -/
theorem KL.site_inner (h : KL G C) (hs : ∀ i x, x ∉ A → C i x = 0)
    (ho : InfiniteSuborbitsAt G A q) (i j k : ι) :
    ⟪C i q, C j q⟫_ℂ = ⟪C k q, C k q⟫_ℂ * ⟪C i, C j⟫_ℂ := by
  obtain ⟨g, _, ht⟩ := ho.tendsto_projection
  refine tendsto_nhds_unique (ht _ _ (hs j))
    (((ht (C k) _ (hs k)).mul tendsto_const_nhds).congr' ?_)
  exact Eventually.of_forall fun F ↦ by
    obtain ⟨z, hz⟩ := h.2 (g F)
    dsimp only
    rw [hz, hz, inner_self_eq_norm_sq_to_K (C k), h.1.1 k, RCLike.ofReal_one, one_pow, mul_one]

/-- A nontrivial logical alphabet has zero amplitude at any site whose
stabilizer moves all other permitted sites infinitely often. -/
theorem KL.zero_of_infinite_suborbits [Nontrivial ι] (h : KL G C)
    (hs : ∀ i x, x ∉ A → C i x = 0) (ho : InfiniteSuborbitsAt G A q) (i : ι) :
    C i q = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have hc := h.site_inner hs ho j i i
  rw [h.1.inner_eq_zero hj, mul_zero, RCLike.inner_apply, mul_eq_zero] at hc
  refine hc.elim id fun hz ↦ ?_
  have he := h.site_inner hs ho i i j
  rw [show C j q = 0 by simpa using hz, inner_zero_right, zero_mul] at he
  exact inner_self_eq_zero.mp he

/-- No nontrivial code on the permitted sites when every off-site stabilizer
orbit is infinite. Neither the support nor the group needs to be countable. -/
theorem not_kl_of_infinite_suborbits [Nontrivial ι] (hs : ∀ i x, x ∉ A → C i x = 0)
    (ho : ∀ q ∈ A, InfiniteSuborbitsAt G A q) : ¬ KL G C := by
  intro h
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  apply h.1.ne_zero i
  apply lp.ext
  funext q
  by_cases hq : q ∈ A
  · exact h.zero_of_infinite_suborbits hs (ho q hq) i
  · exact hs i q hq

end TDCSG.PermutationKL
