/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverDisk
public import TDCSG.Continuation.ThermalCoverOrbit

/-!
# Logistic monodromy, sharp synthesis and recovery by loop residues
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

open Element

/-- Arbitrary paths of inverse elements over loops give no extra logistic branches.
The observable may be lifted independently on the same base path. -/
theorem terminal (N : ℕ) [NeZero N] (hx : x ≠ 0) (hd : ‖x‖ < 1)
    (s p : C(unitInterval, Element)) (h₀ : s 0 = root N hx)
    (h₁ : (s 1).base = (s 0).base) (hv : ∀ t, ‖(s t).value‖ < 1)
    (hb : base ∘ p = base ∘ s) (hp : p 0 = view N hx (fermi_analytic hd)) :
    ∃ (j : ZMod N) (h : AnalyticAt ℂ (fun z ↦ fermi (stdAddChar j * z)) x),
      p 1 = view N hx h := by
  have hi : Inverts (Cyclic.analytic_coord N 0) (s 0) := h₀.symm ▸ root_inverts N hx
  have hf (t) := fermi_analytic (hv t)
  have hinit : p 0 = observe (s 0) (hf 0) := by
    unfold view at hp
    suffices ∀ h : AnalyticAt ℂ fermi (s 0).value, p 0 = observe (s 0) h from this _
    rw [h₀]
    exact fun _ ↦ hp
  have ht := observe_unique s p hf hb hinit 1
  have hq : ((s 1).value / x) ^ N = 1 := by
    have hpow := (hi.along s 1).apply
    rw [Cyclic.coord, sub_zero, h₁, h₀, root_base] at hpow
    rw [div_pow, hpow, div_self (pow_ne_zero N hx)]
  obtain ⟨j, hj⟩ := (mem_pure (D := N) (a := -((s 1).value / x))).mpr (by rwa [neg_neg])
  have he : (s 1).value = stdAddChar j * x := by
    change -stdAddChar j = -((s 1).value / x) at hj
    rw [neg_inj.mp hj, div_mul_cancel₀ _ hx]
  have hn : stdAddChar j * x ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp ((norm_phase j).symm ▸ one_ne_zero)) hx
  have hm : ‖stdAddChar j * x‖ < 1 := he ▸ hv 1
  have hg : AnalyticAt ℂ (fun z ↦ fermi (stdAddChar j * z)) x :=
    (fermi_analytic hm).comp (analyticAt_const.mul analyticAt_id)
  refine ⟨j, hg, ?_⟩
  rw [← view_rotate j hx hn (fermi_analytic hm) hg .rfl]
  have hs : s 1 = root N hn := (hi.along s 1).eq_branch _ he
  suffices ∀ d : Element, d = root N hn → ∀ h : AnalyticAt ℂ fermi d.value,
      observe d h = view N hn (fermi_analytic hm) by exact ht.trans (this _ hs _)
  rintro _ rfl _
  rfl

open PeriodicSeries

/-- Every loop gives a genuine transport in the power coordinate and the same
residue at the thermal and Dirichlet marked points. -/
theorem loop_residues (c : ZMod N → ℂ) (j : ZMod N) (hx : x ≠ 0) (hd : ‖x‖ < 1) :
    Transport N x (angle j) (kernel c) (view N hx (kernel_analytic c hd))
      (view N hx (kernel_analytic (twist c j) hd)) ∧
    Tendsto (fun u ↦ u * kernel c (stdAddChar j * Complex.exp (-u)))
      (𝓝[≠] 0) (𝓝 (residue c j)) ∧
    Tendsto (fun s ↦ (s - 1) * extension N (fun n ↦ twist c j n) s)
      (𝓝[≠] 1) (𝓝 (residue c j)) := by
  refine ⟨loop c j hx hd, exponential c j, ?_⟩
  have hp : Function.Periodic (fun n : ℕ ↦ twist c j n) N := fun n ↦ by simp
  rw [← mean_twist]
  refine (tendsto_residue (NeZero.pos N) hp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [extension_eq_quotient (NeZero.pos N) hp (show z ≠ 1 from hz)]

/-- The measured Dirichlet residues synthesize the ordinary periodic series from
the logistic observations at the translated roots. -/
theorem recovery (c : ZMod N → ℂ) (hx : x ≠ 0) (hd : ‖x‖ < 1)
    {r : ZMod N → ℂ} (hr : ∀ j,
      Tendsto (fun s ↦ (s - 1) * extension N (fun n ↦ twist c j n) s)
        (𝓝[≠] 1) (𝓝 (r j))) :
    (∀ j : ZMod N, ∃ h : AnalyticAt ℂ (fun z ↦ fermi (stdAddChar (-j) * z)) (-x),
      Transport N x (π + angle (-j)) fermi (view N hx (fermi_analytic hd))
        (view N (neg_ne_zero.mpr hx) h)) ∧
    ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun n : ℕ ↦ c (↑(n + 1) : ZMod N) * z ^ (n + 1))
        (∑ j, -r j * fermi (stdAddChar (-j) * -z)) := by
  refine ⟨fun j ↦ shifted (-j) hx hd, fun z hz ↦ ?_⟩
  have h : r = residue c :=
    funext fun j ↦ tendsto_nhds_unique (hr j) (loop_residues c j hx hd).2.2
  simpa only [h, kernel, bose_eq, mul_neg, neg_mul] using hasSum_kernel c hz

/-- Exact path obstruction for the translated Dirichlet series. -/
theorem character_path {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (j : ZMod N)
    {s t : ℂ} (γ : Path s t) (hs : 1 < s.re) :
    (series 0 (fun n ↦ twist χ j n) : Germ (𝓝 s) ℂ) ∈ AnalyticPath.domain γ ↔
      ¬IsUnit j ∨ ∀ u, γ u ≠ 1 := by
  have hp : Function.Periodic (fun n : ℕ ↦ twist χ j n) N := fun n ↦ by simp
  rw [mem_domain_iff (NeZero.pos N) hp hs, mean_twist, ← primitive_support hχ, mem_support,
    not_not]

/-- The loop-only test in the original table. Odd degrees impose antiperiodicity. -/
theorem pure_shift_iff (c : ZMod N → ℂ) (hx : ‖x‖ < 1) (D : ℕ) [NeZero D] :
    Reads c x (purePhases D) ↔ ∀ n : ZMod N, c (n + D) = (-1 : ℂ) ^ D * c n := by
  let b : ZMod N → ℂ := fun j ↦ stdAddChar ((D : ZMod N) * j) * residue c j
  have hb (n : ZMod N) : dft b n = c (n - D) := by
    have he := congrFun (dft.apply_symm_apply c) (n - D)
    rw [dft_apply] at he ⊢
    refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) he
    rw [show -(j * (n - D)) = -(j * n) + (D : ZMod N) * j by ring,
      AddChar.map_add_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  have hs : Reads c x (purePhases D) ↔ b = (-1 : ℂ) ^ D • residue c := by
    rw [pure_iff c hx, funext_iff]
    constructor
    · intro h j
      by_cases hj : residue c j = 0
      · simp [b, hj]
      simp [b, h j ((mem_support c j).mpr hj)]
    · intro h j hj
      exact mul_right_cancel₀ ((mem_support c j).mp hj) (h j)
  have hsign : (-1 : ℂ) ^ D * (-1) ^ D = 1 := by rw [← mul_pow]; simp
  rw [hs, ← dft.injective.eq_iff, _root_.map_smul, residue, dft.apply_symm_apply]
  constructor
  · intro h n
    have he := congrFun h (n + D)
    rw [hb, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul] at he
    rw [he, ← mul_assoc, hsign, one_mul]
  · intro h
    funext n
    have he := h (n - D)
    rw [sub_add_cancel] at he
    rw [hb, Pi.smul_apply, smul_eq_mul, he, ← mul_assoc, hsign, one_mul]

end

end TDCSG.Continuation.ThermalCover
