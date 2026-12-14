/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinKLBasic
import TDCSG.Physics.HolographyDisk
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Resolving spin signatures in a square-summable code

Each transported disk test is a diagonal lift. Finite banks of matching
answers are obtained by successively averaging with these lifts. Dominated
convergence over all finite banks gives scalar compression on a full
signature class, even for codewords of infinite support.
-/

public noncomputable section

open scoped lp InnerProductSpace Topology
open Filter Set TDCSG.Family TDCSG.Physics.Holography

namespace TDCSG.SpinKL

variable {n : ℕ} {r : ℝ} {f : ℂ → ℂ} {p : ℂ} {ι : Type*} {C : ι → Site}

/-- Vanishing against every lift that leaves the plane fixed. -/
private def Vanishes (n : ℕ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ G : spinLiftGroup n r, G.val.1 = 1 → HasSum (fun x ↦ spinLiftPhase G.val x * f x) 0

private theorem Vanishes.sum (h : Vanishes n r f) : HasSum f 0 := by
  simpa only [Subgroup.coe_one, spinLiftPhase_one, one_mul] using h 1 rfl

open Classical in
private def restrictBank (p : ℂ) (T : Finset (Probe n r)) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  if bank T x = bank T p then f x else 0

variable (hn : n ≠ 0) (hr : 0 < r)

private def probeLift (t : Probe n r) : spinLiftGroup n r :=
  ⟨_, reading_lift hn hr t⟩

private theorem probe_phase (t : Probe n r) (x : ℂ) :
    spinLiftPhase (probeLift hn hr t).val x = if reading t x then -1 else 1 := by
  cases hx : reading t x <;> simp [spinLiftPhase, probeLift, hx]

open Classical in
private theorem restrictBank_insert (t : Probe n r) (T : Finset (Probe n r)) (x : ℂ) :
    restrictBank p (insert t T) f x = (2 : ℂ)⁻¹ * (restrictBank p T f x +
      spinLiftPhase (probeLift hn hr t).val p *
        (spinLiftPhase (probeLift hn hr t).val x * restrictBank p T f x)) := by
  classical
  have h : bank (insert t T) x = bank (insert t T) p ↔
      reading t x = reading t p ∧ bank T x = bank T p := by
    simp [bank, funext_iff, Subtype.forall]
  simp only [restrictBank, h, probe_phase]
  by_cases hb : bank T x = bank T p
  · cases hx : reading t x <;> cases hp : reading t p <;> simp [hb] <;> ring
  · simp [hb]

include hn hr in
private theorem Vanishes.restrict (h : Vanishes n r f) (p : ℂ) (T : Finset (Probe n r)) :
    Vanishes n r (restrictBank p T f) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have he : restrictBank p (∅ : Finset (Probe n r)) f = f := by
      funext x
      simp [restrictBank, bank_eq_iff]
    rwa [he]
  | @insert t T _ ih =>
    intro G hG
    let H := probeLift hn hr t
    have hH : H.val.1 = 1 := rfl
    have hGH : (G * H).val.1 = 1 := by rw [Subgroup.coe_mul, Prod.fst_mul, hG, hH, mul_one]
    have hs := ((ih G hG).add ((ih (G * H) hGH).mul_left (spinLiftPhase H.val p))).mul_left
      (2 : ℂ)⁻¹
    rw [mul_zero, add_zero, mul_zero] at hs
    refine hs.congr_fun fun x ↦ ?_
    rw [restrictBank_insert hn hr, Subgroup.coe_mul, spinLiftPhase_mul hn hr G.property H.property,
      hH, Equiv.Perm.one_apply]
    unfold H
    ring

open Classical in
include hn hr in
private theorem Vanishes.signature (h : Vanishes n r f) (p : ℂ) :
    (∑' x, if diskTestSignature n r x = diskTestSignature n r p then f x else 0) = 0 := by
  let g (x : ℂ) := if diskTestSignature n r x = diskTestSignature n r p then f x else 0
  let F (T : Finset (Probe n r)) := restrictBank p T f
  have hlim (x : ℂ) : Tendsto (F · x) atTop (𝓝 (g x)) := by
    apply tendsto_nhds_of_eventually_eq
    by_cases hx : diskTestSignature n r x = diskTestSignature n r p
    · exact Eventually.of_forall fun T ↦ by simp [F, restrictBank, bank_eq_iff, g, hx]
    · obtain ⟨t, ht⟩ := not_forall.mp (mt Set.ext hx)
      filter_upwards [eventually_ge_atTop ({t} : Finset (Probe n r))] with T hT
      have hne : bank T x ≠ bank T p :=
        fun he ↦ ht ((bank_eq_iff T x p).mp he t (hT (Finset.mem_singleton_self t)))
      simp [F, restrictBank, g, hne, hx]
  have hb (T : Finset (Probe n r)) (x : ℂ) : ‖F T x‖ ≤ ‖f x‖ := by
    unfold F restrictBank
    split <;> simp
  have hzero (T : Finset (Probe n r)) : ∑' x, F T x = 0 :=
    (h.restrict hn hr p T).sum.tsum_eq
  exact tendsto_nhds_unique
    (tendsto_tsum_of_dominated_convergence h.sum.summable.norm hlim (Eventually.of_forall hb))
    (tendsto_nhds_of_eventually_eq (Eventually.of_forall hzero))

variable {hn hr}

private theorem KL.vanishes (h : KL hn hr C) (i j k : ι) :
    Vanishes n r (fun x ↦ ⟪C i x, C j x⟫_ℂ - ⟪C i, C j⟫_ℂ * ⟪C k x, C k x⟫_ℂ) := by
  intro G hG
  obtain ⟨z, hz⟩ := h.2 G
  have hv (a b : ι) : HasSum (fun x ↦ spinLiftPhase G.val x * ⟪C a x, C b x⟫_ℂ)
      (z * ⟪C a, C b⟫_ℂ) := by
    rw [← hz]
    refine (lp.hasSum_inner (C a) (error hn hr G (C b))).congr_fun fun x ↦ ?_
    have he := error_image hn hr G (C b) x
    rw [hG, Equiv.Perm.one_apply] at he
    rw [he, RCLike.inner_apply, RCLike.inner_apply, mul_assoc]
  have hs := (hv i j).sub ((hv k k).mul_left ⟪C i, C j⟫_ℂ)
  rw [inner_self_eq_norm_sq_to_K, h.1.1 k, RCLike.ofReal_one, one_pow, mul_one,
    mul_comm z, sub_self] at hs
  exact hs.congr_fun fun x ↦ by rw [mul_sub, mul_left_comm ⟪C i, C j⟫_ℂ]

open Classical in
/-- Scalar compression after retaining just the sites in one signature class.
The scalar is the mass of any one normalized logical column on that class. -/
theorem KL.signature_inner (h : KL hn hr C) (p : ℂ) (i j k : ι) :
    (∑' x, if diskTestSignature n r x = diskTestSignature n r p then
      ⟪C i x, C j x⟫_ℂ else 0) = ⟪C i, C j⟫_ℂ *
      ∑' x, if diskTestSignature n r x = diskTestSignature n r p then
        ⟪C k x, C k x⟫_ℂ else 0 := by
  have hs (a b : ι) : Summable (fun x ↦
      if diskTestSignature n r x = diskTestSignature n r p then ⟪C a x, C b x⟫_ℂ else 0) := by
    refine (lp.summable_inner (𝕜 := ℂ) (C a) (C b)).norm.of_norm_bounded fun x ↦ ?_
    split <;> simp only [norm_zero, norm_nonneg, le_refl]
  rw [← tsum_mul_left, ← sub_eq_zero, ← (hs i j).tsum_sub ((hs k k).mul_left _)]
  refine Eq.trans (tsum_congr fun x ↦ ?_) ((h.vanishes i j k).signature hn hr p)
  split <;> simp

/-- At a site with a unique signature among the permitted sites, both columns
of any logical pair must vanish. No finite support hypothesis is needed. -/
theorem KL.zero_pair (h : KL hn hr C) {A : Set ℂ} (hs : Supported A C)
    (hp : ∀ q ∈ A, p ≠ q → diskTestSignature n r p ≠ diskTestSignature n r q)
    {i j : ι} (hij : i ≠ j) : C i p = 0 ∧ C j p = 0 := by
  classical
  have hi (a b : ι) :
      (∑' x, if diskTestSignature n r x = diskTestSignature n r p then
        ⟪C a x, C b x⟫_ℂ else 0) = ⟪C a p, C b p⟫_ℂ := by
    refine Eq.trans (tsum_congr fun x ↦ ?_) (tsum_ite_eq p (fun x ↦ ⟪C a x, C b x⟫_ℂ))
    by_cases hx : x = p
    · simp [hx]
    by_cases ha : x ∈ A
    · simp [hx, (hp x ha (Ne.symm hx)).symm]
    · simp [hx, hs a x ha]
  have ho := h.signature_inner p i j i
  rw [hi, h.1.inner_eq_zero hij, zero_mul, RCLike.inner_apply, mul_eq_zero] at ho
  have hd := h.signature_inner p i i j
  rw [hi, hi, inner_self_eq_norm_sq_to_K (C i), h.1.1 i, RCLike.ofReal_one,
    one_pow, one_mul] at hd
  rcases ho with hj | hi'
  · rw [hj, inner_zero_right] at hd
    exact ⟨inner_self_eq_zero.mp hd, hj⟩
  · have hi₀ : C i p = 0 := by simpa using hi'
    rw [hi₀, inner_zero_left] at hd
    exact ⟨hi₀, inner_self_eq_zero.mp hd.symm⟩

/-- A nontrivial code assigns zero amplitude to every site distinguished
from the rest of the plane by the transported disk tests. -/
theorem KL.zero_of_unique [Nontrivial ι] (h : KL hn hr C)
    (hp : ∀ q, p ≠ q → diskTestSignature n r p ≠ diskTestSignature n r q) (i : ι) :
    C i p = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact (h.zero_pair (A := univ) (by simp [Supported]) (fun q _ ↦ hp q) hj.symm).1

/-- Signature separation on the support excludes any pair of logical states. -/
theorem not_kl_of_injOn [Nontrivial ι] {A : Set ℂ} (hs : Supported A C)
    (ha : InjOn (diskTestSignature n r) A) : ¬ KL hn hr C := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  apply h.1.ne_zero i
  apply lp.ext
  funext p
  by_cases hp : p ∈ A
  · exact (h.zero_pair hs (fun _ hq hne he ↦ hne (ha hp hq he)) hij).1
  · exact hs i p hp

end TDCSG.SpinKL
