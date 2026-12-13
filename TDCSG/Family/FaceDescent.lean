/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.RealDerivation
public import TDCSG.Family.SplitCubeOrbit
import Mathlib.Analysis.InnerProductSpace.Continuous
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.Family.SplitChord

/-!
# Persistence of finite word covers on translated faces

Differentiate the active disk constraints at a fixed point of a face. A correction to
the two face parameters keeps them in the unit square and transfers each valid word
to the translated face at a smaller radius. Compactness gives a uniform step size.
For a split cube the same translation works on all three faces. At the critical radius
a descent would yield an infinite orbit below the threshold, forcing algebraicity.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology
open TDCSG.CriticalRadius TDCSG.CriticalRadius.IntervalWalk

namespace TDCSG.Family

/-- Apply a derivation of the real field to both real coordinates. -/
noncomputable def complexDeriv (D : Derivation ℚ ℝ ℝ) (x : ℂ) : ℂ :=
  ⟨D x.re, D x.im⟩

variable {n M : ℕ} {R : ℝ} {p v w d : ℂ} {D : Derivation ℚ ℝ ℝ}

private theorem complexDeriv_add_smul (D : Derivation ℚ ℝ ℝ) (p : ℂ) (a : ℝ)
    (hv : IsAlgebraic ℚ v) :
    complexDeriv D (p + a • v) = complexDeriv D p + D a • v := by
  have hre := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_re hv)
  have him := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_im hv)
  apply Complex.ext <;>
    simp only [complexDeriv, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, map_add, Derivation.leibniz, hre, him, mul_zero, zero_add, mul_comm (D a)]

private theorem inner_complexDeriv_of_dist_eq {x c : ℂ} (hD : D R = 1)
    (hc : IsAlgebraic ℚ c) (he : dist x c = R) :
    ⟪x - c, complexDeriv D x⟫_ℝ = R := by
  have hre := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_re hc)
  have him := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_im hc)
  have hsq := dist_sq_eq_re_im x c
  rw [he] at hsq
  have hs := congrArg D hsq
  simp only [pow_two, map_add, Derivation.leibniz, map_sub, smul_eq_mul, hD, hre, him] at hs
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  dsimp only [complexDeriv]
  linarith only [hs]

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {q : ι → ℂ} {x : ℂ}

/-- Near a point of contact, moving by the derivation increases squared distance by
at least `t * R`. Away from contact, continuity suffices. -/
private theorem eventually_disk_descent {c : ℂ} (hR : 0 < R) (hD : D R = 1)
    (hc : IsAlgebraic ℚ c) (ht : Tendsto t l (𝓝[>] 0)) (hq : Tendsto q l (𝓝 x)) :
    ∀ᶠ i in l, dist (q i + t i • complexDeriv D x) c ≤ R → dist (q i) c ≤ R - t i / 2 := by
  have ht₀ := ht.mono_right nhdsWithin_le_nhds
  have hr : Tendsto (fun i ↦ R - t i / 2) l (𝓝 R) := by
    simpa only [zero_div, sub_zero] using (tendsto_const_nhds (x := R)).sub (ht₀.div_const 2)
  rcases lt_trichotomy (dist x c) R with h | h | h
  · filter_upwards [(hq.dist tendsto_const_nhds).eventually_lt hr h] with i hi
    exact fun _ ↦ hi.le
  · have hinner : Tendsto (fun i ↦ ⟪q i - c, complexDeriv D x⟫_ℝ) l (𝓝 R) := by
      conv_rhs => rw [← inner_complexDeriv_of_dist_eq hD hc h]
      exact (hq.sub tendsto_const_nhds).inner tendsto_const_nhds
    filter_upwards [ht.eventually_mem self_mem_nhdsWithin, hr.eventually_const_lt hR,
      hinner.eventually_const_lt (half_lt_self hR)] with i hi hri hi'
    intro hle
    have hsq := pow_le_pow_left₀ dist_nonneg hle 2
    rw [dist_eq_norm, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right] at hsq
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hri.le]
    linarith only [hsq, mul_lt_mul_of_pos_left hi' (show 0 < t i from hi),
      sq_nonneg ‖t i • complexDeriv D x‖, sq_nonneg (t i)]
  · have hx : Tendsto (fun i ↦ q i + t i • complexDeriv D x) l (𝓝 x) := by
      simpa only [zero_smul, add_zero] using
        hq.add (ht₀.smul (tendsto_const_nhds (x := complexDeriv D x)))
    filter_upwards [(hx.dist tendsto_const_nhds).eventually_const_lt h] with i hi
    exact fun hle ↦ (hi.not_ge hle).elim

private theorem eventually_wordValid_descent (hn : 0 < n) (hR : 0 < R) (hD : D R = 1)
    (ht : Tendsto t l (𝓝[>] 0)) (hq : Tendsto q l (𝓝 x)) (A : List Letter) :
    ∀ᶠ i in l, WordValid n R A (q i + t i • complexDeriv D x) (q i + t i • complexDeriv D x) →
      WordValid n (R - t i / 2) A (q i) (q i) := by
  obtain ⟨F, hF, hvalid⟩ := exists_word_support hn.ne' A
  have htests : ∀ᶠ i in l, ∀ c ∈ F, dist (q i + t i • complexDeriv D x) c ≤ R →
      dist (q i) c ≤ R - t i / 2 :=
    (eventually_all_finset F).2 fun c hc ↦ eventually_disk_descent hR hD (hF c hc) ht hq
  filter_upwards [htests] with i hi hv
  simp only [hvalid, and_self] at hv ⊢
  exact fun c hc ↦ hi c hc (hv c hc)

/-- The correction vanishes at both endpoints. At interior parameters, the interval is
a neighborhood of the limiting parameter. -/
private theorem eventually_add_mul_deriv_mem_Icc {a : ℝ} {u : ι → ℝ}
    (D : Derivation ℚ ℝ ℝ) (ha : a ∈ Icc 0 1) (ht : Tendsto t l (𝓝 0))
    (hu : Tendsto u l (𝓝 a)) :
    ∀ᶠ i in l, u i ∈ Icc 0 1 → u i + t i * D a ∈ Icc 0 1 := by
  rcases ha.1.eq_or_lt with h | h
  · simp [← h]
  rcases ha.2.eq_or_lt with h' | h'
  · simp [h', D.map_one_eq_zero]
  have hlim : Tendsto (fun i ↦ u i + t i * D a) l (𝓝 a) := by
    simpa only [zero_mul, add_zero] using hu.add (ht.mul_const (D a))
  exact (hlim.eventually_mem (Icc_mem_nhds h h')).mono fun _ hi _ ↦ hi

private theorem mem_cubeFace_of_corrected_params {a b u y t : ℝ}
    (hv : IsAlgebraic ℚ v) (hw : IsAlgebraic ℚ w)
    (hu : u + t * D a ∈ Icc 0 1) (hy : y + t * D b ∈ Icc 0 1) :
    p - t • complexDeriv D p + u • v + y • w + t • complexDeriv D (p + a • v + b • w) ∈
      cubeFace p v w := by
  refine ⟨_, _, hu, hy, ?_⟩
  rw [complexDeriv_add_smul D _ _ hw, complexDeriv_add_smul D _ _ hv, smul_add,
    smul_add, smul_smul, smul_smul, add_smul, add_smul]
  abel

/-- The same finite collection of words covers the translated face at the smaller radius. -/
theorem eventually_cubeFace_cover (W : Finset (List Letter))
    (h : ∀ x ∈ cubeFace p v w, ∃ A ∈ W, (∀ z, globalWord n A z = z + d) ∧ WordValid n R A x x)
    (hn : 0 < n) (hR : 0 < R) (hv : IsAlgebraic ℚ v) (hw : IsAlgebraic ℚ w)
    (D : Derivation ℚ ℝ ℝ) (hD : D R = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ cubeFace (p - t • complexDeriv D p) v w,
      ∃ A ∈ W, (∀ z, globalWord n A z = z + d) ∧ WordValid n (R - t / 2) A x x := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let q (i : ℝ × ℝ × ℝ) := p - i.1 • complexDeriv D p + i.2.1 • v + i.2.2 • w
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  -- Keep the square membership as a hypothesis so we can work in full neighborhoods.
  have hnear : ∀ᶠ i in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝ˢ K, i.2 ∈ K →
      ∃ A ∈ W, (∀ z, globalWord n A z = z + d) ∧ WordValid n (R - i.1 / 2) A (q i) (q i) := by
    apply hK.mem_prod_nhdsSet_of_forall
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (a, b)
    let x := p + a • v + b • w
    have ht : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) := tendsto_fst
    have ht₀ := ht.mono_right nhdsWithin_le_nhds
    have hy : Tendsto Prod.snd l (𝓝 (a, b)) := tendsto_snd
    have hq : Tendsto q l (𝓝 x) := by
      have hcont : Continuous q := by
        dsimp only [q]
        fun_prop
      simpa only [q, x, Function.comp_def, zero_smul, sub_zero] using
        (hcont.tendsto (0, a, b)).comp (ht₀.prodMk_nhds hy)
    -- Transfer every word at once, before choosing one at the corrected point.
    have hvalid : ∀ᶠ i in l, ∀ A ∈ W,
        WordValid n R A (q i + i.1 • complexDeriv D x) (q i + i.1 • complexDeriv D x) →
          WordValid n (R - i.1 / 2) A (q i) (q i) :=
      (eventually_all_finset W).2 fun A _ ↦ eventually_wordValid_descent hn hR hD ht hq A
    filter_upwards [hvalid, eventually_add_mul_deriv_mem_Icc D ha ht₀ hy.fst_nhds,
      eventually_add_mul_deriv_mem_Icc D hb ht₀ hy.snd_nhds] with i hi ha' hb' hiK
    have hmem : q i + i.1 • complexDeriv D x ∈ cubeFace p v w :=
      mem_cubeFace_of_corrected_params hv hw (ha' hiK.1) (hb' hiK.2)
    obtain ⟨A, hA, hglob, hval⟩ := h _ hmem
    exact ⟨A, hA, hglob, hi A hA hval⟩
  filter_upwards [hnear.curry] with t ht
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ht.self_of_nhdsSet (a, b) ⟨ha, hb⟩ ⟨ha, hb⟩

/-- A finite word cover of a face with algebraic sides persists at smaller radii
after translating its seed by the prescribed derivation. -/
theorem HasWordCover.eventually_cubeFace (h : HasWordCover n R M (cubeFace p v w) d)
    (hn : 0 < n) (hR : 0 < R) (hv : IsAlgebraic ℚ v) (hw : IsAlgebraic ℚ w)
    (D : Derivation ℚ ℝ ℝ) (hD : D R = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      HasWordCover n (R - t / 2) M (cubeFace (p - t • complexDeriv D p) v w) d := by
  obtain ⟨W, hW, hcov⟩ := h
  exact (eventually_cubeFace_cover W hcov hn hR hv hw D hD).mono fun _ ht ↦ ⟨W, hW, ht⟩

/-- The three faces descend together, with the displacements and word bound fixed. -/
theorem SplitCube.eventually_descent (h : SplitCube n R M p v w d)
    (D : Derivation ℚ ℝ ℝ) (hD : D R = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), SplitCube n (R - t / 2) M (p - t • complexDeriv D p) v w d := by
  have hn : 0 < n := Nat.pos_of_ne_zero (order_ne_zero_of_nonempty
    ⟨R, infinite_GG_of_infinite_orbit h.infinite_orbit⟩)
  have hR := zero_lt_one.trans (one_lt_of_infinite h.infinite_orbit)
  have hv := h.face_v.isAlgebraic ⟨p, self_mem_cubeFace _ _ _⟩
  have hw := h.face_w.isAlgebraic ⟨p, self_mem_cubeFace _ _ _⟩
  have hd := h.face_d.isAlgebraic ⟨p, self_mem_cubeFace _ _ _⟩
  filter_upwards [h.face_v.eventually_cubeFace hn hR hw hd D hD,
    h.face_w.eventually_cubeFace hn hR hv hd D hD,
    h.face_d.eventually_cubeFace hn hR hv hw D hD] with t h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃, h.exists_smul_add_smul, h.nat_smul_ne⟩

/-- A split cube at the critical radius forces the radius to be algebraic. -/
theorem SplitCube.isAlgebraic_criticalRadius (h : SplitCube n (criticalRadius n) M p v w d) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra hR
  obtain ⟨D, hD⟩ := exists_real_derivation hR
  obtain ⟨t, ht, hc⟩ := (eventually_mem_nhdsWithin.and (h.eventually_descent D hD)).exists
  have hlt := sub_lt_self (criticalRadius n) (half_pos (show 0 < t from ht))
  exact hlt.not_ge (criticalRadius_le (infinite_GG_of_infinite_orbit hc.infinite_orbit))

/-- Existence of a split cube at the critical radius suffices for algebraicity,
regardless of the width bound. -/
theorem HasSplitCube.isAlgebraic_criticalRadius {ε : ℝ}
    (h : HasSplitCube n (criticalRadius n) M ε) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨_, _, _, _, _, hc⟩ := h
  exact hc.isAlgebraic_criticalRadius

end TDCSG.Family

end
