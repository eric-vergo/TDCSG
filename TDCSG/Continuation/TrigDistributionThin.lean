/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TrigDistributionBasic

/-!
# Small neighborhoods of a level set

If one frequency occurs just once and its coefficient is nonzero, arbitrarily
small sublevels have arbitrarily small upper density. The proof compares many
translates. Each pairwise overlap is controlled by a sum with one fewer term.
For a squared modulus the difference of the highest and lowest frequencies
occurs just once.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace TDCSG.Continuation.TrigDistribution

open scoped ComplexConjugate

private theorem packing {N : ℕ} {J : Set ℝ} (hJ : volume J ≠ ⊤) {E : Fin N → Set ℝ}
    (hE : ∀ i, E i ⊆ J) (hm : ∀ i, MeasurableSet (E i)) {v b : ℝ}
    (hv : ∀ i, volume.real (E i) = v) (hb : 0 ≤ b)
    (hp : ∀ i j, i ≠ j → volume.real (E i ∩ E j) ≤ b) :
    N * v ≤ volume.real J + N * (N * b) := by
  let S (i : Fin N) := Finset.univ.erase i
  let U (i : Fin N) := ⋃ j ∈ S i, E j
  let F (i : Fin N) := E i \ U i
  have hU (i : Fin N) : MeasurableSet (U i) :=
    MeasurableSet.biUnion (S i).countable_toSet fun j _ ↦ hm j
  have hF (i : Fin N) : F i ⊆ J := sdiff_subset.trans (hE i)
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro i j hij
    exact disjoint_left.mpr fun t hi hj ↦ hi.2 (mem_iUnion₂.mpr ⟨j, by simp [S, hij.symm], hj.1⟩)
  have hi (i : Fin N) : volume.real (E i ∩ U i) ≤ N * b := by
    rw [show E i ∩ U i = ⋃ j ∈ S i, E i ∩ E j by simp [U, inter_iUnion]]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ b (fun j hj ↦ hp i j
      (Finset.mem_erase.mp hj).1.symm)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show (S i).card ≤ N by simpa using (S i).card_le_univ)) hb
  calc
    _ = ∑ i : Fin N, volume.real (E i) := by simp [hv]
    _ ≤ ∑ i : Fin N, (volume.real (F i) + N * b) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← measureReal_inter_add_sdiff (hU i) (measure_ne_top_of_subset (hE i) hJ), add_comm]
      exact add_le_add le_rfl (hi i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← measureReal_iUnion_fintype hd
        (fun i ↦ (hm i).diff (hU i)) (fun i ↦ measure_ne_top_of_subset (hF i) hJ)]
      simpa using add_le_add_left (measureReal_mono (iUnion_subset hF) hJ) ((N : ℝ) * (N * b))

private def Thin (f : ℝ → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ L in atTop, frac f δ L ≤ ε

private def diff (f : ℝ → ℂ) (y s r t : ℝ) :=
  f (t + s) * wave y r - f (t + r) * wave y s

private theorem thin_of_diff {f : ℝ → ℂ} (hf : Continuous f) (y : ℝ)
    (h : ∀ N : ℕ, 0 < N → ∃ s : Fin N → ℝ, ∀ i j, i ≠ j → Thin (diff f y (s i) (s j))) :
    Thin f := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) hN
  obtain ⟨s, hs⟩ := h N (by exact_mod_cast hN')
  let b := ε / (4 * N)
  have hb : 0 < b := by unfold b; positivity
  have hδ : Tendsto (fun δ : ℝ ↦ 2 * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2 : ℝ)
    · filter_upwards [eventually_mem_nhdsWithin] with δ hδ using mul_pos (by norm_num) hδ
  have hL : Tendsto (fun L : ℝ ↦ 2 * L) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hp : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ L in atTop, ∀ i j : Fin N, i ≠ j →
      frac (diff f y (s i) (s j)) (2 * δ) (2 * L) ≤ b := by
    simp only [eventually_all]
    intro i j hij
    exact (hδ.eventually (hs i j hij b hb)).mono fun _ ht ↦ hL.eventually ht
  filter_upwards [hp] with δ hd
  have hs' : ∀ᶠ L in atTop, ∀ i, |s i| ≤ L := eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  filter_upwards [hd, hs', eventually_gt_atTop (0 : ℝ)] with L hp' hsL hL'
  let J := Icc (-(2 * L)) (2 * L)
  let U := {t ∈ Icc (-L) L | ‖f t‖ < δ}
  let E (i : Fin N) := (fun t ↦ t + s i) ⁻¹' U
  have hE (i : Fin N) : E i ⊆ J := by
    rintro t ⟨⟨hlt, hrt⟩, _⟩
    obtain ⟨hl, hr⟩ := abs_le.mp (hsL i)
    exact ⟨by linarith, by linarith⟩
  have hm (i : Fin N) : MeasurableSet (E i) :=
    (measurableSet_Icc.inter (isOpen_lt hf.norm continuous_const).measurableSet).preimage
      (measurable_id.add_const _)
  have hv (i : Fin N) : volume.real (E i) = volume.real U := by
    simp only [measureReal_def, E, measure_preimage_add_right]
  have hpair (i j : Fin N) (hij : i ≠ j) :
      volume.real (E i ∩ E j) ≤ b * (2 * (2 * L)) := by
    refine le_trans ?_ ((div_le_iff₀ (by positivity : 0 < 2 * (2 * L))).mp (hp' i j hij))
    refine measureReal_mono ?_ (measure_ne_top_of_subset (fun t ht ↦ ht.1) measure_Icc_lt_top.ne)
    rintro t ⟨hi, hj⟩
    refine ⟨hE i hi, lt_of_le_of_lt (norm_sub_le _ _) ?_⟩
    rw [norm_mul, norm_mul, norm_wave, norm_wave, mul_one, mul_one, two_mul]
    exact add_lt_add hi.2 hj.2
  have hpack := packing measure_Icc_lt_top.ne hE hm hv (by positivity) hpair
  rw [volume_window (by positivity : 0 < 2 * L)] at hpack
  apply (div_le_iff₀ (by positivity : 0 < 2 * L)).mpr
  refine le_of_mul_le_mul_left (hpack.trans ?_) hN'
  have hb' : N * b = ε / 4 := by unfold b; field_simp
  rw [← mul_assoc (N : ℝ) b, hb']
  have hNε := (div_lt_iff₀ hε).mp hN
  nlinarith [mul_lt_mul_of_pos_right hNε hL']

private theorem separating_shifts {x y : ℝ} (hne : x ≠ y) {N : ℕ} (hN : 0 < N) :
    ∃ s : Fin N → ℝ, ∀ i j, i ≠ j →
      wave x (s i) * wave y (s j) - wave x (s j) * wave y (s i) ≠ 0 := by
  let θ (i : Fin N) := (i.val : ℝ) / N
  let s (i : Fin N) := θ i / (x - y)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hθ (i : Fin N) : θ i ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold θ; positivity, (div_le_one hN').mpr (by exact_mod_cast i.isLt.le)⟩
  have hi : Function.Injective (fun i ↦ wave (x - y) (s i)) := by
    intro i j hij
    simp only [wave, s, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)] at hij
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by simpa using (show -Real.pi < θ i by linarith [(hθ i).1, Real.pi_pos]))
      (by simpa using (show θ i ≤ Real.pi by linarith [(hθ i).2, Real.two_le_pi]))
      (by simpa using (show -Real.pi < θ j by linarith [(hθ j).1, Real.pi_pos]))
      (by simpa using (show θ j ≤ Real.pi by linarith [(hθ j).2, Real.two_le_pi])) hij
    have he := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h)
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ hN'.ne').mp he)
  refine ⟨s, fun i j hij ↦ ?_⟩
  have he (t : ℝ) : wave x t = wave (x - y) t * wave y t := by
    rw [← wave_add, sub_add_cancel]
  have hw (i : Fin N) : wave y (s i) ≠ 0 := Complex.exp_ne_zero _
  convert mul_ne_zero (sub_ne_zero.mpr (hi.ne hij)) (mul_ne_zero (hw i) (hw j)) using 1
  rw [he, he]
  ring

private theorem thin_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (w : ι → ℝ)
    {x : ℝ} {b : ℂ} (hb : b ≠ 0) (hw : ∀ i ∈ s, x ≠ w i) :
    Thin (fun t ↦ b * wave x t + ∑ i ∈ s, a i * wave (w i) t) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    intro ε hε
    filter_upwards [eventually_lt_nhds (norm_pos_iff.mpr hb) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))] with δ hd
    exact Eventually.of_forall fun L ↦ by simp [frac, not_lt.mpr hd.le, hε.le]
  | @insert k s hk ih =>
    refine thin_of_diff (by fun_prop) (w k) fun N hN ↦ ?_
    obtain ⟨r, hr⟩ := separating_shifts (hw k (Finset.mem_insert_self _ _)) hN
    refine ⟨r, fun i j hij ↦ ?_⟩
    let f (z : ℝ) := wave z (r i) * wave (w k) (r j) - wave z (r j) * wave (w k) (r i)
    have hf : f x ≠ 0 := hr i j hij
    have hz : f (w k) = 0 := sub_eq_zero.mpr (mul_comm _ _)
    have h := ih (fun l ↦ a l * f (w l)) (mul_ne_zero hb hf)
      (fun l hl ↦ hw l (Finset.mem_insert_of_mem hl))
    convert h using 1
    funext t
    simp only [diff, Finset.sum_insert hk, wave_add_time, add_mul, Finset.sum_mul]
    have he (a : ℂ) (z : ℝ) : a * f z * wave z t =
        a * (wave z t * wave z (r i)) * wave (w k) (r j) -
        a * (wave z t * wave z (r j)) * wave (w k) (r i) := by unfold f; ring
    have hzero := he (a k) (w k)
    rw [hz, mul_zero, zero_mul] at hzero
    simp_rw [he, Finset.sum_sub_distrib]
    linear_combination -hzero

theorem conj_wave (x t : ℝ) : conj (wave x t) = wave (-x) t := by
  simp [wave, ← Complex.exp_conj]

variable {n : ℕ}

theorem norm_sq_poly (a : Fin n → ℂ) (w : Fin n → ℝ) (t : ℝ) :
    ((‖poly a w t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (a i * conj (a j)) * wave (w i - w j) t := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [poly, map_sum, map_mul, conj_wave, Finset.sum_mul, Finset.mul_sum,
    sub_eq_add_neg, wave_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- The boundary strip in squared norm has vanishing upper density with its width. -/
theorem shell (hn : 0 < n) {a : Fin (n + 1) → ℂ} {w : Fin (n + 1) → ℝ}
    (ha : ∀ i, a i ≠ 0) (hw : Function.Injective w) (u : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ L in atTop,
      frac (fun t ↦ ((‖poly a w t‖ ^ 2 - u ^ 2 : ℝ) : ℂ)) δ L ≤ ε := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hij : w i ≠ w j := by
    intro he
    have h (k : Fin (n + 1)) : k = i := hw (le_antisymm (hi k (Finset.mem_univ k))
      (he.symm ▸ hj k (Finset.mem_univ k)))
    have h' := (h 0).trans (h ⟨n, by omega⟩).symm
    exact hn.ne (congrArg Fin.val h')
  let k := some (i, j)
  let W : Option (Fin (n + 1) × Fin (n + 1)) → ℝ
    | none => 0
    | some (p, q) => w p - w q
  let A : Option (Fin (n + 1) × Fin (n + 1)) → ℂ
    | none => -((u ^ 2 : ℝ) : ℂ)
    | some (p, q) => a p * conj (a q)
  have hA : A k ≠ 0 := mul_ne_zero (ha i) (by simpa using ha j)
  have hW : ∀ l ∈ Finset.univ.erase k, W k ≠ W l := by
    rintro (_ | ⟨p, q⟩) hl
    · exact sub_ne_zero.mpr hij
    · change w i - w j ≠ w p - w q
      intro he
      have h₁ := hi p (Finset.mem_univ p)
      have h₂ := hj q (Finset.mem_univ q)
      have hp : p = i := hw (by linarith)
      have hq : q = j := hw (by linarith)
      exact (Finset.mem_erase.mp hl).1 (by rw [hp, hq])
  have hs := thin_sum (Finset.univ.erase k) A W hA hW ε hε
  have he : (fun t ↦ ((‖poly a w t‖ ^ 2 - u ^ 2 : ℝ) : ℂ)) =
      fun t ↦ A k * wave (W k) t + ∑ l ∈ Finset.univ.erase k, A l * wave (W l) t := by
    funext t
    rw [Complex.ofReal_sub, norm_sq_poly,
      Finset.add_sum_erase _ (fun l ↦ A l * wave (W l) t) (Finset.mem_univ k),
      Fintype.sum_option, Fintype.sum_prod_type]
    simp [A, W, sub_eq_add_neg, add_comm]
  rw [he]
  exact hs

end TDCSG.Continuation.TrigDistribution
