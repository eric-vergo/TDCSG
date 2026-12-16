/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.FiniteSwitchOrbit

/-! # A sharp radius for finite switch menus at zero -/

@[expose] public section

open Set TDCSG.Five TDCSG.Walls.SwitchTable

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

variable {m : ℕ} {r : ℝ}

/-- The first twenty-six routes choose one site per slope in the right half-plane. -/
def direction (i : Fin 26) : Cyc := representatives.get ⟨i.val, by
  rw [show representatives.length = 35 by decide]
  omega⟩

theorem direction_mem (i : Fin 26) :
    (direction i).embed ∈ orbit 5 5 radius radius 0 :=
  mem_of_representative (List.get_mem _ _)

theorem direction_right (i : Fin 26) : 0 < (direction i).embed.re := by
  apply right_of_check
  revert i
  decide +kernel

theorem direction_slopes :
    StrictMono fun i ↦ (direction i).embed.im / (direction i).embed.re := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ slope_lt (direction_right _) (direction_right _) ?_
  revert i
  decide +kernel

/-- A fixed physical list for each width. -/
noncomputable def plate (h : m ≤ 13) (i : Fin (2 * m)) : ℂ :=
  (direction (i.castLE (by omega))).embed

/-- Every double occurrence walk at these widths uses exactly the same sites up
to labelling. The order of switches can be chosen after the sites. -/
theorem menu (hm : 0 < m) (h : m ≤ 13) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    (∀ x, antipodal e v (plate h) x ∈ orbit 5 5 radius radius 0) ∧
      StableTable (antipodal e v (plate h)) (fun i ↦ walk e v i.val) := by
  refine ⟨fun x ↦ ?_, stable_antipodal hm e v (fun _ ↦ direction_right _)
    (direction_slopes.comp (Fin.strictMono_castLE (by omega)))⟩
  unfold antipodal
  split
  · exact direction_mem _
  · exact neg_mem (direction_mem _)

private theorem site_count {z : Fin m × Site → ℂ} (hi : Function.Injective z)
    (hz : ∀ x, z x ∈ orbit 5 5 r r 0) : ((m * 4 : ℕ) : ℕ∞) ≤ (orbit 5 5 r r 0).encard := by
  have h : (range z).encard ≤ (orbit 5 5 r r 0).encard :=
    encard_mono (range_subset_iff.mpr hz)
  rw [hi.encard_range, ENat.card_eq_coe_fintype_card] at h
  simpa [Site] using h

theorem necessary (hm : 3 ≤ m) {z : Fin m × Site → ℂ}
    (hi : Function.Injective z) (hz : ∀ x, z x ∈ orbit 5 5 r r 0) : radius ≤ r := by
  by_contra! h
  have hu : ((m * 4 : ℕ) : ℕ∞) ≤ ((9 : ℕ) : ℕ∞) :=
    (site_count hi hz).trans (by simpa using below h)
  have := ENat.natCast_le_natCast.mp hu
  omega

/-- Exact threshold for every prescribed walk, including repeated rows. -/
theorem menu_iff (hm : 3 ≤ m) (h : m ≤ 13) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    (∃ z, (∀ x, z x ∈ orbit 5 5 r r 0) ∧ StableTable z (fun i ↦ walk e v i.val)) ↔
      radius ≤ r := by
  constructor
  · rintro ⟨_, hz, ht⟩
    exact necessary hm ht.at_center.1 hz
  · intro hr
    obtain ⟨hz, ht⟩ := menu (by omega) h e v
    exact ⟨_, fun x ↦ orbit_mono 5 5 hr hr 0 (hz x), ht⟩

/-- Site supply alone allows seventeen copies at the switch. -/
theorem sites_at_iff :
    (∃ z : Fin m × Site → ℂ, Function.Injective z ∧ ∀ x, z x ∈ orbit 5 5 radius radius 0) ↔
      m ≤ 17 := by
  constructor
  · rintro ⟨_, hi, hz⟩
    have h : ((m * 4 : ℕ) : ℕ∞) ≤ ((71 : ℕ) : ℕ∞) := by
      simpa [at_switch] using site_count hi hz
    have := ENat.natCast_le_natCast.mp h
    omega
  · intro hm
    let := finite.fintype
    have hc : Fintype.card (orbit 5 5 radius radius 0) = 71 := by
      have he := at_switch
      rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card] at he
      exact_mod_cast he
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m × Site) ≤ Fintype.card (orbit 5 5 radius radius 0) by
        simp [Site, hc]; omega)
    exact ⟨fun x ↦ f x, Subtype.val_injective.comp f.injective, fun x ↦ (f x).property⟩

/-- Sharp threshold for distinct labelled sites without a menu constraint. -/
theorem sites_iff (hm : 3 ≤ m) (h : m ≤ 17) :
    (∃ z : Fin m × Site → ℂ, Function.Injective z ∧ ∀ x, z x ∈ orbit 5 5 r r 0) ↔
      radius ≤ r := by
  constructor
  · rintro ⟨_, hi, hz⟩
    exact necessary hm hi hz
  · intro hr
    obtain ⟨z, hi, hz⟩ := sites_at_iff.mpr h
    exact ⟨z, hi, fun x ↦ orbit_mono 5 5 hr hr 0 (hz x)⟩

/-! ## The restriction imposed by centered strict witnesses -/

open scoped goldenRatio

private def realNonpos (x : Cyc) : Bool :=
  nonnegCheck (x.c1 - 2 * x.c0) (x.c2 + x.c3 - x.c1)

private def realCheck (x : Cyc) : Bool := x.c1 == 0 && x.c2 == x.c3

private theorem covers :
    (symmetric representatives).all (fun x ↦ realNonpos x ||
      (List.finRange 26).any (fun i ↦ realCheck (x.conj.mul (direction i)))) = true := by
  decide +kernel

/-- The list exhausts the slopes of all points in the open right half-plane. -/
theorem slope_mem {z : ℂ} (hz : z ∈ orbit 5 5 radius radius 0) (hp : 0 < z.re) :
    ∃ i, z.im / z.re = (direction i).embed.im / (direction i).embed.re := by
  rw [orbit_eq] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp covers x (List.mem_toFinset.mp hx))
    with h | h
  · have hn := nonneg_of_nonnegCheck h
    push_cast at hn
    simp only [Cyc.embed, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, re_zeta, re_zeta_sq, re_zeta_pow_three] at hp
    linarith
  · obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
    have hreal (y : Cyc) (hy : realCheck y = true) : y.embed.im = 0 := by
      simp only [realCheck, Bool.and_eq_true, beq_iff_eq] at hy
      simp [Cyc.embed, hy.1, hy.2, ← conj_zeta_sq, -map_pow]
    have hdet := hreal _ hi
    rw [Cyc.embed_mul, Cyc.embed_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hdet
    exact ⟨i, (div_eq_div_iff hp.ne' (direction_right i).ne').mpr (by linarith)⟩

private noncomputable def linear (a b : ℝ) (x : ℂ) := x.re * a + x.im * b

private noncomputable def code (a b : ℝ) : Fin 27 :=
  let p := fun i ↦ a + (direction i).embed.im / (direction i).embed.re * b < 0
  ⟨(Finset.univ.filter p).card, by
    have h := Finset.card_filter_le Finset.univ p
    rw [Finset.card_fin] at h
    omega⟩

private theorem negative_iff {x : ℂ} (hx : 0 < x.re) {i : Fin 26}
    (hi : x.im / x.re = (direction i).embed.im / (direction i).embed.re)
    (a b : ℝ) (hb : 0 ≤ b) : linear a b x < 0 ↔ i.val < (code a b).val := by
  unfold code
  dsimp only
  rw [Fin.lt_card_filter_univ_iff_apply_of_imp _ (fun j k h hj ↦
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right
      (direction_slopes.monotone h) hb) _) hj)]
  rw [← hi, ← mul_lt_mul_iff_right₀ hx]
  field_simp
  unfold linear
  constructor <;> intro <;> linarith

private theorem same_side {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (he : code a b = code c d)
    {x : ℂ} (hx : x ∈ orbit 5 5 radius radius 0) (h₁ : linear a b x ≠ 0) (h₂ : linear c d x ≠ 0) :
    linear a b x < 0 ↔ linear c d x < 0 := by
  rcases lt_trichotomy 0 x.re with hp | hp | hp
  · obtain ⟨i, hi⟩ := slope_mem hx hp
    rw [negative_iff hp hi a b hb, negative_iff hp hi c d hd, he]
  · simp only [linear, ← hp, zero_mul, zero_add] at h₁ h₂ ⊢
    have hn (t : ℝ) (ht : 0 ≤ t) (he : x.im * t ≠ 0) : x.im * t < 0 ↔ x.im < 0 := by
      have hp := ht.lt_of_ne (by rintro rfl; simp at he)
      simpa only [zero_mul] using (show x.im * t < 0 * t ↔ x.im < 0 from mul_lt_mul_iff_left₀ hp)
    rw [hn _ hb h₁, hn _ hd h₂]
  · have hn : 0 < (-x).re := neg_pos.mpr hp
    obtain ⟨i, hi⟩ := slope_mem (neg_mem hx) hn
    have h : linear a b (-x) < 0 ↔ linear c d (-x) < 0 := by
      rw [negative_iff hn hi a b hb, negative_iff hn hi c d hd, he]
    have hneg (s t) : linear s t (-x) = -linear s t x := by simp [linear, add_comm]
    rw [hneg, hneg, neg_lt_zero, neg_lt_zero] at h
    exact ⟨fun h₃ ↦ (lt_of_le_of_ne (not_lt.mp (mt h.mpr (not_lt.mpr h₃.le))) h₂),
      fun h₃ ↦ (lt_of_le_of_ne (not_lt.mp (mt h.mp (not_lt.mpr h₃.le))) h₁)⟩

private theorem normalize {z : Fin m × Site → ℂ} {θ : ℝ} {v w : Word m}
    (h : StrictCut z θ 0 v w) :
    ∃ a b : ℝ, 0 ≤ b ∧ ∃ u, ∀ x, linear a b (z x) ≠ 0 ∧
      (linear a b (z x) < 0 ↔ x ∈ oriented v u) := by
  have hc (x : Fin m × Site) : x ∈ oriented v (fun j ↦ !(w j)) ↔ x ∉ oriented v w := by
    obtain ⟨j, s, t⟩ := x
    rw [mem_oriented, mem_oriented]
    cases s <;> cases t <;> cases w j <;> cases v j <;> decide
  rcases le_total 0 (Real.sin θ) with hb | hb
  · refine ⟨Real.cos θ, _, hb, fun j ↦ !(w j), fun x ↦ ?_⟩
    change proj θ (z x) ≠ 0 ∧ (proj θ (z x) < 0 ↔ _)
    rw [hc]
    by_cases hx : x ∈ oriented v w
    · exact ⟨((h x).1 hx).ne', fun he ↦ ((h x).1 hx).not_gt he |>.elim,
        fun he ↦ (he hx).elim⟩
    · exact ⟨((h x).2 hx).ne, fun _ ↦ hx, (h x).2⟩
  · refine ⟨-Real.cos θ, -Real.sin θ, neg_nonneg.mpr hb, w, fun x ↦ ?_⟩
    rw [show linear (-Real.cos θ) (-Real.sin θ) (z x) = -proj θ (z x) by
      simp [linear, proj, add_comm], neg_ne_zero, neg_lt_zero]
    by_cases hx : x ∈ oriented v w
    · exact ⟨((h x).1 hx).ne', fun _ ↦ hx, (h x).1⟩
    · exact ⟨((h x).2 hx).ne, fun he ↦ (((h x).2 hx).not_gt he).elim,
        fun he ↦ (hx he).elim⟩

/-- A strict line through zero uses one of at most twenty-seven unoriented
sign patterns, even if the sites were chosen without antipodal pairing. -/
theorem centered_bound {z : Fin m × Site → ℂ} (hz : ∀ x, z x ∈ orbit 5 5 radius radius 0)
    {n : ℕ} {T : Fin n → Word m} (hi : Function.Injective T)
    (ht : ∀ i, ∃ θ b, StrictCut z θ 0 (T i) b) : n ≤ 27 := by
  choose θ b hb using ht
  choose a d hd u hu using fun i ↦ normalize (hb i)
  have hinj : Function.Injective fun i ↦ code (a i) (d i) := by
    intro i j he
    have hor : oriented (T i) (u i) = oriented (T j) (u j) := by
      ext x
      rw [← (hu i x).2, ← (hu j x).2]
      exact same_side (hd i) (hd j) he (hz x) (hu i x).1 (hu j x).1
    exact hi (congrArg Prod.fst (oriented_injective (a₁ := (T i, u i)) (a₂ := (T j, u j)) hor))
  simpa using Fintype.card_le_of_injective _ hinj

theorem stable_bound {z : Fin m × Site → ℂ} (hz : ∀ x, z x ∈ orbit 5 5 radius radius 0)
    {T : Fin (2 * m) → Word m} (hi : Function.Injective T) (ht : StableTable z T) : m ≤ 13 := by
  obtain ⟨_, _, hu, _, hw⟩ := ht
  have := centered_bound hz hi fun i ↦ by
    obtain ⟨θ, b, hb⟩ := hw i
    exact ⟨θ, b, hb _ hu⟩
  omega

/-- Flip all coordinates in order, then repeat in the same order. -/
def twice (m : ℕ) : Fin m × Bool ≃ Fin (2 * m) :=
  ((Equiv.prodComm _ _).trans (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _))).trans
    finProdFinEquiv

theorem twice_walk (i : Fin (2 * m)) :
    walk (twice m) (fun _ ↦ false) i.val = Tiling.PatternSynthesis.row i := by
  funext j
  have hf : (twice m (j, false)).val = j.val := by
    change j.val + m * 0 = _
    simp
  have ht : (twice m (j, true)).val = j.val + m := by
    change j.val + m * 1 = _
    simp
  simp only [walk, hf, ht, Tiling.PatternSynthesis.row]
  by_cases hj : j.val < i.val
  · by_cases h : i.val ≤ j.val + m
    · simp [hj, h, not_lt.mpr h]
    · simp [hj, h, lt_of_not_ge h]
  · simp [hj, show ¬ j.val + m < i.val by omega]

/-- At the switch exactly thirteen copies are possible for arbitrary stable
walks. The upper bound uses the centered witnesses required by `StableTable`. -/
theorem all_walks_iff (hm : 0 < m) :
    (∀ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
      ∃ z, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
        StableTable z (fun i ↦ walk e v i.val)) ↔ m ≤ 13 := by
  constructor
  · intro h
    obtain ⟨z, hz, ht⟩ := h (twice m) (fun _ ↦ false)
    simp only [twice_walk] at ht
    exact stable_bound hz (Tiling.PatternSynthesis.row_injective m) ht
  · intro h e v
    exact ⟨_, menu hm h e v⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch
