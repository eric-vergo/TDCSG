/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TDCSG.CriticalRadius.ProjectionHeightPaths
import TDCSG.Smoothing.Circle

/-!
# Hausdorff measure from a colored sequence of sites

A lower bound on return times in each color gives a lower bound on the
cost of any finite cover. Even after deleting countably many circles we
retain the same Hausdorff measure bound, provided the short same-color
displacements are cyclotomic integers of bounded conjugates.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Polynomial
open scoped Topology ENNReal

namespace TDCSG.CriticalRadius.OrbitDimension

/-- Reciprocal of the number of pairs of embeddings other than the physical pair. -/
noncomputable def exponent (N : ℕ) : ℝ := ((↑(N.totient / 2 - 1) : ℝ))⁻¹

/-- The only arithmetic datum needed on the sequence is the displacement
between two sites of the same color. -/
structure Colored (N : ℕ) (x u : ℕ → ℂ) : Prop where
  injective : Function.Injective x
  root : ∀ i, u i ^ N = 1
  displacement : ∀ i j, i < j → u i = u j →
    CyclotomicSize N (2 * ((j : ℝ) - i)) (x j - x i)

variable {N : ℕ} {x u : ℕ → ℂ} {V : Set ℂ} {w : ℝ}

/-- A visit of one color to a set of cost `w` blocks further visits of that
color for at least `1 / (2 * w)` steps. Cost zero allows at most one visit. -/
def Spaced (x u : ℕ → ℂ) (V : Set ℂ) (w : ℝ) : Prop :=
  0 ≤ w ∧ ∀ i j, i < j → u i = u j → x i ∈ V → x j ∈ V →
    1 ≤ 2 * ((j : ℝ) - i) * w

theorem Colored.separation (a : Colored N x u) (hN : 3 ≤ N) {i j : ℕ}
    (hij : i < j) (hu : u i = u j) :
    1 ≤ dist (x j) (x i) * (2 * ((j : ℝ) - i)) ^ (N.totient / 2 - 1) := by
  rw [dist_eq_norm]
  exact (a.displacement i j hij hu).one_le_mul_pow hN (sub_ne_zero.mpr (a.injective.ne hij.ne'))

theorem Colored.spaced (a : Colored N x u) (hN : 3 ≤ N) (hd : 1 < N.totient / 2)
    (hb : Bornology.IsBounded V) : Spaced x u V (diam V ^ exponent N) := by
  refine ⟨Real.rpow_nonneg diam_nonneg _, fun i j hij hu hi hj ↦ ?_⟩
  have h : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij.le)
  have he : N.totient / 2 - 1 ≠ 0 := by omega
  apply (pow_le_pow_iff_left₀ (by norm_num)
    (mul_nonneg (by positivity) (Real.rpow_nonneg diam_nonneg _)) he).mp
  rw [one_pow, mul_pow, exponent, Real.rpow_inv_natCast_pow diam_nonneg he, mul_comm]
  exact (a.separation hN hij hu).trans
    (mul_le_mul_of_nonneg_right (dist_le_diam_of_mem hb hj hi) (by positivity))

private theorem card_spaced (h : Spaced x u V w) (q : ℂ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, u i = q ∧ x i ∈ V) (L : ℕ) (hL : ∀ i ∈ S, i ≤ L) :
    (S.card : ℝ) ≤ 1 + 2 * L * w := by
  have hw := h.1
  induction S using Finset.induction_on_max generalizing L with
  | empty => rw [Finset.card_empty, Nat.cast_zero]; positivity
  | insert b S hb ih =>
    have hL' : (b : ℝ) ≤ L := by exact_mod_cast hL b (Finset.mem_insert_self ..)
    have hn : b ∉ S := fun he ↦ (hb _ he).false
    rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [Finset.card_empty, Nat.cast_zero, zero_add, le_add_iff_nonneg_right]; positivity
    have hs' : ∀ i ∈ S, u i = q ∧ x i ∈ V := fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    have ha := S.max'_mem hS
    have hk := hs _ (Finset.mem_insert_self b S)
    have hg := h.2 _ b (hb _ ha) ((hs' _ ha).1.trans hk.1.symm) (hs' _ ha).2 hk.2
    have hi := ih hs' (S.max' hS) (fun i hi ↦ S.le_max' i hi)
    nlinarith [mul_le_mul_of_nonneg_right hL' hw]

open scoped Classical in
/-- Visits among the first `L` vertices. -/
noncomputable def visits (x : ℕ → ℂ) (V : Set ℂ) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun i ↦ x i ∈ V

@[simp] theorem mem_visits {i L : ℕ} : i ∈ visits x V L ↔ i < L ∧ x i ∈ V := by
  classical
  simp [visits]

theorem Colored.count (a : Colored N x u) (hN : N ≠ 0) (h : Spaced x u V w) (L : ℕ) :
    ((visits x V L).card : ℝ) ≤ N * (1 + 2 * L * w) := by
  classical
  let Q := nthRootsFinset N (1 : ℂ)
  let A := fun q ↦ (visits x V L).filter fun i ↦ u i = q
  have hsub : visits x V L ⊆ Q.biUnion A := fun i hi ↦ Finset.mem_biUnion.mpr
    ⟨u i, (mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).mpr (a.root i),
      Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    _ ≤ ∑ q ∈ Q, ((A q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, (1 + 2 * (L : ℝ) * w) := by
      refine Finset.sum_le_sum fun q _ ↦ card_spaced h q (A q) ?_ L ?_
      · intro i hi
        simp only [A, Finset.mem_filter, mem_visits] at hi
        exact ⟨hi.2, hi.1.2⟩
      · intro i hi
        exact (mem_visits.mp (Finset.mem_filter.mp hi).1).1.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, (isPrimitiveRoot_factor hN).card_nthRootsFinset]

/-- Finite covers may use a different return time bound on each member. -/
theorem Colored.cover {ι : Type*} (a : Colored N x u) (hN : N ≠ 0)
    (S : Finset ι) (A : ι → Set ℂ) (w : ι → ℝ) (hs : ∀ i ∈ S, Spaced x u (A i) (w i))
    (hc : range x ⊆ ⋃ i ∈ S, A i) : 1 / (2 * (N : ℝ)) ≤ ∑ i ∈ S, w i := by
  classical
  have hn : 0 < (N : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  by_contra! h
  obtain ⟨L, hL⟩ := exists_nat_gt ((S.card : ℝ) * N / (1 - (∑ i ∈ S, w i) * (2 * N)))
  rw [div_lt_iff₀ (by linarith)] at hL
  have hsub : Finset.range L ⊆ S.biUnion (fun i ↦ visits x (A i) L) := by
    intro j hj
    obtain ⟨i, hi, hji⟩ := mem_iUnion₂.mp (hc (mem_range_self j))
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_visits.mpr ⟨Finset.mem_range.mp hj, hji⟩⟩
  have hle : (L : ℝ) ≤ ∑ i ∈ S, (N : ℝ) * (1 + 2 * L * w i) := by
    refine le_trans (b := ∑ i ∈ S, ((visits x (A i) L).card : ℝ)) ?_
      (Finset.sum_le_sum fun i hi ↦ a.count hN (hs i hi) L)
    have ht := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.card_range] at ht
    exact_mod_cast ht
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hle
  linarith

/-- A continuous zero set meeting every nontrivial cyclotomic integer
translate in a finite set. -/
def Thin (N : ℕ) (V : Set ℂ) : Prop :=
  (∃ g : ℂ → ℝ, Continuous g ∧ ∀ z, z ∈ V ↔ g z = 0) ∧
    ∀ v ≠ 0, ∀ H, CyclotomicSize N H v → {z ∈ V | z + v ∈ V}.Finite

theorem thin_sphere (N : ℕ) (c : ℂ) (r : ℝ) : Thin N (sphere c r) := by
  refine ⟨⟨fun z ↦ dist z c - r, by fun_prop, fun z ↦ mem_sphere.trans sub_eq_zero.symm⟩,
    fun v hv _ _ ↦ ?_⟩
  have hn : c ≠ c - v := fun he ↦ hv (sub_eq_self.mp he.symm)
  refine (Smoothing.sphere_inter_sphere_finite hn r r).subset ?_
  rintro z ⟨hz, hz'⟩
  refine ⟨hz, mem_sphere.mpr ?_⟩
  rw [dist_eq_norm, show z - (c - v) = z + v - c by ring, ← dist_eq_norm]
  exact mem_sphere.mp hz'

/-- Keep the sites with strictly smaller absolute error in the defining
equation than every nontrivial short translate. -/
theorem Colored.avoid (a : Colored N x u) (hN : 3 ≤ N) (ht : Thin N V) (hw : 0 < w) :
    ∃ A : Set ℂ, IsOpen A ∧ Spaced x u A w ∧ (V \ A).Finite := by
  obtain ⟨⟨g, hg, he⟩, hfin⟩ := ht
  let D := {v : ℂ | CyclotomicSize N (1 / w) v} \ {0}
  have hf : D.Finite := (finite_cyclotomicSize hN _).sdiff
  let f := fun z : ℂ ↦ |g z|
  let A := ⋂ v ∈ D, {z | f z < f (z + v)}
  have hA : IsOpen A := hf.isOpen_biInter fun v _ ↦ isOpen_lt (by unfold f; fun_prop)
    (by unfold f; fun_prop)
  refine ⟨A, hA, ⟨hw.le, ?_⟩, ?_⟩
  · intro i j hij hu hi hj
    by_contra! h
    have ht := (a.displacement i j hij hu).mono ((lt_div_iff₀ hw).mpr h).le
    have hne := sub_ne_zero.mpr (a.injective.ne hij.ne')
    have hd : x j - x i ∈ D := ⟨ht, hne⟩
    have hd' : x i - x j ∈ D := by rw [← neg_sub]; exact ⟨ht.neg, neg_ne_zero.mpr hne⟩
    have h₁ : f (x i) < f (x i + (x j - x i)) := mem_iInter₂.mp hi _ hd
    have h₂ : f (x j) < f (x j + (x i - x j)) := mem_iInter₂.mp hj _ hd'
    rw [add_sub_cancel] at h₁ h₂
    exact h₁.not_ge h₂.le
  · refine (hf.biUnion fun v hv ↦ hfin v hv.2 _ hv.1).subset ?_
    rintro z ⟨hz, hz'⟩
    by_contra h
    apply hz'
    refine mem_iInter₂.mpr fun v hv ↦ ?_
    have hn : g (z + v) ≠ 0 := fun h' ↦ h
      (mem_iUnion₂.mpr ⟨v, hv, hz, (he _).mpr h'⟩)
    change |g z| < |g (z + v)|
    rw [(he z).mp hz, abs_zero]
    exact abs_pos.mpr hn

private theorem open_enlargement {s : ℝ} (hs : 0 < s) (hb : Bornology.IsBounded V)
    {ε : ℝ} (hε : 0 < ε) : ∃ W, V ⊆ W ∧ IsOpen W ∧ Bornology.IsBounded W ∧
      diam W ^ s ≤ diam V ^ s + ε := by
  have hc : Continuous (fun δ : ℝ ↦ (diam V + 2 * δ) ^ s) :=
    (continuous_const.add (continuous_const.mul continuous_id)).rpow_const fun _ ↦ .inr hs.le
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, (diam V + 2 * δ) ^ s < diam V ^ s + ε :=
    (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by simpa))
  obtain ⟨δ, hδ, hd⟩ := (ht.and self_mem_nhdsWithin).exists
  refine ⟨thickening δ V, self_subset_thickening hd _, isOpen_thickening, hb.thickening, ?_⟩
  exact (Real.rpow_le_rpow diam_nonneg (diam_thickening_le _ (le_of_lt hd)) hs.le).trans hδ.le

private theorem open_cover_of_lt {s b : ℝ} (hs : 0 < s) (h : μH[s] V < ENNReal.ofReal b) :
    ∃ W : ℕ → Set ℂ, V ⊆ ⋃ i, W i ∧ (∀ i, IsOpen (W i)) ∧
      (∀ i, Bornology.IsBounded (W i)) ∧ ∀ S : Finset ℕ, ∑ i ∈ S, diam (W i) ^ s < b := by
  rw [Measure.hausdorffMeasure_apply] at h
  obtain ⟨A, hA, hd, hc⟩ := by
    simpa only [iInf_lt_iff] using (le_iSup₂ (1 : ℝ≥0∞) zero_lt_one).trans_lt h
  have hcost : (∑' i, ediam (A i) ^ s) < ENNReal.ofReal b := by
    refine lt_of_le_of_lt (tsum_le_tsum fun i ↦ ?_) hc
    rcases (A i).eq_empty_or_nonempty with he | hne
    · simp [he, hs]
    · exact le_iSup (fun _ : (A i).Nonempty ↦ ediam (A i) ^ s) hne
  let H := ∑' i, ediam (A i) ^ s
  have htop : H ≠ ∞ := hcost.ne_top
  have hlt : H.toReal < b := lt_of_not_ge fun he ↦
    hcost.not_ge ((ENNReal.ofReal_le_iff_le_toReal htop).mpr he)
  obtain ⟨ε, hε, hsum⟩ := (countable_univ (α := ℕ)).exists_pos_forall_sum_le
    (show 0 < (b - H.toReal) / 2 by linarith)
  have hb (i : ℕ) : Bornology.IsBounded (A i) :=
    isBounded_iff_ediam_ne_top.mpr (lt_of_le_of_lt (hd i) ENNReal.one_lt_top).ne
  choose W hsub ho hw hdiam using fun i ↦ open_enlargement hs (hb i) (hε i)
  refine ⟨W, hA.trans (iUnion_mono hsub), ho, hw, fun S ↦ ?_⟩
  have hpart : ∑ i ∈ S, diam (A i) ^ s ≤ H.toReal := by
    have hle : ∑ i ∈ S, ediam (A i) ^ s ≤ H := sum_le_tsum S
    have hfin (i : ℕ) (_ : i ∈ S) : ediam (A i) ^ s ≠ ∞ :=
      (lt_of_le_of_lt (le_tsum (fun j ↦ ediam (A j) ^ s) i) htop.lt_top).ne
    simpa only [diam, ENNReal.toReal_rpow, ENNReal.toReal_sum hfin] using
      ENNReal.toReal_mono htop hle
  refine (Finset.sum_le_sum fun i (_ : i ∈ S) ↦ hdiam i).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hsum S (subset_univ _)]

theorem exponent_pos (hd : 1 < N.totient / 2) : 0 < exponent N := by
  have : 0 < N.totient / 2 - 1 := by omega
  unfold exponent
  positivity

/-- Deleting any prescribed countable family of thin sets still leaves at least
`1 / (2 * N)` units of Hausdorff measure at the critical exponent. -/
theorem Colored.hausdorff_avoiding {ι : Type*} [Countable ι] (a : Colored N x u) (hN : 3 ≤ N)
    (hd : 1 < N.totient / 2) {K : Set ℂ} (hk : IsCompact K) (hx : range x ⊆ K)
    (V : ι → Set ℂ) (hV : ∀ i, Thin N (V i)) :
    ENNReal.ofReal (1 / (2 * (N : ℝ))) ≤ μH[exponent N] (K \ ⋃ i, V i) := by
  classical
  let H := μH[exponent N] (K \ ⋃ i, V i)
  let b := 1 / (2 * (N : ℝ))
  by_contra! h
  have htop : H ≠ ∞ := h.ne_top
  have hlt : H.toReal < b := lt_of_not_ge fun he ↦
    h.not_ge ((ENNReal.ofReal_le_iff_le_toReal htop).mpr he)
  obtain ⟨ε, hε, hsum⟩ := (countable_univ (α := ι)).exists_pos_forall_sum_le
    (show 0 < (b - H.toReal) / 2 by linarith)
  choose A ho hs hf using fun i ↦ a.avoid hN (hV i) (hε i)
  have hsmall : μH[exponent N] (K \ ⋃ i, A i) ≤ H := by
    let := Measure.nullSingletonClass_hausdorff ℂ (exponent_pos hd)
    have hnull := (countable_iUnion fun i ↦ (hf i).countable).measure_zero μH[exponent N]
    have hsub : K \ ⋃ i, A i ⊆ (K \ ⋃ i, V i) ∪
        ⋃ i, V i \ A i := by
      rintro z ⟨hz, hn⟩
      by_cases hh : z ∈ ⋃ i, V i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hh
        exact .inr (mem_iUnion.mpr ⟨i, hi, fun he ↦ hn (mem_iUnion.mpr ⟨i, he⟩)⟩)
      exact .inl ⟨hz, hh⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  have ht : H < ENNReal.ofReal ((b + H.toReal) / 2) :=
    lt_of_not_ge fun he ↦ (show ¬ (b + H.toReal) / 2 ≤ H.toReal by linarith)
      ((ENNReal.ofReal_le_iff_le_toReal htop).mp he)
  obtain ⟨W, hw, hwopen, hb, hcost⟩ :=
    open_cover_of_lt (exponent_pos hd) (hsmall.trans_lt ht)
  obtain ⟨S, hS⟩ := (hk.diff (isOpen_iUnion ho)).elim_finite_subcover W hwopen hw
  have hsub : K \ (⋃ i ∈ S, W i) ⊆ ⋃ i, A i :=
    fun _ hz ↦ by_contra fun he ↦ hz.2 (hS ⟨hz.1, he⟩)
  have hW : IsOpen (⋃ i ∈ S, W i) := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hwopen i
  obtain ⟨T, hT⟩ := (hk.diff hW).elim_finite_subcover
    A ho hsub
  let U := Sum.elim W A
  let v := Sum.elim (fun i ↦ diam (W i) ^ exponent N) ε
  have hu : ∀ i ∈ S.disjSum T, Spaced x u (U i) (v i) := by
    rintro (i | i) _
    · exact a.spaced hN hd (hb i)
    · exact hs i
  have hcov : range x ⊆ ⋃ i ∈ S.disjSum T, U i := by
    intro z hz
    by_cases hm : z ∈ ⋃ i ∈ S, W i
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hm
      exact mem_iUnion₂.mpr ⟨.inl i, Finset.mem_disjSum.mpr (.inl ⟨i, hi, rfl⟩), hzi⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hT ⟨hx hz, hm⟩)
    exact mem_iUnion₂.mpr ⟨.inr i, Finset.mem_disjSum.mpr (.inr ⟨i, hi, rfl⟩), hzi⟩
  have hle := a.cover (by omega) _ _ _ hu hcov
  rw [Finset.sum_disjSum] at hle
  change b ≤ (∑ i ∈ S, diam (W i) ^ exponent N) + ∑ i ∈ T, ε i at hle
  linarith [hcost S, hsum T (subset_univ _)]

/-- Deleting any prescribed countable family of circles still leaves at least
`1 / (2 * N)` units of Hausdorff measure at the critical exponent. -/
theorem Colored.hausdorff {ι : Type*} [Countable ι] (a : Colored N x u) (hN : 3 ≤ N)
    (hd : 1 < N.totient / 2) {K : Set ℂ} (hk : IsCompact K) (hx : range x ⊆ K)
    (c : ι → ℂ) (r : ι → ℝ) :
    ENNReal.ofReal (1 / (2 * (N : ℝ))) ≤ μH[exponent N] (K \ ⋃ i, sphere (c i) (r i)) := by
  exact a.hausdorff_avoiding hN hd hk hx _ (fun i ↦ thin_sphere N (c i) (r i))

end TDCSG.CriticalRadius.OrbitDimension

end
