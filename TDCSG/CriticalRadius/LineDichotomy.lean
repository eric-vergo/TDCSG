/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AlgebraicLines
public import TDCSG.CriticalRadius.HeightField
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Line covers of minimal compact restricted orbits

A relatively open line patch in a minimal compact restriction gives a finite line cover of
the restriction. The seeds of normalized critical line walks, even when taken anywhere
in the full orbit of the seed, are contained in a fixed countable union of lines.
-/

public section

open Complex Filter Metric Polynomial Set
open scoped Topology Real

namespace TDCSG.CriticalRadius

/-- The real affine line with a given anchor and direction. A zero direction gives a
singleton. -/
@[expose] def realAffineLine (l : ℂ × ℂ) : Set ℂ := range fun t : ℝ ↦ l.1 + (t : ℂ) * l.2

private theorem realAffineLine_eq_of_ne_zero (l : ℂ × ℂ) (hl : l.2 ≠ 0) :
    realAffineLine l = {z | ((z - l.1) / l.2).im = 0} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    change ((l.1 + (t : ℂ) * l.2 - l.1) / l.2).im = 0
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hl, ofReal_im]
  · intro hz
    let w := (z - l.1) / l.2
    have hw : (w.re : ℂ) = w := by
      have him : w.im = 0 := hz
      simpa only [him, ofReal_zero, zero_mul, add_zero] using re_add_im w
    refine ⟨w.re, ?_⟩
    change l.1 + (w.re : ℂ) * l.2 = z
    rw [hw, show w = (z - l.1) / l.2 from rfl, div_mul_cancel₀ _ hl, add_sub_cancel]

/-- A real affine line is closed, including the case of zero direction. -/
theorem isClosed_realAffineLine (l : ℂ × ℂ) : IsClosed (realAffineLine l) := by
  by_cases hl : l.2 = 0
  · simp [realAffineLine, hl]
  · rw [realAffineLine_eq_of_ne_zero l hl]
    exact isClosed_eq (continuous_im.comp ((continuous_id.sub continuous_const).div_const _))
      continuous_const

private theorem interior_realAffineLine (l : ℂ × ℂ) : interior (realAffineLine l) = ∅ := by
  by_cases hl : l.2 = 0
  · simp [realAffineLine, hl, interior_singleton]
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  have hn : 0 < ‖l.2‖ := norm_pos_iff.mpr hl
  let t := (ε / 2) / ‖l.2‖
  have ht : 0 < t := div_pos (half_pos hε) hn
  let y := x + ((t : ℂ) * I) * l.2
  have hy : y ∈ ball x ε := by
    change dist y x < ε
    rw [dist_eq_norm, show y = x + ((t : ℂ) * I) * l.2 from rfl, add_sub_cancel_left,
      norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le]
    exact (div_mul_cancel₀ _ hn.ne').trans_lt (half_lt_self hε)
  have hx' := interior_subset hx
  have hy' := interior_subset (hB hy)
  rw [realAffineLine_eq_of_ne_zero l hl] at hx' hy'
  change ((x - l.1) / l.2).im = 0 at hx'
  change ((x + ((t : ℂ) * I) * l.2 - l.1) / l.2).im = 0 at hy'
  rw [add_sub_right_comm, add_div, mul_div_cancel_right₀ _ hl, add_im, hx', zero_add,
    mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero] at hy'
  exact ht.ne' hy'

private theorem exists_open_patch_of_nonempty_interior_preimage {K S : Set ℂ}
    (h : (interior ((Subtype.val : K → ℂ) ⁻¹' S)).Nonempty) :
    ∃ U : Set ℂ, IsOpen U ∧ (K ∩ U).Nonempty ∧ K ∩ U ⊆ S := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : K → ℂ) ⁻¹' S)))
  refine ⟨U, hU, ⟨q, q.2, ?_⟩, fun p hp ↦ ?_⟩
  · exact show q ∈ (Subtype.val : K → ℂ) ⁻¹' U from hUeq.symm ▸ hq
  · have hp' : (⟨p, hp.1⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' U := hp.2
    have hpint : (⟨p, hp.1⟩ : K) ∈ interior (Subtype.val ⁻¹' S) := hUeq ▸ hp'
    exact show (⟨p, hp.1⟩ : K) ∈ Subtype.val ⁻¹' S from interior_subset hpint

/-- A countable closed cover of a nonempty compact set contains a nonempty relatively
open patch in one of its members. -/
theorem exists_open_patch_of_countable_closed_cover {ι : Type*} {T : Set ι}
    {F : ι → Set ℂ} {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hT : T.Countable) (hF : ∀ i ∈ T, IsClosed (F i)) (hcover : K ⊆ ⋃ i ∈ T, F i) :
    ∃ i ∈ T, ∃ U, IsOpen U ∧ (K ∩ U).Nonempty ∧ K ∩ U ⊆ F i := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let f (i : ι) : Set K := Subtype.val ⁻¹' F i
  have hf (i : ι) (hi : i ∈ T) : IsClosed (f i) :=
    (hF i hi).preimage continuous_subtype_val
  have hu : (⋃ i ∈ T, f i) = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (hcover p.2)
    exact mem_iUnion₂.mpr ⟨i, hi, hp⟩
  have hinter : ∃ i ∈ T, (interior (f i)).Nonempty := by
    by_contra! h
    have he := interior_biUnion_of_isClosed hf hT fun i hi ↦
      (hf i hi).isNowhereDense_iff.mpr (h i hi)
    rw [hu, interior_univ] at he
    exact univ_nonempty.ne_empty he
  obtain ⟨i, hi, hi'⟩ := hinter
  exact ⟨i, hi, exists_open_patch_of_nonempty_interior_preimage hi'⟩

/-- A normalized infinite switch walk whose pulled-back centres lie on finitely many lines. -/
@[expose] def HasFiniteLineSwitchWalk (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∃ a c : ℕ → ℂ, a 0 = c 0 ∧ (range a).Infinite ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
    (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    CoveredByLines (range a)

/-- An infinite switch walk supported on finitely many lines has an infinite parallel
slice walk at the same seed and radius, with an algebraic unit direction. -/
theorem exists_parallel_slice_walk_of_finite_line_cover {n : ℕ} (hn : n ≠ 0) {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : CoveredByLines (range a)) :
    ∃ (V : ℂ) (a' c' : ℕ → ℂ), ‖V‖ = 1 ∧ IsAlgebraic ℚ V ∧ (range a').Infinite ∧
      (∀ i, c' i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a' i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a' (i + 1) - a' i) = c' (i + 1) - c' i) ∧
      (range fun i ↦ ((a' i - p) / V).im).Finite ∧ range a' ⊆ range a := by
  classical
  obtain ⟨b, d, hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hbd (i : ℕ) : ∃ j, a j = b i ∧ c j = d i := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  have hd (i : ℕ) : d i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨j, -, hj⟩ := hbd i
    exact hj ▸ hcenter j
  have hbf (i : ℕ) : dist p (b i) ≤ r := by
    obtain ⟨j, hj, -⟩ := hbd i
    exact hj ▸ hactive j
  have hcent : (range d).Finite := ((finite_singleton rightCenter).insert leftCenter).subset
    (range_subset_iff.mpr hd)
  obtain ⟨T, hT⟩ := hcover
  have hlabels (i : ℕ) : ∃ l ∈ T, ∃ t : ℝ, b i = l.1 + (t : ℂ) * l.2 := by
    obtain ⟨j, hj, -⟩ := hbd i
    exact hT _ ⟨j, hj⟩
  choose l hl t ht using hlabels
  obtain ⟨N, hdir, hparallel⟩ := exists_parallel_tail (p := 0)
    (fun i ↦ by simpa only [sub_zero] using ht i) hinj
    (T.finite_toSet.subset (range_subset_iff.mpr hl)) hcent
    (finite_range_switch_displacement hn hd hstep')
  let v := (l N).2
  let V := v / (‖v‖ : ℂ)
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hdir
  have hV : ‖V‖ = 1 := by
    dsimp only [V]
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnorm]
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hscale : v = (‖v‖ : ℂ) * V := by
    dsimp only [V]
    rw [mul_comm, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hnorm)]
  let a' (i : ℕ) := b (N + i)
  let c' (i : ℕ) := d (N + i)
  have hi : (range a').Infinite := by
    intro hfin
    have hpair : (range fun i ↦ (a' i, c' i)).Finite :=
      (hfin.prod hcent).subset (by
        rintro _ ⟨i, rfl⟩
        exact ⟨mem_range_self i, mem_range_self (N + i)⟩)
    exact infinite_range_of_injective (fun _ _ h ↦ Nat.add_left_cancel (hinj h)) hpair
  have hc' (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) := hd (N + i)
  have hstep'' (i : ℕ) : ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k *
      (a' (i + 1) - a' i) = c' (i + 1) - c' i := hstep' (N + i)
  have hheight (i : ℕ) : ((a' i - p) / V).im = (((l (N + i)).1 - p) / V).im := by
    obtain ⟨s, hs⟩ := (hparallel i).2
    have hs' : (l (N + i)).2 = (s : ℂ) * ((‖v‖ : ℂ) * V) :=
      hs.trans (congrArg (fun z : ℂ ↦ (s : ℂ) * z) hscale)
    have he : (t (N + i) : ℂ) * (l (N + i)).2 / V =
        ((t (N + i) * s * ‖v‖ : ℝ) : ℂ) := by
      rw [hs', ofReal_mul, ofReal_mul, ← mul_assoc, ← mul_assoc,
        mul_div_cancel_right₀ _ hV₀]
    change ((b (N + i) - p) / V).im = _
    rw [ht, add_sub_right_comm, add_div, he, add_im, ofReal_im, add_zero]
  have hf : (range fun i ↦ ((a' i - p) / V).im).Finite := by
    refine (T.finite_toSet.image fun l ↦ ((l.1 - p) / V).im).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨l (N + i), hl (N + i), (hheight i).symm⟩
  refine ⟨V, a', c', hV, isAlgebraic_direction_of_parallel_slices hn hV hi hc' hstep'' hf,
    hi, hc', fun i ↦ hbf (N + i), hstep'', hf, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj, -⟩ := hbd (N + i)
  exact ⟨j, hj⟩

/-- An infinite critical restricted orbit on finitely many lines yields a parallel slice
walk. Any one signed height is algebraic exactly when the critical radius is algebraic. -/
theorem exists_critical_parallel_slice_walk_of_infinite_restrictedOrbit
    {n : ℕ} (hn : n ≠ 0) {K : Set ℂ} {p : ℂ} (hK : CoveredByLines K)
    (hp : (restrictedOrbit n (criticalRadius n) K p).Infinite) :
    ∃ (V : ℂ) (a c : ℕ → ℂ), ‖V‖ = 1 ∧ IsAlgebraic ℚ V ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ criticalRadius n) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (range fun i ↦ ((a i - p) / V).im).Finite ∧
      ∀ i, IsAlgebraic ℚ (criticalRadius n) ↔ IsAlgebraic ℚ ((a i - p) / V).im := by
  obtain ⟨a, c, -, hi, hc, ha, hs, -, hcover⟩ :=
    exists_infinite_switch_walk_of_infinite_restrictedOrbit hn hK hp
  obtain ⟨V, b, d, hV, hValg, hi', hc', ha', hs', hf, -⟩ :=
    exists_parallel_slice_walk_of_finite_line_cover hn hi hc ha hs hcover
  exact ⟨V, b, d, hV, hValg, hi', hc', ha', hs', hf,
    isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height hn hV hi' hc' ha' hs' hf⟩

private theorem exists_finite_affine_cover_of_compact {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K : Set ℂ} (hK : IsCompact K) (hfin : ∀ p ∈ K, (restrictedOrbit n r K p).Finite) :
    ∃ T : Set (ℂ × ℂ), T.Finite ∧
      (∀ t ∈ T, IsAlgebraic ℚ t.1 ∧ IsAlgebraic ℚ t.2 ∧ t.2 ≠ 0) ∧
      ∀ p ∈ K, ∀ y ∈ restrictedOrbit n r K p, ∃ t ∈ T, y = t.1 + t.2 * p := by
  classical
  have hlocal (p : K) := exists_eventually_restrictedOrbit_subset_algebraic_affine hn hK.isClosed
    (hfin p p.2)
  choose T hT hT₀ hTp using hlocal
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover'
    (fun p hp ↦ {q | ∀ y ∈ restrictedOrbit n r K q, ∃ t ∈ T ⟨p, hp⟩, y = t.1 + t.2 * q})
    (fun p hp ↦ hTp ⟨p, hp⟩)
  refine ⟨⋃ p ∈ F, T p, F.finite_toSet.biUnion fun p _ ↦ hT p, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, -, hp⟩ := mem_iUnion₂.mp ht
    exact hT₀ p t hp
  · intro p hp y hy
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp (hF hp)
    obtain ⟨t, ht, he⟩ := hpq y hy
    exact ⟨t, mem_iUnion₂.mpr ⟨q, hq, ht⟩, he⟩

private theorem exists_first_exit_or_mem {n : ℕ} {r : ℝ} {K U : Set ℂ} {p x : ℂ}
    (hx : RestrictedReach n r K p x) : p ∈ U ∨
      (∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ y ∈ restrictedOrbit n r (K \ U) p,
        rotation n c y ∈ K ∩ U) ∨ RestrictedReach n r (K \ U) p x := by
  induction hx with
  | self hp =>
    by_cases h : p ∈ U
    · exact .inl h
    · exact .inr (.inr (.self ⟨hp, h⟩))
  | @step x c hx hc ha hb ih =>
    rcases ih with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · by_cases hU : rotation n c x ∈ U
      · exact .inr (.inl ⟨c, hc, x, h, hb, hU⟩)
      · exact .inr (.inr (.step h hc ha ⟨hb, hU⟩))

private theorem exists_line_cover_extension_of_open_patch {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K U : Set ℂ} (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) (A : Finset (ℂ × ℂ))
    (hA : ∀ p ∈ K ∩ U, ∃ l ∈ A, ∃ t : ℝ, p = l.1 + (t : ℂ) * l.2) :
    ∃ B : Finset (ℂ × ℂ), (∀ p ∈ K, ∃ l ∈ B, ∃ t : ℝ, p = l.1 + (t : ℂ) * l.2) ∧
      ((∀ l ∈ A, IsAlgebraic ℚ l.1 ∧ IsAlgebraic ℚ l.2) →
        ∀ l ∈ B, IsAlgebraic ℚ l.1 ∧ IsAlgebraic ℚ l.2) := by
  classical
  let L := K \ U
  have hL : IsCompact L := hK.inter_right hU.isClosed_compl
  have hLK : L ⊂ K := ssubset_of_subset_not_subset sdiff_subset
    fun h ↦ (h hne.choose_spec.1).2 hne.choose_spec.2
  obtain ⟨F, hF, hFalg, hOrbit⟩ :=
    exists_finite_affine_cover_of_compact hn hL (fun p _ ↦ hmin L hL hLK p)
  let C : Finset ℂ := {leftCenter, rightCenter}
  let u := exp (-(2 * π * I / n))
  let pullback (v : (ℂ × ℂ) × (ℂ × ℂ) × ℂ) : ℂ × ℂ :=
    ((v.1.1 - rotation n v.2.2 v.2.1.1) / (u * v.2.1.2), v.1.2 / (u * v.2.1.2))
  let T := (A.product (hF.toFinset.product C)).image pullback
  refine ⟨A ∪ T, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, hxU⟩ := (infinite_restrictedOrbit_inter_of_isOpen hK hmin
      (hinf p hp) hU hne).nonempty
    rcases exists_first_exit_or_mem (U := U) hx with hpU | h | h
    · obtain ⟨l, hl, t, ht⟩ := hA p ⟨hp, hpU⟩
      exact ⟨l, Finset.mem_union_left _ hl, t, ht⟩
    · obtain ⟨c, hc, y, hy, hyU⟩ := h
      obtain ⟨l, hl, t, ht⟩ := hA (rotation n c y) hyU
      obtain ⟨f, hf, he⟩ := hOrbit p (RestrictedReach.seed_mem hy) y hy
      have hc' : c ∈ C := by simpa [C] using hc
      refine ⟨pullback (l, f, c), Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
          ⟨hl, Finset.mem_product.mpr ⟨hF.mem_toFinset.mpr hf, hc'⟩⟩)), t, ?_⟩
      have hne' : u * f.2 ≠ 0 := mul_ne_zero (exp_ne_zero _) (hFalg f hf).2.2
      have hcoord : p = (rotation n c y - rotation n c f.1) / (u * f.2) := by
        apply (eq_div_iff hne').mpr
        rw [he]
        dsimp [rotation, u]
        ring
      rw [hcoord, ht, add_sub_right_comm, add_div, mul_div_assoc]
    · exact ((RestrictedReach.mem h).2 hxU).elim
  · intro hAalg q hq
    rcases Finset.mem_union.mp hq with hqA | hqT
    · exact hAalg q hqA
    · obtain ⟨⟨l, f, c⟩, hlfc, rfl⟩ := Finset.mem_image.mp hqT
      obtain ⟨hl, hfc⟩ := Finset.mem_product.mp hlfc
      obtain ⟨hf, hc⟩ := Finset.mem_product.mp hfc
      have hfl := hFalg f (hF.mem_toFinset.mp hf)
      have hcl := isAlgebraic_of_mem_centers (by simpa [C] using hc)
      have hu : IsAlgebraic ℚ u := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
      have hr : IsAlgebraic ℚ (rotation n c f.1) := hcl.add (hu.mul (hfl.1.sub hcl))
      have hd : IsAlgebraic ℚ (u * f.2) := hu.mul hfl.2.1
      simp only [pullback, div_eq_mul_inv]
      exact ⟨((hAalg l hl).1.sub hr).mul hd.inv, (hAalg l hl).2.mul hd.inv⟩

/-- A finite line cover of a nonempty relatively open patch of a minimal compact
restriction gives a finite line cover of the whole restriction. -/
theorem coveredByLines_of_covered_open_patch {n : ℕ} (hn : n ≠ 0) {r : ℝ} {K U : Set ℂ}
    (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty)
    (hline : CoveredByLines (K ∩ U)) : CoveredByLines K := by
  obtain ⟨A, hA⟩ := hline
  obtain ⟨B, hB, -⟩ := exists_line_cover_extension_of_open_patch hn hK hinf hmin hU hne A hA
  exact ⟨B, hB⟩

/-- An algebraic line cover of a nonempty relatively open patch of a minimal compact
restriction gives an algebraic line cover of the whole restriction. -/
theorem coveredByAlgebraicLines_of_covered_open_patch {n : ℕ} (hn : n ≠ 0) {r : ℝ} {K U : Set ℂ}
    (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty)
    (hline : CoveredByAlgebraicLines (K ∩ U)) : CoveredByAlgebraicLines K := by
  obtain ⟨A, hAalg, hA⟩ := hline
  obtain ⟨B, hB, hBalg⟩ := exists_line_cover_extension_of_open_patch hn hK hinf hmin hU hne A hA
  exact ⟨B, hBalg hAalg, hB⟩

/-- A nonempty relatively open patch on one algebraic line forces the critical radius
of a minimal compact restriction to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_algebraic_line_patch {n : ℕ} (hn : n ≠ 0) {K U : Set ℂ}
    (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) {l : ℂ × ℂ}
    (hanchor : IsAlgebraic ℚ l.1) (hdir : IsAlgebraic ℚ l.2)
    (hline : K ∩ U ⊆ realAffineLine l) : IsAlgebraic ℚ (criticalRadius n) := by
  have hL : CoveredByAlgebraicLines (K ∩ U) := by
    refine ⟨{l}, ?_, fun p hp ↦ ?_⟩
    · intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨hanchor, hdir⟩
    · obtain ⟨t, ht⟩ := hline hp
      exact ⟨l, Finset.mem_singleton_self _, t, ht.symm⟩
  exact isAlgebraic_criticalRadius_of_infinite_restrictedOrbit_algebraic_lines hn
    (coveredByAlgebraicLines_of_covered_open_patch hn hK hinf hmin hU hne hL)
    (hinf _ hne.choose_spec.1)

/-- At a transcendental critical radius, any algebraic line has empty interior relative
to a minimal compact restriction. -/
theorem interior_preimage_realAffineLine_eq_empty_of_transcendental_criticalRadius
    {n : ℕ} (hn : n ≠ 0) (hR : ¬ IsAlgebraic ℚ (criticalRadius n)) {K : Set ℂ}
    (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite)
    {l : ℂ × ℂ} (hanchor : IsAlgebraic ℚ l.1) (hdir : IsAlgebraic ℚ l.2) :
    interior ((Subtype.val : K → ℂ) ⁻¹' realAffineLine l) = ∅ := by
  by_contra h
  obtain ⟨U, hU, hne, hline⟩ :=
    exists_open_patch_of_nonempty_interior_preimage (nonempty_iff_ne_empty.mpr h)
  exact hR (isAlgebraic_criticalRadius_of_algebraic_line_patch hn hK hinf hmin hU hne
    hanchor hdir hline)

/-- If a nonempty relatively open patch of a minimal compact restriction lies on
one line, the whole restriction lies on finitely many lines. -/
theorem coveredByLines_of_open_patch {n : ℕ} (hn : n ≠ 0) {r : ℝ} {K U : Set ℂ}
    (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) {l : ℂ × ℂ}
    (hline : K ∩ U ⊆ realAffineLine l) : CoveredByLines K := by
  exact coveredByLines_of_covered_open_patch hn hK hinf hmin hU hne
    ⟨{l}, fun p hp ↦ by
      obtain ⟨t, ht⟩ := hline hp
      exact ⟨l, Finset.mem_singleton_self _, t, ht.symm⟩⟩

/-- A minimal compact restriction is covered by countably many lines exactly when
it is covered by finitely many. -/
theorem coveredByLines_iff_countable_line_cover {n : ℕ} (hn : n ≠ 0) {r : ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite) :
    CoveredByLines K ↔
      ∃ T : Set (ℂ × ℂ), T.Countable ∧ K ⊆ ⋃ l ∈ T, realAffineLine l := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, T.finite_toSet.countable, fun p hp ↦ ?_⟩
    obtain ⟨l, hl, t, ht⟩ := hT p hp
    exact mem_iUnion₂.mpr ⟨l, hl, t, ht.symm⟩
  · rintro ⟨T, hT, hcover⟩
    obtain ⟨l, -, U, hU, hne, hUline⟩ := exists_open_patch_of_countable_closed_cover hK hKne
      hT (fun l _ ↦ isClosed_realAffineLine l) hcover
    exact coveredByLines_of_open_patch hn hK hinf hmin hU hne hUline

private theorem exists_algebraic_affine_of_restrictedReach {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K : Set ℂ} {p q : ℂ} (hq : RestrictedReach n r K p q) :
    ∃ d ∈ nthRootsFinset n (1 : ℂ), ∃ b, IsAlgebraic ℚ b ∧ q = b + d * p := by
  let u := exp (-(2 * π * I / n))
  have hn' := Nat.pos_of_ne_zero hn
  have hu : u ∈ nthRootsFinset n (1 : ℂ) :=
    (mem_nthRootsFinset hn' _).mpr (exp_rotationAngle_pow_self hn)
  have huAlg : IsAlgebraic ℚ u := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  induction hq with
  | self => exact ⟨1, one_mem_nthRootsFinset hn', 0, isAlgebraic_zero, by simp⟩
  | @step x c hx hc hxc hK ih =>
    obtain ⟨d, hd, b, hb, he⟩ := ih
    have hcAlg := isAlgebraic_of_mem_centers hc
    refine ⟨u * d, ?_, c + u * (b - c), hcAlg.add (huAlg.mul (hb.sub hcAlg)), ?_⟩
    · simpa only [one_mul] using mul_mem_nthRootsFinset hu hd
    · rw [he]
      dsimp [rotation, u]
      ring

private theorem exists_algebraic_affine_of_mem_orbit {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {p q : ℂ} (hq : q ∈ orbit n n r r p) :
    ∃ d b : ℂ, IsAlgebraic ℚ d ∧ IsAlgebraic ℚ b ∧ d ≠ 0 ∧ q = b + d * p := by
  by_cases hp : p ∈ diskUnion r r
  · rw [← restrictedOrbit_diskUnion_eq_orbit hn hp] at hq
    obtain ⟨d, hd, b, hb, he⟩ := exists_algebraic_affine_of_restrictedReach hn hq
    have hdAlg := isAlgebraic_of_pow_eq_one hn
      ((mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mp hd)
    exact ⟨d, b, hdAlg, hb, ne_zero_of_mem_nthRootsFinset one_ne_zero hd, he⟩
  · obtain ⟨g, hg, he⟩ := hq
    have hqp := apply_eq_of_notMem_diskUnion hg hp
    refine ⟨1, 0, isAlgebraic_one, isAlgebraic_zero, one_ne_zero, ?_⟩
    exact he.symm.trans (hqp.trans (by simp))

/-- Seeds whose full critical orbit contains a seed of a normalized infinite line
walk all belong to a single countable union of lines. -/
theorem exists_countable_line_cover_of_orbits_with_finite_line_switch_walk {n : ℕ} (hn : n ≠ 0) :
    ∃ T : Set (ℂ × ℂ), T.Countable ∧
      ∀ p q : ℂ, q ∈ orbit n n (criticalRadius n) (criticalRadius n) p →
        HasFiniteLineSwitchWalk n (criticalRadius n) q → p ∈ ⋃ l ∈ T, realAffineLine l := by
  obtain ⟨H, hH, hHspec⟩ := exists_countable_set_of_critical_slice_heights hn
  let A : Set ℂ := {b | IsAlgebraic ℚ b}
  let line (v : ℂ × ℂ × ℝ) : ℂ × ℂ := (v.1 - (v.2.2 : ℂ) * I * v.2.1, v.2.1)
  let T := line '' (A ×ˢ (A ×ˢ H))
  have hA : A.Countable := Algebraic.countable ℚ ℂ
  refine ⟨T, (hA.prod (hA.prod hH)).image line, fun p q hq h ↦ ?_⟩
  obtain ⟨a, c, hzero, hi, hc, ha, hs, hcover⟩ := h
  obtain ⟨V, a', c', hV, hVa, hi', hc', ha', hs', hf, hsub⟩ :=
    exists_parallel_slice_walk_of_finite_line_cover hn hi hc ha hs hcover
  obtain ⟨j, hj⟩ := hsub (mem_range_self 0)
  have ha₀ : IsAlgebraic ℚ (a 0) := hzero.symm ▸ isAlgebraic_of_mem_centers (hc 0)
  have haj : IsAlgebraic ℚ (a j) := by
    simpa only [sub_add_cancel] using
      (isAlgebraic_switch_displacement_between hn hc hs j 0).add ha₀
  have ha'₀ : IsAlgebraic ℚ (a' 0) := hj ▸ haj
  obtain ⟨d, b, hd, hb, hd₀, he⟩ := exists_algebraic_affine_of_mem_orbit hn hq
  let w := (a' 0 - q) / V
  let v := V / d
  let z := (a' 0 - b) / d
  have hv : v ∈ A := by
    change IsAlgebraic ℚ (V / d)
    rw [div_eq_mul_inv]
    exact hVa.mul hd.inv
  have hz : z ∈ A := by
    change IsAlgebraic ℚ ((a' 0 - b) / d)
    rw [div_eq_mul_inv]
    exact (ha'₀.sub hb).mul hd.inv
  have hw : w.im ∈ H := hHspec hV hi' hc' ha' hs' hf 0
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hp : p = z - w * v := by
    dsimp only [z, w, v]
    rw [he]
    field_simp
    ring
  refine mem_iUnion₂.mpr ⟨line (z, v, w.im), ⟨(z, v, w.im), ⟨hz, hv, hw⟩, rfl⟩, -w.re, ?_⟩
  change z - (w.im : ℂ) * I * v + ((-w.re : ℝ) : ℂ) * v = p
  rw [hp, ofReal_neg]
  calc
    _ = z - ((w.re : ℂ) + (w.im : ℂ) * I) * v := by ring
    _ = _ := by rw [re_add_im]

/-- If a seed has no infinite normalized switch walk on finitely many lines, every
restriction of its orbit to a finite line cover is finite. -/
theorem finite_restrictedOrbit_of_not_hasFiniteLineSwitchWalk {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} {p : ℂ} {K : Set ℂ} (h : ¬ HasFiniteLineSwitchWalk n r p)
    (hK : CoveredByLines K) : (restrictedOrbit n r K p).Finite := by
  by_contra hp
  obtain ⟨a, c, hzero, hi, hc, ha, hs, -, hcover⟩ :=
    exists_infinite_switch_walk_of_infinite_restrictedOrbit hn hK hp
  exact h ⟨a, c, hzero, hi, hc, ha, hs, hcover⟩

private theorem dense_no_finite_line_switch_walk_of_interior_eq_empty {n : ℕ} (hn : n ≠ 0)
    {K : Set ℂ} [BaireSpace K]
    (h : ∀ l : ℂ × ℂ, interior ((Subtype.val : K → ℂ) ⁻¹' realAffineLine l) = ∅) :
    Dense {p : K | ∀ q ∈ orbit n n (criticalRadius n) (criticalRadius n) p,
      ¬ HasFiniteLineSwitchWalk n (criticalRadius n) q} := by
  obtain ⟨T, hT, hcover⟩ := exists_countable_line_cover_of_orbits_with_finite_line_switch_walk hn
  let F (l : ℂ × ℂ) : Set K := Subtype.val ⁻¹' realAffineLine l
  have hclosed (l : ℂ × ℂ) : IsClosed (F l) :=
    (isClosed_realAffineLine l).preimage continuous_subtype_val
  have hd : Dense (⋂ l ∈ T, (F l)ᶜ) := dense_biInter_of_isOpen
    (fun l _ ↦ (hclosed l).isOpen_compl) hT
    (fun l _ ↦ interior_eq_empty_iff_dense_compl.mp (h l))
  refine hd.mono fun p hp q hq hw ↦ ?_
  obtain ⟨l, hl, he⟩ := mem_iUnion₂.mp (hcover p q hq hw)
  exact mem_iInter₂.mp hp l hl he

/-- In a minimal compact restriction with no finite line cover, the seeds whose
full critical orbits admit no normalized infinite line walk are dense. -/
theorem dense_no_finite_line_switch_walk_of_not_coveredByLines {n : ℕ} (hn : n ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K →
      ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite)
    (hline : ¬ CoveredByLines K) :
    Dense {p : K | ∀ q ∈ orbit n n (criticalRadius n) (criticalRadius n) p,
      ¬ HasFiniteLineSwitchWalk n (criticalRadius n) q} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply dense_no_finite_line_switch_walk_of_interior_eq_empty hn
  intro l
  by_contra h
  obtain ⟨U, hU, hne, hline'⟩ :=
    exists_open_patch_of_nonempty_interior_preimage (nonempty_iff_ne_empty.mpr h)
  exact hline (coveredByLines_of_open_patch hn hK hinf hmin hU hne hline')

/-- At an infinite critical group there is a minimal compact restriction which either
lies on finitely many lines or has densely many seeds with no infinite line walk
anywhere in their full orbits. -/
theorem exists_minimal_compact_line_dichotomy {n : ℕ}
    (h : Infinite (GG n n (criticalRadius n) (criticalRadius n))) :
    ∃ K : Set ℂ, IsCompact K ∧ K.Nonempty ∧ K ⊆ diskUnion (criticalRadius n) (criticalRadius n) ∧
      (∀ p ∈ K, (restrictedOrbit n (criticalRadius n) K p).Infinite) ∧
      (∀ L : Set ℂ, IsCompact L → L ⊂ K →
        ∀ p : ℂ, (restrictedOrbit n (criticalRadius n) L p).Finite) ∧
      (CoveredByLines K ∨
        (¬ CoveredByLines K ∧ Dense {p : K |
          ∀ q ∈ orbit n n (criticalRadius n) (criticalRadius n) p,
            ¬ HasFiniteLineSwitchWalk n (criticalRadius n) q})) := by
  have hn : n ≠ 0 := order_ne_zero_of_nonempty ⟨criticalRadius n, h⟩
  obtain ⟨K, hK, hKne, hKD, hinf, hmin⟩ := exists_minimal_compact_restrictedOrbit h
  refine ⟨K, hK, hKne, hKD, hinf, hmin, ?_⟩
  by_cases hline : CoveredByLines K
  · exact .inl hline
  · exact .inr ⟨hline,
      dense_no_finite_line_switch_walk_of_not_coveredByLines hn hK hinf hmin hline⟩

/-- The seeds with no normalized infinite line walk anywhere in their full critical
orbits are dense in every open set of infinite critical seeds. -/
theorem dense_no_finite_line_switch_walk_of_isOpen {n : ℕ} (hn : n ≠ 0) {U : Set ℂ}
    (hU : IsOpen U)
    (hinf : ∀ p ∈ U, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :
    Dense {p : U | (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      ∀ q ∈ orbit n n (criticalRadius n) (criticalRadius n) p,
        ¬ HasFiniteLineSwitchWalk n (criticalRadius n) q} := by
  let : BaireSpace U := hU.baireSpace
  refine (dense_no_finite_line_switch_walk_of_interior_eq_empty hn ?_).mono
    fun p hp ↦ ⟨hinf p p.2, hp⟩
  intro l
  by_contra h
  obtain ⟨W, hW, hne, hl⟩ :=
    exists_open_patch_of_nonempty_interior_preimage (nonempty_iff_ne_empty.mpr h)
  have hsub := interior_maximal hl (hU.inter hW)
  rw [interior_realAffineLine] at hsub
  exact hne.ne_empty (eq_empty_of_subset_empty hsub)

private theorem exists_equal_multiplier_affine_pair_on_open_patch_of_separates
    {n : ℕ} (hn : n ≠ 0) {r : ℝ} {K U : Set ℂ} (hK : IsCompact K)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) {P : ℂ → Prop}
    (hsep : ∀ {p z : ℂ} {ε : ℝ}, p ∈ K → z ∈ K → 0 < ε →
      ∀ d : ↑(restrictedOrbit n r K p ∩ ball z ε) → ℂ, (∀ x, d x ∈ nthRootsFinset n 1) →
        ∃ x y, d x = d y ∧ P ((x : ℂ) - (y : ℂ))) :
    ∃ (d b c : ℂ) (W : Set ℂ), d ≠ 0 ∧ P (b - c) ∧ IsOpen W ∧ (K ∩ W).Nonempty ∧
      ∀ p ∈ K ∩ W, b + d * p ∈ K ∩ U ∧ c + d * p ∈ K ∩ U := by
  classical
  obtain ⟨z, hzK, hzU⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  let B := closedBall z (ε / 2)
  have hBU : B ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
  let D : Set ℂ := nthRootsFinset n (1 : ℂ)
  let A : Set ℂ := {v | IsAlgebraic ℚ v}
  let T : Set (ℂ × ℂ × ℂ) := {v | v.1 ∈ D ∧ v.2.1 ∈ A ∧ v.2.2 ∈ A ∧ P (v.2.1 - v.2.2)}
  have hA : A.Countable := Algebraic.countable ℚ ℂ
  have hD : D.Countable := (Finset.finite_toSet _).countable
  have hT : T.Countable := by
    refine (hD.prod (hA.prod hA)).mono ?_
    intro v hv
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  let F (v : ℂ × ℂ × ℂ) : Set ℂ :=
    (fun p ↦ v.2.1 + v.1 * p) ⁻¹' (K ∩ B) ∩ (fun p ↦ v.2.2 + v.1 * p) ⁻¹' (K ∩ B)
  have hF (v : ℂ × ℂ × ℂ) : IsClosed (F v) := by
    have hclosed : IsClosed (K ∩ B) := hK.isClosed.inter isClosed_closedBall
    exact (hclosed.preimage (by fun_prop)).inter (hclosed.preimage (by fun_prop))
  have hcover : K ⊆ ⋃ v ∈ T, F v := by
    intro p hp
    let S := restrictedOrbit n r K p ∩ ball z (ε / 2)
    have hcode (x : S) : ∃ d ∈ D, ∃ b, b ∈ A ∧ (x : ℂ) = b + d * p :=
      exists_algebraic_affine_of_restrictedReach hn x.2.1
    choose d hd b hb he using hcode
    obtain ⟨x, y, hxy, hsep'⟩ := hsep hp hzK (half_pos hε) d hd
    have hsep'' : P (b x - b y) := by
      have heq : (x : ℂ) - (y : ℂ) = b x - b y := by
        rw [he x, he y, hxy]
        ring
      exact heq ▸ hsep'
    have hxB : b x + d x * p ∈ K ∩ B := by
      rw [← he]
      exact ⟨RestrictedReach.mem x.2.1, ball_subset_closedBall x.2.2⟩
    have hyB : b y + d x * p ∈ K ∩ B := by
      rw [hxy, ← he]
      exact ⟨RestrictedReach.mem y.2.1, ball_subset_closedBall y.2.2⟩
    exact mem_iUnion₂.mpr ⟨(d x, b x, b y), ⟨hd x, hb x, hb y, hsep''⟩, hxB, hyB⟩
  obtain ⟨v, hv, W, hW, hWne, hWF⟩ :=
    exists_open_patch_of_countable_closed_cover hK ⟨z, hzK⟩ hT (fun v _ ↦ hF v) hcover
  refine ⟨v.1, v.2.1, v.2.2, W, ne_zero_of_mem_nthRootsFinset one_ne_zero hv.1,
    hv.2.2.2, hW, hWne, fun p hp ↦ ?_⟩
  have h := hWF hp
  exact ⟨⟨h.1.1, hBU h.1.2⟩, ⟨h.2.1, hBU h.2.2⟩⟩

/-- If a minimal compact restriction has no finite line cover, pairs of affine
hits of an open patch can be chosen with displacements transverse to any fixed
nonzero direction. -/
theorem exists_equal_multiplier_affine_pair_transverse_on_open_patch
    {n : ℕ} (hn : n ≠ 0) {r : ℝ} {K U : Set ℂ} (hK : IsCompact K)
    (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) (hKline : ¬ CoveredByLines K) {v : ℂ}
    (hv : v ≠ 0) :
    ∃ (d b c : ℂ) (W : Set ℂ), d ≠ 0 ∧ ((b - c) / v).im ≠ 0 ∧
      IsOpen W ∧ (K ∩ W).Nonempty ∧
      ∀ p ∈ K ∩ W, b + d * p ∈ K ∩ U ∧ c + d * p ∈ K ∩ U := by
  classical
  apply exists_equal_multiplier_affine_pair_on_open_patch_of_separates hn (r := r) hK hU hne
    (P := fun a ↦ (a / v).im ≠ 0)
  intro p z ε hp hz hε d hd
  let S := restrictedOrbit n r K p ∩ ball z ε
  by_contra! h
  have hdf : (range d).Finite :=
    (Finset.finite_toSet (nthRootsFinset n (1 : ℂ))).subset (range_subset_iff.mpr hd)
  let I := ↥(range d)
  let : Finite I := hdf.to_subtype
  let x (k : I) : S := k.2.choose
  have hx (k : I) : d (x k) = k := k.2.choose_spec
  let line (k : I) : ℂ × ℂ := (x k, v)
  let T := range line
  have hT : T.Finite := finite_range _
  have hS : S ⊆ ⋃ l ∈ T, realAffineLine l := by
    intro w hw
    let a : S := ⟨w, hw⟩
    let j : I := ⟨d a, mem_range_self a⟩
    refine mem_iUnion₂.mpr ⟨line j, mem_range_self j, ?_⟩
    rw [realAffineLine_eq_of_ne_zero (line j) hv]
    exact h a (x j) (hx j).symm
  have hclosed : IsClosed (⋃ l ∈ T, realAffineLine l) :=
    hT.isClosed_biUnion fun l _ ↦ isClosed_realAffineLine l
  have hdense : K ∩ ball z ε ⊆ closure S := by
    intro q hq
    apply _root_.mem_closure_iff.mpr
    intro W hW hqW
    have hne' : (K ∩ (ball z ε ∩ W)).Nonempty := ⟨q, hq.1, hq.2, hqW⟩
    obtain ⟨y, hy, hyB, hyW⟩ := (infinite_restrictedOrbit_inter_of_isOpen hK hmin
      (hinf p hp) (isOpen_ball.inter hW) hne').nonempty
    exact ⟨y, hyW, hy, hyB⟩
  have hcover : K ∩ ball z ε ⊆ ⋃ l ∈ T, realAffineLine l :=
    hdense.trans (closure_minimal hS hclosed)
  apply hKline (coveredByLines_of_covered_open_patch hn hK hinf hmin
    isOpen_ball ⟨z, hz, mem_ball_self hε⟩ ?_)
  refine ⟨hT.toFinset, fun q hq ↦ ?_⟩
  obtain ⟨l, hl, t, ht⟩ := mem_iUnion₂.mp (hcover hq)
  exact ⟨l, hT.mem_toFinset.mpr hl, t, ht.symm⟩

/-- A nonempty relatively open target in a minimal compact restriction receives two
distinct translates with the same nonzero linear part from all points of some
nonempty relatively open source. -/
theorem exists_equal_multiplier_affine_pair_on_open_patch {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {K U : Set ℂ} (hK : IsCompact K) (hinf : ∀ p ∈ K, (restrictedOrbit n r K p).Infinite)
    (hmin : ∀ L : Set ℂ, IsCompact L → L ⊂ K → ∀ p : ℂ, (restrictedOrbit n r L p).Finite)
    (hU : IsOpen U) (hne : (K ∩ U).Nonempty) :
    ∃ (d b c : ℂ) (W : Set ℂ), d ≠ 0 ∧ b ≠ c ∧ IsOpen W ∧ (K ∩ W).Nonempty ∧
      ∀ p ∈ K ∩ W, b + d * p ∈ K ∩ U ∧ c + d * p ∈ K ∩ U := by
  classical
  have hsep {p z : ℂ} {ε : ℝ} (hp : p ∈ K) (hz : z ∈ K) (hε : 0 < ε)
      (d : ↑(restrictedOrbit n r K p ∩ ball z ε) → ℂ)
      (hd : ∀ x, d x ∈ nthRootsFinset n 1) :
      ∃ x y, d x = d y ∧ (x : ℂ) - (y : ℂ) ≠ 0 := by
    let S := restrictedOrbit n r K p ∩ ball z ε
    have hS : S.Infinite :=
      infinite_restrictedOrbit_inter_of_isOpen hK hmin (hinf p hp)
        isOpen_ball ⟨z, hz, mem_ball_self hε⟩
    by_contra! h
    have hs : Finite S :=
      Finite.of_injective (fun x : S ↦ (⟨d x, hd x⟩ : ↥(nthRootsFinset n (1 : ℂ))))
        (fun x y hxy ↦ Subtype.ext (sub_eq_zero.mp (h x y (congrArg Subtype.val hxy))))
    exact hS (Set.finite_coe_iff.mp hs)
  obtain ⟨d, b, c, W, hd, hbc, hW, hWne, hWB⟩ :=
    exists_equal_multiplier_affine_pair_on_open_patch_of_separates hn (r := r) hK hU hne
      (P := fun a ↦ a ≠ 0) hsep
  exact ⟨d, b, c, W, hd, sub_ne_zero.mp hbc, hW, hWne, hWB⟩

end TDCSG.CriticalRadius
