/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ParallelSlices
public import TDCSG.CriticalRadius.RestrictedLines
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.Nonempty

/-!
# Switch walks on algebraic lines

An injective switch walk covered by finitely many algebraic lines eventually follows
parallel lines with algebraic heights. This gives a witness at the original radius and
proves algebraicity when that radius is critical.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

open Complex Polynomial Set
open scoped Real

/-- An infinite switch walk at radius `r` contained in finitely many parallel slices
with algebraic unit direction and algebraic signed heights relative to its seed. -/
def HasAlgebraicSliceWalk (n : ℕ) (r : ℝ) : Prop :=
  ∃ (p V : ℂ) (a c : ℕ → ℂ), ‖V‖ = 1 ∧ IsAlgebraic ℚ V ∧ (range a).Infinite ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
    (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    (range fun i ↦ ((a i - p) / V).im).Finite ∧ ∀ i, IsAlgebraic ℚ ((a i - p) / V).im

/-- An algebraic slice walk remains active as the radius increases. -/
theorem HasAlgebraicSliceWalk.mono {n : ℕ} {r s : ℝ} (h : HasAlgebraicSliceWalk n r)
    (hrs : r ≤ s) : HasAlgebraicSliceWalk n s := by
  obtain ⟨p, V, a, c, hV, hVa, ha, hc, hactive, hstep, hf, halg⟩ := h
  exact ⟨p, V, a, c, hV, hVa, ha, hc, fun i ↦ (hactive i).trans hrs, hstep, hf, halg⟩

/-- At order zero the switch steps allow only finitely many walk positions. -/
theorem HasAlgebraicSliceWalk.ne_zero {n : ℕ} {r : ℝ} (h : HasAlgebraicSliceWalk n r) :
    n ≠ 0 := by
  rintro rfl
  obtain ⟨p, V, a, c, _, _, ha, hc, _, hstep, _, _⟩ := h
  have hpos (i : ℕ) : a i = a 0 - c 0 + c i := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      simp only [Nat.cast_zero, div_zero, neg_zero, exp_zero, one_pow, one_mul] at hk
      linear_combination hk + ih
  refine ha ((((finite_singleton rightCenter).insert leftCenter).image
    (fun z ↦ a 0 - c 0 + z)).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨c i, hc i, (hpos i).symm⟩

/-- An infinite algebraic slice walk gives an infinite matching two-disk group. -/
theorem HasAlgebraicSliceWalk.infinite_GG {n : ℕ} {r : ℝ} (h : HasAlgebraicSliceWalk n r) :
    Infinite (GG n n r r) := by
  have hn := h.ne_zero
  obtain ⟨p, _, a, c, _, _, ha, hc, hactive, hstep, _, _⟩ := h
  exact (infinite_GG_iff_exists_infinite_switch_walk hn).2 ⟨p, a, c, ha, hc, hactive, hstep⟩

/-- Only order five and orders at least seven admit an infinite algebraic slice walk. -/
theorem HasAlgebraicSliceWalk.order {n : ℕ} {r : ℝ} (h : HasAlgebraicSliceWalk n r) :
    n = 5 ∨ 7 ≤ n :=
  infiniteRadii_nonempty_iff.1 ⟨r, mem_infiniteRadii.2 h.infinite_GG⟩

/-- If the matching group is finite at every radius, no radius admits an algebraic slice walk. -/
theorem not_hasAlgebraicSliceWalk_of_not_nonempty {n : ℕ} {r : ℝ}
    (h : ¬ (infiniteRadii n).Nonempty) : ¬ HasAlgebraicSliceWalk n r :=
  fun hw ↦ h ⟨r, mem_infiniteRadii.2 hw.infinite_GG⟩

/-- An algebraic slice walk at the critical radius forces that radius to be algebraic. -/
theorem HasAlgebraicSliceWalk.isAlgebraic_criticalRadius {n : ℕ}
    (h : HasAlgebraicSliceWalk n (criticalRadius n)) : IsAlgebraic ℚ (criticalRadius n) := by
  have hn := h.ne_zero
  obtain ⟨p, V, a, c, hV, hVa, ha, hc, hactive, hstep, hf, halg⟩ := h
  exact isAlgebraic_criticalRadius_of_parallel_slices hn hV hVa ha hc hactive hstep hf halg

/-- Every point of `S` lies on one of finitely many real affine lines in `ℂ` with
algebraic anchors and directions. A zero direction represents a singleton. -/
def CoveredByAlgebraicLines (S : Set ℂ) : Prop :=
  ∃ T : Finset (ℂ × ℂ), (∀ l ∈ T, IsAlgebraic ℚ l.1 ∧ IsAlgebraic ℚ l.2) ∧
    ∀ x ∈ S, ∃ l ∈ T, ∃ t : ℝ, x = l.1 + (t : ℂ) * l.2

/-- Past a finite prefix, every value of a finite-range sequence occurs at another index. -/
private theorem exists_repeated_value_on_tail {α : Type*} (f : ℕ → α)
    (hf : (range f).Finite) : ∃ N, ∀ i, N ≤ i → ∃ j, j ≠ i ∧ f j = f i := by
  let S : Set ℕ := {i | ∀ j, f j = f i → j = i}
  have hS : S.Finite := (hf.subset (image_subset_range f S)).of_finite_image (by
    intro i hi j _ hij
    exact (hi j hij.symm).symm)
  obtain ⟨B, hB⟩ := bddAbove_def.mp hS.bddAbove
  refine ⟨B + 1, fun i hi ↦ ?_⟩
  by_contra h
  have hs : i ∈ S := fun j hj ↦ by
    by_contra hji
    exact h ⟨j, hji, hj⟩
  exact (Nat.not_succ_le_self B) (hi.trans (hB i hs))

/-- When a step repeats with the same line labels, displacement, and source center,
the difference between the two source points is a nonzero real multiple of both
line directions. Far enough along the walk, every step has such a repetition. -/
theorem exists_parallel_tail {p : ℂ} {a c : ℕ → ℂ} {l : ℕ → ℂ × ℂ} {t : ℕ → ℝ}
    (hpos : ∀ i, a i - p = (l i).1 + (t i : ℂ) * (l i).2)
    (hinj : Function.Injective (fun i ↦ (a i, c i))) (hl : (range l).Finite)
    (hc : (range c).Finite) (hδ : (range fun i ↦ a (i + 1) - a i).Finite) :
    ∃ N, (l N).2 ≠ 0 ∧ ∀ i, (l (N + i)).2 ≠ 0 ∧
      ∃ s : ℝ, (l (N + i)).2 = (s : ℂ) * (l N).2 := by
  let δ (i : ℕ) := a (i + 1) - a i
  let color (i : ℕ) := (l i, l (i + 1), δ i, c i)
  have hcolor : (range color).Finite := by
    refine (hl.prod (hl.prod (hδ.prod hc))).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, mem_range_self (i + 1), mem_range_self i, mem_range_self i⟩
  obtain ⟨N, hrepeat⟩ := exists_repeated_value_on_tail color hcolor
  have hdiff (i j : ℕ) (hij : l j = l i) :
      a j - a i = ((t j - t i : ℝ) : ℂ) * (l i).2 := by
    have hj := hpos j
    rw [hij] at hj
    rw [ofReal_sub]
    linear_combination hj - hpos i
  have hparallel (i : ℕ) (hi : N ≤ i) :
      (l i).2 ≠ 0 ∧ ∃ s : ℝ, (l (i + 1)).2 = (s : ℂ) * (l i).2 := by
    obtain ⟨j, hji, hj⟩ := hrepeat i hi
    have ⟨h₁, h₂, hshift, hcenter⟩ : l j = l i ∧ l (j + 1) = l (i + 1) ∧
        δ j = δ i ∧ c j = c i := by
      simpa only [color, Prod.mk.injEq] using hj
    have hd : a j - a i ≠ 0 :=
      fun h ↦ hji (hinj (Prod.ext (sub_eq_zero.mp h) hcenter))
    have heq : a (j + 1) - a (i + 1) = a j - a i := by
      dsimp only [δ] at hshift
      linear_combination hshift
    have hmul := (hdiff i j h₁).symm.trans (heq.symm.trans (hdiff (i + 1) (j + 1) h₂))
    have ht : t (j + 1) - t (i + 1) ≠ 0 := by
      intro h
      apply hd
      rw [← heq, hdiff _ _ h₂, h, ofReal_zero, zero_mul]
    refine ⟨fun h ↦ hd (by rw [hdiff i j h₁, h, mul_zero]),
      (t j - t i) / (t (j + 1) - t (i + 1)), ?_⟩
    rw [ofReal_div, div_mul_eq_mul_div]
    exact (eq_div_iff (ofReal_ne_zero.mpr ht)).2 ((mul_comm _ _).trans hmul.symm)
  refine ⟨N, (hparallel N le_rfl).1, ?_⟩
  intro i
  refine ⟨(hparallel _ (Nat.le_add_right N i)).1, ?_⟩
  induction i with
  | zero => exact ⟨1, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨z, hz⟩ := (hparallel (N + i) (Nat.le_add_right N i)).2
    refine ⟨z * s, ?_⟩
    rw [← Nat.add_assoc, hz, hs, ofReal_mul, mul_assoc]

/-- From an infinite switch walk on finitely many algebraic lines relative to its seed,
extract an infinite walk on parallel algebraic slices at the same radius. -/
theorem hasAlgebraicSliceWalk_of_algebraic_lines {n : ℕ} {r : ℝ} (hn : n ≠ 0) {p : ℂ}
    {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : CoveredByAlgebraicLines (range fun i ↦ a i - p)) : HasAlgebraicSliceWalk n r := by
  classical
  obtain ⟨a', c', hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hmem (i : ℕ) : ∃ j, (a j, c j) = (a' i, c' i) := hsub (mem_range_self i)
  choose j hj using hmem
  have ha' (i : ℕ) : a (j i) = a' i := congrArg Prod.fst (hj i)
  have hc' (i : ℕ) : c (j i) = c' i := congrArg Prod.snd (hj i)
  have hcenter' (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) :=
    hc' i ▸ hcenter (j i)
  have hcenters : (range c').Finite := ((finite_singleton rightCenter).insert leftCenter).subset (by
    rintro _ ⟨i, rfl⟩
    exact hcenter' i)
  obtain ⟨T, hT, hcover⟩ := hcover
  have hlines (i : ℕ) : ∃ l ∈ T, ∃ t : ℝ, a' i - p = l.1 + (t : ℂ) * l.2 := by
    apply hcover
    exact ⟨j i, congrArg (· - p) (ha' i)⟩
  choose l hl t hpos using hlines
  have hfinite : (range l).Finite := T.finite_toSet.subset (range_subset_iff.2 hl)
  obtain ⟨N, hdir, hparallel⟩ := exists_parallel_tail hpos hinj hfinite hcenters
    (finite_range_switch_displacement hn hcenter' hstep')
  let v := (l N).2
  let V := v / (‖v‖ : ℂ)
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hdir
  have hV : ‖V‖ = 1 := by
    dsimp only [V]
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnorm]
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hv : IsAlgebraic ℚ v := (hT _ (hl N)).2
  have hnormAlg : IsAlgebraic ℚ ‖v‖ := by
    simpa only [dist_zero_right] using isAlgebraic_dist hv isAlgebraic_zero
  have hVa : IsAlgebraic ℚ V := by
    dsimp only [V]
    rw [div_eq_mul_inv]
    exact hv.mul ((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).2 hnormAlg).inv
  have hscale : v = (‖v‖ : ℂ) * V := by
    dsimp only [V]
    rw [mul_comm, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hnorm)]
  have hheight (i : ℕ) : ((a' (N + i) - p) / V).im = ((l (N + i)).1 / V).im := by
    obtain ⟨s, hs⟩ := (hparallel i).2
    have hs' : (l (N + i)).2 = (s : ℂ) * ((‖v‖ : ℂ) * V) :=
      hs.trans (congrArg (fun z : ℂ ↦ (s : ℂ) * z) hscale)
    have hscaled : (t (N + i) : ℂ) * (l (N + i)).2 / V =
        ((t (N + i) * s * ‖v‖ : ℝ) : ℂ) := by
      rw [hs', ofReal_mul, ofReal_mul, ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ hV₀]
    rw [hpos, add_div, hscaled, add_im, ofReal_im, add_zero]
  refine ⟨p, V, fun i ↦ a' (N + i), fun i ↦ c' (N + i), hV, hVa, ?_,
    fun i ↦ hcenter' (N + i), ?_, ?_, ?_, ?_⟩
  · intro hfin
    have hpair : (range fun i ↦ (a' (N + i), c' (N + i))).Finite :=
      (hfin.prod hcenters).subset (by
        rintro _ ⟨i, rfl⟩
        exact ⟨mem_range_self i, mem_range_self (N + i)⟩)
    exact infinite_range_of_injective (fun _ _ h ↦ Nat.add_left_cancel (hinj h)) hpair
  · intro i
    change dist p (a' (N + i)) ≤ r
    exact ha' (N + i) ▸ hactive (j (N + i))
  · intro i
    simpa only [Nat.add_assoc] using hstep' (N + i)
  · refine (T.finite_toSet.image fun l ↦ (l.1 / V).im).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨l (N + i), hl (N + i), (hheight i).symm⟩
  · intro i
    change IsAlgebraic ℚ ((a' (N + i) - p) / V).im
    rw [hheight i, div_eq_mul_inv]
    exact isAlgebraic_im ((hT _ (hl (N + i))).1.mul hVa.inv)

/-- An infinite switch walk at the critical radius forces algebraicity if its positions
relative to the seed lie on finitely many algebraic lines. -/
theorem isAlgebraic_criticalRadius_of_algebraic_lines {n : ℕ} (hn : n ≠ 0) {p : ℂ}
    {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : CoveredByAlgebraicLines (range fun i ↦ a i - p)) :
    IsAlgebraic ℚ (criticalRadius n) :=
  HasAlgebraicSliceWalk.isAlgebraic_criticalRadius
    (hasAlgebraicSliceWalk_of_algebraic_lines hn hinf hcenter hactive hstep hcover)

/-- An infinite restricted orbit on finitely many algebraic lines gives an algebraic
slice walk at the same radius. -/
theorem hasAlgebraicSliceWalk_of_infinite_restrictedOrbit_algebraic_lines
    {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ} (hn : n ≠ 0) (hK : CoveredByAlgebraicLines K)
    (hp : (restrictedOrbit n r K p).Infinite) : HasAlgebraicSliceWalk n r := by
  classical
  obtain ⟨a, c, _, ha, hc, hactive, hstep, _, heval⟩ :=
    SwitchWalk.exists_of_infinite_restrictedOrbit hn hp
  apply hasAlgebraicSliceWalk_of_algebraic_lines hn ha hc hactive hstep
  obtain ⟨T, hT, hcover⟩ := hK
  let centers : Finset ℂ := {leftCenter, rightCenter}
  let pullback (v : (ℂ × ℂ) × ℂ × ℂ) : ℂ × ℂ :=
    ((v.2.1 - v.1.1) / v.2.2, -v.1.2 / v.2.2)
  refine ⟨(T.product (centers.product (nthRootsFinset n (1 : ℂ)))).image pullback, ?_, ?_⟩
  · intro l hl
    obtain ⟨⟨u, b, z⟩, hv, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hu, hbz⟩ := Finset.mem_product.mp hv
    obtain ⟨hb, hz⟩ := Finset.mem_product.mp hbz
    have hbalg : IsAlgebraic ℚ b :=
      isAlgebraic_of_mem_centers (by simpa [centers] using hb)
    have hzalg : IsAlgebraic ℚ z :=
      isAlgebraic_of_pow_eq_one hn ((mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).1 hz)
    obtain ⟨hanchor, hdir⟩ := hT _ hu
    simpa only [pullback, div_eq_mul_inv] using
      ⟨(hbalg.sub hanchor).mul hzalg.inv, hdir.neg.mul hzalg.inv⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨z, hz, hi⟩ := heval i
    obtain ⟨l, hl, t, ht⟩ := hcover _ hi
    have hc' : c i ∈ centers := by simpa [centers] using hc i
    have hz₀ : z ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hz
    refine ⟨pullback (l, c i, z), Finset.mem_image_of_mem _ (Finset.mem_product.2
      ⟨hl, Finset.mem_product.2 ⟨hc', hz⟩⟩), t, ?_⟩
    calc
      a i - p = (c i - (c i + z * (p - a i))) / z := by
        apply (eq_div_iff hz₀).2
        ring
      _ = (pullback (l, c i, z)).1 + (t : ℂ) * (pullback (l, c i, z)).2 := by
        rw [ht]
        dsimp only [pullback]
        ring

/-- An infinite restricted orbit in a set covered by finitely many algebraic lines
forces the critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_infinite_restrictedOrbit_algebraic_lines
    {n : ℕ} {K : Set ℂ} {p : ℂ} (hn : n ≠ 0) (hK : CoveredByAlgebraicLines K)
    (hp : (restrictedOrbit n (criticalRadius n) K p).Infinite) :
    IsAlgebraic ℚ (criticalRadius n) :=
  HasAlgebraicSliceWalk.isAlgebraic_criticalRadius
    (hasAlgebraicSliceWalk_of_infinite_restrictedOrbit_algebraic_lines hn hK hp)

/-- A union of sets covered by finitely many algebraic lines has such a cover. -/
private theorem CoveredByAlgebraicLines.union {S T : Set ℂ} (hS : CoveredByAlgebraicLines S)
    (hT : CoveredByAlgebraicLines T) : CoveredByAlgebraicLines (S ∪ T) := by
  classical
  obtain ⟨A, hA, hcoverA⟩ := hS
  obtain ⟨B, hB, hcoverB⟩ := hT
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_union.mp hl with hl | hl
    · exact hA l hl
    · exact hB l hl
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨l, hl, t, ht⟩ := hcoverA x hx
      exact ⟨l, Finset.mem_union_left _ hl, t, ht⟩
    · obtain ⟨l, hl, t, ht⟩ := hcoverB x hx
      exact ⟨l, Finset.mem_union_right _ hl, t, ht⟩

/-- A rotation of an algebraic line cover about an algebraic centre preserves algebraicity. -/
private theorem CoveredByAlgebraicLines.rotation_image {S : Set ℂ} (hS : CoveredByAlgebraicLines S)
    {n : ℕ} (hn : n ≠ 0) {c : ℂ} (hc : IsAlgebraic ℚ c) :
    CoveredByAlgebraicLines (rotation n c '' S) := by
  classical
  let q := exp (-(2 * π * I / n))
  have hq : IsAlgebraic ℚ q := isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  let f (l : ℂ × ℂ) : ℂ × ℂ := (rotation n c l.1, q * l.2)
  obtain ⟨T, hT, hcover⟩ := hS
  refine ⟨T.image f, ?_, ?_⟩
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨ha, hd⟩ := hT u hu
    exact ⟨hc.add (hq.mul (ha.sub hc)), hq.mul hd⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨l, hl, t, rfl⟩ := hcover x hx
    refine ⟨f l, Finset.mem_image_of_mem _ hl, t, ?_⟩
    dsimp only [f, q, rotation]
    ring

/-- Rotations about the disk centres through bounded-length words preserve finite
algebraic line covers. -/
theorem CoveredByAlgebraicLines.rotationImages {S : Set ℂ} (hS : CoveredByAlgebraicLines S)
    {n : ℕ} (hn : n ≠ 0) (k : ℕ) : CoveredByAlgebraicLines (rotationImages n S k) := by
  have hl : IsAlgebraic ℚ leftCenter := isAlgebraic_of_mem_centers (by simp)
  have hr : IsAlgebraic ℚ rightCenter := isAlgebraic_of_mem_centers (by simp)
  induction k with
  | zero => exact hS
  | succ _ ih => exact ih.union ((ih.rotation_image hn hl).union (ih.rotation_image hn hr))

/-- Infinitely many reachable returns to an algebraic chord give an algebraic slice
walk at the same radius. -/
theorem hasAlgebraicSliceWalk_of_chordReach {n : ℕ} {r : ℝ} {p V : ℂ}
    {W : List (List Letter)} (hV : V ≠ 0) (hp : IsAlgebraic ℚ p) (hVa : IsAlgebraic ℚ V)
    (h : {s | ChordReach n r p V W 0 s}.Infinite) : HasAlgebraicSliceWalk n r := by
  have hn := ne_zero_of_infinite_chordReach hV h
  have hline : CoveredByAlgebraicLines (range fun t : ℝ ↦ p + (t : ℂ) * V) := by
    refine ⟨{(p, V)}, ?_, ?_⟩
    · intro l hl
      obtain rfl := Finset.mem_singleton.mp hl
      exact ⟨hp, hVa⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(p, V), Finset.mem_singleton_self _, t, rfl⟩
  exact hasAlgebraicSliceWalk_of_infinite_restrictedOrbit_algebraic_lines hn
    (hline.rotationImages hn _) (infinite_restrictedOrbit_rotationImages_of_chordReach hn hV h)

end TDCSG.CriticalRadius

end
