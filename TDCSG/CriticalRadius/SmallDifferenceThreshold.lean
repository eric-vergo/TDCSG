/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SmallDifferencePrefix
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.LineDegree
import TDCSG.CriticalRadius.SupercriticalCosets

/-!
# The threshold for small difference prefixes

An infinite switch walk with bounded transverse offsets in finitely many cosets yields
arbitrarily long prefixes with bounded height jumps and uniformly small difference sets.
This characterizes the limiting small difference condition at the exact radius.
-/

@[expose] public section

open Complex Set
open scoped Finset Pointwise Real

namespace TDCSG.CriticalRadius

open scoped Classical in
private theorem card_smallDifferencePrefixPoints_sub_le {a c : ℕ → ℂ} {b : ℕ → ℤ}
    {m L : ℕ} (F : Finset ℂ)
    (hinj : Function.Injective (fun i ↦ (a i, c i)))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hheight : ∀ i, |b (i + 1) - b i| ≤ (L : ℤ))
    (hF : ∀ u ∈ smallDifferencePrefixPoints a b m - smallDifferencePrefixPoints a b m,
      ∀ v ∈ smallDifferencePrefixPoints a b m - smallDifferencePrefixPoints a b m,
        u.1 = v.1 → u.2 - v.2 ∈ F) :
    let T := smallDifferencePrefixPoints a b m
    #(T - T) ≤ ((4 * L + 1) * #F * (2 * #F)) * #(T.image Prod.fst) := by
  let T := smallDifferencePrefixPoints a b m
  let D := T - T
  let D₀ (j : ℤ) := D.filter fun x ↦ x.1 = j
  -- Translate each nonempty fiber by one of its points.
  have hD₀ (j : ℤ) : #(D₀ j) ≤ #F := by
    by_cases hj : (D₀ j).Nonempty
    · obtain ⟨v, hv⟩ := hj
      refine Finset.card_le_card_of_injOn (fun u : ℤ × ℂ ↦ u.2 - v.2) ?_ ?_
      · intro u hu
        obtain ⟨huD, huj⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvD, hvj⟩ := Finset.mem_filter.mp hv
        exact hF u huD v hvD (huj.trans hvj.symm)
      · intro u hu v' hv' he
        exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv').2.symm)
          (sub_left_injective he)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hj]
  have hmem (i : ℕ) (hi : i ≤ m) : (b i - b 0, a i - a 0) ∈ T :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have hzero : 0 ∈ T := by
    change ((0 : ℤ), (0 : ℂ)) ∈ T
    simpa using hmem 0 (Nat.zero_le m)
  have hTD : T ⊆ D := by
    intro u hu
    simpa only [sub_zero] using Finset.sub_mem_sub hu hzero
  have hT : #T ≤ #(T.image Prod.fst) * #F := by
    refine (Finset.card_le_card (s := T) (t := (T.image Prod.fst).biUnion D₀) ?_).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ hD₀ j)
    exact fun u hu ↦ Finset.mem_biUnion.mpr
      ⟨u.1, Finset.mem_image_of_mem _ hu, Finset.mem_filter.mpr ⟨hTD hu, rfl⟩⟩
  let labels : Finset ℂ := {leftCenter, rightCenter}
  have hlabels : #labels ≤ 2 := by
    simpa [labels] using (Finset.card_insert_le leftCenter ({rightCenter} : Finset ℂ))
  -- A prefix point can occur with either disk label.
  have hlength : m + 1 ≤ #(T.image Prod.fst) * (2 * #F) := by
    have hcard : #(Finset.range (m + 1)) ≤ #(T ×ˢ labels) :=
      Finset.card_le_card_of_injOn (fun i ↦ ((b i - b 0, a i - a 0), c i))
        (fun i hi ↦ Finset.mem_product.mpr
          ⟨hmem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
            by simpa [labels] using hcenter i⟩)
        (fun i _ j _ he ↦ hinj (Prod.ext
          (sub_left_injective (congrArg (fun v : (ℤ × ℂ) × ℂ ↦ v.1.2) he))
          (congrArg (fun v : (ℤ × ℂ) × ℂ ↦ v.2) he)))
    rw [Finset.card_range, Finset.card_product] at hcard
    calc
      m + 1 ≤ #T * #labels := hcard
      _ ≤ (#(T.image Prod.fst) * #F) * 2 := Nat.mul_le_mul hT hlabels
      _ = _ := by ac_rfl
  have hdist (i : ℕ) : |b i - b 0| ≤ (L : ℤ) * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ ≤ |b (i + 1) - b i| + |b i - b 0| := abs_sub_le _ _ _
        _ ≤ (L : ℤ) + (L : ℤ) * i := add_le_add (hheight i) ih
        _ = _ := by rw [Nat.cast_succ, mul_add, mul_one, add_comm]
  have hTdist (u : ℤ × ℂ) (hu : u ∈ T) : |u.1| ≤ (L : ℤ) * m := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact (hdist i).trans (by gcongr; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  let I := Finset.Icc (-(2 * (L : ℤ) * m)) (2 * (L : ℤ) * m)
  have hI : #I = 4 * L * m + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    have hnonneg : 0 ≤ 2 * (L : ℤ) * m := by positivity
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hD : D ⊆ I.biUnion D₀ := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
    refine Finset.mem_biUnion.mpr ⟨u.1 - v.1, Finset.mem_Icc.mpr (abs_le.mp ?_),
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [two_mul, add_mul]
    exact (abs_sub _ _).trans (add_le_add (hTdist u hu) (hTdist v hv))
  change #D ≤ _
  calc
    #D ≤ #I * #F := (Finset.card_le_card hD).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun j _ ↦ hD₀ j)
    _ ≤ ((4 * L + 1) * (m + 1)) * #F := by
      rw [hI]
      apply Nat.mul_le_mul_right
      rw [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
      omega
    _ = (4 * L + 1) * #F * (m + 1) := by ac_rfl
    _ ≤ (4 * L + 1) * #F * (#(T.image Prod.fst) * (2 * #F)) :=
      Nat.mul_le_mul_left _ hlength
    _ = _ := by ac_rfl

/-- An infinite switch walk covered by finitely many cosets with bounded transverse
offsets and a jointly proper integer height gives small difference prefixes at its radius. -/
theorem exists_small_difference_prefixes_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {d : ℕ} (w : H →+ (Fin d → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} {r : ℝ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ L C : ℕ, ∀ m, HasSmallDifferenceSwitchPrefix n L C m r := by
  classical
  obtain ⟨x, y, hinj, hrange, hxy⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hmatch (i : ℕ) : ∃ j, a j = x i ∧ c j = y i := by
    obtain ⟨j, hj⟩ := hrange (mem_range_self i)
    exact ⟨j, Prod.mk.inj hj⟩
  have hx (i : ℕ) : dist p (x i) ≤ r := by
    obtain ⟨j, hj, _⟩ := hmatch i
    rw [← hj]
    exact hactive j
  have hy (i : ℕ) : y i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨j, _, hj⟩ := hmatch i
    rw [← hj]
    exact hcenter j
  have hcover (i : ℕ) : ∃ t ∈ A, ∃ z : H, x i = t + (z : ℂ) ∧ ‖w z‖ ≤ B := by
    obtain ⟨j, hj, _⟩ := hmatch i
    rw [← hj]
    exact hcoset j
  choose t ht z hz hw using hcover
  let b (i : ℕ) := h (z i)
  have hstep_fin : (range fun i ↦ z (i + 1) - z i).Finite := by
    apply Set.Finite.of_finite_image (f := fun u : H ↦ (u : ℂ)) ?_ Subtype.val_injective.injOn
    refine (((finite_range_switch_displacement hn hy hxy).prod
      (A - A).finite_toSet).image fun u : ℂ × ℂ ↦ u.1 - u.2).subset ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨(x (i + 1) - x i, t (i + 1) - t i),
      ⟨mem_range_self i, Finset.sub_mem_sub (ht (i + 1)) (ht i)⟩, ?_⟩
    rw [hz (i + 1), hz i]
    change _ = (z (i + 1) : ℂ) - (z i : ℂ)
    ring
  obtain ⟨L, hL⟩ := (hstep_fin.image fun u ↦ (h u).natAbs).bddAbove
  have hheight (i : ℕ) : |b (i + 1) - b i| ≤ (L : ℤ) := by
    rw [← h.map_sub, Int.abs_eq_natAbs]
    exact_mod_cast hL (mem_image_of_mem (fun u ↦ (h u).natAbs) (mem_range_self i))
  obtain ⟨S, hS⟩ := (A.finite_toSet.image fun u ↦ ‖u‖).bddAbove
  let R := max (‖p‖ + r + S) B
  have hzbound (i : ℕ) : ‖(z i : ℂ)‖ ≤ R := calc
    _ = ‖x i - t i‖ := by rw [hz i, add_sub_cancel_left]
    _ ≤ ‖x i‖ + ‖t i‖ := norm_sub_le _ _
    _ ≤ ‖p‖ + r + S := by
      refine add_le_add ?_ (hS (mem_image_of_mem _ (ht i)))
      rw [← sub_add_cancel (x i) p]
      refine (norm_add_le _ _).trans ?_
      rw [add_comm ‖p‖ r]
      exact add_le_add (by simpa only [dist_eq_norm, norm_sub_rev p (x i)] using hx i) le_rfl
    _ ≤ R := le_max_left _ _
  have hwbound (i : ℕ) : ‖w (z i)‖ ≤ R := (hw i).trans (le_max_right _ _)
  -- Offsets of two equal-height differences differ by a bounded element of height zero.
  let G := (hproper 0 (4 * R)).toFinset
  let F := ((A - A) - (A - A)) + G.image (fun u : H ↦ (u : ℂ))
  have hnorm {V : Type} [SeminormedAddGroup V] {u₁ u₂ u₃ u₄ : V}
      (h₁ : ‖u₁‖ ≤ R) (h₂ : ‖u₂‖ ≤ R) (h₃ : ‖u₃‖ ≤ R) (h₄ : ‖u₄‖ ≤ R) :
      ‖(u₁ - u₂) - (u₃ - u₄)‖ ≤ 4 * R := by
    have h₁₂ := (norm_sub_le u₁ u₂).trans (add_le_add h₁ h₂)
    have h₃₄ := (norm_sub_le u₃ u₄).trans (add_le_add h₃ h₄)
    exact (norm_sub_le _ _).trans ((add_le_add h₁₂ h₃₄).trans (by linarith))
  refine ⟨L, (4 * L + 1) * #F * (2 * #F), fun m ↦
    ⟨m, p, x, y, b, le_rfl, hinj.injOn, fun i _ ↦ hy i, fun i _ ↦ hx i,
      fun i _ ↦ hxy i, fun i _ ↦ hheight i, ?_⟩⟩
  refine card_smallDifferencePrefixPoints_sub_le F hinj hy hheight ?_
  intro u hu v hv huv
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_sub.mp hu
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_sub.mp hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu₁
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu₂
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv₁
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv₂
  let q := (z i - z j) - (z k - z l)
  have hq : q ∈ G := by
    refine (hproper 0 (4 * R)).mem_toFinset.mpr ⟨?_, ?_, ?_⟩
    · have he : b i - b j = b k - b l := by
        simpa only [Prod.fst_sub, sub_sub_sub_cancel_right] using huv
      dsimp only [b] at he
      simp only [q, map_sub, he, sub_self, abs_zero, le_refl]
    · exact hnorm (hzbound i) (hzbound j) (hzbound k) (hzbound l)
    · simpa only [q, map_sub] using hnorm (hwbound i) (hwbound j) (hwbound k) (hwbound l)
  refine Finset.mem_add.mpr ⟨(t i - t j) - (t k - t l), ?_, (q : ℂ),
    Finset.mem_image_of_mem _ hq, ?_⟩
  · exact Finset.sub_mem_sub (Finset.sub_mem_sub (ht i) (ht j)) (Finset.sub_mem_sub (ht k) (ht l))
  · simp only [q, AddSubgroup.coe_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
    rw [hz i, hz j, hz k, hz l]
    abel

/-- The radii admitting small difference prefixes of every length at enlarged radii
with uniform bounds on the height jumps and the difference sets. -/
def smallDifferenceRadii (n : ℕ) : Set ℝ :=
  {r | ∃ L C : ℕ, ∀ m, HasSmallDifferenceSwitchPrefix n L C m (r + 1 / ((m : ℝ) + 1))}

/-- Small difference prefixes at the enlarged radii exist exactly when they exist
at the limiting radius with uniform bounds. -/
theorem mem_smallDifferenceRadii_iff {n : ℕ} (hn : n ≠ 0) {r : ℝ} :
    r ∈ smallDifferenceRadii n ↔ ∃ L C : ℕ, ∀ m, HasSmallDifferenceSwitchPrefix n L C m r := by
  refine ⟨?_, ?_⟩
  · rintro ⟨L, C, hprefix⟩
    obtain ⟨p, a, c, H, h, d, w, B, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
      exists_infinite_switch_walk_of_small_difference_prefixes hn hprefix
    exact exists_small_difference_prefixes_of_bounded_transverse_walk hn {a 0} H h w B
      (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩) hinf
      (fun i ↦ ⟨a 0, Finset.mem_singleton_self _, hcover i⟩) hcenter hactive hstep
  · rintro ⟨L, C, hprefix⟩
    refine ⟨L, C, fun m ↦ ?_⟩
    obtain ⟨k, p, a, c, b, hlength, hinj, hcenter, hactive, hstep, hheight, hcard⟩ := hprefix m
    exact ⟨k, p, a, c, b, hlength, hinj, hcenter, fun i hi ↦
      (hactive i hi).trans (le_add_of_nonneg_right (by positivity)), hstep, hheight, hcard⟩

/-- An infinite-range switch walk covered by finitely many cosets of a subgroup with a proper
integer height gives small difference prefixes at its radius. -/
theorem mem_smallDifferenceRadii_of_infinite_switch_walk_with_finite_coset_cover {n : ℕ}
    (hn : n ≠ 0) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : ∀ i, ∃ b ∈ A, a i - b ∈ H) : r ∈ smallDifferenceRadii n := by
  refine (mem_smallDifferenceRadii_iff hn).2
    (exists_small_difference_prefixes_of_bounded_transverse_walk
      hn A H h (0 : H →+ (Fin 0 → ℝ)) 0
      (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
      hinf ?_ hcenter hactive hstep)
  intro i
  obtain ⟨b, hb, hi⟩ := hcover i
  exact ⟨b, hb, ⟨a i - b, hi⟩, by simp, by simp⟩

/-- Above the critical radius, uniform bounds on height jumps and difference sets
work for all prefix lengths. -/
theorem Ioi_criticalRadius_subset_smallDifferenceRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    Ioi (criticalRadius n) ⊆ smallDifferenceRadii n := by
  intro r hr
  obtain ⟨p, a, c, A, H, h, hproper, _, _, hinf, hcenter, hactive, hstep, _, hcover⟩ :=
    exists_infinite_switch_walk_with_finite_coset_cover_of_criticalRadius_lt hn (mem_Ioi.1 hr)
  exact mem_smallDifferenceRadii_of_infinite_switch_walk_with_finite_coset_cover
    (order_ne_zero_of_nonempty hn) A H h hproper hinf hcenter hactive hstep hcover

/-- Arbitrarily long small difference prefixes force the limiting radius to be
at least the critical radius. -/
theorem smallDifferenceRadii_subset_Ici_criticalRadius {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    smallDifferenceRadii n ⊆ Ici (criticalRadius n) := by
  rintro r ⟨L, C, hprefix⟩
  have hn₀ := order_ne_zero_of_nonempty hn
  obtain ⟨p, a, c, _, _, _, _, _, _, hinf, hcenter, hactive, hstep, _⟩ :=
    exists_infinite_switch_walk_of_small_difference_prefixes hn₀ hprefix
  exact criticalRadius_le ((infinite_GG_iff_exists_infinite_switch_walk hn₀).2
    ⟨p, a, c, hinf, hcenter, hactive, hstep⟩)

/-- The infimum of the radii with small difference prefixes is the critical radius. -/
theorem criticalRadius_eq_sInf_smallDifferenceRadii {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    criticalRadius n = sInf (smallDifferenceRadii n) := by
  have hne : (Ioi (criticalRadius n)).Nonempty := nonempty_Ioi
  have hsub := Ioi_criticalRadius_subset_smallDifferenceRadii hn
  have hlower := smallDifferenceRadii_subset_Ici_criticalRadius hn
  apply le_antisymm
  · exact le_csInf (hne.mono hsub) fun _ hr ↦ hlower hr
  · calc
      sInf (smallDifferenceRadii n) ≤ sInf (Ioi (criticalRadius n)) :=
        csInf_le_csInf ⟨criticalRadius n, fun _ hr ↦ hlower hr⟩ hne hsub
      _ = criticalRadius n := csInf_Ioi

/-- If the small difference threshold is attained, it is algebraic over the rationals. -/
theorem isAlgebraic_criticalRadius_of_mem_smallDifferenceRadii {n : ℕ}
    (h : criticalRadius n ∈ smallDifferenceRadii n) : IsAlgebraic ℚ (criticalRadius n) := by
  by_cases hn : (infiniteRadii n).Nonempty
  · obtain ⟨L, C, hprefix⟩ := h
    exact isAlgebraic_criticalRadius_of_small_difference_prefixes
      (order_ne_zero_of_nonempty hn) hprefix
  · exact isAlgebraic_criticalRadius_of_not_nonempty hn

/-- At orders greater than two, attaining the small difference threshold bounds the
rational degree of the critical radius by twice the degree of the rotation field. -/
theorem natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_mem_smallDifferenceRadii
    {n : ℕ} (hn : 2 < n) (h : criticalRadius n ∈ smallDifferenceRadii n) :
    (minpoly ℚ (criticalRadius n)).natDegree ≤ 2 * Module.finrank ℚ (cyclotomicField n) := by
  obtain ⟨L, C, hprefix⟩ := h
  obtain ⟨p, a, c, H, h, d, w, B, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_of_small_difference_prefixes (by omega) hprefix
  exact natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_bounded_transverse_walk
    hn {a 0} H h w B (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩)
    hinf (fun i ↦ ⟨a 0, Finset.mem_singleton_self _, hcover i⟩) hcenter hactive hstep

end TDCSG.CriticalRadius
