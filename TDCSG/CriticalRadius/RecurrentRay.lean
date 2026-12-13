/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RaySplit
import TDCSG.ForMathlib.LagDisplacements

/-!
# Uniformly recurrent limits of switch rays

At nonzero order the limits of shifts of a ray still satisfy the switch equations and
injectivity. The relative positions and the physical labels in any fixed finite block have
only finitely many possibilities. A minimal compact set of such limits gives a ray on which
each neighbourhood of any observed pattern recurs with bounded gaps.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- The one-sided sequence of switch states starting at index `j`. -/
def switchRayShift (a c : ℕ → ℂ) (j i : ℕ) : ℂ × ℂ := (a (j + i), c (j + i))

/-- A limit of arbitrarily late shifts, with convergence in the product topology. -/
def IsSwitchRayLimit (a c b d : ℕ → ℂ) : Prop :=
  ∀ j, (fun i ↦ (b i, d i)) ∈ closure (switchRayShift a c '' Ici j)

/-- Every open set meeting the shift orbit closure is visited with bounded forward gaps. -/
def IsRecurrentSwitchRay (a c : ℕ → ℂ) : Prop :=
  ∀ {U : Set (ℕ → ℂ × ℂ)}, IsOpen U → (U ∩ closure (range (switchRayShift a c))).Nonempty →
    ∃ B : ℕ, ∀ j, ∃ k ≤ B, switchRayShift a c (j + k) ∈ U

variable {a c b d : ℕ → ℂ} {n : ℕ} {r : ℝ} {p V : ℂ}

/-- Every continuous observation on a limit ray takes values in the closure of the
corresponding observations on every tail of the original ray. -/
theorem IsSwitchRayLimit.closure_subset (hl : IsSwitchRayLimit a c b d)
    {X : Type*} [TopologicalSpace X] {f : ℂ × ℂ → X} (hf : Continuous f) (j : ℕ) :
    closure (range fun i ↦ f (b i, d i)) ⊆ closure ((fun i ↦ f (a i, c i)) '' Ici j) := by
  refine closure_minimal (range_subset_iff.mpr fun i ↦ ?_) isClosed_closure
  have hmap : MapsTo (fun x ↦ f (x i)) (switchRayShift a c '' Ici j)
      ((fun i ↦ f (a i, c i)) '' Ici j) := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k + i, le_trans hk (Nat.le_add_right _ _), rfl⟩
  exact hmap.closure (hf.comp (continuous_apply i)) (hl j)

/-- Offset limits persist on every original tail. -/
theorem IsSwitchRayLimit.offsets_subset (hl : IsSwitchRayLimit a c b d) (p : ℂ) (j : ℕ) :
    closure (range fun i ↦ p - b i) ⊆ closure ((fun i ↦ p - a i) '' Ici j) :=
  hl.closure_subset (continuous_const.sub continuous_fst) j

/-- Offset limits with a prescribed physical label persist on every original tail. -/
theorem IsSwitchRayLimit.states_subset (hl : IsSwitchRayLimit a c b d) (p : ℂ) (j : ℕ) :
    closure (range fun i ↦ (p - b i, d i)) ⊆ closure ((fun i ↦ (p - a i, c i)) '' Ici j) :=
  hl.closure_subset ((continuous_const.sub continuous_fst).prodMk continuous_snd) j

/-- With finitely many heights the limiting ray stays on the same lines. -/
theorem IsSwitchRayLimit.heights_subset (hl : IsSwitchRayLimit a c b d)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    (range fun i ↦ ((b i - p) / V).im) ⊆ range fun i ↦ ((a i - p) / V).im := by
  have hh : Continuous (fun x : ℂ × ℂ ↦ ((x.1 - p) / V).im) :=
    continuous_im.comp ((continuous_fst.sub continuous_const).div_const _)
  exact subset_closure.trans ((hl.closure_subset hh 0).trans
    (closure_minimal (image_subset_range _ _) hf.isClosed))

/-- Uniform recurrence passes to continuous observations of single states. -/
theorem IsRecurrentSwitchRay.bounded_gap_of_continuous (hr : IsRecurrentSwitchRay b d)
    {X : Type*} [TopologicalSpace X] {f : ℂ × ℂ → X} (hf : Continuous f)
    {U : Set X} {z : X} (hU : IsOpen U) (hz : z ∈ closure (range fun i ↦ f (b i, d i)))
    (hzu : z ∈ U) : ∃ B : ℕ, ∀ j, ∃ k ≤ B, f (b (j + k), d (j + k)) ∈ U := by
  obtain ⟨_, hi, i, rfl⟩ := mem_closure_iff.mp hz U hU hzu
  exact hr (U := (fun y ↦ f (y 0)) ⁻¹' U) (hU.preimage (hf.comp (continuous_apply 0)))
    ⟨switchRayShift b d i, hi, subset_closure (mem_range_self i)⟩

/-- Every neighbourhood of an offset limit is visited with bounded forward gaps. -/
theorem IsRecurrentSwitchRay.bounded_gap (hr : IsRecurrentSwitchRay b d)
    {U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ closure (range fun i ↦ p - b i))
    (hzu : z ∈ U) : ∃ B : ℕ, ∀ j, ∃ k ≤ B, p - b (j + k) ∈ U :=
  hr.bounded_gap_of_continuous (continuous_const.sub continuous_fst) hU hz hzu

/-- Every neighbourhood of a labelled offset limit is visited with bounded forward gaps. -/
theorem IsRecurrentSwitchRay.bounded_gap_state (hr : IsRecurrentSwitchRay b d)
    {U : Set (ℂ × ℂ)} {z : ℂ × ℂ} (hU : IsOpen U)
    (hz : z ∈ closure (range fun i ↦ (p - b i, d i))) (hzu : z ∈ U) :
    ∃ B : ℕ, ∀ j, ∃ k ≤ B, (p - b (j + k), d (j + k)) ∈ U :=
  hr.bounded_gap_of_continuous
    ((continuous_const.sub continuous_fst).prodMk continuous_snd) hU hz hzu

/-! ## Finite blocks -/

/-- One open neighbourhood enforces all the relative positions and labels in the block.
Each coordinate excludes the finite set of other possible values on the original ray. -/
theorem IsSwitchRay.exists_block_neighbourhood (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) (x : ℕ → ℂ × ℂ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ j, switchRayShift a c j ∈ U →
      ∃ v : ℂ, ‖v‖ < ε ∧ ∀ k ≤ m, a (j + k) = (x k).1 + v ∧ c (j + k) = (x k).2 := by
  let f (k : ℕ) (y : ℕ → ℂ × ℂ) := ((y k).1 - (y 0).1, (y k).2)
  let D (k : ℕ) := lagDisplacements a k ×ˢ ({leftCenter, rightCenter} : Set ℂ)
  let W (k : ℕ) := f k ⁻¹' (D k \ {f k x})ᶜ
  have hopen (k : ℕ) : IsOpen (W k) := by
    have hD : (D k).Finite :=
      (finite_lagDisplacements (finite_range_switch_displacement hn h.center h.step) k).prod
        ((finite_singleton rightCenter).insert leftCenter)
    have hf : Continuous (f k) :=
      ((continuous_apply k).fst.sub (continuous_apply 0).fst).prodMk (continuous_apply k).snd
    exact hD.sdiff.isClosed.isOpen_compl.preimage hf
  refine ⟨((fun y ↦ (y 0).1) ⁻¹' ball (x 0).1 ε) ∩ ⋂ k ∈ Iic m, W k,
    (isOpen_ball.preimage (continuous_apply 0).fst).inter
      ((finite_Iic m).isOpen_biInter fun k _ ↦ hopen k),
    ⟨mem_ball_self hε, mem_iInter₂.mpr fun k _ hbad ↦ hbad.2 rfl⟩, ?_⟩
  rintro j ⟨hj, hw⟩
  refine ⟨a j - (x 0).1, ?_, fun k hk ↦ ?_⟩
  · rw [← dist_eq_norm]
    exact hj
  · have he : f k (switchRayShift a c j) = f k x := by
      by_contra hne
      exact mem_iInter₂.mp hw k hk ⟨⟨mem_range_self j, h.center _⟩, hne⟩
    obtain ⟨ha, hc⟩ := Prod.mk.inj he
    change a (j + k) - a j = (x k).1 - (x 0).1 at ha
    exact ⟨by linear_combination ha, hc⟩

private def shift (j : ℕ) (x : ℕ → ℂ × ℂ) (i : ℕ) := x (j + i)

private theorem continuous_shift (j : ℕ) : Continuous (shift j) :=
  continuous_pi fun i ↦ continuous_apply (j + i)

private theorem shift_switchRayShift (i j : ℕ) :
    shift i (switchRayShift a c j) = switchRayShift a c (j + i) := by
  ext k <;> simp [shift, switchRayShift, Nat.add_assoc]

/-- A late-shift limit of a late-shift limit is a limit of the original ray. -/
theorem IsSwitchRayLimit.trans (h₁ : IsSwitchRayLimit a c b d)
    {e f : ℕ → ℂ} (h₂ : IsSwitchRayLimit b d e f) : IsSwitchRayLimit a c e f := by
  intro N
  refine closure_minimal ?_ isClosed_closure (h₂ 0)
  rintro _ ⟨i, -, rfl⟩
  have hi : MapsTo (shift i) (switchRayShift a c '' Ici N) (switchRayShift a c '' Ici N) := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j + i, hj.trans (Nat.le_add_right _ _), (shift_switchRayShift i j).symm⟩
  exact hi.closure (continuous_shift i) (h₁ N)

/-- Each finite block of a limit ray occurs arbitrarily late in the original ray, up to an
arbitrarily small translation of the pulled-back centres. All physical labels agree exactly. -/
theorem IsSwitchRayLimit.exists_block (hl : IsSwitchRayLimit a c b d) (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) (i m N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ N, ∃ v : ℂ, ‖v‖ < ε ∧ ∀ k ≤ m, a (j + k) = b (i + k) + v ∧
      c (j + k) = d (i + k) := by
  obtain ⟨U, hU, hi, hblock⟩ := h.exists_block_neighbourhood hn (switchRayShift b d i) m hε
  obtain ⟨_, hj, j, hjN, rfl⟩ :=
    mem_closure_iff.mp (hl N) _ (hU.preimage (continuous_shift i)) hi
  refine ⟨j + i, le_trans hjN (Nat.le_add_right _ _), hblock _ ?_⟩
  rwa [← shift_switchRayShift]

/-- Each finite block of a recurrent ray occurs with bounded gaps, up to an arbitrarily
small translation of all pulled-back centres by the same vector. -/
theorem IsRecurrentSwitchRay.bounded_gap_block (hr : IsRecurrentSwitchRay a c) (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) (i m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ j, ∃ l ≤ B, ∃ v : ℂ, ‖v‖ < ε ∧ ∀ k ≤ m,
      a (j + l + k) = a (i + k) + v ∧ c (j + l + k) = c (i + k) := by
  obtain ⟨U, hU, hi, hblock⟩ := h.exists_block_neighbourhood hn (switchRayShift a c i) m hε
  obtain ⟨B, hB⟩ := hr hU ⟨_, hi, subset_closure (mem_range_self i)⟩
  refine ⟨B, fun j ↦ ?_⟩
  obtain ⟨l, hl, hj⟩ := hB j
  exact ⟨l, hl, hblock _ hj⟩

/-- On a recurrent ray every tail has the same closure of centres with the initial label. -/
theorem IsSwitchRay.label_closure_subset_tail (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (j : ℕ) :
    closure (a '' {i | c i = c 0}) ⊆ closure (a '' {i | j ≤ i ∧ c i = c 0}) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨i, hi, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, hB⟩ := hr.bounded_gap_block hn h i 0 hε
  obtain ⟨l, _, v, hv, hl⟩ := hB j
  obtain ⟨ha, hc⟩ := hl 0 le_rfl
  refine ⟨a (j + l), ⟨j + l, ⟨Nat.le_add_right _ _, hc.trans hi⟩, rfl⟩, ?_⟩
  rw [show a (j + l) = a i + v from ha, dist_comm, add_comm, dist_add_self_left]
  exact hv

/-- A limit of late shifts is again an injective switch ray, at the original phase. -/
theorem IsSwitchRayLimit.isSwitchRay (hl : IsSwitchRayLimit a c b d) (hn : n ≠ 0)
    (h : IsSwitchRay n r p a c) : IsSwitchRay n r p b d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨s, -, v, -, hs⟩ := hl.exists_block hn h 0 (max i j) 0 one_pos
    simp only [zero_add] at hs
    obtain ⟨hi, hi'⟩ := hs i (le_max_left _ _)
    obtain ⟨hj, hj'⟩ := hs j (le_max_right _ _)
    obtain ⟨he, he'⟩ := Prod.mk.inj hij
    exact Nat.add_left_cancel (h.injective (Prod.ext
      (hi.trans ((congrArg (· + v) he).trans hj.symm)) (hi'.trans (he'.trans hj'.symm))))
  · intro i
    obtain ⟨s, -, _, -, hs⟩ := hl.exists_block hn h i 0 0 one_pos
    exact (hs 0 le_rfl).2 ▸ h.center s
  · intro i
    have hle : closure ((fun j ↦ p - a j) '' Ici 0) ⊆ closedBall 0 r := by
      refine closure_minimal (image_subset_iff.mpr fun j _ ↦ ?_) isClosed_closedBall
      simpa only [mem_preimage, mem_closedBall, dist_zero_right, ← dist_eq_norm] using h.active j
    have hi := hle (hl.offsets_subset p 0 (subset_closure (mem_range_self i)))
    simpa only [mem_closedBall, dist_zero_right, ← dist_eq_norm] using hi
  · intro i
    obtain ⟨s, -, v, -, hs⟩ := hl.exists_block hn h i 1 0 one_pos
    obtain ⟨k, hk⟩ := h.step s
    obtain ⟨ha, hc⟩ := hs 0 (Nat.zero_le _)
    obtain ⟨ha', hc'⟩ := hs 1 le_rfl
    rw [add_zero, add_zero] at ha hc
    rw [ha', ha, hc', hc, add_sub_add_right_eq_sub] at hk
    exact ⟨k, hk⟩

/-! ## Minimal shift orbit closure -/

private noncomputable def hull (x : ℕ → ℂ × ℂ) := closure (range fun j ↦ shift j x)

private theorem shift_shift (x : ℕ → ℂ × ℂ) (i j : ℕ) :
    shift i (shift j x) = shift (j + i) x := by
  funext k
  exact congrArg x (Nat.add_assoc j i k).symm

private theorem shift_hull (x : ℕ → ℂ × ℂ) (j : ℕ) :
    MapsTo (shift j) (hull x) (hull x) := by
  refine MapsTo.closure ?_ (continuous_shift j)
  rintro _ ⟨i, rfl⟩
  exact ⟨i + j, (shift_shift x j i).symm⟩

/-- In a minimal compact invariant set every forward orbit is dense. -/
private theorem exists_minimal_hull (x : ℕ → ℂ × ℂ) (h : IsCompact (hull x)) :
    ∃ M ⊆ hull x, M.Nonempty ∧ IsCompact M ∧ ∀ y ∈ M, hull y = M := by
  let S : Set (Set (ℕ → ℂ × ℂ)) :=
    {T | T.Nonempty ∧ IsCompact T ∧ ∀ j, MapsTo (shift j) T T}
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ T ∈ S, ∀ t ∈ C, T ⊆ t := by
    intro C hC hc hne
    let := nonempty_coe_sort.mpr hne
    have hcl : ∀ t ∈ C, IsClosed t := fun t ht ↦ (hC ht).2.1.isClosed
    have hnonempty := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (show IsChain (· ⊇ ·) C from hc.symm).directedOn
      (fun _ ht ↦ (hC ht).1) (fun _ ht ↦ (hC ht).2.1) hcl
    obtain ⟨t, ht⟩ := hne
    refine ⟨⋂₀ C, ⟨hnonempty, (hC ht).2.1.of_isClosed_subset (isClosed_sInter hcl)
      (sInter_subset_of_mem ht), ?_⟩, fun _ hT ↦ sInter_subset_of_mem hT⟩
    exact fun j _ hy ↦ mem_sInter.mpr fun T hT ↦ (hC hT).2.2 j (mem_sInter.mp hy T hT)
  obtain ⟨M, hM, hmin⟩ := zorn_superset_nonempty S hchain (hull x)
    ⟨(range_nonempty _).closure, h, shift_hull x⟩
  obtain ⟨hne, hcompact, hinv⟩ := hmin.prop
  refine ⟨M, hM, hne, hcompact, fun y hy ↦ ?_⟩
  have hsub : hull y ⊆ M :=
    closure_minimal (range_subset_iff.mpr fun j ↦ hinv j hy) hcompact.isClosed
  exact hsub.antisymm (hmin.le_of_le
    ⟨(range_nonempty _).closure, hcompact.of_isClosed_subset isClosed_closure hsub, shift_hull y⟩
    hsub)

/-- The shift orbit closure is compact in the product topology on labelled rays. -/
theorem IsSwitchRay.isCompact_closure_shifts (h : IsSwitchRay n r p a c) :
    IsCompact (closure (range (switchRayShift a c))) := by
  let D := closedBall p r ×ˢ ({leftCenter, rightCenter} : Set ℂ)
  have hD : IsCompact D := (isCompact_closedBall p r).prod
    ((finite_singleton rightCenter).insert leftCenter).isCompact
  have hK : IsCompact (univ.pi fun _ : ℕ ↦ D) := isCompact_univ_pi fun _ ↦ hD
  refine hK.closure_of_subset (range_subset_iff.mpr fun j i _ ↦ ⟨?_, h.center _⟩)
  exact (dist_comm _ _).trans_le (h.active _)

private theorem limit_of_minimal_hull {M : Set (ℕ → ℂ × ℂ)}
    (hsub : M ⊆ hull fun i ↦ (a i, c i)) (hmin : ∀ y ∈ M, hull y = M)
    (hy : (fun i ↦ (b i, d i)) ∈ M) : IsSwitchRayLimit a c b d := by
  let x := fun i ↦ (a i, c i)
  let y := fun i ↦ (b i, d i)
  intro j
  have hj : shift j y ∈ M := (hmin y hy).subset (subset_closure (mem_range_self j))
  have ht : hull (shift j y) ⊆ closure (switchRayShift a c '' Ici j) := by
    refine closure_minimal (range_subset_iff.mpr fun k ↦ ?_) isClosed_closure
    rw [shift_shift]
    have hmap : MapsTo (shift (j + k)) (range fun i ↦ shift i x) (switchRayShift a c '' Ici j) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i + (j + k), show j ≤ i + (j + k) by omega, (shift_shift x _ i).symm⟩
    exact hmap.closure (continuous_shift _) (hsub hy)
  exact ht ((hmin _ hj).symm.subset hy)

private theorem recurrent_of_minimal_hull {M : Set (ℕ → ℂ × ℂ)}
    (hcompact : IsCompact M) (hmin : ∀ y ∈ M, hull y = M)
    (hy : (fun i ↦ (b i, d i)) ∈ M) : IsRecurrentSwitchRay b d := by
  rintro U hU ⟨z, hzu, hz⟩
  have hzM : z ∈ M := (hmin _ hy).subset hz
  have hcover : M ⊆ ⋃ k, shift k ⁻¹' U := by
    intro x hx
    have hzx : z ∈ hull x := (hmin x hx).symm.subset hzM
    obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff.mp hzx U hU hzu
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover (fun k ↦ shift k ⁻¹' U)
    (fun k ↦ hU.preimage (continuous_shift k)) hcover
  refine ⟨s.sup id, fun j ↦ ?_⟩
  have hj : switchRayShift b d j ∈ M := (hmin _ hy).subset (subset_closure (mem_range_self j))
  obtain ⟨k, hk, hu⟩ := mem_iUnion₂.mp (hs hj)
  exact ⟨k, Finset.le_sup (f := id) hk, by rwa [← shift_switchRayShift]⟩

/-- At any nonzero order, each switch ray has a uniformly recurrent limit of late shifts
at the same phase and radius. This holds in the full product topology on labelled rays. -/
theorem IsSwitchRay.exists_recurrent (hn : n ≠ 0) (h : IsSwitchRay n r p a c) :
    ∃ b d : ℕ → ℂ, IsSwitchRay n r p b d ∧ IsSwitchRayLimit a c b d ∧
      IsRecurrentSwitchRay b d := by
  obtain ⟨M, hsub, ⟨y, hy⟩, hcompact, hmin⟩ :=
    exists_minimal_hull (fun i ↦ (a i, c i)) h.isCompact_closure_shifts
  let b (i : ℕ) := (y i).1
  let d (i : ℕ) := (y i).2
  have hl : IsSwitchRayLimit a c b d := limit_of_minimal_hull hsub hmin hy
  exact ⟨b, d, hl.isSwitchRay hn h, hl, recurrent_of_minimal_hull hcompact hmin hy⟩

end TDCSG.CriticalRadius
