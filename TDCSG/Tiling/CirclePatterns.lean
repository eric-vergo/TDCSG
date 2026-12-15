/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.CircleMinima
public import TDCSG.Tiling.Shatter
public import TDCSG.Walls.OrbitRow
public import TDCSG.Walls.OrbitMeterWindow

/-! # Patterns of translates of the closed two-disk window -/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology
open TDCSG.Supercritical TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitRow TDCSG.Walls.OrbitMeter TDCSG.Tiling.Distance

namespace TDCSG.Tiling.CirclePatterns

variable {S L : Type} [Fintype S]

open Classical in
/-- Occupied sites of a translate of the closed window. -/
def record (c : S → ℂ) (r : ℝ) (x : ℂ) : Finset S :=
  Finset.univ.filter fun i ↦ c i - x ∈ diskUnion r r

open Classical in
/-- All patterns on the same fixed list of sites. -/
def family (c : S → ℂ) (r : ℝ) : Finset (Finset S) :=
  Finset.univ.filter fun p ↦ ∃ x, record c r x = p

theorem mem_record {c : S → ℂ} {r : ℝ} {x : ℂ} {i : S} :
    i ∈ record c r x ↔ c i - x ∈ diskUnion r r := by
  simp [record]

theorem mem_family {c : S → ℂ} {r : ℝ} {p : Finset S} :
    p ∈ family c r ↔ ∃ x, record c r x = p := by
  simp [family]

private def centers (c : S → ℂ) (a : S × Bool) := if a.2 then c a.1 + 1 else c a.1 - 1

private theorem hit (c : S → ℂ) (r : ℝ) (x : ℂ) (i : S) :
    i ∈ record c r x ↔ gap (centers c) i x ≤ r := by
  simp only [mem_record, diskUnion, mem_union, leftDisk, rightDisk, mem_closedBall,
    leftCenter, rightCenter, gap, centers, Bool.false_eq_true, ↓reduceIte, min_le_iff]
  rw [dist_comm x, dist_comm x, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show c i - x - -1 = c i + 1 - x by ring, show c i - x - 1 = c i - 1 - x by ring,
    or_comm]

private def Strict (d : S × Bool → ℂ) (R : ℝ) (p : Finset S) (x : ℂ) : Prop :=
  ∀ i, (i ∈ p → gap d i x < R) ∧ (i ∉ p → R < gap d i x)

private theorem enlarge (c : S → ℂ) (r : ℝ) :
    ∀ᶠ R in 𝓝[>] r, ∀ p ∈ family c r, ∃ x, Strict (centers c) R p x := by
  refine (eventually_all_finite (family c r).finite_toSet).mpr ?_
  intro p hp
  obtain ⟨x, rfl⟩ := mem_family.mp hp
  suffices ∀ᶠ R in 𝓝[>] r, Strict (centers c) R (record c r x) x from
    this.mono fun R h ↦ ⟨x, h⟩
  unfold Strict
  refine eventually_all.mpr fun i ↦ ?_
  by_cases hi : i ∈ record c r x
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact ⟨fun _ ↦ lt_of_le_of_lt ((hit c r x i).mp hi) hR, fun h ↦ (h hi).elim⟩
  have hlt := lt_of_not_ge (mt (hit c r x i).mpr hi)
  filter_upwards [(gt_mem_nhds hlt : Iio _ ∈ 𝓝 r) |> mem_nhdsWithin_of_mem_nhds] with R hR
  exact ⟨fun h ↦ (hi h).elim, fun _ ↦ hR⟩

private theorem retain {c : S → ℂ} {r R : ℝ}
    (h : ∀ p ∈ family c r, ∃ x, Strict (centers c) R p x) :
    ∀ᶠ d in 𝓝 (centers c), ∀ p ∈ family c r, (Weak d R p).Nonempty := by
  refine (eventually_all_finite (family c r).finite_toSet).mpr ?_
  intro p hp
  obtain ⟨x, hx⟩ := h p hp
  suffices ∀ᶠ d in 𝓝 (centers c), x ∈ Weak d R p from this.mono fun d hd ↦ ⟨x, hd⟩
  refine eventually_all.mpr fun i ↦ ?_
  have hc : Continuous fun d : S × Bool → ℂ ↦ gap d i x := by
    unfold gap
    fun_prop
  by_cases hi : i ∈ p
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ((hx i).1 hi))] with d hd
    exact ⟨fun _ ↦ le_of_lt hd, fun h ↦ (h hi).elim⟩
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ((hx i).2 hi))] with d hd
  exact ⟨fun h ↦ (hi h).elim, fun _ ↦ le_of_lt hd⟩

private theorem card_overlap (c : S → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    (family c r).card ≤ 1 + Fintype.card S + 2 * Fintype.card S * (2 * Fintype.card S - 1) := by
  obtain ⟨R, h, hR⟩ := ((enlarge c r).and
    (self_mem_nhdsWithin : ∀ᶠ R in 𝓝[>] r, R ∈ Ioi r)).exists
  have hleft : ∀ᶠ d in 𝓝 (centers c), ∀ i, dist (d (i, true) - (R : ℂ)) (d (i, false)) < R := by
    refine eventually_all.mpr fun i ↦ ?_
    have hcont : Continuous fun d : S × Bool → ℂ ↦ dist (d (i, true) - R) (d (i, false)) := by
      fun_prop
    apply hcont.continuousAt.eventually_lt continuousAt_const
    have he : centers c (i, true) - R - centers c (i, false) = ((2 - R : ℝ) : ℂ) := by
      simp [centers]
      ring
    change dist _ _ < R
    rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [show r < R from hR]
  obtain ⟨d, hd, h₁, h₂⟩ := exists_regular R (hleft.and (retain h))
  exact card_weak_overlap hd h₁ h₂

/-- Disjoint disks do not contribute any crossing between partners. -/
theorem card_family_le_of_lt_one (c : S → ℂ) {r : ℝ} (hr : r < 1) :
    (family c r).card ≤ 1 + 2 * Fintype.card S + Fintype.card S * (Fintype.card S - 1) * 4 := by
  obtain ⟨R, h, hR⟩ := ((enlarge c r).and
    ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)).exists
  have hsep : ∀ᶠ d in 𝓝 (centers c), ∀ i, 2 * R < dist (d (i, false)) (d (i, true)) := by
    refine eventually_all.mpr fun i ↦ ?_
    have hcont : Continuous fun d : S × Bool → ℂ ↦ dist (d (i, false)) (d (i, true)) := by
      fun_prop
    apply continuousAt_const.eventually_lt hcont.continuousAt
    have he : centers c (i, false) - centers c (i, true) = ((-2 : ℝ) : ℂ) := by
      simp [centers]
      ring
    change 2 * R < dist _ _
    rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  obtain ⟨d, hd, h₁, h₂⟩ := exists_regular R (hsep.and (retain h))
  exact card_weak_separated hd h₁ h₂

/-- A quadratic bound for the actual closed records. Repeated sites are allowed. -/
theorem card_family_le (c : S → ℂ) (r : ℝ) :
    (family c r).card ≤ 1 + Fintype.card S + 2 * Fintype.card S * (2 * Fintype.card S - 1) := by
  rcases lt_or_ge r 1 with hr | hr
  · refine (card_family_le_of_lt_one c hr).trans ?_
    rw [Nat.mul_sub_one, Nat.mul_sub_one]
    have he : 2 * Fintype.card S * (2 * Fintype.card S) =
        Fintype.card S * Fintype.card S * 4 := by ring
    have := Nat.le_mul_self (Fintype.card S)
    omega
  · exact card_overlap c hr

/-- At least seven of the 256 words are missing. -/
theorem card_eight_le (c : Fin 8 → ℂ) (r : ℝ) : (family c r).card ≤ 249 := by
  simpa using card_family_le c r

variable [DecidableEq S]

omit [Fintype S] in
/-- A fixed mask may force any set of coordinates to zero. -/
theorem vcDim_le_seven_of_mask (c : S → ℂ) (r : ℝ) (P : S → Prop)
    {F : Finset (Finset S)}
    (hF : ∀ p ∈ F, ∃ x, ∀ i, i ∈ p ↔ P i ∧ c i - x ∈ diskUnion r r) :
    F.vcDim ≤ 7 := by
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra! hn
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (show 8 ≤ s.card from hn)
  have h : F.Shatters t := (Finset.mem_shatterer.mp hs).mono_right ht
  obtain ⟨p, hp, hsub⟩ := h.exists_superset
  obtain ⟨y, hy⟩ := hF p hp
  have hP (i : t) := ((hy i).mp (hsub i.property)).1
  let d : t → ℂ := fun i ↦ c i
  have hall : family d r = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun q ↦ ?_
    have hqt : q.image Subtype.val ⊆ t := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    obtain ⟨u, hu, he⟩ := h hqt
    obtain ⟨x, hx⟩ := hF u hu
    refine mem_family.mpr ⟨x, ?_⟩
    ext i
    rw [mem_record]
    change c i - x ∈ diskUnion r r ↔ i ∈ q
    have hm : i.val ∈ t ∩ u ↔ i.val ∈ q.image Subtype.val := by rw [he]
    simpa [i.property, hx, hP i, Finset.mem_image, ← Subtype.ext_iff] using hm
  have hb := card_family_le d r
  rw [hall, Finset.card_univ, Fintype.card_finset, Fintype.card_coe, hcard] at hb
  norm_num at hb

/-- No eight sites are shattered by translates at a fixed radius. -/
theorem vcDim_le_seven (c : S → ℂ) (r : ℝ) : (family c r).vcDim ≤ 7 := by
  refine vcDim_le_seven_of_mask c r (fun _ ↦ True) fun p hp ↦ ?_
  obtain ⟨x, rfl⟩ := mem_family.mp hp
  exact ⟨x, fun i ↦ by simp [mem_record]⟩

variable [DecidableEq L] [Nontrivial L] {V : L → (S → Bool) → ℂ}

/-- Exact distance with one common translation per supported word. -/
theorem distance_le_seven (h : IsCode V) (c : S → ℂ) (r : ℝ)
    (hs : ∀ l y, V l y ≠ 0 → ∃ x, ∀ i, y i = true ↔ c i - x ∈ diskUnion r r) :
    distance V ≤ 7 := by
  refine (h.distance_le_vcDim (F := family c r) ?_).trans (vcDim_le_seven c r)
  intro l y hy
  obtain ⟨x, hx⟩ := hs l y hy
  refine mem_family.mpr ⟨x, ?_⟩
  ext i
  rw [mem_occupied, hx, mem_record]

/-- A fixed list of internal addresses in the fivefold row. Sites outside the
weight-zero module never contribute a hit. -/
theorem distance_le_seven_of_row (h : IsCode V) (z : S → ℂ) {r : ℝ}
    (hr : necklaceRadius 5 ≤ r)
    (hs : ∀ l y, V l y ≠ 0 → ∃ x, ∀ i, y i = true ↔ z i ∈ row r x) :
    distance V ≤ 7 := by
  classical
  let P (i : S) := ∃ a : Label, weight a = 0 ∧ z i = internal a
  let c (i : S) : ℂ := if hp : P i then 2 * proj hp.choose else 0
  let F := Finset.univ.filter fun p : Finset S ↦ ∃ x, ∀ i, i ∈ p ↔ z i ∈ row r x
  refine (h.distance_le_vcDim (F := F) ?_).trans (vcDim_le_seven_of_mask c r P ?_)
  · intro l y hy
    obtain ⟨x, hx⟩ := hs l y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun i ↦ mem_occupied.trans (hx i)⟩
  intro p hp
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨x, fun i ↦ ?_⟩
  rw [hx]
  by_cases hi : P i
  · rw [hi.choose_spec.2, internal_mem_row_iff hi.choose_spec.1,
      (closedSublevel_eq_closedUnion_iff
        (criticalRadius_five_lt_necklaceRadius.le.trans hr)).mpr hr]
    simp [c, hi, closedUnion]
  · exact ⟨fun ⟨a, ha, he, _⟩ ↦ (hi ⟨a, ha, he⟩).elim, fun hn ↦ (hi hn.1).elim⟩

/-- Each supported word comes from one actual infinite orbit chart.
The radius and internal addresses are common to every word. -/
theorem distance_le_seven_of_sample (h : IsCode V) (z : S → ℂ) {r : ℝ}
    (hr : necklaceRadius 5 ≤ r)
    (hs : ∀ l y, V l y ≠ 0 → ∃ x k, seedThreshold 5 x ≤ r ∧
      ∀ i, y i = true ↔ z i ∈ Walls.StarModel.sample x k r) :
    distance V ≤ 7 := by
  refine distance_le_seven_of_row h z hr fun l y hy ↦ ?_
  obtain ⟨x, k, hx, he⟩ := hs l y hy
  rw [sample_eq_row (criticalRadius_five_lt_necklaceRadius.trans_le hr) hx k] at he
  exact ⟨_, he⟩

end TDCSG.Tiling.CirclePatterns
