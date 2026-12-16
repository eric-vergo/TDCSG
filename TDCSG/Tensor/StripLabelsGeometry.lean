/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.OffLine
public import TDCSG.Tensor.RankQutrit

/-! # A single lift from the optimal code strip to a complete affine menu -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels

open RankGaps

variable {m k : ℕ}

/-- The last walk row is unnecessary for the universal upper bound on this placement. -/
theorem strip_reads {m : ℕ} (hm : 0 < m) : Resolves (OffLine.placement m) m := by
  obtain ⟨f, hsep, hl⟩ := after_first_short (FiniteSwitch.twice m) (fun _ ↦ false) hm
  refine resolves_iff.mpr ⟨_, fun i ↦ ?_, hsep⟩
  rw [FiniteSwitch.twice_walk]
  exact OffLine.strip_row (f i) (hl i)

/-- Even with one row absent, the strip has the exact read threshold at minimum width. -/
theorem strip_read_iff {k q : ℕ} (hk : 2 ≤ k) :
    Resolves (OffLine.placement (2 * k)) q ↔ 2 * k ≤ q :=
  ⟨(OffLine.strip_encodes (by omega : 0 < k)).read_lower hk rfl,
    fun hq ↦ (strip_reads (by omega : 0 < 2 * k)).mono hq (by omega)⟩

/-- A single injective placement simultaneously attains the width, off-line and read bounds. -/
theorem strip_joint {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (OffLine.placement (2 * k)) ∧ Encodes (OffLine.placement (2 * k)) k ∧
      offLine (OffLine.placement (2 * k)) (0, 1) = 4 * k - 2 ∧
      ∀ q, Resolves (OffLine.placement (2 * k)) q ↔ 2 * k ≤ q := by
  refine ⟨OffLine.strip_injective.comp (linkLabel _ _).injective,
    OffLine.strip_encodes (by omega), ?_, fun _ ↦ strip_read_iff hk⟩
  have := OffLine.strip_count (m := 2 * k) (by omega)
  omega

private theorem saturated {n : ℕ} {z : Fin m × Site → ℂ} (T : Fin n → Word m)
    (hi : Function.Injective T) (ht : ∀ i, Realizable z (T i))
    (hb : Nat.card {w // Realizable z w} ≤ n) (w : Word m) (hw : Realizable z w) :
    ∃ i, w = T i := by
  let f (i : Fin n) : {v // Realizable z v} := ⟨T i, ht i⟩
  have hf : Function.Injective f := fun _ _ h ↦ hi (congrArg Subtype.val h)
  obtain ⟨i, he⟩ := (hf.bijective_of_nat_card_le (by rwa [Nat.card_fin])).2 ⟨w, hw⟩
  exact ⟨i, congrArg Subtype.val he.symm⟩

/-- The last row is absent because the short prefix saturates the geometric bound. -/
theorem strip_menu {m : ℕ} (hm : 0 < m) (w : Word m) :
    Realizable (OffLine.placement m) w ↔
      ∃ i : Fin (2 * m), i.val + 2 ≤ 2 * m ∧ w = PatternSynthesis.row i := by
  refine ⟨?_, fun ⟨i, hi, hw⟩ ↦ hw ▸ OffLine.strip_row i hi⟩
  intro hw
  have hcount := OffLine.strip_count (m := m) hm
  have hbound := OffLine.words (z := OffLine.placement m) (0, 1) one_ne_zero
  let f (i : Fin (2 * m - 1)) : Fin (2 * m) := ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 2 * m)) h)
  obtain ⟨i, rfl⟩ := saturated _ ((PatternSynthesis.row_injective m).comp hf)
    (fun i ↦ OffLine.strip_row (f i) (by dsimp [f]; omega)) (by omega) w hw
  exact ⟨f i, by dsimp [f]; omega, rfl⟩

/-- A menu of the maximum size needs one more off-line site than the strip. -/
theorem complete_menu_cost {m : ℕ} {z : Fin m × Site → ℂ} {l : ℂ × ℂ}
    (hl : l.2 ≠ 0) {T : Fin (2 * m) → Word m} (hi : Function.Injective T)
    (ht : ∀ i, Realizable z (T i)) : 2 * m - 1 ≤ offLine z l := by
  let f (i : Fin (2 * m)) : {v : Word m // Realizable z v} := ⟨T i, ht i⟩
  have hc := Nat.card_le_card_of_injective f
    (fun _ _ he ↦ hi (congrArg Subtype.val he))
  rw [Nat.card_fin] at hc
  have hb := OffLine.words (z := z) l hl
  omega

/-- Keep only the last positive endpoint on the axis. -/
def raised (x : Fin (2 * m) × Bool) : ℂ :=
  if x.2 then ⟨x.1.val + 1, if x.1.val + 1 < 2 * m then 1 else 0⟩
  else ⟨-(x.1.val + 1 : ℝ), 0⟩

/-- The ordinary grouping on the lifted strip. -/
def full (m : ℕ) := raised ∘ linkLabel (FiniteSwitch.twice m) (fun _ ↦ false)

theorem raised_eq (x : Fin (2 * m) × Bool) :
    raised x = OffLine.strip x + if x.2 ∧ x.1.val + 2 = 2 * m then Complex.I else 0 := by
  obtain ⟨i, b⟩ := x
  cases b
  · simp [raised, OffLine.strip]
  apply Complex.ext <;> simp [raised, OffLine.strip] <;>
    split_ifs <;> norm_num <;> omega

/-- The same strict line for each row, in both placements where available. -/
private theorem split {p : Fin (2 * m) × Bool → ℂ} (r : Fin (2 * m))
    (hn : ∀ i, p (i, false) = ⟨-(i.val + 1 : ℝ), 0⟩)
    (hp : ∀ i, (p (i, true)).re = i.val + 1 ∧ (p (i, true)).im ≤ 1 ∧
      (i < r → (p (i, true)).im = 1)) (i : Fin (2 * m)) :
    (p (i, !decide (i < r))).im + -1 / (2 * (r.val : ℝ) + 1) *
      (p (i, !decide (i < r))).re < 1 / 2 ∧
    1 / 2 < (p (i, decide (i < r))).im + -1 / (2 * (r.val : ℝ) + 1) *
      (p (i, decide (i < r))).re := by
  let a := 2 * (r.val : ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have scaling (x y : ℝ) :
      y + -1 / a * x < 1 / 2 ↔ y * a - x < a / 2 := by
    rw [div_mul_eq_mul_div, ← lt_sub_iff_add_lt', neg_one_mul, div_lt_iff₀ ha]
    constructor <;> intro h <;> linarith
  have scaling' (x y : ℝ) :
      1 / 2 < y + -1 / a * x ↔ a / 2 < y * a - x := by
    rw [div_mul_eq_mul_div, ← sub_lt_iff_lt_add', neg_one_mul, lt_div_iff₀ ha]
    constructor <;> intro h <;> linarith
  rw [scaling, scaling']
  by_cases h : i < r
  · have hi : (i.val : ℝ) + 1 ≤ r.val := by exact_mod_cast (show i.val + 1 ≤ r.val by omega)
    simp [h, hn, (hp i).1, (hp i).2.2 h, a]
    constructor <;> linarith
  · have hi : (r.val : ℝ) ≤ i.val := by exact_mod_cast (show r.val ≤ i.val by omega)
    simp [h, hn, (hp i).1]
    constructor <;> linarith [mul_le_mul_of_nonneg_right (hp i).2.1 ha.le,
      show a = 2 * (r.val : ℝ) + 1 from rfl]

/-- The actual flags for all available rows, before any exchanges. -/
theorem strip_strict (r : Fin (2 * m)) (hr : r.val + 2 ≤ 2 * m) :
    ∃ θ h, StrictCut (OffLine.placement m) θ h (PatternSynthesis.row r)
      (fun j ↦ decide (j.val < r.val)) := by
  have he (j : Fin m) : (FiniteSwitch.twice m (j, false)).val = j.val := by
    change j.val + m * 0 = _
    simp
  rw [← FiniteSwitch.twice_walk]
  simp_rw [← he]
  refine ⟨_, _, Sweep.strict_of_split _ _ _ (split r (fun _ ↦ rfl) ?_)⟩
  intro i
  simp [OffLine.strip]
  split <;> simp <;> omega

open Set in
/-- A strict witness for each of the maximum number of distinct rows already
implies local stability, including injectivity of the sites. -/
theorem movable_of_strict {z : Fin m × Site → ℂ} (hm : 0 < m) {T : Fin (2 * m) → Word m}
    (hi : Function.Injective T) (ht : ∀ i, ∃ θ t b, StrictCut z θ t (T i) b) :
    MovableTable z T := by
  choose θ t b hc using ht
  let U := {y | ∀ i, StrictCut y (θ i) (t i) (T i) (b i)}
  have ho : IsOpen U := by
    simp only [U, StrictCut, ofPred_forall, ofPred_and]
    refine isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun i ↦ IsOpen.inter
      (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const ?_)
      (isOpen_iInter_of_finite fun _ ↦ isOpen_lt ?_ continuous_const) <;> unfold proj <;> fun_prop
  refine ⟨U, ho, hc, fun y hy ↦ ?_, fun i ↦ ⟨θ i, t i, b i, fun _ h ↦ h i⟩⟩
  have hcut i := (hy i).above_eq
  have hr i : Realizable y (T i) := ⟨_, _, _, hcut i⟩
  refine ⟨?_, fun w ↦ ⟨saturated T hi hr (card_realizable_le hm y) w, ?_⟩⟩
  · intro p q h
    by_contra hne
    obtain ⟨i, hn⟩ := exists_separating_cut_of_full_menu θ t b hi hcut hne
    exact hn (by simp [above, h])
  · rintro ⟨i, rfl⟩
    exact hr i

/-- The raised placement is stable with fixed affine witnesses for every row. -/
theorem full_movable (hm : 0 < m) : MovableTable (full m) PatternSynthesis.row := by
  apply movable_of_strict hm (PatternSynthesis.row_injective m)
  intro r
  rw [← FiniteSwitch.twice_walk]
  refine ⟨_, _, _, Sweep.strict_of_split _ _ _ (split r (fun _ ↦ rfl) ?_)⟩
  intro i
  simp [raised]
  split <;> simp <;> omega

theorem full_count (hm : 0 < m) : offLine (full m) (0, 1) = 2 * m - 1 := by
  classical
  have h := (full_movable hm).at_center.2
  refine Nat.le_antisymm ?_ (complete_menu_cost one_ne_zero (PatternSynthesis.row_injective m)
    (fun i ↦ (h _).mpr ⟨i, rfl⟩))
  let e := linkLabel (FiniteSwitch.twice m) (fun _ ↦ false)
  let s := Finset.univ.filter fun x ↦ full m x ∉ realAffineLine (0, 1)
  have hmem (x) (hx : x ∈ s) : (e x).2 = true ∧ (e x).1.val + 1 < 2 * m := by
    have hi : (raised (e x)).im ≠ 0 := by
      intro he
      exact (Finset.mem_filter.mp hx).2 ⟨(raised (e x)).re, by
        change _ = raised (e x)
        apply Complex.ext <;> simp [he]⟩
    generalize e x = y at *
    obtain ⟨i, b⟩ := y
    cases b
    · simp [raised] at hi
    · exact ⟨rfl, by simpa [raised] using hi⟩
  rw [← Finset.card_range (2 * m - 1)]
  refine Finset.card_le_card_of_injOn (fun x ↦ (e x).1.val)
    (fun x hx ↦ Finset.mem_range.mpr ?_) ?_
  · have := (hmem x hx).2
    change (e x).1.val < 2 * m - 1
    omega
  · exact fun x hx y hy he ↦ e.injective (Prod.ext (Fin.ext he)
      ((hmem x hx).1.trans (hmem y hy).1.symm))

/-- Sharp off-axis price of a complete menu, at each prescribed positive width. -/
theorem complete_minimum (hm : 0 < m) :
    IsLeast {d : ℕ | ∃ (z : Fin m × Site → ℂ) (T : Fin (2 * m) → Word m),
      Function.Injective T ∧ (∀ i, Realizable z (T i)) ∧ offLine z (0, 1) = d} (2 * m - 1) := by
  constructor
  · exact ⟨full m, _, PatternSynthesis.row_injective m,
      fun i ↦ ((full_movable hm).at_center.2 _).mpr ⟨i, rfl⟩, full_count hm⟩
  · rintro _ ⟨z, T, hi, ht, rfl⟩
    exact complete_menu_cost one_ne_zero hi ht

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.StripLabels
