/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGExamples.Exact
import TDCSGExamples.Reach
import TDCSGFigures.Data.RunningExamples

/-!
# The computable definitions agree with those of the proof

The running examples are computed with `TDCSGFigures.inWindow`, `TDCSGFigures.isGoodLevel`, the
searches `TDCSGFigures.Examples.layers` and `TDCSGFigures.Examples.edges` and the frames
`TDCSGFigures.Examples.stepFrame`. This file proves that these are, for a rational window centre `x`
and a radius `r ≥ 0` whose square lies in `ℚ(√5)`, the notions `InWindow`, `IsGoodLevel`,
`centerGraph`, `CenterEdge` of `TDCSG.Five` and the action of the letters of `TDCSG.Letter`.

A computed label is an array of five integers, a label of the proof a function on `Fin 5`;
`toLabel` passes from the first to the second.

## Main statements

* `TDCSGExamples.inWindow_iff`: the window tests agree.
* `TDCSGExamples.isGoodLevel_iff`: whenever `TDCSGFigures.isGoodLevel` gives an answer, it is that
  of `TDCSG.Five.IsGoodLevel`.
* `TDCSGExamples.reachable_zero_iff`: a search that ends lists the component of `0`.
* `TDCSGExamples.dist_zero_of_mem_layers`: its layers are the labels by their distance from `0`.
* `TDCSGExamples.mem_edges_iff`: the listed edges are the edges of the center graph.
* `TDCSGExamples.goodCrossing_iff`: `TDCSGFigures.Examples.goodCrossings` lists the edges of the
  component that cross a good level.
* `TDCSGExamples.toC_pointOf_stepFrame`: a letter moves the point of a frame to the point of the
  next frame.
-/

open PILean.Exact TDCSGFigures TDCSGFigures.Examples
open TDCSG.Five (InWindow IsGoodLevel CenterEdge centerGraph dir)
open TDCSG.Five.Label (basis)
open scoped goldenRatio

namespace TDCSGExamples

/-! ### Labels -/

/-- The label `ℤ⁵` of an array of integers. -/
def toLabel (n : Label) : TDCSG.Five.Label := fun j ↦ n.getD j 0

/-- An array of five integers, written out. -/
theorem exists_eq_of_size {n : Label} (hn : n.size = 5) :
    ∃ a b c d e : ℤ, n = #[a, b, c, d, e] := by
  obtain ⟨l⟩ := n
  match l, hn with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

/-- Labels of five coordinates are equal when their images in `ℤ⁵` are. -/
theorem toLabel_injOn {n m : Label} (hn : n.size = 5) (hm : m.size = 5)
    (h : toLabel n = toLabel m) : n = m := by
  obtain ⟨a, b, c, d, e, rfl⟩ := exists_eq_of_size hn
  obtain ⟨a', b', c', d', e', rfl⟩ := exists_eq_of_size hm
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp [toLabel] at h0 h1 h2 h3 h4
  simp [*]

/-- The label `0`. -/
@[simp] theorem toLabel_zeroLabel : toLabel zeroLabel = 0 := by
  funext j
  fin_cases j <;> rfl

/-- The weights agree. -/
theorem weight_toLabel {n : Label} (hn : n.size = 5) :
    TDCSG.Five.Label.weight (toLabel n) = weight n := by
  obtain ⟨a, b, c, d, e, rfl⟩ := exists_eq_of_size hn
  simp [TDCSG.Five.Label.weight_apply, Fin.sum_univ_five, toLabel, weight]

/-- The projections agree. -/
theorem toComplex_proj {n : Label} (hn : n.size = 5) :
    toComplex (proj n) = TDCSG.Five.Label.proj (toLabel n) := by
  obtain ⟨a, b, c, d, e, rfl⟩ := exists_eq_of_size hn
  rw [toComplex, proj, toCyc_reduce_five]
  simp only [TDCSG.Five.Cyc.embed, TDCSG.Five.Label.proj_apply, Fin.sum_univ_five, toLabel, dir]
  simp
  linear_combination (-(e : ℂ)) * TDCSG.Five.one_add_zeta_add

/-- A shifted label has as many coordinates. -/
theorem size_shift (n : Label) (j : ℕ) (k : ℤ) : (shift n j k).size = n.size :=
  Array.size_modify ..

/-- `n + k eⱼ` is the same label on both sides. -/
theorem toLabel_shift {n : Label} (hn : n.size = 5) (j : Fin 5) (k : ℤ) :
    toLabel (shift n j k) = toLabel n + k • basis j := by
  obtain ⟨a, b, c, d, e, rfl⟩ := exists_eq_of_size hn
  funext i
  fin_cases j <;> fin_cases i <;> simp [toLabel, shift, TDCSG.Five.Label.basis_apply]

/-! ### The window and the good levels -/

variable {r : ℝ} {r2 : QSqrt5} {x : ℚ}

/-- **The window tests agree.** For a rational window centre `x` and a radius `r ≥ 0` whose square
is the number `r2` of `ℚ(√5)`, `TDCSGFigures.inWindow` decides `TDCSG.Five.InWindow`. -/
theorem inWindow_iff (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) {n : Label} (hn : n.size = 5) :
    inWindow r2 x n = true ↔ InWindow r (x : ℂ) (toLabel n) := by
  have hq : (0 : ℝ) < x.den := by exact_mod_cast x.pos
  have hx : (x : ℂ) = x.num / x.den := by exact_mod_cast (Rat.num_div_den x).symm
  have hqc : (x.den : ℂ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have hw : ‖toComplex (Zeta5.ofInt x.den * proj n - Zeta5.ofInt x.num)‖ =
      x.den * ‖TDCSG.Five.Label.proj (toLabel n) - x‖ := by
    rw [toComplex_sub, toComplex_mul, toComplex_ofInt, toComplex_ofInt, toComplex_proj hn,
      ← Complex.norm_natCast x.den, ← norm_mul, hx]
    congr 1
    push_cast
    field_simp
  simp only [inWindow]
  rw [le_iff, toReal_normSq, hw, toReal_mul, toReal_rat, h2, InWindow,
    show r ^ 2 * (((((x.den : ℤ) * x.den : ℤ) : ℚ) / 4 : ℚ) : ℝ) = (x.den * (r / 2)) ^ 2 by
      push_cast; ring,
    pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_le_mul_iff_right₀ hq]

/-- The value of the phase of a level. -/
theorem toReal_phase (x : ℚ) (j : Fin 5) (m : ℤ) :
    toReal (phase x j m) =
      (1 + φ / 2) * m + (1 / 2 - ((x : ℂ) * (starRingEnd ℂ) (dir j)).re) := by
  rw [phase, toReal_sub, toReal_add, toReal_mul, toReal_mul, toReal_slope, toReal_realPart,
    toComplex_zeta]
  simp only [toReal_rat, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul, Complex.conj_re, dir]
  push_cast
  ring

/-- **The good-level tests agree.** Whenever `TDCSGFigures.isGoodLevel` gives an answer, it is that
of `TDCSG.Five.IsGoodLevel`. -/
theorem isGoodLevel_iff (h2 : toReal r2 = r ^ 2) {j : Fin 5} {m : ℤ} {b : Bool}
    (h : isGoodLevel r2 x j m = some b) : IsGoodLevel r (x : ℂ) j m ↔ b = true := by
  simp only [isGoodLevel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨k, hk, rfl⟩ := h
  have hfl := floor_toReal_of_floorQ hk
  have hL : (0 : ℝ) < φ - 1 / 2 := by linarith [Real.one_lt_goldenRatio]
  have hinv : toReal ⟨0, 2 / 5⟩ * (φ - 1 / 2) = 1 := by
    have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    rw [toReal_mk, Real.goldenRatio]
    push_cast
    linear_combination h5 / 5
  rw [toReal_mul] at hfl
  set a := toReal (phase x j m) with ha
  obtain ⟨h₁, h₂⟩ := Int.floor_eq_iff.1 hfl
  have hlo : (φ - 1 / 2) * k ≤ a := by
    have := mul_le_mul_of_nonneg_right h₁ hL.le
    rw [mul_assoc, hinv] at this
    linarith
  have hhi : a < (φ - 1 / 2) * (k + 1) := by
    have := mul_lt_mul_of_pos_right h₂ hL
    rw [mul_assoc, hinv] at this
    linarith
  rw [Bool.and_eq_true, lt_iff, lt_iff]
  simp only [toReal_sub, toReal_mul, toReal_period, toReal_margin, toReal_rat, h2, ← ha]
  simp only [IsGoodLevel, ← toReal_phase, ← ha]
  push_cast
  constructor
  · intro h
    have h₃ := h (-k)
    have h₄ := h (-(k + 1))
    push_cast at h₃ h₄
    rw [abs_of_nonneg (by linarith)] at h₃
    rw [abs_of_neg (by linarith)] at h₄
    constructor <;> linarith
  · rintro ⟨h₃, h₄⟩ p
    rw [lt_abs]
    rcases le_or_gt (-p) k with hp | hp
    · left
      have hp' : (-p : ℝ) ≤ k := by exact_mod_cast hp
      nlinarith [mul_le_mul_of_nonneg_left hp' hL.le]
    · right
      have hp' : (k : ℝ) + 1 ≤ -p := by exact_mod_cast hp
      nlinarith [mul_le_mul_of_nonneg_left hp' hL.le]

/-! ### The center graph -/

/-- The labels the searches meet: five coordinates, of sum `0` or `1`. -/
def IsCenter (n : Label) : Prop := n.size = 5 ∧ (weight n = 0 ∨ weight n = 1)

/-- The label `0` is one of them. -/
theorem isCenter_zeroLabel : IsCenter zeroLabel := ⟨rfl, .inl rfl⟩

/-- The listed neighbours of `n` are the labels `n ± eⱼ` in the window, if `n` is in it. -/
theorem mem_neighbours {n m : Label} :
    m ∈ neighbours r2 x n ↔ inWindow r2 x n = true ∧
      ∃ j : Fin 5, shift n j (if weight n = 0 then 1 else -1) = m ∧ inWindow r2 x m = true := by
  simp only [neighbours, neighboursIn, beq_iff_eq]
  by_cases h : inWindow r2 x n = true
  · rw [ite_eq_left h]
    simp only [List.mem_filter, List.mem_map, List.mem_range, h, true_and]
    constructor
    · rintro ⟨⟨j, hj, e⟩, hm⟩
      exact ⟨⟨j, hj⟩, e, hm⟩
    · rintro ⟨j, e, hm⟩
      exact ⟨⟨j, j.2, e⟩, hm⟩
  · simp [h]

/-- The listed neighbours of a label are again labels of this kind. -/
theorem isCenter_of_mem_neighbours {n m : Label} (hn : IsCenter n)
    (hm : m ∈ neighbours r2 x n) : IsCenter m := by
  obtain ⟨-, j, rfl, -⟩ := mem_neighbours.1 hm
  have hs (k : ℤ) : (shift n j k).size = 5 := (size_shift n j k).trans hn.1
  refine ⟨hs _, ?_⟩
  rw [← weight_toLabel (hs _), toLabel_shift hn.1, map_add, map_zsmul, weight_toLabel hn.1,
    TDCSG.Five.Label.weight_basis]
  rcases hn.2 with h | h <;> simp [h]

/-- **The listed neighbours are the neighbours in the center graph.** -/
theorem adj_iff (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) {n : Label} (hn : IsCenter n)
    {w : TDCSG.Five.Label} :
    (centerGraph r (x : ℂ)).Adj (toLabel n) w ↔ ∃ m ∈ neighbours r2 x n, toLabel m = w := by
  have hs (j : Fin 5) (k : ℤ) : (shift n j k).size = 5 := (size_shift n j k).trans hn.1
  have hw := weight_toLabel hn.1
  simp only [mem_neighbours, TDCSG.Five.centerGraph_adj, CenterEdge, inWindow_iff hr h2 hn.1]
  rcases hn.2 with h | h
  · rw [h] at hw
    have e (j : Fin 5) : toLabel (shift n j 1) = toLabel n + basis j := by
      rw [toLabel_shift hn.1, one_smul]
    simp only [h, ↓reduceIte]
    constructor
    · rintro (⟨-, ⟨j, rfl⟩, h₁, h₂⟩ | ⟨hw', ⟨j, hj⟩, -⟩)
      · exact ⟨_, ⟨h₁, j, rfl, (inWindow_iff hr h2 (hs _ _)).2 (e j ▸ h₂)⟩, e j⟩
      · have := congrArg TDCSG.Five.Label.weight hj
        simp [hw, hw'] at this
    · rintro ⟨_, ⟨h₁, j, rfl, h₂⟩, rfl⟩
      exact .inl ⟨hw, ⟨j, e j⟩, h₁, (inWindow_iff hr h2 (hs _ _)).1 h₂⟩
  · rw [h] at hw
    have e (j : Fin 5) : toLabel (shift n j (-1)) = toLabel n - basis j := by
      rw [toLabel_shift hn.1, neg_one_smul, sub_eq_add_neg]
    simp only [h, one_ne_zero, ↓reduceIte]
    constructor
    · rintro (⟨hw', -⟩ | ⟨-, ⟨j, hj⟩, h₁, h₂⟩)
      · simp [hw] at hw'
      · have e' : toLabel (shift n j (-1)) = w := by rw [e, hj, add_sub_cancel_right]
        exact ⟨_, ⟨h₂, j, rfl, (inWindow_iff hr h2 (hs _ _)).2 (e' ▸ h₁)⟩, e'⟩
    · rintro ⟨_, ⟨h₁, j, rfl, h₂⟩, rfl⟩
      exact .inr ⟨by rw [e, map_sub, hw, TDCSG.Five.Label.weight_basis, sub_self],
        ⟨j, by rw [e, sub_add_cancel]⟩, (inWindow_iff hr h2 (hs _ _)).1 h₂, h₁⟩

/-- The new members are members that were not seen. -/
theorem mem_fresh {seen ms : List Label} {m : Label} :
    m ∈ fresh seen ms ↔ m ∈ ms ∧ m ∉ seen := by
  have key (acc : List Label) :
      m ∈ ms.foldl (fun acc m ↦ if seen.contains m || acc.contains m then acc else acc ++ [m]) acc ↔
        m ∈ acc ∨ m ∈ ms ∧ m ∉ seen := by
    induction ms generalizing acc with
    | nil => simp
    | cons a ms ih =>
      rw [List.foldl_cons, ih]
      split_ifs with h
      · simp only [Bool.or_eq_true, List.contains_iff_mem] at h
        grind
      · simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at h
        grind
  simpa only [fresh, List.not_mem_nil, false_or] using key []

section Search

variable {win : Label → Bool}

/-- What a search that ends found: the layer `0` is the starting one, every later layer consists of
neighbours of the layer before it, and every neighbour of a layer lies in the layer before it or
after it. -/
theorem layersFrom_spec {fuel : ℕ} {prev cur : List Label} {ls : List (List Label)}
    (h : layersFrom win fuel prev cur = some ls) (i : ℕ) :
    (∀ n ∈ ls.getD 0 [], n ∈ cur) ∧ (∀ n ∈ cur, n ∈ ls.getD 0 []) ∧
      (∀ m ∈ ls.getD (i + 1) [], ∃ n ∈ ls.getD i [], m ∈ neighboursIn win n) ∧
      ∀ n ∈ ls.getD i [], ∀ m ∈ neighboursIn win n,
        m ∈ ls.getD (i + 1) [] ∨ (i = 0 ∧ m ∈ prev) ∨ ∃ k, k + 1 = i ∧ m ∈ ls.getD k [] := by
  induction fuel generalizing prev cur ls i with
  | zero =>
    cases cur with
    | nil => simp_all [layersFrom]
    | cons => simp [layersFrom] at h
  | succ fuel ih =>
    cases cur with
    | nil => simp_all [layersFrom]
    | cons a cur =>
      simp only [layersFrom, Option.map_eq_some_iff] at h
      obtain ⟨ls, h, rfl⟩ := h
      refine ⟨by simp, by simp, ?_, ?_⟩
      · cases i with
        | zero =>
          intro m hm
          have := (mem_fresh.1 ((ih h 0).1 m (by simpa using hm))).1
          simpa using this
        | succ i => simpa using (ih h i).2.2.1
      · cases i with
        | zero =>
          intro n hn m hm
          by_cases hp : m ∈ prev
          · exact .inr (.inl ⟨rfl, hp⟩)
          · refine .inl ?_
            have := (ih h 0).2.1 m (mem_fresh.2 ⟨List.mem_flatMap.2 ⟨n, by simpa using hn, hm⟩, hp⟩)
            simpa using this
        | succ i =>
          intro n hn m hm
          rcases (ih h i).2.2.2 n (by simpa using hn) m hm with h' | ⟨rfl, h'⟩ | ⟨k, rfl, h'⟩
          · exact .inl (by simpa using h')
          · exact .inr (.inr ⟨0, rfl, by simpa using h'⟩)
          · exact .inr (.inr ⟨k + 1, rfl, by simpa using h'⟩)

end Search

variable {fuel : ℕ} {ls : List (List Label)}

/-- The labels of a finished search have five coordinates, of sum `0` or `1`. -/
theorem isCenter_of_mem_layers (h : layers r2 x fuel = some ls) {i : ℕ} {n : Label}
    (hn : n ∈ ls.getD i []) : IsCenter n := by
  induction i generalizing n with
  | zero =>
    obtain rfl := List.mem_singleton.1 ((layersFrom_spec h 0).1 n hn)
    exact isCenter_zeroLabel
  | succ i ih =>
    obtain ⟨m, hm, hmn⟩ := (layersFrom_spec h i).2.2.1 n hn
    exact isCenter_of_mem_neighbours (ih hm) hmn

/-- A label of the layer `i` is joined to `0` by a walk of length `i`. -/
theorem exists_walk_of_mem_layers (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2)
    (h : layers r2 x fuel = some ls) {i : ℕ} {n : Label} (hn : n ∈ ls.getD i []) :
    ∃ p : (centerGraph r (x : ℂ)).Walk 0 (toLabel n), p.length = i := by
  induction i generalizing n with
  | zero =>
    obtain rfl := List.mem_singleton.1 ((layersFrom_spec h 0).1 n hn)
    exact ⟨.copy .nil rfl toLabel_zeroLabel.symm, by simp⟩
  | succ i ih =>
    obtain ⟨m, hm, hmn⟩ := (layersFrom_spec h i).2.2.1 n hn
    obtain ⟨p, hp⟩ := ih hm
    exact ⟨p.concat ((adj_iff hr h2 (isCenter_of_mem_layers h hm)).2 ⟨n, hmn, rfl⟩), by simp [hp]⟩

/-- A walk from a label of the layer `i` ends in one of the layers `0, …, i + k`, `k` its length. -/
theorem mem_layers_of_walk (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2)
    (h : layers r2 x fuel = some ls) {v w : TDCSG.Five.Label}
    (p : (centerGraph r (x : ℂ)).Walk v w) {i : ℕ} {n : Label} (hn : n ∈ ls.getD i [])
    (hv : toLabel n = v) : ∃ k ≤ i + p.length, ∃ m ∈ ls.getD k [], toLabel m = w := by
  induction p generalizing i n with
  | nil => exact ⟨i, by simp, n, hn, hv⟩
  | cons hadj p ih =>
    subst hv
    obtain ⟨m, hm, hmw⟩ := (adj_iff hr h2 (isCenter_of_mem_layers h hn)).1 hadj
    have hstep : ∃ k ≤ i + 1, m ∈ ls.getD k [] := by
      rcases (layersFrom_spec h i).2.2.2 n hn m hm with h' | ⟨-, h'⟩ | ⟨k, rfl, h'⟩
      · exact ⟨i + 1, le_rfl, h'⟩
      · simp at h'
      · exact ⟨k, by omega, h'⟩
    obtain ⟨k, hk, hmk⟩ := hstep
    obtain ⟨l, hl, m', hm', e⟩ := ih hmk hmw
    exact ⟨l, by rw [SimpleGraph.Walk.length_cons]; omega, m', hm', e⟩

/-- `0` is the label of the layer `0`. -/
theorem zeroLabel_mem_layers (h : layers r2 x fuel = some ls) : zeroLabel ∈ ls.getD 0 [] :=
  (layersFrom_spec h 0).2.1 _ (List.mem_singleton.2 rfl)

/-- A label lies in one of the layers exactly when it is listed. -/
private theorem mem_flatten_iff {n : Label} : n ∈ ls.flatten ↔ ∃ i, n ∈ ls.getD i [] := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
    exact ⟨i, by simpa [List.getD_eq_getElem?_getD, hi] using hn⟩
  · rintro ⟨i, hn⟩
    by_cases hi : i < ls.length
    · exact ⟨ls[i], List.getElem_mem hi, by simpa [List.getD_eq_getElem?_getD, hi] using hn⟩
    · simp [List.getD_eq_getElem?_getD, not_lt.1 hi] at hn

/-- **A search that ends lists the component of `0`** in the center graph. -/
theorem reachable_zero_iff (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2)
    (h : layers r2 x fuel = some ls) {w : TDCSG.Five.Label} :
    (centerGraph r (x : ℂ)).Reachable 0 w ↔ ∃ n ∈ ls.flatten, toLabel n = w := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨k, -, m, hm, e⟩ :=
      mem_layers_of_walk hr h2 h p (zeroLabel_mem_layers h) toLabel_zeroLabel
    exact ⟨m, mem_flatten_iff.2 ⟨k, hm⟩, e⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨i, hi⟩ := mem_flatten_iff.1 hn
    exact (exists_walk_of_mem_layers hr h2 h hi).choose.reachable

/-- The listed labels have five coordinates, of sum `0` or `1`. -/
theorem isCenter_of_mem_flatten (h : layers r2 x fuel = some ls) {n : Label}
    (hn : n ∈ ls.flatten) : IsCenter n :=
  have ⟨_, hi⟩ := mem_flatten_iff.1 hn
  isCenter_of_mem_layers h hi

/-- **The layers are the labels by their distance from `0`**, if no label is listed twice. -/
theorem dist_zero_of_mem_layers (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2)
    (h : layers r2 x fuel = some ls) (hls : ls.flatten.Nodup) {i : ℕ} {n : Label}
    (hn : n ∈ ls.getD i []) : (centerGraph r (x : ℂ)).dist 0 (toLabel n) = i := by
  obtain ⟨p, hp⟩ := exists_walk_of_mem_layers (r := r) hr h2 h hn
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨k, hk, m, hm, e⟩ :=
    mem_layers_of_walk hr h2 h q (zeroLabel_mem_layers h) toLabel_zeroLabel
  obtain rfl := toLabel_injOn (isCenter_of_mem_layers h hm).1 (isCenter_of_mem_layers h hn).1 e
  have hki : k = i := by
    have hk' : k < ls.length := by
      by_contra hc
      simp [List.getD_eq_getElem?_getD, not_lt.1 hc] at hm
    have hi' : i < ls.length := by
      by_contra hc
      simp [List.getD_eq_getElem?_getD, not_lt.1 hc] at hn
    have hd := (List.nodup_flatten.1 hls).2
    rw [List.pairwise_iff_getElem] at hd
    simp only [List.getD_eq_getElem?_getD, hk', hi', List.getElem?_eq_getElem,
      Option.getD_some] at hm hn
    rcases lt_trichotomy k i with hlt | heq | hlt
    · exact (hd k i hk' hi' hlt hm hn).elim
    · exact heq
    · exact (hd i k hi' hk' hlt hn hm).elim
  omega

/-- **The listed edges are the edges of the center graph** that start at a listed label. -/
theorem mem_edges_iff (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) {labels : List Label}
    (hl : ∀ n ∈ labels, IsCenter n) {n : Label} {j : Fin 5} :
    (n, (j : ℕ)) ∈ edges r2 x labels ↔
      n ∈ labels ∧ CenterEdge r (x : ℂ) (toLabel n) (toLabel n + basis j) := by
  have hs (hn : IsCenter n) : (shift n j 1).size = 5 := (size_shift n j 1).trans hn.1
  have e (hn : IsCenter n) : toLabel (shift n j 1) = toLabel n + basis j := by
    rw [toLabel_shift hn.1, one_smul]
  simp only [edges, edgesIn, List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hmem⟩
    split_ifs at hmem with hw
    · simp only [List.mem_map, List.mem_filter, Prod.mk.injEq] at hmem
      obtain ⟨k, ⟨-, hk⟩, rfl, rfl⟩ := hmem
      have hn := hl m hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      exact ⟨hm, (weight_toLabel hn.1).trans hw.1, ⟨j, rfl⟩, (inWindow_iff hr h2 hn.1).1 hw.2,
        e hn ▸ (inWindow_iff hr h2 (hs hn)).1 hk⟩
    · simp at hmem
  · rintro ⟨hm, hw, -, h₁, h₂⟩
    have hn := hl n hm
    refine ⟨n, hm, ?_⟩
    rw [ite_eq_left]
    · simp only [List.mem_map, List.mem_filter, Prod.mk.injEq, List.mem_range]
      exact ⟨j, ⟨j.2, (inWindow_iff hr h2 (hs hn)).2 (e hn ▸ h₂)⟩, by simp⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨(weight_toLabel hn.1).symm.trans hw, (inWindow_iff hr h2 hn.1).2 h₁⟩

/-- The listed edges that cross a good level are the edges of the center graph that do, from a
listed label, if every edge has its level decided. -/
theorem mem_goodCrossings_iff (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) {labels : List Label}
    (hl : ∀ n ∈ labels, IsCenter n)
    (hd : (edges r2 x labels).all (fun (n, j) ↦ (isGoodLevel r2 x j (n.getD j 0)).isSome) = true)
    {n : Label} {j : Fin 5} :
    (n, (j : ℕ)) ∈ goodCrossings r2 x labels ↔
      n ∈ labels ∧ CenterEdge r (x : ℂ) (toLabel n) (toLabel n + basis j) ∧
        IsGoodLevel r (x : ℂ) j (toLabel n j) := by
  rw [goodCrossings, List.mem_filter, ← and_assoc, ← mem_edges_iff hr h2 hl]
  refine and_congr_right fun he ↦ ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hd _ he)
  rw [show toLabel n j = n.getD j 0 from rfl, isGoodLevel_iff h2 hb]
  simp only [hb]
  cases b <;> simp

/-- The edges of the component of `0` that cross a good level are the listed ones. -/
theorem goodCrossing_iff (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) (h : layers r2 x fuel = some ls)
    (hd : (edges r2 x ls.flatten).all
      (fun (n, j) ↦ (isGoodLevel r2 x j (n.getD j 0)).isSome) = true)
    {v : TDCSG.Five.Label} {j : Fin 5} :
    ((centerGraph r (x : ℂ)).Reachable 0 v ∧ CenterEdge r (x : ℂ) v (v + basis j) ∧
      IsGoodLevel r (x : ℂ) j (v j)) ↔
      ∃ n, (n, (j : ℕ)) ∈ goodCrossings r2 x ls.flatten ∧ toLabel n = v := by
  simp only [mem_goodCrossings_iff hr h2 (fun _ ↦ isCenter_of_mem_flatten h) hd,
    reachable_zero_iff hr h2 h]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, h'⟩
    exact ⟨n, ⟨hn, h'⟩, rfl⟩
  · rintro ⟨n, ⟨hn, h'⟩, rfl⟩
    exact ⟨⟨n, hn, rfl⟩, h'⟩

/-- The component of `0` has as many labels as the search lists, if none is listed twice. -/
theorem ncard_reachable_zero (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2)
    (h : layers r2 x fuel = some ls) (hls : ls.flatten.Nodup) :
    {w | (centerGraph r (x : ℂ)).Reachable 0 w}.ncard = ls.flatten.length := by
  have e : {w | (centerGraph r (x : ℂ)).Reachable 0 w} =
      toLabel '' (ls.flatten.toFinset : Set Label) := by
    ext w
    simp only [Set.mem_ofPred_eq, reachable_zero_iff hr h2 h, Set.mem_image, SetLike.mem_coe,
      List.mem_toFinset]
  have hinj : Set.InjOn toLabel (ls.flatten.toFinset : Set Label) := fun n hn m hm ↦
    toLabel_injOn (isCenter_of_mem_flatten h (List.mem_toFinset.1 hn)).1
      (isCenter_of_mem_flatten h (List.mem_toFinset.1 hm)).1
  rw [e, hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hls]

/-! ### Words -/

/-- The letter of the proof that a computed letter stands for. -/
def toLetter : Early.Letter → TDCSG.Letter
  | .a => .a
  | .aInv => .aInv
  | .b => .b
  | .bInv => .bInv

/-- The complex number of a fraction. -/
noncomputable def toC (z : ZetaFrac) : ℂ := toComplex z.num / z.den

/-- A frame of the walk: a label of five coordinates and a direction below `5`. -/
def IsFrame (f : Frame) : Prop := f.1.size = 5 ∧ f.2 < 5

/-- The point of a frame solves the frame equation of `TDCSG.Five.Framed`. -/
theorem two_mul_sub_proj_pointOf {n : Label} (hn : n.size = 5) (j : Fin 5) :
    2 * ((x : ℂ) - TDCSG.Five.Label.proj (toLabel n)) =
      dir j * (toC (pointOf x (n, (j : ℕ))) + 1) := by
  have hqc : (x.den : ℂ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have hx : (x : ℂ) = x.num / x.den := by exact_mod_cast (Rat.num_div_den x).symm
  have hz : dir j * TDCSG.Five.zeta ^ ((5 - (j : ℕ)) % 5) = 1 := by
    rw [TDCSG.Five.zeta_pow_mod, dir, ← pow_add, Nat.add_sub_cancel' j.2.le,
      TDCSG.Five.zeta_pow_five]
  have hp : toC (pointOf x (n, (j : ℕ))) + 1 =
      2 * ((x : ℂ) - TDCSG.Five.Label.proj (toLabel n)) *
        TDCSG.Five.zeta ^ ((5 - (j : ℕ)) % 5) := by
    simp only [toC, pointOf, toComplex_sub, toComplex_mul, toComplex_ofInt, toComplex_zeta,
      toComplex_proj hn, hx]
    push_cast
    field_simp
    ring
  rw [hp]
  linear_combination (-2 * ((x : ℂ) - TDCSG.Five.Label.proj (toLabel n))) * hz

/-- The first frame is that of the starting point `2 x - 1`. -/
theorem toC_pointOf_zero (x : ℚ) : toC (pointOf x (zeroLabel, 0)) = 2 * x - 1 := by
  have h := two_mul_sub_proj_pointOf (x := x) (n := zeroLabel) rfl 0
  rw [toLabel_zeroLabel, map_zero, sub_zero, TDCSG.Five.dir_zero, one_mul] at h
  simpa using (eq_sub_of_add_eq h.symm)

/-- A letter takes frames to frames. -/
theorem isFrame_stepFrame (l : Early.Letter) {f : Frame} (hf : IsFrame f) :
    IsFrame (stepFrame r2 x l f) := by
  unfold stepFrame
  split_ifs
  · cases l <;>
      exact ⟨by simp only [size_shift]; exact hf.1, Nat.mod_lt _ (by norm_num)⟩
  · exact hf

/-- **A letter does to the point of a frame what it does to the frame.** -/
theorem toC_pointOf_stepFrame (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) (l : Early.Letter) {f : Frame}
    (hf : IsFrame f) :
    toC (pointOf x (stepFrame r2 x l f)) = (toLetter l).perm 5 r (toC (pointOf x f)) := by
  obtain ⟨n, j⟩ := f
  obtain ⟨hn, hj⟩ := hf
  lift j to Fin 5 using hj
  replace hn : n.size = 5 := hn
  have heq := two_mul_sub_proj_pointOf (x := x) hn j
  have heq' := TDCSG.Five.two_mul_sub_proj_add_basis heq
  have hs (i : Fin 5) (k : ℤ) {m : Label} (hm : m.size = 5) : (shift m i k).size = 5 :=
    (size_shift m i k).trans hm
  have e₁ : toLabel (shift n j 1) = toLabel n + basis j := by rw [toLabel_shift hn, one_smul]
  have e₂ (i : Fin 5) : toLabel (shift (shift n j 1) i (-1)) = toLabel n + basis j - basis i := by
    rw [toLabel_shift (hs _ _ hn), e₁, neg_one_smul, sub_eq_add_neg]
  have hl : inWindow r2 x n = true ↔
      toC (pointOf x (n, (j : ℕ))) ∈ Metric.closedBall TDCSG.leftCenter r := by
    rw [inWindow_iff hr h2 hn]
    exact (TDCSG.Five.mem_closedBall_iff_inWindow
      (by simpa [TDCSG.leftCenter] using heq)).symm
  have hrr : inWindow r2 x (shift n j 1) = true ↔
      toC (pointOf x (n, (j : ℕ))) ∈ Metric.closedBall TDCSG.rightCenter r := by
    rw [inWindow_iff hr h2 (hs _ _ hn), e₁]
    exact (TDCSG.Five.mem_closedBall_iff_inWindow
      (by simpa [TDCSG.rightCenter] using heq')).symm
  have fin {m : Label} (hm : m.size = 5) (i : Fin 5) {y : ℂ}
      (h : 2 * ((x : ℂ) - TDCSG.Five.Label.proj (toLabel m)) = dir i * (y + 1)) :
      toC (pointOf x (m, (i : ℕ))) = y := by
    rw [two_mul_sub_proj_pointOf hm i] at h
    simpa using mul_left_cancel₀ (TDCSG.Five.dir_ne_zero i) h
  have hsucc : ((j : ℕ) + 1) % 5 = ((j + 1 : Fin 5) : ℕ) := by rw [Fin.val_add]; rfl
  have hpred : ((j : ℕ) + 4) % 5 = ((j - 1 : Fin 5) : ℕ) := by
    rw [show j - 1 = j + 4 by rw [sub_eq_add_neg]; rfl, Fin.val_add]; rfl
  cases l <;> simp only [stepFrame, pivot, toLetter, TDCSG.Letter.perm, hsucc, hpred] <;>
    split_ifs with h
  · exact fin hn _ (TDCSG.Five.two_mul_sub_proj_genA heq (hl.1 h))
  · exact (TDCSG.Five.two_mul_sub_proj_genA_of_notMem heq (mt hl.2 h)).1.symm
  · exact fin hn _ (TDCSG.Five.two_mul_sub_proj_permA_symm heq (hl.1 h))
  · exact (TDCSG.Five.permA_symm_of_notMem (mt hl.2 h)).symm
  · refine fin (hs _ _ (hs _ _ hn)) _ ?_
    rw [e₂]
    exact TDCSG.Five.two_mul_sub_proj_genB heq (hrr.1 h)
  · exact (TDCSG.Five.two_mul_sub_proj_genB_of_notMem heq (mt hrr.2 h)).1.symm
  · refine fin (hs _ _ (hs _ _ hn)) _ ?_
    rw [e₂]
    exact TDCSG.Five.two_mul_sub_proj_permB_symm heq (hrr.1 h)
  · exact (TDCSG.Five.permB_symm_of_notMem (mt hrr.2 h)).symm

/-- **A word does to the point of a frame what it does to the frame.** -/
theorem applyWord_pointOf (hr : 0 ≤ r) (h2 : toReal r2 = r ^ 2) (w : List Early.Letter) {f : Frame}
    (hf : IsFrame f) :
    TDCSG.applyWord 5 r (w.map toLetter) (toC (pointOf x f)) =
      toC (pointOf x (w.foldl (fun f l ↦ stepFrame r2 x l f) f)) := by
  induction w generalizing f with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, TDCSG.applyWord, ← toC_pointOf_stepFrame hr h2 l hf,
      ih (isFrame_stepFrame l hf), List.foldl_cons]

end TDCSGExamples
