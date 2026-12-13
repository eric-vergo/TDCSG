/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PositiveReturns
import TDCSG.CriticalRadius.ChordReach
import TDCSG.CriticalRadius.CosetWalk
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Positive returns from a single walk

An orbit walk with a finite word alphabet gives a finite return cover when its chart visits
are dense, have bounded return gaps, and are ordered by a common additive function at all
sufficiently long lags. The walk may leave the chart between visits.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Complex Equiv Function Metric Set
open scoped Real

private def boundedWords (W : Finset (List Letter)) : ℕ → Finset (List Letter)
  | 0 => {[]}
  | k + 1 => boundedWords W k ∪ (boundedWords W k).biUnion (fun w ↦ W.image (w ++ ·))

private theorem exists_word_of_le_steps {n : ℕ} {r : ℝ} {W : Finset (List Letter)} {p : ℕ → ℂ}
    (hstep : ∀ i, ∃ w ∈ W, applyWord n r w (p i) = p (i + 1))
    (i : ℕ) {k G : ℕ} (hk : k ≤ G) :
    ∃ w ∈ boundedWords W G, applyWord n r w (p i) = p (i + k) := by
  induction G generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨[], by simp [boundedWords], rfl⟩
  | succ G ih =>
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨w, hw, heq⟩ := ih (Nat.le_of_lt_succ hlt)
      exact ⟨w, Finset.mem_union_left _ hw, heq⟩
    · obtain ⟨u, hu, heu⟩ := ih le_rfl
      obtain ⟨v, hv, hev⟩ := hstep (i + G)
      refine ⟨u ++ v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_image_of_mem _ hv⟩), ?_⟩
      rw [applyWord_append, heu, hev, Nat.add_assoc]

/-- A single walk with dense chart visits and bounded increasing returns forces the critical
radius to be algebraic when the additive function diverges along its chart visits. -/
theorem isAlgebraic_criticalRadius_of_divergent_walk_returns {n : ℕ} (hn : n ≠ 0)
    {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) {W : Finset (List Letter)} {p : ℕ → ℂ}
    (hstep : ∀ i, ∃ w ∈ W, applyWord n (criticalRadius n) w (p i) = p (i + 1))
    (h : ℝ →+ ℝ) {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B) {G : ℕ}
    (hdense : Ioo A B ⊆ closure {x | ∃ i, p i = V * linePoint x y})
    (hlarge : ∀ M : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ x ∈ Ioo A B, p i = V * linePoint x y → M < h x)
    (hreturn : ∀ i x, x ∈ Ioo A B → p i = V * linePoint x y →
      ∃ j, i < j ∧ j ≤ i + G ∧ ∃ z ∈ Icc a b, p j = V * linePoint z y ∧ h x < h z) :
    IsAlgebraic ℚ (criticalRadius n) := by
  let S := {x | ∃ i, p i = V * linePoint x y}
  refine isAlgebraic_criticalRadius_of_increasing_word_returns_on_dense_high_values hn hV hValg
    (boundedWords W G) h (y := y) hAa hab hbB (S := S) ?_ ?_
  · intro M x hx
    obtain ⟨N, hN⟩ := hlarge M
    let E := (fun i : ℕ ↦ (p i / V).re) '' Iio N
    have hE : E.Finite := (finite_Iio N).image _
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    let δ := min ε (B - x) / 2
    have hmin : 0 < min ε (B - x) := lt_min hε (sub_pos.mpr hx.2)
    have hδ : 0 < δ := half_pos hmin
    have hδε : δ < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
    have hδB : δ < B - x := (half_lt_self hmin).trans_le (min_le_right _ _)
    let U := Ioo x (x + δ) \ E
    obtain ⟨u, hu⟩ : U.Nonempty := ((Ioo_infinite (lt_add_of_pos_right x hδ)).sdiff hE).nonempty
    have huB : u < B := hu.1.2.trans (by linarith only [hδB])
    have huS : u ∈ closure S := hdense ⟨hx.1.trans hu.1.1, huB⟩
    have hU : IsOpen U := isOpen_Ioo.sdiff hE.isClosed
    obtain ⟨z, hz, ⟨i, hi⟩⟩ := mem_closure_iff_nhds.1 huS _ (hU.mem_nhds hu)
    have hz' : z < x + δ := hz.1.2
    have hzI : z ∈ Ioo A B := ⟨hx.1.trans hz.1.1, hz'.trans (by linarith only [hδB])⟩
    have hiN : N ≤ i := by
      by_contra! hlt
      apply hz.2
      refine ⟨i, hlt, ?_⟩
      change (p i / V).re = z
      rw [hi, mul_div_cancel_left₀ _ hV, linePoint_re]
    refine ⟨z, ⟨⟨i, hi⟩, hzI, hN i hiN z hzI hi⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.1.1)]
    linarith only [hz', hδε]
  · rintro x ⟨i, hi⟩ hx
    obtain ⟨j, hij, hjG, z, hz, hj, hinc⟩ := hreturn i x hx hi
    obtain ⟨w, hw, hword⟩ := exists_word_of_le_steps hstep i (show j - i ≤ G by omega)
    refine ⟨w, hw, z, hz, ?_, hinc⟩
    rw [← hi, ← hj, ← Nat.add_sub_of_le hij.le]
    exact hword

private theorem exists_lt_of_increasing_chart_walk {n : ℕ} {r y : ℝ} {V : ℂ} (hV : V ≠ 0)
    {W : Finset (List Letter)} {x : ℕ → ℝ} (h : ℝ →+ ℝ)
    (hstep : ∀ i, ∃ w ∈ W, applyWord n r w (V * linePoint (x i) y) =
      V * linePoint (x (i + 1)) y) (hmono : StrictMono (fun i ↦ h (x i))) (M : ℝ) :
    ∃ i, M < h (x i) := by
  classical
  let W₀ := W.biUnion (fun w ↦ w.sublists.toFinset)
  have hglobal (i : ℕ) : ∃ w ∈ W₀, globalWord n w (V * linePoint (x i) y) =
      V * linePoint (x (i + 1)) y := by
    obtain ⟨w, hw, heq⟩ := hstep i
    obtain ⟨v, hv, _, hvw⟩ := exists_active_sublist n r w (V * linePoint (x i) y)
    exact ⟨v, Finset.mem_biUnion.mpr ⟨w, hw, by simpa using List.mem_sublists.mpr hv⟩,
      hvw.trans heq⟩
  choose w hw heq using hglobal
  let d (i : ℕ) := h (x (i + 1)) - h (x i)
  have hd_eq (i j : ℕ) (hij : i < j) (hword : w i = w j) : d i = d j := by
    have h' := sub_eq_of_globalWord_increasing_pairs hV h (hmono hij)
      (hmono (Nat.succ_lt_succ hij)) (heq i) (hword.symm ▸ heq j)
    simpa only [d, map_sub] using congrArg h h'
  have hd_eq' (i j : ℕ) (hword : w i = w j) : d i = d j := by
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact hd_eq i j hlt hword
    · rfl
    · exact (hd_eq j i hlt hword.symm).symm
  let U := range w
  have hU : U.Finite := W₀.finite_toSet.subset (by rintro _ ⟨i, rfl⟩; exact hw i)
  let _ : Finite U := hU.to_subtype
  let value (u : U) := d u.property.choose
  have hfin : (range d).Finite := (finite_range value).subset (by
    rintro _ ⟨i, rfl⟩
    let u : U := ⟨w i, mem_range_self i⟩
    exact ⟨u, hd_eq' _ _ u.property.choose_spec⟩)
  obtain ⟨_, ⟨j, rfl⟩, hmin⟩ := Set.exists_min_image (range d) id hfin (range_nonempty d)
  have hδ : 0 < d j := sub_pos.mpr (hmono (Nat.lt_succ_self j))
  have hbound (k : ℕ) : h (x 0) + (k : ℝ) * d j ≤ h (x k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : d j ≤ h (x (k + 1)) - h (x k) := hmin _ (mem_range_self k)
      push_cast
      linarith only [ih, hd]
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - h (x 0)) / d j)
  exact ⟨k, by linarith only [(div_lt_iff₀ hδ).mp hk, hbound k]⟩

/-- A walk with a finite word alphabet and dense chart visits forces critical-radius
algebraicity if every visit returns to the smaller interval in bounded steps and any
sufficiently separated pair of chart visits is strictly ordered by an additive function. -/
theorem isAlgebraic_criticalRadius_of_lag_ordered_walk_returns {n : ℕ} (hn : n ≠ 0)
    {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) {W : Finset (List Letter)} {p : ℕ → ℂ}
    (hstep : ∀ i, ∃ w ∈ W, applyWord n (criticalRadius n) w (p i) = p (i + 1))
    (h : ℝ →+ ℝ) {A a b B y : ℝ} (hAa : A < a) (hab : a ≤ b) (hbB : b < B) {G L : ℕ}
    (hdense : Ioo A B ⊆ closure {x | ∃ i, p i = V * linePoint x y})
    (hgap : ∀ i x, x ∈ Ioo A B → p i = V * linePoint x y →
      ∃ j, i < j ∧ j ≤ i + G ∧ ∃ z ∈ Icc a b, p j = V * linePoint z y)
    (horder : ∀ i j x z, x ∈ Ioo A B → z ∈ Ioo A B → p i = V * linePoint x y →
      p j = V * linePoint z y → i + L < j → h x < h z) : IsAlgebraic ℚ (criticalRadius n) := by
  classical
  let I := {i : ℕ // ∃ x ∈ Ioo A B, p i = V * linePoint x y}
  choose x hx hchart using fun i : I ↦ i.property
  have hline : Injective (fun t ↦ V * linePoint t y) := by
    intro a b heq
    simpa only [linePoint_re] using congrArg Complex.re (mul_left_cancel₀ hV heq)
  have hnext (i : I) : ∃ j : I, (i : ℕ) < j ∧ (j : ℕ) ≤ i + G ∧ x j ∈ Icc a b := by
    obtain ⟨j, hij, hjG, z, hz, hj⟩ := hgap i (x i) (hx i) (hchart i)
    let j' : I := ⟨j, z, ⟨hAa.trans_le hz.1, hz.2.trans_lt hbB⟩, hj⟩
    have heq : x j' = z := hline ((hchart j').symm.trans hj)
    exact ⟨j', hij, hjG, heq.symm ▸ hz⟩
  choose T hTlt hTle hTtarget using hnext
  have hiterate (i : I) (k : ℕ) :
      (i : ℕ) + k ≤ ((T^[k]) i : ℕ) ∧ ((T^[k]) i : ℕ) ≤ (i : ℕ) + k * G := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hlow := hTlt ((T^[k]) i)
      have hupp := hTle ((T^[k]) i)
      constructor
      · omega
      · rw [Nat.succ_mul]
        omega
  have hmid : (A + B) / 2 ∈ Ioo A B :=
    ⟨by linarith only [hAa, hab, hbB], by linarith only [hAa, hab, hbB]⟩
  obtain ⟨z, hz, ⟨i, hi⟩⟩ := mem_closure_iff_nhds.1 (hdense hmid) _ (Ioo_mem_nhds hmid.1 hmid.2)
  let i₀ : I := ⟨i, z, hz, hi⟩
  let S := T^[L + 1]
  let u (k : ℕ) := (S^[k]) i₀
  have hu (k : ℕ) : u (k + 1) = S (u k) := Function.iterate_succ_apply' _ _ _
  let D := (L + 1) * G
  have hspan (i : I) : (i : ℕ) + L < (S i : ℕ) ∧ (S i : ℕ) ≤ (i : ℕ) + D :=
    ⟨(Nat.lt_succ_self _).trans_le (hiterate i (L + 1)).1, (hiterate i (L + 1)).2⟩
  have hmono : StrictMono (fun k ↦ h (x (u k))) := by
    refine strictMono_nat_of_lt_succ fun k ↦ horder (u k) (u (k + 1)) _ _
      (hx _) (hx _) (hchart _) (hchart _) ?_
    exact hu k ▸ (hspan (u k)).1
  have hwords (k : ℕ) : ∃ w ∈ boundedWords W D,
      applyWord n (criticalRadius n) w (V * linePoint (x (u k)) y) =
        V * linePoint (x (u (k + 1))) y := by
    have hlower : (u k : ℕ) ≤ (u (k + 1) : ℕ) := by
      rw [hu]
      exact (Nat.le_add_right _ _).trans (hspan (u k)).1.le
    have hupper : (u (k + 1) : ℕ) ≤ (u k : ℕ) + D := hu k ▸ (hspan (u k)).2
    obtain ⟨w, hw, heq⟩ := exists_word_of_le_steps hstep (u k : ℕ)
      (show (u (k + 1) : ℕ) - (u k : ℕ) ≤ D by omega)
    exact ⟨w, hw, by
      simpa only [Nat.add_sub_of_le hlower, hchart (u k), hchart (u (k + 1))] using heq⟩
  refine isAlgebraic_criticalRadius_of_divergent_walk_returns hn hV hValg hstep h
    hAa hab hbB (G := D) hdense ?_ ?_
  · intro M
    obtain ⟨k, hk⟩ := exists_lt_of_increasing_chart_walk hV h hwords hmono M
    refine ⟨(u k : ℕ) + L + 1, fun i hi t ht hti ↦ hk.trans ?_⟩
    exact horder (u k) i _ t (hx _) ht (hchart _) hti (by omega)
  · intro i t ht hti
    let j : I := ⟨i, t, ht, hti⟩
    have hst : x (S j) ∈ Icc a b := by
      change x ((T^[L + 1]) j) ∈ Icc a b
      rw [Function.iterate_succ_apply']
      exact hTtarget _
    refine ⟨(S j : ℕ), (Nat.le_add_right _ _).trans_lt (hspan j).1,
      (hspan j).2, x (S j), hst, hchart _, ?_⟩
    exact horder i (S j) t _ ht (hx _) hti (hchart _) (hspan j).1

private theorem exists_switch_word_alphabet {n : ℕ} (hn : n ≠ 0) {r : ℝ} {z : ℂ} {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ CosetWalk.DiskCenter) (hactive : ∀ i, dist z (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ W : Finset (List Letter), ∀ i, ∃ w ∈ W,
      applyWord n r w (c i + (z - a i)) = c (i + 1) + (z - a (i + 1)) := by
  classical
  let T := CosetWalk.DiskCenter × CosetWalk.DiskCenter × Fin n
  let _ : Finite CosetWalk.DiskCenter :=
    ((finite_singleton rightCenter).insert leftCenter).to_subtype
  let _ : Fintype T := Fintype.ofFinite _
  let g (t : T) : Perm ℂ := (diskPerm n t.2.1 r ^ (t.2.2 : ℕ))⁻¹ *
    diskPerm n t.1 r ^ (t.2.2 : ℕ)
  have hg (t : T) : g t ∈ GG n n r r := by
    exact mul_mem (inv_mem (pow_mem (diskPerm_mem_GG_of_mem_centers t.2.1.property) _))
      (pow_mem (diskPerm_mem_GG_of_mem_centers t.1.property) _)
  choose word hword using fun t ↦ exists_applyWord_eq (hg t)
  refine ⟨Finset.univ.image word, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := hstep i
  let m : Fin n := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  let t : T := (⟨c i, hcenter i⟩, ⟨c (i + 1), hcenter (i + 1)⟩, m)
  have hkm : exp (-(2 * π * I / n)) ^ (m : ℕ) * (a (i + 1) - a i) = c (i + 1) - c i := by
    simpa only [m, ← pow_eq_pow_mod k (exp_rotationAngle_pow_self hn)] using hk
  refine ⟨word t, Finset.mem_image_of_mem _ (Finset.mem_univ t), ?_⟩
  rw [hword, show g t = (diskPerm n (c (i + 1)) r ^ (m : ℕ))⁻¹ *
    diskPerm n (c i) r ^ (m : ℕ) from rfl, Perm.mul_apply, Perm.inv_eq_iff_eq]
  exact CosetWalk.diskPerm_pow_switch_eq (hactive i) (hactive (i + 1)) hkm

/-- The physical evaluation of a switch walk has a finite word alphabet. Dense, lag-ordered
chart visits of this evaluation with bounded return gaps force critical-radius algebraicity. -/
theorem isAlgebraic_criticalRadius_of_lag_ordered_switch_returns {n : ℕ} (hn : n ≠ 0)
    {V : ℂ} (hV : V ≠ 0) (hValg : IsAlgebraic ℚ V) {z : ℂ} {a c p : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist z (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (heval : ∀ i, p i = c i + (z - a i)) (h : ℝ →+ ℝ) {A l u B y : ℝ}
    (hAl : A < l) (hlu : l ≤ u) (huB : u < B) {G L : ℕ}
    (hdense : Ioo A B ⊆ closure {x | ∃ i, p i = V * linePoint x y})
    (hgap : ∀ i x, x ∈ Ioo A B → p i = V * linePoint x y →
      ∃ j, i < j ∧ j ≤ i + G ∧ ∃ v ∈ Icc l u, p j = V * linePoint v y)
    (horder : ∀ i j x v, x ∈ Ioo A B → v ∈ Ioo A B → p i = V * linePoint x y →
      p j = V * linePoint v y → i + L < j → h x < h v) : IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨W, hW⟩ := exists_switch_word_alphabet hn hcenter hactive hstep
  have hword (i : ℕ) : ∃ w ∈ W, applyWord n (criticalRadius n) w (p i) = p (i + 1) := by
    rw [heval i, heval (i + 1)]
    exact hW i
  exact isAlgebraic_criticalRadius_of_lag_ordered_walk_returns hn hV hValg hword h
    hAl hlu huB hdense hgap horder

end TDCSG.CriticalRadius.IntervalWalk
