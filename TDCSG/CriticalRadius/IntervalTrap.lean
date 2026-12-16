/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.IntervalTrapBasic
public import TDCSG.Family.FaceDescent
public import TDCSG.Supercritical.FirstRadius
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.Family.SplitChord

/-!
# Moving cuts of a finite interval translation

Use one nonzero word displacement as the algebraic unit of length.
The derivation moves the base, both endpoints of every cell, and the
end of the carrier segment. All branch displacements remain fixed.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalTrap

open Set Metric Filter Family Supercritical Physics.SpinMask Walls.MixedSpelling
open scoped Topology

variable {ι : Type*} {m n : ℕ} {r L x : ℝ} {c v : ℂ} {a b d : ι → ℝ} {w : ι → Word}

/-- The physical displacements are algebraic even for an arbitrary choice of units. -/
theorem Certificate.isAlgebraic_displacement (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (i : ι) : IsAlgebraic ℚ (d i • v) := by
  classical
  obtain ⟨u, hu, hv⟩ := Sturmian.expand_mixed hN (w i)
  let p := c + a i • v
  have hc : HasWordCover (m.lcm n) r 1 {p} (d i • v) := by
    refine ⟨{u}, by simp, fun z hz ↦ ?_⟩
    obtain rfl := mem_singleton_iff.mp hz
    exact ⟨u, by simp, fun z ↦ (hu z).trans (H.shift i z), (hv _ _).mpr (H.left i)⟩
  exact hc.isAlgebraic (singleton_nonempty _)

private theorem eventually_active {p u : ℂ} {A : Word}
    (hN : m.lcm n ≠ 0) (hr : 0 < r) (D : Derivation ℚ ℝ ℝ) (hD : D r = 1)
    (ha : Active m n r A p) (he : ∀ z, point m n A z = z + u) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Active m n (r - t / 2) A (p - t • complexDeriv D p) := by
  classical
  obtain ⟨B, hb, hv⟩ := Sturmian.expand_mixed hN A
  have hc : ∀ z ∈ cubeFace p 0 0, ∃ U ∈ ({B} : Finset (List Letter)),
      (∀ y, globalWord (m.lcm n) U y = y + u) ∧ WordValid (m.lcm n) r U z z := by
    rintro _ ⟨x, y, _, _, rfl⟩
    simp only [smul_zero, add_zero]
    exact ⟨B, by simp, fun z ↦ (hb z).trans (he z), (hv _ _).mpr ha⟩
  filter_upwards [eventually_cubeFace_cover _ hc (Nat.pos_of_ne_zero hN) hr
    isAlgebraic_zero isAlgebraic_zero D hD] with t ht
  obtain ⟨U, hU, _, hvalid⟩ := ht _ (self_mem_cubeFace _ _ _)
  obtain rfl := Finset.mem_singleton.mp hU
  exact (hv _ _).mp hvalid

private theorem deriv_add_smul (D : Derivation ℚ ℝ ℝ) (c : ℂ) (x : ℝ)
    (hv : IsAlgebraic ℚ v) :
    complexDeriv D (c + x • v) = complexDeriv D c + D x • v := by
  have hre := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_re hv)
  have him := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_im hv)
  apply Complex.ext <;>
    simp only [complexDeriv, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, map_add, Derivation.leibniz, hre, him, mul_zero, zero_add, mul_comm (D x)]

/-- Move the real coordinate using a reference displacement of size `q` in this chart. -/
noncomputable def adjust (D : Derivation ℚ ℝ ℝ) (q t x : ℝ) : ℝ :=
  x - t * (D (x / q) * q)

private theorem adjust_le (D : Derivation ℚ ℝ ℝ) (q : ℝ) {x y : ℝ} (h : x ≤ y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), adjust D q t x ≤ adjust D q t y := by
  rcases h.eq_or_lt with rfl | h
  · exact Eventually.of_forall fun _ ↦ le_rfl
  have lim (z : ℝ) : Tendsto (fun t ↦ adjust D q t z) (𝓝[>] 0) (𝓝 z) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [adjust, zero_mul, sub_zero] using
      (tendsto_const_nhds (x := z)).sub (ht.mul_const (D (z / q) * q))
  exact ((lim x).eventually_lt (lim y) h).mono fun _ ht ↦ ht.le

private theorem cover_of_order [Finite ι] (H : Certificate m n r c v L a b d w)
    {f : ℝ → ℝ} (hz : f 0 = 0) (ho : ∀ i j, a i ≤ b j → f (a i) ≤ f (b j))
    {y : ℝ} (hy : y ∈ Icc 0 (f L)) : ∃ i, y ∈ Icc (f (a i)) (f (b i)) := by
  classical
  let := Fintype.ofFinite ι
  by_contra h
  have gap (i) : f (b i) < y ∨ y < f (a i) := by
    by_cases ht : f (a i) ≤ y
    · exact Or.inl (lt_of_not_ge fun hu ↦ h ⟨i, ht, hu⟩)
    · exact Or.inr (lt_of_not_ge ht)
  let S := Finset.univ.filter fun i ↦ f (b i) < y
  let T := Finset.univ.filter fun i ↦ y < f (a i)
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := H.cover 0 ⟨le_rfl, H.pos.le⟩
    have he := hi.1.antisymm (H.inside i).1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (gap i).resolve_right (by rw [he, hz]; exact hy.1.not_gt)⟩⟩
  have ht : T.Nonempty := by
    obtain ⟨i, hi⟩ := H.cover L ⟨H.pos.le, le_rfl⟩
    have he := hi.2.antisymm (H.inside i).2.2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (gap i).resolve_left (by rw [← he]; exact hy.2.not_gt)⟩⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image b hs
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image a ht
  have hlt : b j < a i := lt_of_not_ge fun hle ↦
    ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2).not_ge (ho i j hle)
  obtain ⟨z, hz₁, hz₂⟩ := exists_between hlt
  obtain ⟨k, hk, hk'⟩ := H.cover z
    ⟨((H.inside j).1.trans (H.inside j).2.1).trans hz₁.le,
      hz₂.le.trans ((H.inside i).2.1.trans (H.inside i).2.2)⟩
  rcases gap k with hk₁ | hk₂
  · exact hz₁.not_ge (hk'.trans (hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩)))
  · exact hz₂.not_ge ((hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂⟩)).trans hk)

variable [Finite ι]

/-- One nonzero step suffices to choose the reference scale. The base, length
and all cuts can be arbitrary real data in the initial chart. -/
theorem Certificate.eventually_descent (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (hr : 0 < r) (D : Derivation ℚ ℝ ℝ) (hD : D r = 1)
    (j : ι) (hj : d j ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Certificate m n (r - t / 2) (c - t • complexDeriv D c) v
      (adjust D (d j) t L) (adjust D (d j) t ∘ a) (adjust D (d j) t ∘ b) d w := by
  let f := adjust D (d j)
  have zero (t) : f t 0 = 0 := by simp [f, adjust]
  have move (x t : ℝ) :
      c + x • v - t • complexDeriv D (c + x • v) = c - t • complexDeriv D c + f t x • v := by
    have hd := deriv_add_smul D c (x / d j) (H.isAlgebraic_displacement hN j)
    rw [smul_smul, div_mul_cancel₀ _ hj, smul_smul] at hd
    rw [hd, smul_add, smul_smul]
    unfold f adjust
    rw [sub_smul]
    abel
  have fix (x t : ℝ) (i : ι) : f t (x + d i) = f t x + d i := by
    have hd := deriv_add_smul D c (d i / d j) (H.isAlgebraic_displacement hN j)
    rw [smul_smul, div_mul_cancel₀ _ hj, smul_smul] at hd
    have he := deriv_add_smul D c 1 (H.isAlgebraic_displacement hN i)
    rw [one_smul, D.map_one_eq_zero, smul_smul, zero_mul] at he
    have hz : D (d i / d j) * d j = 0 :=
      smul_left_injective ℝ H.ne (add_left_cancel (hd.symm.trans he))
    simp only [f, adjust, add_div, map_add, add_mul, hz, add_zero]
    ring
  have inside : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      0 ≤ f t (a i) ∧ f t (a i) ≤ f t (b i) ∧ f t (b i) ≤ f t L := by
    refine eventually_all.mpr fun i ↦ ?_
    obtain ⟨ha, hab, hb⟩ := H.inside i
    filter_upwards [adjust_le D (d j) ha, adjust_le D (d j) hab,
      adjust_le D (d j) hb] with t ht hu hv
    exact ⟨(zero t).symm.le.trans ht, hu, hv⟩
  have order : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i k, a i ≤ b k → f t (a i) ≤ f t (b k) := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ ?_
    by_cases h : a i ≤ b k
    · exact (adjust_le D (d j) h).mono fun _ ht _ ↦ ht
    · exact Eventually.of_forall fun _ ht ↦ (h ht).elim
  have lands : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
      0 ≤ f t (a i) + d i ∧ f t (b i) + d i ≤ f t L := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [adjust_le D (d j) (H.lands i).1, adjust_le D (d j) (H.lands i).2]
      with t ht hu
    rw [← fix, ← fix]
    exact ⟨(zero t).symm.le.trans ht, hu⟩
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t L := by
    have hc : Continuous fun t ↦ f t L := by unfold f adjust; fun_prop
    exact (hc.continuousWithinAt.tendsto).eventually_const_lt
      (by simpa [f, adjust] using H.pos : 0 < f 0 L)
  have ends (u : ι → ℝ) (hu : ∀ i, Active m n r (w i) (c + u i • v)) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i,
        Active m n (r - t / 2) (w i) (c - t • complexDeriv D c + f t (u i) • v) := by
    refine eventually_all.mpr fun i ↦ ?_
    filter_upwards [eventually_active hN hr D hD (hu i) (H.shift i)] with t ht
    rwa [move] at ht
  filter_upwards [pos, inside, order, lands, ends a H.left, ends b H.right]
    with t ht hi ho hl ha hb
  exact ⟨ht, H.ne, hi, fun _ hx ↦ cover_of_order H (zero t) ho hx, hl, H.shift, ha, hb⟩

/-- A finite escaping interval translation at mixed onset forces algebraicity. -/
theorem Certificate.isAlgebraic_firstRadius
    (H : Certificate m n (firstRadius m n) c v L a b d w)
    (had : Admissible m n) (he : Escapes d) : IsAlgebraic ℚ (firstRadius m n) := by
  have hN : m.lcm n ≠ 0 := by have := had.lcm; omega
  obtain ⟨j, _⟩ := H.cover 0 ⟨le_rfl, H.pos.le⟩
  have hj : d j ≠ 0 := by simpa using he [j] (by simp)
  by_contra ht
  obtain ⟨D, hD⟩ := exists_real_derivation ht
  have hd := H.eventually_descent hN (zero_lt_one.trans (one_lt_firstRadius had)) D hD j hj
  obtain ⟨t, ht, hc⟩ := (eventually_mem_nhdsWithin.and hd).exists
  have hs := (hasInfinite_iff_firstRadius_le had).mp
    (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit
      (hc.infinite_orbit hN he ⟨le_rfl, hc.pos.le⟩)))
  exact (sub_lt_self _ (half_pos (show 0 < t from ht))).not_ge hs

/-- At a transcendental sevenfold onset every such finite list of branch
types must allow formal cancellation. The list need not be a legal itinerary. -/
theorem Certificate.cancellation_seven
    (H : Certificate 7 7 (criticalRadius 7) c v L a b d w)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius 7)) :
    ∃ l : List ι, l ≠ [] ∧ (l.map d).sum = 0 := by
  rw [← firstRadius_eq_criticalRadius] at ht H
  by_contra! he
  exact ht (H.isAlgebraic_firstRadius (admissible_of_seven_le le_rfl le_rfl) he)

end TDCSG.CriticalRadius.IntervalTrap
