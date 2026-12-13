/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameThreshold

/-!
# Infinite orbits from three frame shifts

Two reachable frames with the same linear part give a translation between nearby points in an
orbit. Three such translations certify an infinite orbit when one lies in the parallelogram
spanned by the other two and has infinite order modulo their integer span. The certificate gives
an algebraic upper bound on the critical radius when the frame radius is algebraic.

The underlying coefficient argument also gives infinitude for sets closed under the three
translations at starting points whose parallelogram coefficients are between zero and two.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- A shift is witnessed by two reachable frames with the same linear part. -/
def FrameShift (n : ℕ) (s : ℝ) (p v : ℂ) : Prop :=
  ∃ u b : ℂ, ReachableFrame n s p (u, b) ∧ ReachableFrame n s p (u, b + u * v)

/-- Two shifts span a parallelogram containing a third shift of infinite order modulo their
integer span. The parallelogram may be degenerate. -/
structure FrameTile (n : ℕ) (s : ℝ) (p v w d : ℂ) : Prop where
  /-- The first side of the parallelogram is a shift. -/
  shift_v : FrameShift n s p v
  /-- The second side of the parallelogram is a shift. -/
  shift_w : FrameShift n s p w
  /-- The displacement inside the parallelogram is a shift. -/
  shift_d : FrameShift n s p d
  /-- The displacement lies in the parallelogram spanned by the side vectors. -/
  exists_smul_add_smul : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w
  /-- Distinct nonnegative multiples of the displacement lie in distinct cosets of the integer
  span of the side vectors. -/
  nat_smul_ne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w

/-- Upper bounds on the critical radius from parallelogram certificates at algebraic radii. -/
def tileRadii (n : ℕ) : Set ℝ :=
  {r | ∃ (s : ℝ) (p v w d : ℂ), IsAlgebraic ℚ s ∧ FrameTile n s p v w d ∧
      r = s + 2 * (‖v‖ + ‖w‖)}

/-- Every seed has a zero shift. -/
theorem FrameShift.zero (n : ℕ) (s : ℝ) (p : ℂ) : FrameShift n s p 0 := by
  refine ⟨1, 0, .one, ?_⟩
  simpa using (ReachableFrame.one : ReachableFrame n s p (1, 0))

/-- Reversing the frames witnesses the opposite shift. -/
theorem FrameShift.neg {n : ℕ} {s : ℝ} {p v : ℂ} (h : FrameShift n s p v) :
    FrameShift n s p (-v) := by
  obtain ⟨u, b, h₁, h₂⟩ := h
  refine ⟨u, b + u * v, h₂, ?_⟩
  rwa [mul_neg, add_neg_cancel_right]

/-- A frame shift is algebraic over the rationals. -/
theorem FrameShift.isAlgebraic {n : ℕ} {s : ℝ} {p v : ℂ} (h : FrameShift n s p v)
    (hn : n ≠ 0) : IsAlgebraic ℚ v := by
  obtain ⟨u, b, h₁, h₂⟩ := h
  have hu := h₁.pow_fst_eq_one hn
  have hne : u ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_eq_one_of_pow_eq_one hu hn]
    exact one_ne_zero)
  have hv : IsAlgebraic ℚ (u * v) := by
    simpa only [Prod.snd, add_sub_cancel_left] using (h₂.isAlgebraic_snd hn).sub
      (h₁.isAlgebraic_snd hn)
  simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using
    (isAlgebraic_of_pow_eq_one hn hu).inv.mul hv

/-- A frame shift preserves orbit membership when both offsets are within the radius margin. -/
theorem FrameShift.add_mem_orbit {n : ℕ} {s r : ℝ} {p v x q : ℂ} (h : FrameShift n s p v)
    (hn : n ≠ 0) (hx : ‖x‖ ≤ r - s) (hxv : ‖x + v‖ ≤ r - s)
    (hmem : p + x ∈ orbit n n r r q) : p + (x + v) ∈ orbit n n r r q := by
  have hmove {f : ℂ × ℂ} (hf : ReachableFrame n s p f) {y : ℂ} (hy : ‖y‖ ≤ r - s) :
      ReachableFrame n r (p + y) f := by
    obtain ⟨A, _, hA, hreach⟩ := hf.exists_finite_support hn
    apply hreach
    intro a ha
    have hdist : dist p (p + y) = ‖y‖ := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall.2 (calc
      dist a (p + y) ≤ dist a p + dist p (p + y) := dist_triangle _ _ _
      _ ≤ s + (r - s) := add_le_add (mem_closedBall.1 (hA ha)) (hdist ▸ hy)
      _ = r := by ring)
  obtain ⟨u, b, h₁, h₂⟩ := h
  obtain ⟨g, hg, hge⟩ := (hmove h₂ hx).eval_mem_orbit
  obtain ⟨f, hf, hfe⟩ := (hmove h₁ hxv).eval_mem_orbit
  have he : g (p + x) = f (p + (x + v)) := by
    rw [hge, hfe]
    change u * (p + x) + (b + u * v) = u * (p + (x + v)) + b
    ring
  have hm : f (p + (x + v)) ∈ orbit n n r r q := he ▸ apply_mem_orbit hg hmem
  simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using
    apply_mem_orbit (Subgroup.inv_mem _ hf) hm

private theorem norm_smul_add_smul_le {a b : ℝ} {v w : ℂ}
    (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2) :
    ‖a • v + b • w‖ ≤ 2 * (‖v‖ + ‖w‖) := by
  calc
    ‖a • v + b • w‖ ≤ ‖a • v‖ + ‖b • w‖ := norm_add_le _ _
    _ = a * ‖v‖ + b * ‖w‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.1, Real.norm_of_nonneg hb.1]
    _ ≤ 2 * ‖v‖ + 2 * ‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _))
    _ = 2 * (‖v‖ + ‖w‖) := by rw [mul_add]

private theorem exists_reduce_coeff {P : Set ℂ} {a b : ℝ} {v w : ℂ}
    (h : ∀ ⦃a a' b : ℝ⦄, a ∈ Icc 0 2 → a' ∈ Icc 0 2 → b ∈ Icc 0 2 →
      a' • v + b • w = a • v + b • w - v → a • v + b • w ∈ P → a' • v + b • w ∈ P)
    (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2)
    (hmem : a • v + b • w ∈ P) :
    ∃ (a' : ℝ) (i : ℤ), a' ∈ Icc 0 1 ∧
      a' • v + b • w = a • v + b • w - i • v ∧
      a' • v + b • w ∈ P := by
  by_cases hale : a ≤ 1
  · exact ⟨a, 0, ⟨ha.1, hale⟩, by simp, hmem⟩
  · have ha' : a - 1 ∈ Icc 0 1 := ⟨by linarith [lt_of_not_ge hale], by linarith [ha.2]⟩
    have he : (a - 1) • v + b • w = a • v + b • w - v := by
      rw [sub_smul, one_smul]
      abel
    have ha'' : a - 1 ∈ Icc 0 2 := ⟨ha'.1, ha'.2.trans (by norm_num)⟩
    exact ⟨a - 1, 1, ha', by simpa only [one_zsmul] using he, h ha ha'' hb he hmem⟩

private theorem infinite_of_closed_under_parallelogram_steps {v w d : ℂ}
    (hd : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w)
    {P : Set ℂ} (h0 : 0 ∈ P)
    (hstep : ∀ ⦃a b a' b' : ℝ⦄, a ∈ Icc 0 2 → b ∈ Icc 0 2 → a' ∈ Icc 0 2 → b' ∈ Icc 0 2 →
      a • v + b • w ∈ P →
      (a' • v + b' • w = a • v + b • w - v ∨ a' • v + b' • w = a • v + b • w - w ∨
        a' • v + b' • w = a • v + b • w + d) → a' • v + b' • w ∈ P) :
    P.Infinite := by
  have hc {a : ℝ} (ha : a ∈ Icc 0 1) : a ∈ Icc 0 2 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  obtain ⟨t, u, ht, hu, hd⟩ := hd
  have hiter (k : ℕ) : ∃ (a b : ℝ) (i j : ℤ), a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧
      a • v + b • w ∈ P ∧
      k • d = (a • v + b • w) + i • v + j • w := by
    induction k with
    | zero =>
      exact ⟨0, 0, 0, 0, by simp, by simp, by simpa using h0, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, i, j, ha, hb, hmem, heq⟩ := ih
      have hat : a + t ∈ Icc 0 2 :=
        ⟨by linarith only [ha.1, ht.1], by linarith only [ha.2, ht.2]⟩
      have hbu : b + u ∈ Icc 0 2 :=
        ⟨by linarith only [hb.1, hu.1], by linarith only [hb.2, hu.2]⟩
      have hnext : (a + t) • v + (b + u) • w = a • v + b • w + d := by
        rw [hd, add_smul, add_smul]
        abel
      have hmem' := hstep (hc ha) (hc hb) hat hbu hmem (Or.inr (Or.inr hnext))
      obtain ⟨a', i', ha', hei, hmi⟩ := exists_reduce_coeff
        (fun {_ _ _} ha ha' hb he hm ↦ hstep ha hb ha' hb hm (Or.inl he)) hat hbu hmem'
      obtain ⟨b', j', hb', hej, hmj⟩ := exists_reduce_coeff (v := w) (w := v)
        (fun {_ _ _} hb hb' ha he hm ↦ by
          have hnext' := hstep ha hb ha hb' (by simpa only [add_comm] using hm)
            (Or.inr (Or.inl (by simpa only [add_comm] using he)))
          simpa only [add_comm] using hnext') hbu (hc ha') (by simpa only [add_comm] using hmi)
      refine ⟨a', b', i + i', j + j', ha', hb', by simpa only [add_comm] using hmj, ?_⟩
      have hej' : a' • v + b' • w = a' • v + (b + u) • w - j' • w := by
        simpa only [add_comm] using hej
      rw [succ_nsmul, heq, add_zsmul, add_zsmul, hej', hei, hnext]
      abel
  choose a b i j _ _ hmem heq using hiter
  let f (k : ℕ) := a k • v + b k • w
  have hdistinct {l m : ℕ} (hlm : l < m) : f l ≠ f m := by
    intro hsame
    change a l • v + b l • w = a m • v + b m • w at hsame
    apply hne (m - l) (Nat.sub_pos_of_lt hlm) (i m - i l) (j m - j l)
    rw [sub_nsmul _ hlm.le, heq m, heq l, ← hsame, sub_zsmul, sub_zsmul]
    abel
  have hf : Function.Injective f := by
    intro l m he
    rcases lt_trichotomy l m with hlm | hlm | hlm
    · exact (hdistinct hlm he).elim
    · exact hlm
    · exact (hdistinct hlm he.symm).elim
  exact (infinite_range_of_injective hf).mono (range_subset_iff.2 hmem)

/-- If `d` lies in the parallelogram on `v` and `w` and has infinite order modulo their
integer span, a set containing zero is infinite whenever it is closed under subtracting
`v` and `w` and adding `d` at points with both coefficients in `[0, 2]`. -/
theorem infinite_of_closed_under_parallelogram_shifts {v w d : ℂ}
    (hd : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w)
    (hne : ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w)
    {P : Set ℂ} (h0 : 0 ∈ P)
    (hshift : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 2 → b ∈ Icc 0 2 → a • v + b • w ∈ P →
      a • v + b • w - v ∈ P ∧ a • v + b • w - w ∈ P ∧ a • v + b • w + d ∈ P) :
    P.Infinite := by
  refine infinite_of_closed_under_parallelogram_steps hd hne h0 ?_
  intro a b a' b' ha hb _ _ hmem hstep
  obtain ⟨hv, hw, hd'⟩ := hshift ha hb hmem
  rcases hstep with he | he | he
  · exact he.symm ▸ hv
  · exact he.symm ▸ hw
  · exact he.symm ▸ hd'

/-- A set containing zero is infinite if adding the tile displacement and subtracting
either side preserve membership whenever both endpoints have norm at most the margin. -/
theorem FrameTile.infinite_of_closed_under_shifts {n : ℕ} {s R : ℝ} {p v w d : ℂ}
    (h : FrameTile n s p v w d) (hR : 2 * (‖v‖ + ‖w‖) ≤ R) {P : Set ℂ} (h0 : 0 ∈ P)
    (hv : ∀ ⦃x⦄, ‖x‖ ≤ R → ‖x - v‖ ≤ R → x ∈ P → x - v ∈ P)
    (hw : ∀ ⦃x⦄, ‖x‖ ≤ R → ‖x - w‖ ≤ R → x ∈ P → x - w ∈ P)
    (hd' : ∀ ⦃x⦄, ‖x‖ ≤ R → ‖x + d‖ ≤ R → x ∈ P → x + d ∈ P) :
    P.Infinite := by
  refine infinite_of_closed_under_parallelogram_steps h.exists_smul_add_smul h.nat_smul_ne h0 ?_
  intro a b a' b' ha hb ha' hb' hmem hstep
  have hx := (norm_smul_add_smul_le (v := v) (w := w) ha hb).trans hR
  have hy := (norm_smul_add_smul_le (v := v) (w := w) ha' hb').trans hR
  rcases hstep with he | he | he
  · rw [he]
    exact hv hx (he ▸ hy) hmem
  · rw [he]
    exact hw hx (he ▸ hy) hmem
  · rw [he]
    exact hd' hx (he ▸ hy) hmem

/-- A parallelogram certificate gives an infinite orbit once the radius margin allows both
coefficients to reach two before reducing them back to the unit interval. -/
theorem FrameTile.infinite_orbit {n : ℕ} {s r : ℝ} {p v w d : ℂ} (h : FrameTile n s p v w d)
    (hn : n ≠ 0) (hr : s + 2 * (‖v‖ + ‖w‖) ≤ r) : (orbit n n r r p).Infinite := by
  let P := {x : ℂ | p + x ∈ orbit n n r r p}
  have hsub {q : ℂ} (hq : FrameShift n s p q) ⦃x : ℂ⦄ (hx : ‖x‖ ≤ r - s)
      (hxq : ‖x - q‖ ≤ r - s) (hmem : x ∈ P) : x - q ∈ P := by
    simpa only [P, mem_ofPred_eq, ← sub_eq_add_neg] using
      hq.neg.add_mem_orbit hn hx (sub_eq_add_neg x q ▸ hxq) hmem
  have hP : P.Infinite := h.infinite_of_closed_under_shifts (R := r - s) (P := P)
    (by linarith only [hr])
    (by simpa only [P, mem_ofPred_eq, add_zero] using mem_orbit_self n n r r p)
    (hsub h.shift_v) (hsub h.shift_w)
    (fun {x} hx hxd hmem ↦ h.shift_d.add_mem_orbit (r := r) (x := x) (q := p) hn hx hxd hmem)
  exact (hP.image (add_right_injective p).injOn).mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx)

/-- The radius certified by an algebraic frame radius is algebraic. -/
theorem FrameTile.isAlgebraic_radius {n : ℕ} {s : ℝ} {p v w d : ℂ}
    (h : FrameTile n s p v w d) (hn : n ≠ 0) (hs : IsAlgebraic ℚ s) :
    IsAlgebraic ℚ (s + 2 * (‖v‖ + ‖w‖)) := by
  have hv : IsAlgebraic ℚ ‖v‖ := by
    simpa only [dist_zero_right] using isAlgebraic_dist (h.shift_v.isAlgebraic hn) isAlgebraic_zero
  have hw : IsAlgebraic ℚ ‖w‖ := by
    simpa only [dist_zero_right] using isAlgebraic_dist (h.shift_w.isAlgebraic hn) isAlgebraic_zero
  exact hs.add ((isAlgebraic_natCast 2).mul (hv.add hw))

/-- Each radius from a parallelogram certificate at an algebraic frame radius is algebraic. -/
theorem isAlgebraic_of_mem_tileRadii {n : ℕ} {r : ℝ} (hn : n ≠ 0) (hr : r ∈ tileRadii n) :
    IsAlgebraic ℚ r := by
  obtain ⟨s, p, v, w, d, hs, h, rfl⟩ := hr
  exact h.isAlgebraic_radius hn hs

/-- A radius from a parallelogram certificate bounds the critical radius from above. -/
theorem criticalRadius_le_of_mem_tileRadii {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    (hr : r ∈ tileRadii n) : criticalRadius n ≤ r := by
  obtain ⟨s, p, v, w, d, _, h, rfl⟩ := hr
  exact criticalRadius_le (infinite_GG_of_infinite_orbit (h.infinite_orbit hn le_rfl))

end TDCSG.CriticalRadius
