/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitCube
import Mathlib.Topology.Order.Compact

/-!
# Infinite orbits from finite word covers on three faces

The three covers connect opposite faces of the coefficient cube. If the orbit were finite,
each occupied integer coset would have a point on the base face. The cover on that face
then reaches the next coset of the integer span of the two side vectors.
-/

@[expose] public section

open Set

namespace TDCSG.Family

private theorem applyWord_mem_orbit_iff {n : ℕ} {r : ℝ} {p q : ℂ} (A : List Letter) :
    applyWord n r A q ∈ orbit n n r r p ↔ q ∈ orbit n n r r p := by
  induction A generalizing q with
  | nil => rfl
  | cons l A ih =>
    change applyWord n r A (l.perm n r q) ∈ orbit n n r r p ↔ _
    rw [ih]
    refine ⟨fun h ↦ ?_, apply_mem_orbit (l.perm_mem_GG n r)⟩
    simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using
      apply_mem_orbit (Subgroup.inv_mem _ (l.perm_mem_GG n r)) h

private theorem HasWordCover.add_mem_orbit_iff {n M : ℕ} {r : ℝ} {p u v w q : ℂ}
    (h : HasWordCover n r M (cubeFace p v w) u) {x y : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    (p + x • v + y • w) + u ∈ orbit n n r r q ↔ p + x • v + y • w ∈ orbit n n r r q := by
  obtain ⟨F, _, hcover⟩ := h
  obtain ⟨A, _, htranslate, hvalid⟩ := hcover _ ⟨x, y, hx, hy, rfl⟩
  have haction := applyWord_segment hvalid (s := 0) (by simp)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, htranslate] at haction
  rw [← haction, applyWord_mem_orbit_iff]

/-- Every point parametrized by the coefficient cube has an infinite orbit. -/
theorem SplitCube.infinite_orbit_at {n M : ℕ} {r : ℝ} {p v w d : ℂ}
    (h : SplitCube n r M p v w d) {x y z : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    (orbit n n r r (p + x • v + y • w + z • d)).Infinite := by
  classical
  let q := p + x • v + y • w + z • d
  change (orbit n n r r q).Infinite
  by_contra hnotInfinite
  have hfinite := not_infinite.mp hnotInfinite
  obtain ⟨a, b, ha, hb, hd⟩ := h.exists_smul_add_smul
  let P := orbit n n r r q
  let layer (k : ℕ) := {u ∈ P | ∃ i j : ℤ, u = q + k • d + i • v + j • w}
  let point (x y z : ℝ) := p + x • v + y • w + z • d
  have hbase (k : ℕ) (hoccupied : ∃ x ∈ Icc 0 1, ∃ y ∈ Icc 0 1, ∃ z ∈ Icc 0 1,
      point x y z ∈ layer k) : ∃ x ∈ Icc 0 1, ∃ y ∈ Icc 0 1, point x y 0 ∈ layer k := by
    let eval (c : ℝ × ℝ × ℝ) := point c.1 c.2.1 c.2.2
    let S := (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ∩ eval ⁻¹' layer k
    have hsubset : layer k ⊆ P := fun _ hmem ↦ hmem.1
    have hlayer : IsClosed (layer k) := (hfinite.subset hsubset).isClosed
    have heval : Continuous eval := by
      dsimp [eval, point]
      fun_prop
    have hcompact : IsCompact S :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (hlayer.preimage heval)
    have hnonempty : S.Nonempty := by
      obtain ⟨x, hx, y, hy, z, hz, hmem⟩ := hoccupied
      exact ⟨(x, y, z), ⟨hx, hy, hz⟩, hmem⟩
    obtain ⟨⟨x, y, z⟩, ⟨⟨hx, hy, hz⟩, hmem⟩, hmin⟩ := hcompact.exists_isMinOn hnonempty
      (continuous_snd.snd.continuousOn : ContinuousOn (fun c : ℝ × ℝ × ℝ ↦ c.2.2) S)
    change point x y z ∈ layer k at hmem
    by_cases hz0 : z = 0
    · exact ⟨x, hx, y, hy, hz0 ▸ hmem⟩
    -- The side covers move saturated horizontal coordinates to zero within the same coset.
    obtain ⟨x', hx', hmem'⟩ : ∃ x' ∈ Ico (0 : ℝ) 1, point x' y z ∈ layer k := by
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · exact ⟨x, ⟨hx.1, hlt⟩, hmem⟩
      · refine ⟨0, by simp, ?_⟩
        have he : point 1 y z = point 0 y z + v := by
          simp only [point, one_smul, zero_smul, add_zero]
          abel
        rw [he] at hmem
        obtain ⟨horbit, i, j, hij⟩ := hmem
        refine ⟨?_, i - 1, j, ?_⟩
        · have hmove := h.face_v.add_mem_orbit_iff (q := q) hy hz
          simpa only [point, zero_smul, add_zero] using hmove.1 (by
            simpa only [point, zero_smul, add_zero] using horbit)
        · rw [sub_zsmul, one_zsmul]
          linear_combination (norm := abel) hij
    obtain ⟨y', hy', hmem'⟩ : ∃ y' ∈ Ico (0 : ℝ) 1, point x' y' z ∈ layer k := by
      rcases lt_or_eq_of_le hy.2 with hlt | rfl
      · exact ⟨y, ⟨hy.1, hlt⟩, hmem'⟩
      · refine ⟨0, by simp, ?_⟩
        have he : point x' 1 z = point x' 0 z + w := by
          simp only [point, one_smul, zero_smul, add_zero]
          abel
        rw [he] at hmem'
        obtain ⟨horbit, i, j, hij⟩ := hmem'
        refine ⟨?_, i, j - 1, ?_⟩
        · have hmove := h.face_w.add_mem_orbit_iff (q := q) ⟨hx'.1, hx'.2.le⟩ hz
          simpa only [point, zero_smul, add_zero] using hmove.1 (by
            simpa only [point, zero_smul, add_zero] using horbit)
        · rw [sub_zsmul, one_zsmul]
          linear_combination (norm := abel) hij
    -- Use the relation for `d` to lower the height without changing the point.
    let t := min z (min (1 - x') (1 - y'))
    have ht : 0 < t := lt_min (lt_of_le_of_ne hz.1 (Ne.symm hz0))
      (lt_min (sub_pos.mpr hx'.2) (sub_pos.mpr hy'.2))
    have htz : t ≤ z := min_le_left _ _
    have htx : t ≤ 1 - x' := (min_le_right _ _).trans (min_le_left _ _)
    have hty : t ≤ 1 - y' := (min_le_right _ _).trans (min_le_right _ _)
    have hxNew : x' + t * a ∈ Icc 0 1 :=
      ⟨add_nonneg hx'.1 (mul_nonneg ht.le ha.1),
        by linarith only [htx, mul_le_of_le_one_right ht.le ha.2]⟩
    have hyNew : y' + t * b ∈ Icc 0 1 :=
      ⟨add_nonneg hy'.1 (mul_nonneg ht.le hb.1),
        by linarith only [hty, mul_le_of_le_one_right ht.le hb.2]⟩
    have hzNew : z - t ∈ Icc 0 1 := ⟨sub_nonneg.mpr htz, (sub_le_self _ ht.le).trans hz.2⟩
    have he : point (x' + t * a) (y' + t * b) (z - t) = point x' y' z := by
      dsimp only [point]
      simp only [add_smul, sub_smul, mul_smul, smul_add, hd]
      abel
    have hNew : (x' + t * a, y' + t * b, z - t) ∈ S := ⟨⟨hxNew, hyNew, hzNew⟩, by
      change point (x' + t * a) (y' + t * b) (z - t) ∈ layer k
      rwa [he]⟩
    have hle : z ≤ z - t := hmin hNew
    exact (not_le_of_gt (sub_lt_self _ ht) hle).elim
  have hiter (k : ℕ) : ∃ x ∈ Icc 0 1, ∃ y ∈ Icc 0 1, point x y 0 ∈ layer k := by
    induction k with
    | zero =>
      apply hbase
      refine ⟨x, hx, y, hy, z, hz, mem_orbit_self n n r r q, 0, 0, ?_⟩
      simp [point, q]
    | succ k ih =>
      obtain ⟨x, hx, y, hy, horbit, i, j, hij⟩ := ih
      apply hbase
      refine ⟨x, hx, y, hy, 1, by simp, ?_⟩
      have he : point x y 1 = point x y 0 + d := by simp [point]
      rw [he]
      refine ⟨?_, i, j, ?_⟩
      · have hmove := h.face_d.add_mem_orbit_iff (q := q) hx hy
        simpa only [point, zero_smul, add_zero] using hmove.2 (by
          simpa only [point, zero_smul, add_zero] using horbit)
      · rw [hij, succ_nsmul]
        abel
  have hex (k : ℕ) : (layer k).Nonempty := by
    obtain ⟨x, _, y, _, hmem⟩ := hiter k
    exact ⟨point x y 0, hmem⟩
  choose f hf using hex
  have hdistinct {l m : ℕ} (hlm : l < m) : f l ≠ f m := by
    intro hsame
    obtain ⟨_, i, j, heql⟩ := hf l
    obtain ⟨_, i', j', heqm⟩ := hf m
    apply h.nat_smul_ne (m - l) (Nat.sub_pos_of_lt hlm) (i - i') (j - j')
    rw [sub_nsmul _ hlm.le, sub_zsmul, sub_zsmul]
    rw [heql, heqm] at hsame
    linear_combination (norm := abel) -hsame
  have hinj : Function.Injective f := by
    intro l m he
    rcases lt_trichotomy l m with hlm | hlm | hlm
    · exact (hdistinct hlm he).elim
    · exact hlm
    · exact (hdistinct hlm he.symm).elim
  exact hfinite.not_infinite (infinite_of_injective_forall_mem hinj fun k ↦ (hf k).1)

/-- Every point of the base face of a split cube has an infinite orbit. -/
theorem SplitCube.infinite_orbit_of_mem_cubeFace {n M : ℕ} {r : ℝ} {p v w d q : ℂ}
    (h : SplitCube n r M p v w d) (hq : q ∈ cubeFace p v w) :
    (orbit n n r r q).Infinite := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hq
  simpa only [zero_smul, add_zero] using h.infinite_orbit_at hx hy (z := 0) (by simp)

/-- The seed of a split cube has an infinite orbit. -/
theorem SplitCube.infinite_orbit {n M : ℕ} {r : ℝ} {p v w d : ℂ}
    (h : SplitCube n r M p v w d) : (orbit n n r r p).Infinite :=
  h.infinite_orbit_of_mem_cubeFace (self_mem_cubeFace p v w)

end TDCSG.Family

end
