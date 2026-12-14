/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TriangleMemoryRank

/-!
# Exact memory capacity and simultaneous cyclic readout

A code uses only the given distinguishable slots. The columns may have
arbitrary complex amplitudes. Every nonempty block bounds the dimension.
The largest bound is attained by basis strings in just one block, even if
the decoder must also distinguish the three possible cyclic shifts.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TriangleMemory

open scoped ComplexConjugate

variable {k : ℕ}

variable {D : ℕ} [NeZero D] {J : Columns k D}

/-- Orthonormality on the full register, with no additional system. -/
def Encoding (J : Columns k D) : Prop :=
  ∀ i j, ∑ x, conj (J i x) * J j x = if i = j then 1 else 0

/-- Exact correction, with orthogonal outputs whenever the motion differs. -/
def Reads (J : Columns k D) : Prop :=
  Encoding J ∧ KL J (fun _ ↦ True) ∧
    ∀ a b, shift a ≠ shift b → ∀ i j,
      (∑ y, conj (output a (J i) y) * output b (J j) y) = 0

theorem Blocks.occupied (h : Blocks J) (x : Config k) (i : Fin D) (hi : J i x ≠ 0) :
    weight J (occ x) ≠ 0 := by
  have he : gram J 0 (mask (occ x)) i i = weight J (occ x) :=
    (h x 0 i i).trans (ite_eq_left rfl)
  rw [← he, gram_sector]
  simp only [rot_zero, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum,
    ne_eq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _),
    Complex.normSq_eq_zero, Finset.mem_univ, forall_const, not_forall]
  exact ⟨⟨x, rfl⟩, hi⟩

variable [NeZero k]

/-- Keep the first letter fixed exactly in the balanced case. -/
abbrev Pool (k : ℕ) [NeZero k] (p : Counts) :=
  {x : Config k // occ x = p ∧ (Balanced p → x 0 = 0)}

/-- Size of the string pool expressed using ordinary occupation multiplicities. -/
theorem pool_size (p : Counts) : Fintype.card (Pool k p) =
    if Balanced p then Fintype.card (Sector k p) / 3 else Fintype.card (Sector k p) := by
  split
  next hp =>
    rw [card_balanced hp, Nat.mul_div_cancel _ (by decide : 0 < 3)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [hp])
  next hp =>
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [hp])

theorem Blocks.bound (h : Blocks J) (x : Config k) (i : Fin D) (hi : J i x ≠ 0) :
    D ≤ Fintype.card (Pool k (occ x)) := by
  rw [pool_size]
  split
  next hb =>
    rw [card_balanced hb, Nat.mul_div_cancel _ (by decide : 0 < 3)]
    exact h.rank_balanced x hb (h.occupied x i hi)
  next => exact h.rank x (h.occupied x i hi)

omit [NeZero k] in
private theorem fixed_counts {p : Counts} {s : Site} (hs : s ≠ 0)
    (he : ∀ t, p (s + t) = p t) : Balanced p := by
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  rcases (show ∀ j : Site, j ≠ 0 → j = 1 ∨ j = 2 by decide) s hs with rfl | rfl
  · change p 1 = p 0 at h0
    change p 2 = p 1 at h1
    have hp (i : Site) : p i = p 0 := by
      rcases (show ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
      · rfl
      · exact h0
      · exact h1.trans h0
    exact fun i j ↦ (hp i).trans (hp j).symm
  · change p 2 = p 0 at h0
    change p 1 = p 2 at h2
    have hp (i : Site) : p i = p 0 := by
      rcases (show ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
      · rfl
      · exact h2.trans h0
      · exact h0
    exact fun i j ↦ (hp i).trans (hp j).symm

variable {p : Counts}

/-- The observed basis string determines the position shift and the original string. -/
theorem decode {x y : Pool k p} {s t : Site} (h : rot s x.val = rot t y.val) :
    s = t ∧ x = y := by
  have he : rot (s - t) x.val = y.val := by
    simpa [rot_rot, sub_eq_add_neg] using congrArg (rot (-t)) h
  by_cases hs : s = t
  · exact ⟨hs, Subtype.ext (by simpa [hs] using he)⟩
  have hb : Balanced p := fixed_counts (sub_ne_zero.mpr hs) fun r ↦ by
    have hh := congrFun (congrArg occ he) r
    simpa [occ_rot, x.property.1, y.property.1] using hh
  exact (hs (by simpa [rot, x.property.2 hb, y.property.2 hb] using congrFun h 0)).elim

/-- Send a logical basis vector to its selected basis string. -/
def basisCode (e : Fin D ↪ Pool k p) : Columns k D :=
  fun i x ↦ if x = (e i).val then 1 else 0

omit [NeZero D] in
private theorem basis_overlap (e : Fin D ↪ Pool k p) (a b : Word) (i j : Fin D) :
    (∑ y, conj (output a (basisCode e i) y) * output b (basisCode e j) y) =
      if shift a = shift b ∧ i = j then
        conj (coeff a (e i).val) * coeff b (e i).val else 0 := by
  rw [overlap]
  have ho : rot (shift b - shift a) (e j).val = (e i).val ↔ shift a = shift b ∧ i = j := by
    constructor
    · intro he
      have hh := decode (x := e j) (y := e i) (t := 0) (he.trans (rot_zero _).symm)
      exact ⟨(sub_eq_zero.mp hh.1).symm, (e.injective hh.2).symm⟩
    · rintro ⟨hs, rfl⟩
      simp [hs]
  rw [gram, Finset.sum_eq_single (e j).val]
  · by_cases he : shift a = shift b ∧ i = j
    · rcases he with ⟨hs, rfl⟩
      simp [basisCode, pair, hs]
    · simp [basisCode, mt ho.mp he, he]
  · intro x _ hx; simp [basisCode, hx]
  · simp

theorem basis_reads (e : Fin D ↪ Pool k p) : Reads (basisCode e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simpa [output, shift] using basis_overlap e [] [] i j
  · intro a b _ _ i j
    rw [← overlap, ← overlap, basis_overlap, basis_overlap]
    have hi : occ (e i).val = occ (e 0).val := (e i).property.1.trans (e 0).property.1.symm
    rw [coeff_eq a hi, coeff_eq b hi]
    by_cases hs : shift a = shift b <;> simp [hs]
  · intro a b hs i j
    simp [basis_overlap, hs]

/-- A sharp upper bound for arbitrary amplitudes, including superpositions of sectors. -/
theorem capacity_bound (he : Encoding J) (h : KL J (fun _ ↦ True)) :
    ∃ p, D ≤ Fintype.card (Pool k p) := by
  obtain ⟨x, hx⟩ : ∃ x, J 0 x ≠ 0 := by
    by_contra! hn
    simpa [hn] using he 0 0
  exact ⟨_, (kl_iff.mp h).bound x 0 hx⟩

/-- The optimum already distinguishes the cyclic motion, with no reference system. -/
theorem readout_iff :
    (∃ J : Columns k D, Reads J) ↔ ∃ p, D ≤ Fintype.card (Pool k p) := by
  constructor
  · rintro ⟨J, he, h, -⟩
    exact capacity_bound he h
  · rintro ⟨p, hp⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin D) ≤ Fintype.card (Pool k p) by simpa using hp)
    exact ⟨_, basis_reads e⟩

/-- Exact unassisted capacity of the three-site orbit for every positive register size. -/
theorem capacity_iff :
    (∃ J : Columns k D, Encoding J ∧ KL J (fun _ ↦ True)) ↔
      ∃ p, D ≤ if Balanced p then Fintype.card (Sector k p) / 3 else
        Fintype.card (Sector k p) := by
  simp_rw [← pool_size]
  constructor
  · rintro ⟨J, he, h⟩
    exact capacity_bound he h
  · intro h
    obtain ⟨J, he, hj, -⟩ := (readout_iff (k := k) (D := D)).mpr h
    exact ⟨J, he, hj⟩

end TDCSG.Physics.TriangleMemory
