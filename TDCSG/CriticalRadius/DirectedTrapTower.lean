/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.DirectedTrap
public import TDCSG.CriticalRadius.QuarticTracks
public import TDCSG.CriticalRadius.RotationCentresSeven

/-!
# A four-level tower with cancelling steps

The floor order is 0, 1, 3, 2. The last floor splits to perform one
irrational rotation before returning to the first. Each floor is
indispensable for coverage. Successors at a seam can be restricted.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.IntervalTrap.Tower

open Set Supercritical Physics.SpinMask Walls.MixedSpelling Sturmian QuarticTracks
open RotationCentres Submodule

variable {α s r ε δ : ℝ} {m n : ℕ} {p v : ℂ}

/-- Left endpoints, indexed in visiting order. -/
def left (α : ℝ) : Fin 5 → ℝ := ![0, 1, 3, 2, 3 - α]

/-- Right endpoints, including both sides of each seam. -/
def right (α : ℝ) : Fin 5 → ℝ := ![1, 2, 4, 3 - α, 3]

/-- Steps on the four levels, splitting the last level in two. -/
def steps (α : ℝ) : Fin 5 → ℝ := ![1, 2, -1, α - 2, α - 3]

/-- Use only the next level, even at endpoints shared by other cells. -/
def edge (i j : Fin 5) : Prop :=
  i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ (j = 3 ∨ j = 4) ∨ (i = 3 ∨ i = 4) ∧ j = 0

theorem not_escapes (α : ℝ) : ¬ Escapes (steps α) := by
  intro h
  exact h [0, 2] (by simp) (by simp [steps])

theorem routes (ha : α ∈ Ioo 0 1) : Routes edge (left α) (right α) (steps α) := by
  intro i x hx
  obtain ⟨ha₀, ha₁⟩ := ha
  fin_cases i <;> norm_num [left, right, steps, mem_Icc] at hx
  · exact ⟨1, by simp [edge], hx⟩
  · exact ⟨2, by simp [edge], hx⟩
  · rcases le_total x (3 - α) with h | h
    · exact ⟨3, by simp [edge], hx.1, h⟩
    · exact ⟨4, by simp [edge], h, hx.2⟩
  · refine ⟨0, by simp [edge], ?_⟩
    norm_num [left, right, mem_Icc]
    constructor <;> linarith [hx.1, hx.2]
  · refine ⟨0, by simp [edge], ?_⟩
    norm_num [left, right, mem_Icc]
    constructor <;> linarith [hx.1, hx.2]

private theorem coordinate (ha : Irrational α) : ∃ P : ℝ →+ ℝ, P 1 = 0 ∧ P α = 1 := by
  let V := span ℚ ({1} : Set ℝ)
  have h : V.mkQ α ≠ 0 := by
    rw [mkQ_apply, Ne, Quotient.mk_eq_zero]
    intro hx
    obtain ⟨q, hq⟩ := mem_span_singleton.mp hx
    exact ha.ne_rat q (by simpa [Rat.smul_def] using hq.symm)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ h
  have hz : V.mkQ 1 = 0 := (Quotient.mk_eq_zero _).mpr (subset_span (mem_singleton _))
  refine ⟨(Rat.castHom ℝ).toAddMonoidHom.comp (f.comp V.mkQ).toAddMonoidHom, ?_, ?_⟩
  · change Rat.castHom ℝ (f (V.mkQ 1)) = 0
    rw [hz, map_zero, map_zero]
  · change Rat.castHom ℝ (f (V.mkQ α)) = 1
    rw [hf, map_one]

/-- The irrational coordinate increases by one per circuit. -/
theorem acyclic (ha : Irrational α) : Acyclic edge (steps α) := by
  obtain ⟨P, h₀, h₁⟩ := coordinate ha
  have h₂ : P 2 = 0 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, h₀, zero_add]
  have h₃ : P 3 = 0 := by rw [show (3 : ℝ) = 2 + 1 by norm_num, map_add, h₂, h₀, zero_add]
  apply acyclic_of_potential P ![0, 1/4, 1/2, 3/4, 3/4]
  rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩) <;>
    norm_num [steps, h₀, h₁, h₂, h₃]

/-- Each of the five steps is forced by coverage on an open subinterval. -/
theorem indispensable (ha : α ∈ Ioo 0 1) (i : Fin 5) :
    ∃ x ∈ Ioo (left α i) (right α i), ∀ j, x ∈ Icc (left α j) (right α j) → i = j := by
  obtain ⟨ha₀, ha₁⟩ := ha
  refine ⟨(left α i + right α i) / 2, ?_, ?_⟩
  · fin_cases i <;> norm_num [left, right, mem_Ioo] <;> constructor <;> linarith
  intro j hj
  by_contra h
  fin_cases i <;> fin_cases j <;> norm_num [left, right, mem_Icc] at hj <;>
    norm_num at h <;> linarith

/-- A fixed spelling on every source coordinate for which the destination fits. -/
private def Move (m n : ℕ) (s : ℝ) (p v : ℂ) (d : ℝ) : Prop :=
  ∃ w : Word, (∀ y, point m n w y = y + d • v) ∧
    ∀ x ∈ Icc (0 : ℝ) 4, x + d ∈ Icc 0 4 → Active m n s w (p + x • v)

private theorem Move.neg {d : ℝ} (h : Move m n s p v d) : Move m n s p v (-d) := by
  obtain ⟨w, hw, ha⟩ := h
  refine ⟨undo w, fun y ↦ ?_, fun x hx hx' ↦ ?_⟩
  · have he := point_undo (m := m) (n := n) w (y + -d • v)
    rwa [hw, add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at he
  · have he := (ha _ hx' (by rwa [add_assoc, neg_add_cancel, add_zero])).reverse
    rwa [hw, add_assoc, ← add_smul, add_assoc, neg_add_cancel, add_zero] at he

private theorem Move.add {d e : ℝ} (h : Move m n s p v d) (k : Move m n s p v e)
    (hint : ∀ x ∈ Icc (0 : ℝ) 4, x + (d + e) ∈ Icc 0 4 → x + d ∈ Icc 0 4) :
    Move m n s p v (d + e) := by
  obtain ⟨u, hu, ha⟩ := h
  obtain ⟨w, hw, hb⟩ := k
  refine ⟨w ++ u, fun y ↦ ?_, fun x hx hx' ↦ ?_⟩
  · rw [point_append, hw, hu, add_smul, add_assoc]
  · have ht := hint x hx hx'
    apply Active.append _ (ha _ hx ht)
    rw [hu, add_assoc, ← add_smul]
    exact hb _ ht (by rwa [add_assoc])

/-- A placement uses actual signed mixed words, with the same base at every level. -/
def Placed (m n : ℕ) (s : ℝ) (p v : ℂ) (α : ℝ) : Prop :=
  ∃ w, Certificate m n s p v 4 (left α) (right α) (steps α) w

/-- A placement forces the slope into the rotation field even without irrationality. -/
theorem Placed.slope (H : Placed m n s p v α) (hN : m.lcm n ≠ 0) :
    (α : ℂ) ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨w, hw⟩ := H
  have hv := hw.displacement_mem hN 0
  have hu := hw.displacement_mem hN 3
  rw [show steps α 0 = 1 from rfl, one_smul] at hv
  rw [show steps α 3 = α - 2 from rfl, Complex.real_smul] at hu
  have ht := div_mem hu hv
  rw [mul_div_cancel_right₀ _ hw.ne, Complex.ofReal_sub, Complex.ofReal_ofNat] at ht
  simpa using add_mem ht (show (2 : ℂ) ∈ cyclotomicField (m.lcm n) by norm_num)

private theorem placed (ha : α ∈ Ioo 0 1) (hv : v ≠ 0)
    (h : Move m n s p v α) (k : Move m n s p v (α - 1)) : Placed m n s p v α := by
  obtain ⟨ha₀, ha₁⟩ := ha
  have h₁ : Move m n s p v 1 := by
    rw [show (1 : ℝ) = α + -(α - 1) by ring]
    apply h.add k.neg
    rintro x ⟨hx, -⟩ ⟨-, hy⟩
    exact ⟨by linarith, by linarith⟩
  have h₂ : Move m n s p v 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    apply h₁.add h₁
    rintro x ⟨hx, -⟩ ⟨-, hy⟩
    exact ⟨by linarith, by linarith⟩
  have h₃ : Move m n s p v (α - 2) := by
    rw [show α - 2 = α - 1 + -1 by ring]
    apply k.add h₁.neg
    rintro x ⟨-, hx⟩ ⟨hy, -⟩
    exact ⟨by linarith, by linarith⟩
  have h₄ : Move m n s p v (α - 3) := by
    rw [show α - 3 = α - 1 + -2 by ring]
    apply k.add h₂.neg
    rintro x ⟨-, hx⟩ ⟨hy, -⟩
    exact ⟨by linarith, by linarith⟩
  have move (i : Fin 5) : Move m n s p v (steps α i) := by
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₁.neg
    · exact h₃
    · exact h₄
  choose w hw hw' using move
  have inside (i) : 0 ≤ left α i ∧ left α i ≤ right α i ∧ right α i ≤ 4 := by
    fin_cases i <;> norm_num [left, right] <;> constructor <;> linarith
  have land (i) : 0 ≤ left α i + steps α i ∧ right α i + steps α i ≤ 4 := by
    fin_cases i <;> norm_num [left, right, steps] <;> linarith
  have valid (i) (x) (hx : x ∈ Icc (left α i) (right α i)) :
      Active m n s (w i) (p + x • v) :=
    hw' i _ ⟨(inside i).1.trans hx.1, hx.2.trans (inside i).2.2⟩
      ⟨(land i).1.trans (add_le_add_left hx.1 _), (add_le_add_left hx.2 _).trans (land i).2⟩
  refine ⟨w, by norm_num, hv, inside, ?_, land, hw, fun i ↦ valid i _ ⟨le_rfl, (inside i).2.1⟩,
    fun i ↦ valid i _ ⟨(inside i).2.1, le_rfl⟩⟩
  intro x hx
  rcases le_total x 1 with h | h
  · exact ⟨0, hx.1, h⟩
  rcases le_total x 2 with k | k
  · exact ⟨1, h, k⟩
  rcases le_total x (3 - α) with l | l
  · exact ⟨3, k, l⟩
  rcases le_total x 3 with u | u
  · exact ⟨4, l, u⟩
  · exact ⟨2, u, hx.2⟩

/-- Shift both words from the seed to an entire four-level carrier. -/
theorem of_triple (hN : m.lcm n ≠ 0) (ha : Irrational α) (ha' : α ∈ Ioo 0 1)
    (hδ : 0 < δ) (h : HasTriple α (span ℚ (shifts m n r p δ))) {c : ℂ}
    (hs : r + ((m.lcm n).totient + 6 : ℝ) * δ + dist c p ≤ s) :
    ∃ v : ℂ, ‖v‖ < δ ∧ Placed m n s c v α := by
  let t := r + ((m.lcm n).totient + 2 : ℝ) * δ
  obtain ⟨v, w, hv, hsmall, hw, ha₀⟩ := words_of_triple hN ha ha' hδ h (s := t) le_rfl
  have move (b : Bool) : Move m n s c v (if b then α - 1 else α) := by
    refine ⟨w b, hw b, fun x hx _ ↦ ?_⟩
    have hd : dist (c + x • v) p ≤ 4 * δ + dist c p := by
      apply (dist_triangle _ c _).trans
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hx.1]
      exact add_le_add (mul_le_mul hx.2 hsmall.le (norm_nonneg _) (by norm_num)) le_rfl
    have hv' := (ha₀ p (by simpa using hδ.le) b).shift (c + x • v)
    obtain ⟨u, -, hu⟩ := expand_mixed hN (w b)
    apply (hu _ _).mp
    exact ((hu _ _).mpr hv').mono (by unfold t; linarith)
  exact ⟨v, hsmall, placed ha' hv (move false) (move true)⟩

/-- Each mixed quartic first radius is the infimum for this five-cell pattern,
even with any prescribed upper bound on the size of one level. -/
theorem mixed (had : Admissible m n) (hd : (m.lcm n).totient = 4)
    (ha : Irrational α) (ha' : α ∈ Ioo 0 1) (hk : (α : ℂ) ∈ cyclotomicField (m.lcm n))
    (hε : 0 < ε) :
    IsGLB {s : ℝ | ∃ p v, ‖v‖ < ε ∧ Placed m n s p v α} (firstRadius m n) := by
  have hn : 3 ≤ m.lcm n := by have := had.lcm; omega
  have hn' : m.lcm n ≠ 0 := by omega
  constructor
  · rintro s ⟨p, v, -, w, H⟩
    exact (hasInfinite_iff_firstRadius_le had).mp
      (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit
        (H.infinite_orbit_of_routes hn' (routes ha') (acyclic ha) ⟨le_rfl, H.pos.le⟩)))
  · intro b hb
    apply le_of_forall_gt_imp_ge_of_dense
    intro s hs
    obtain ⟨p, -, hp⟩ := hasInfinite_firstRadius had
    let δ := min ε ((s - firstRadius m n) / 10)
    have hδ : 0 < δ := lt_min hε (by linarith)
    have ht := (rankTest_quartic hn hd hk (S := shifts m n (firstRadius m n) p δ)
      (fun _ hz ↦ shifts_size hn' hz) (fun _ h ↦ exists_shift hn' hp hδ h)).triple ha.ne_zero
    obtain ⟨v, hv, he⟩ := of_triple hn' ha ha' hδ ht (c := p) (s := s) (by
      rw [hd, dist_self]
      norm_num
      linarith [show δ ≤ (s - firstRadius m n) / 10 from min_le_right _ _])
    exact hb (show ∃ p v, ‖v‖ < ε ∧ Placed m n s p v α from
      ⟨p, v, hv.trans_le (min_le_left _ _), he⟩)

local notation "B" => (1.623576155884372 : ℝ)

/-- At order seven, every strict enlargement of the certified upper bound
admits arbitrarily small towers based at zero for every eligible slope. -/
theorem seven (hs : B < s) (ha : Irrational α) (ha' : α ∈ Ioo 0 1)
    (hk : (α : ℂ) ∈ cyclotomicField 7) (hε : 0 < ε) :
    ∃ v : ℂ, ‖v‖ < ε ∧ Placed 7 7 s 0 v α := by
  let δ := min ε ((s - B) / 14)
  have hδ : 0 < δ := lt_min hε (by linarith)
  obtain ⟨C, -, hC, hlt, hsites⟩ := seven_centres
  obtain ⟨k, hk'⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 4 by positivity) hlt
  have h₁ : ‖C ^ k‖ < δ / 4 := by rwa [norm_pow]
  have h₂ : ‖C ^ (k + 1)‖ < ‖C ^ k‖ := by
    rw [norm_pow, norm_pow, pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) hlt
  have hne : C ^ k ≠ C ^ (k + 1) := by intro h; exact h₂.ne (congrArg norm h.symm)
  have hd : dist (C ^ k) (C ^ (k + 1)) < δ / 2 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (C ^ k) (C ^ (k + 1))]
  let u := Letter.factor 7 .a
  have hu : u ^ 12 ≠ 1 :=
    mt ((isPrimitiveRoot_factor (n := 7) (by decide)).pow_eq_one_iff_dvd 12).mp (by decide)
  have hnorm : ‖1 - u‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one, show ‖u‖ = 1 from Letter.norm_factor _ _]
    norm_num
  have hline := line_of_pair (n := 7) (by decide) (by decide) hu (hsites k) (hsites (k + 1))
    hne (δ := δ) (s := B + δ)
    ((mul_le_mul_of_nonneg_right hnorm dist_nonneg).trans (by linarith)) (by linarith)
  have ht := (CubicRank.hasTriple_iff_line (by decide) (by decide) ha hk).mpr hline
  obtain ⟨v, hv, he⟩ := of_triple (by decide) ha ha' hδ ht (c := 0) (s := s) (by
    rw [dist_zero_left, Nat.lcm_self, show Nat.totient 7 = 6 by decide]
    norm_num
    linarith [show δ ≤ (s - B) / 14 from min_le_right _ _])
  exact ⟨v, hv.trans_le (min_le_left _ _), he⟩

variable {w : Fin 5 → Word}

/-- Without the routing restriction a genuine cycle of active words is
available at the seams, from coordinate four to three to two and back. -/
theorem seam_cycle (H : Certificate m n s p v 4 (left α) (right α) (steps α) w) :
    Active m n s (w 1 ++ (w 2 ++ w 2)) (p + (4 : ℝ) • v) ∧
    ∀ z, point m n (w 1 ++ (w 2 ++ w 2)) z = z := by
  have h₁ : point m n (w 2) (p + (4 : ℝ) • v) = p + (3 : ℝ) • v := by
    rw [H.shift, add_assoc, ← add_smul]
    norm_num [steps]
  have h₂ : point m n (w 2) (p + (3 : ℝ) • v) = p + (2 : ℝ) • v := by
    rw [H.shift, add_assoc, ← add_smul]
    norm_num [steps]
  constructor
  · apply Active.append _ (Active.append _ (H.right 2))
    · rw [show right α 2 = 4 from rfl, point_append, h₁, h₂]
      exact H.right 1
    · rw [show right α 2 = 4 from rfl, h₁]
      exact H.left 2
  · intro z
    rw [point_append, point_append, H.shift, H.shift, H.shift, add_assoc, ← add_smul,
      add_assoc, ← add_smul]
    norm_num [steps]

/-- Inducing on the first floor gives an ordinary two-step certificate at
the same radius. Strictness of the directed test concerns the original cells. -/
theorem reblock (H : Certificate m n s p v 4 (left α) (right α) (steps α) w)
    (hN : m.lcm n ≠ 0) (ha : Irrational α) (ha' : α ∈ Ioo 0 1) :
    ∃ u : Bool → Word, Certificate m n s p v 1 (fun b ↦ if b then 1 - α else 0)
      (fun b ↦ if b then 1 else 1 - α) (fun b ↦ if b then α - 1 else α) u ∧
      Escapes (fun b : Bool ↦ if b then α - 1 else α) := by
  let j (b : Bool) : Fin 5 := if b then 4 else 3
  let l (b : Bool) := if b then 1 - α else 0
  let u (b : Bool) := if b then 1 else 1 - α
  let t := w 2 ++ (w 1 ++ w 0)
  obtain ⟨ha₀, ha₁⟩ := ha'
  have ht (z) : point m n t z = z + (2 : ℝ) • v := by
    unfold t
    rw [point_append, point_append, H.shift, H.shift, H.shift,
      add_assoc, ← add_smul, add_assoc, ← add_smul]
    norm_num [steps]
  have inside (b : Bool) : 0 ≤ l b ∧ l b ≤ u b ∧ u b ≤ 1 := by
    cases b <;> simp [l, u] <;> constructor <;> linarith
  have valid (b : Bool) (x) (hx : x ∈ Icc (l b) (u b)) :
      Active m n s (w (j b) ++ t) (p + x • v) := by
    have hx₀ := (inside b).1.trans hx.1
    have hx₁ := hx.2.trans (inside b).2.2
    apply Active.append
    · rw [ht, add_assoc, ← add_smul]
      apply H.active hN
      cases b <;> norm_num [j, left, right, l, u, mem_Icc] at hx ⊢ <;>
        constructor <;> linarith [hx.1, hx.2]
    · unfold t
      apply Active.append
      · rw [point_append, H.shift, H.shift, add_assoc, ← add_smul, add_assoc, ← add_smul]
        apply H.active hN
        norm_num [left, right, steps, mem_Icc]
        constructor <;> linarith
      · apply Active.append _ (H.active hN 0 ⟨hx₀, hx₁⟩)
        rw [H.shift, add_assoc, ← add_smul]
        apply H.active hN
        norm_num [left, right, steps, mem_Icc]
        constructor <;> linarith
  refine ⟨fun b ↦ w (j b) ++ t, ⟨one_pos, H.ne, inside, ?_, ?_, ?_,
    fun b ↦ valid b _ ⟨le_rfl, (inside b).2.1⟩,
    fun b ↦ valid b _ ⟨(inside b).2.1, le_rfl⟩⟩, ?_⟩
  · intro x hx
    rcases le_total x (1 - α) with h | h
    · exact ⟨false, hx.1, h⟩
    · exact ⟨true, h, hx.2⟩
  · intro b
    cases b <;> simp <;> linarith
  · intro b z
    rw [point_append, ht, H.shift, add_assoc, ← add_smul]
    have he : 2 + steps α (j b) = (if b then α - 1 else α) := by
      cases b <;> norm_num [j, steps]
      ring
    rw [he]
  · obtain ⟨P, h₀, h₁⟩ := coordinate ha
    apply escapes_of_positive P
    intro b
    cases b <;> norm_num [h₀, h₁]

end TDCSG.CriticalRadius.IntervalTrap.Tower
