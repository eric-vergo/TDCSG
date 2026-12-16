/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicTorusSides

/-!
# A deterministic exchange of four legal words

The four words all act on the closed tile. On the half-open tile precisely one
of the four ends in that half-open tile. Its index is read from the two
coordinates alone. The intermediate turns need only be legal in their disks.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus

open Set Submodule CubicRank QuarticTracks

variable {N : ℕ} {S : Set ℂ} {a ε : ℝ} {v w : ℂ}

open Physics.SpinMask Walls.MixedSpelling

variable {n : ℕ} {r s δ : ℝ} {p c : ℂ} {W : Bool × Bool → Word}

/-- Points of the half-open parallelogram. -/
def tile (p v w : ℂ) : Set ℂ :=
  {z | ∃ x ∈ Ico (0 : ℝ) 1, ∃ y ∈ Ico (0 : ℝ) 1, p + x • v + y • w = z}

/-- Subtract one on a wrapped coordinate. -/
def step (a : ℝ) (b : Bool) : ℝ := if b then a - 1 else a

/-- The two seams belong to the cells which wrap. -/
def branch (a x y : ℝ) : Bool × Bool :=
  (decide (1 ≤ x + a), decide (1 ≤ y + a ^ 2))

/-- One menu, legal everywhere on the closed tile. -/
structure Placed (n : ℕ) (s : ℝ) (p v w : ℂ) (a : ℝ) (W : Bool × Bool → Word) : Prop where
  independent : LinearIndependent ℝ ![v, w]
  angle : a ∈ Ioo 0 1
  shift : ∀ b z, point n n (W b) z = z + (step a b.1 • v + step (a ^ 2) b.2 • w)
  active : ∀ b x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
    Active n n s (W b) (p + x • v + y • w)
  rank : CubicItinerary.Full (mark a (a ^ 2) p v w)

private theorem square (ha : a ∈ Ioo 0 1) : a ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos ha.1 _, pow_lt_one₀ ha.1.le ha.2 (by decide)⟩

private theorem wrap {x : ℝ} (ha : a ∈ Ioo 0 1) (hx : x ∈ Ico 0 1) :
    x + step a (decide (1 ≤ x + a)) = Int.fract (x + a) := by
  unfold step
  simp only [decide_eq_true_eq, Int.fract]
  split
  · rw [show ⌊x + a⌋ = 1 by rw [Int.floor_eq_iff]; push_cast; constructor <;>
      linarith [hx.2, ha.2]]
    push_cast
    ring
  · rw [show ⌊x + a⌋ = 0 by rw [Int.floor_eq_iff]; push_cast; constructor <;>
      linarith [hx.1, ha.1]]
    simp

private theorem stays (x a : ℝ) (b : Bool) (h : x + step a b ∈ Ico (0 : ℝ) 1) :
    b = decide (1 ≤ x + a) := by
  cases b
  · exact (decide_eq_false (not_le.mpr h.2)).symm
  · exact (decide_eq_true (by have ht : 0 ≤ x + (a - 1) := h.1; linarith)).symm

private theorem Placed.move (h : Placed n s p v w a W) (b : Bool × Bool) (x y : ℝ) :
    point n n (W b) (p + x • v + y • w) =
      p + (x + step a b.1) • v + (y + step (a ^ 2) b.2) • w := by
  rw [h.shift, add_smul, add_smul]
  abel

/-- The selected word performs exactly the prescribed rotation. -/
theorem Placed.rotate (h : Placed n s p v w a W) {x y : ℝ}
    (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) :
    point n n (W (branch a x y)) (p + x • v + y • w) =
      p + Int.fract (x + a) • v + Int.fract (y + a ^ 2) • w := by
  rw [h.move, branch, wrap h.angle hx, wrap (square h.angle) hy]

/-- Return to the half-open tile singles out the branch, including on the seams. -/
theorem Placed.return_iff (h : Placed n s p v w a W) {x y : ℝ}
    (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (b : Bool × Bool) :
    point n n (W b) (p + x • v + y • w) ∈ tile p v w ↔ b = branch a x y := by
  constructor
  · rw [h.move]
    rintro ⟨u, hu, t, ht, he⟩
    have hz : (u - (x + step a b.1)) • v + (t - (y + step (a ^ 2) b.2)) • w = 0 := by
      rw [sub_smul, sub_smul, ← sub_eq_zero.mpr he]
      abel
    obtain ⟨hx', hy'⟩ := LinearIndependent.pair_iff.mp h.independent _ _ hz
    rw [sub_eq_zero.mp hx'] at hu
    rw [sub_eq_zero.mp hy'] at ht
    exact Prod.ext (stays _ _ _ hu) (stays _ _ _ ht)
  · rintro rfl
    rw [h.rotate hx hy]
    exact ⟨_, Int.fract_eq_self.mp (Int.fract_fract _),
      _, Int.fract_eq_self.mp (Int.fract_fract _), rfl⟩

/-- Both coordinates determine the next word, with no time-dependent selector. -/
theorem Placed.next (h : Placed n s p v w a W) (i : ℕ) :
    point n n (W (branch a (Int.fract (i * a)) (Int.fract (i * a ^ 2))))
        (mark a (a ^ 2) p v w i) = mark a (a ^ 2) p v w (i + 1) := by
  unfold mark
  rw [h.rotate ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Int.fract_fract_add, Int.fract_fract_add,
    Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]

theorem Placed.orbit (h : Placed n s p v w a W) (hn : n ≠ 0) :
    range (mark a (a ^ 2) p v w) ⊆ TDCSG.orbit n n s s p := by
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => simpa [mark] using mem_orbit_self n n s s p
  | succ i ih =>
    rw [← orbit_eq_of_mem ih, ← h.next]
    exact IntervalTrap.mem_orbit_of_active (by simpa)
      (h.active _ _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

private theorem norm_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖x • v + y • w‖ ≤ ‖v‖ + ‖w‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hx)
    (mul_le_of_le_one_left (norm_nonneg _) hy)

/-- The sum of side lengths controls the diameter. -/
theorem dist_le {z u : ℂ} (hz : z ∈ tile p v w) (hu : u ∈ tile p v w) :
    dist z u ≤ ‖v‖ + ‖w‖ := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  obtain ⟨s, hs, t, ht, rfl⟩ := hu
  rw [dist_eq_norm, add_sub_add_comm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul]
  apply norm_le <;> rw [abs_le] <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hs.1, hs.2, ht.1, ht.2]

/-- Place one menu on a closed tile near a seed supplying two rational directions. -/
theorem of_directions (hn : 3 ≤ n) (hd : n.totient = 6)
    (ha : Irrational a) (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n)
    (hδ : 0 < δ) (hvw : LinearIndependent ℝ ![v, w])
    (hv : v ∈ Scale.space n r p δ) (hav : a • v ∈ Scale.space n r p δ)
    (hw : w ∈ Scale.space n r p δ) (haw : a • w ∈ Scale.space n r p δ)
    (hs : r + 8 * δ + dist c p ≤ s) :
    ∃ x y W, ‖x‖ + ‖y‖ < δ ∧ Placed n s c x y a W := by
  have hn₀ : n.lcm n ≠ 0 := by rw [Nat.lcm_self]; omega
  have hK : Module.finrank ℚ (cyclotomicField (n.lcm n)).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero hn₀).trans (by simpa)
  let : FiniteDimensional ℚ (cyclotomicField (n.lcm n)).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hK]; decide)
  let : FiniteDimensional ℚ (span ℚ (shifts n n r p δ)) :=
    finiteDimensional_of_le (shifts_le hn₀)
  obtain ⟨T, ht, hc, he, -⟩ := exists_finset_span_eq_linearIndepOn ℚ (shifts n n r p δ)
  have hb : ∑ u ∈ T, ‖u‖ ≤ 6 * δ := by
    refine (T.sum_le_card_nsmul (fun u ↦ ‖u‖) δ (fun _ hu ↦ (ht hu).1)).trans ?_
    rw [nsmul_eq_mul]
    have hcard : T.card ≤ 6 := hc.le.trans ((Submodule.finrank_mono (shifts_le hn₀)).trans_eq hK)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ.le
  obtain ⟨_, _, _, hred⟩ := reduction hn hd ha hk
  have hp := powers hn hd ha hk
  unfold Scale.space at hv hav hw haw
  rw [← he] at hv hav hw haw
  obtain ⟨x, y, hxy, hind, hx, hy, hz⟩ := sides_of_directions hp hred hv hav hw haw hvw hδ
  have move (b : Bool × Bool) : Translates n n (r + 7 * δ) p
      (step a b.1 • x + step (a ^ 2) b.2 • y) := by
    refine translate_span hn₀ ht ?_ ?_
    · unfold step
      split_ifs <;> simp only [sub_smul, one_smul, hz]
      · rw [sub_add_sub_comm]
        exact sub_mem hz (add_mem hx hy)
      · rw [sub_add_eq_add_sub]
        exact sub_mem hz hx
      · rw [← add_sub_assoc]
        exact sub_mem hz hy
    · have hbound (t : ℝ) (ht : t ∈ Ioo 0 1) (b : Bool) : |step t b| ≤ 1 := by
        unfold step
        split <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]
      linarith [norm_le (v := x) (w := y) (hbound a hi b.1) (hbound _ (square hi) b.2)]
  choose W hW hmap using move
  refine ⟨x, y, W, hxy, hind, hi, hmap, ?_, full hp hind⟩
  intro b u t hu ht'
  have hdist : dist (c + u • x + t • y) p ≤ δ + dist c p := by
    apply (dist_triangle _ c _).trans
    rw [add_assoc, dist_eq_norm, add_sub_cancel_left]
    exact add_le_add ((norm_le (by rw [abs_of_nonneg hu.1]; exact hu.2)
      (by rw [abs_of_nonneg ht'.1]; exact ht'.2)).trans hxy.le) le_rfl
  obtain ⟨_, -, hu'⟩ := expand_mixed hn₀ (W b)
  exact (hu' _ _).mp (((hu' _ _).mpr ((hW b).shift _)).mono (by linarith))

end TDCSG.CriticalRadius.Sturmian.CubicTorus
