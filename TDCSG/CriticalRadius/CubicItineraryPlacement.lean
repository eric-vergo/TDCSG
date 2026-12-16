/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicItinerarySpan
public import TDCSG.CriticalRadius.QuarticTracks
public import TDCSG.CriticalRadius.IntervalTrapBasic

/-!
# Four active words on the same physical segment
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicItinerary

open Set Submodule CubicRank

variable {a : ℝ} {p v : ℂ}

open QuarticTracks Physics.SpinMask Walls.MixedSpelling

variable {m n : ℕ} {r s δ : ℝ} {c : ℂ}

/-- The Boolean selects a rotation, independently of the wrap bit. -/
def angle (a : ℝ) (b : Bool) : ℝ := if b then a ^ 2 else a

/-- Four scalar displacements. -/
def step (a : ℝ) (b : Bool × Bool) : ℝ :=
  if b.2 then angle a b.1 - 1 else angle a b.1

/-- First select the rotation according to whether the square root jumps,
then compute the wrap bit at the current phase. -/
def choice (a : ℝ) (i : ℕ) : Bool × Bool :=
  let b := decide (i.sqrt < (i + 1).sqrt)
  (b, bit (angle a b) (lift a i) 0)

/-- The same word for each displacement is active on the entire closed segment.
The selected marks enjoy the stronger rank property. -/
structure Placed (m n : ℕ) (s : ℝ) (p v : ℂ) (a : ℝ) (w : Bool × Bool → Word) : Prop where
  ne : v ≠ 0
  shift : ∀ b z, point m n (w b) z = z + step a b • v
  active : ∀ b t, t ∈ Icc (0 : ℝ) 1 → Active m n s (w b) (p + t • v)
  next : ∀ i, mark a p v (i + 1) = point m n (w (choice a i)) (mark a p v i)
  rank : Full (mark a p v)

variable {w : Bool × Bool → Word}

theorem Placed.orbit (h : Placed m n s p v a w) (hN : m.lcm n ≠ 0) :
    range (mark a p v) ⊆ TDCSG.orbit m n s s p := by
  rintro _ ⟨i, rfl⟩
  induction i with
  | zero => simpa [mark, lift] using mem_orbit_self m n s s p
  | succ i ih =>
    rw [← orbit_eq_of_mem ih, h.next]
    exact IntervalTrap.mem_orbit_of_active hN (h.active _ _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

theorem Placed.infinite (h : Placed m n s p v a w) (hN : m.lcm n ≠ 0) :
    (TDCSG.orbit m n s s p).Infinite :=
  (infinite_range_of_injective h.rank.1).mono (h.orbit hN)

/-- Committing to the first rotation instead gives ordinary two-word tracks. -/
theorem Placed.single (h : Placed m n s p v a w) (ha : Irrational a) (hi : a ∈ Ioo 0 1)
    (x : ℝ) :
    MixedTracks m n s (fun b ↦ w (false, b)) (bit a x) (fun i ↦ p + site v a x i) := by
  refine ⟨fun i ↦ h.active _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    fun i ↦ ?_, infinite_range_of_injective ((add_right_injective p).comp
      (site_injective h.ne ha x))⟩
  dsimp only
  rw [site_step hi.1 hi.2, h.shift, add_assoc]
  rfl

private theorem angle_mem (ha : a ∈ Ioo 0 1) (b : Bool) : angle a b ∈ Ioo 0 1 := by
  cases b
  · exact ha
  · exact ⟨pow_pos ha.1 _, pow_lt_one₀ ha.1.le ha.2 (by decide)⟩

private theorem next_mark (ha : a ∈ Ioo 0 1) (p v : ℂ) (i : ℕ) :
    mark a p v (i + 1) = mark a p v i + step a (choice a i) • v := by
  let b := decide (i.sqrt < (i + 1).sqrt)
  have he : lift a (i + 1) = lift a i + angle a b := by
    have hlo : i.sqrt ≤ (i + 1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ i)
    have hhi : (i + 1).sqrt ≤ i.sqrt + 1 := Nat.sqrt_succ_le_succ_sqrt i
    unfold lift angle b
    simp only [decide_eq_true_eq]
    split
    · rw [show (i + 1).sqrt = i.sqrt + 1 by omega]
      push_cast
      ring
    · rw [show (i + 1).sqrt = i.sqrt by omega]
      push_cast
      ring
  have hi := angle_mem ha b
  have h := site_step hi.1 hi.2 v (lift a i) 0
  simp only [site, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, add_zero, Nat.zero_add] at h
  rw [mark, he, h, mark, add_assoc]
  rfl

/-- Simultaneous realization on a common segment, with an explicit radius reserve
for changing the base and visiting the entire segment. -/
theorem of_line (hN : 3 ≤ m.lcm n) (hd : (m.lcm n).totient = 6)
    (ha : Irrational a) (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField (m.lcm n))
    (hδ : 0 < δ) (h : Line (m.lcm n) (span ℚ (shifts m n r p δ)))
    (hs : r + 8 * δ + dist c p ≤ s) :
    ∃ v w, ‖v‖ < δ ∧ Placed m n s c v a w := by
  have hn : m.lcm n ≠ 0 := by omega
  have hK : Module.finrank ℚ (cyclotomicField (m.lcm n)).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero hn).trans hd
  let : FiniteDimensional ℚ (cyclotomicField (m.lcm n)).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hK]; decide)
  let : FiniteDimensional ℚ (span ℚ (shifts m n r p δ)) :=
    finiteDimensional_of_le (shifts_le hn)
  obtain ⟨T, ht, hc, he, -⟩ := exists_finset_span_eq_linearIndepOn ℚ (shifts m n r p δ)
  have hb : ∑ u ∈ T, ‖u‖ ≤ 6 * δ := by
    refine (T.sum_le_card_nsmul (fun u ↦ ‖u‖) δ (fun _ hu ↦ (ht hu).1)).trans ?_
    rw [nsmul_eq_mul]
    have hcard : T.card ≤ 6 := hc.le.trans ((Submodule.finrank_mono (shifts_le hn)).trans_eq hK)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ.le
  rw [← he] at h
  obtain ⟨v, hv, hnz, hl, hy, hz⟩ := (triples_iff_line hN hd ha hk).mpr h δ hδ
  have move (b : Bool × Bool) : Translates m n (r + 7 * δ) p (step a b • v) := by
    refine translate_span hn ht ?_ ?_
    · have hm : angle a b.1 • v ∈ span ℤ (T : Set ℂ) := by
        unfold angle
        split
        · rwa [pow_two, mul_smul]
        · exact hy
      unfold step
      split
      · rw [sub_smul, one_smul]
        exact sub_mem hm hv
      · exact hm
    · obtain ⟨h₀, h₁⟩ := angle_mem hi b.1
      have hu : |step a b| ≤ 1 := by
        unfold step
        split <;> rw [abs_le] <;> constructor <;> linarith
      rw [norm_smul, Real.norm_eq_abs]
      linarith [mul_le_of_le_one_left (norm_nonneg v) hu]
  choose w hw hmap using move
  refine ⟨v, w, hl, hnz, hmap, ?_, ?_, full hN hd ha hk hnz c⟩
  · intro b t ht
    have hdist : dist (c + t • v) p ≤ δ + dist c p := by
      apply (dist_triangle _ c _).trans
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hl.le) le_rfl
    obtain ⟨_, -, hu⟩ := expand_mixed hn (w b)
    exact (hu _ _).mp (((hu _ _).mpr ((hw b).shift _)).mono (by linarith))
  · intro i
    rw [hmap, next_mark hi]


/-- Even after a fixed word, only finitely many marks can lie in any
translate of a two-generator rational subspace. -/
theorem Full.finite_hits {x : ℕ → ℂ} (h : Full x) (m n : ℕ) (u : Word) (y d e : ℂ) :
    {i | point m n u (x i) - y ∈ span ℚ ({d, e} : Set ℂ)}.Finite := by
  classical
  by_contra hi
  obtain ⟨f, hf, hm⟩ := Nat.exists_strictMono_subsequence
    (P := fun i ↦ point m n u (x i) - y ∈ span ℚ ({d, e} : Set ℂ))
    (fun i ↦ by obtain ⟨j, hj, hj'⟩ := Set.Infinite.exists_gt hi i; exact ⟨j, hj', hj⟩)
  let V := span ℚ ({d, e} : Set ℂ)
  let L := LinearMap.mulLeft ℚ (character m n (turns (undo u)) ^ 2)
  have hs : span ℚ (jumps x f) ≤ V.map L := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨_, sub_mem (hm (i + 1)) (hm i), ?_⟩
    rw [sub_sub_sub_cancel_right]
    unfold L
    rw [LinearMap.mulLeft_apply, ← point_sub, point_undo, point_undo]
  let : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (by simp)
  have hle := (Submodule.finrank_mono hs).trans ((Submodule.finrank_map_le L V).trans
    (finrank_span_le_ncard _ (by simp)))
  rw [h.2 f hf] at hle
  exact (by decide : ¬ 3 ≤ 2) (hle.trans (by simpa using Set.ncard_insert_le d ({e} : Set ℂ)))

/-- Allow cutting inside the chosen words, at any signed-block boundary.
Only finitely many words can contribute a cut on a fixed rational plane. -/
theorem Placed.finite_cuts (h : Placed m n s p v a w) (y d e : ℂ) :
    {i | ∃ u : Word, u <:+ w (choice a i) ∧
      point m n u (mark a p v i) - y ∈ span ℚ ({d, e} : Set ℂ)}.Finite := by
  have hfin (b : Bool × Bool) :
      (⋃ u ∈ {u | u ∈ (w b).tails},
        {i | point m n u (mark a p v i) - y ∈ span ℚ ({d, e} : Set ℂ)}).Finite :=
    (w b).tails.finite_toSet.biUnion fun u _ ↦ h.rank.finite_hits m n u y d e
  apply (finite_iUnion hfin).subset
  rintro i ⟨u, hu, hx⟩
  exact mem_iUnion.mpr ⟨choice a i, mem_iUnion₂.mpr ⟨u, (List.mem_tails _ _).mpr hu, hx⟩⟩

/-- Any sequence of cuts meeting infinitely many of the selected words
needs more than two translations. The cuts may skip words or repeat indices. -/
theorem Placed.no_recut (h : Placed m n s p v a w) {f : ℕ → ℕ} (hf : (range f).Infinite)
    {u : ℕ → Word} (hu : ∀ j, u j <:+ w (choice a (f j))) (d e : ℂ) :
    ¬ jumps (fun j ↦ point m n (u j) (mark a p v (f j))) id ⊆ span ℚ ({d, e} : Set ℂ) := by
  let x (j : ℕ) := point m n (u j) (mark a p v (f j))
  intro hj
  have hm (j : ℕ) : x j - x 0 ∈ span ℚ ({d, e} : Set ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : x (j + 1) - x j ∈ span ℚ ({d, e} : Set ℂ) := hj ⟨j, rfl⟩
      simpa using add_mem he ih
  apply hf ((h.finite_cuts (x 0) d e).subset ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨u j, hu j, hm j⟩

end TDCSG.CriticalRadius.Sturmian.CubicItinerary
