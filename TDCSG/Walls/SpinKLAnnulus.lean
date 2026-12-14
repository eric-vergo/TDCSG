/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairCone
public import TDCSG.Walls.SpinKL
public import TDCSG.Walls.Suborbit
public import TDCSG.Supercritical.AnnulusDensity

/-!
# Spin codes and separation at radius two

The closed-orbit cone argument applies at the centres even though their
strict orbits at radius two are singletons. At orders eight and twelve it
also applies throughout the active core above the overlap threshold.
-/

public section

open Set Metric TDCSG.Family TDCSG.Supercritical

namespace TDCSG.Supercritical

variable {n : ℕ} {r a K : ℝ} {p q : ℂ}

/-- Directional separation by a transported disk test and a full cycle in
the stabilizer of the other site. -/
@[expose] def PairSeparated (n : ℕ) (r : ℝ) (p q : ℂ) : Prop :=
  (¬diskTestSignature n r p ⊆ diskTestSignature n r q) ∧
    ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p)

theorem pairSeparated_of_interior (hn : 1 < n)
    (hp : (interior (closure (orbit n n r r p))).Nonempty) (hne : p ≠ q) :
    PairSeparated n r p q :=
  ⟨diskTestSignature_not_subset_of_interior (by omega) hp hne,
    exists_conjugate_cycle_of_interior hn hp hne⟩

/-- Attained density at two gives separation at every larger radius too. -/
theorem pairSeparated_of_allDense_two (hn : Admissible n n)
    (hd : AllDense n n 2 (closedUnion 2)) (hr : 2 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) : PairSeparated n r p q := by
  have h := (hd.mono_radius hn.left_le hn.right_le hn.orders le_rfl hr).2 p hp
  have hb : ball leftCenter r ⊆ closure (orbit n n r r p) :=
    fun _ hx ↦ h (.inl (ball_subset_closedBall hx))
  exact pairSeparated_of_interior (by linarith [hn.left_le])
    ⟨_, interior_maximal hb isOpen_ball (mem_ball_self (by linarith))⟩ hne

theorem pairSeparated_of_overlapSuperRadius_lt_two (hn : Admissible n n)
    (hu : overlapSuperRadius n n < 2) (hr : 2 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) : PairSeparated n r p q :=
  pairSeparated_of_allDense_two hn (allDense_two_of_overlapSuperRadius_lt hn hu) hr hp hne

theorem pairSeparated_of_large_order (hn : 110 ≤ n) (hr : 2 ≤ r)
    (hp : p ∈ closedUnion r) (hne : p ≠ q) : PairSeparated n r p q :=
  pairSeparated_of_allDense_two (admissible_of_seven_le (by omega) (by omega))
    (allDense_two_of_large_orders hn hn) hr hp hne

theorem pairSeparated_of_annulus (hn : Admissible n n) (hu : overlapSuperRadius n n < r)
    (B : Annulus.Bounds n r a K) (hp : p ∈ activeCore n n r) (hne : p ≠ q) :
    PairSeparated n r p q := by
  apply pairSeparated_of_interior (by linarith [hn.left_le]) _ hne
  rw [Annulus.closure_eq hn hu B B hp]
  have hb : ball leftCenter r ∩ ball rightCenter r ⊆ activeCore n n r :=
    fun _ hx ↦ overlap_subset_activeCore n n r
      ⟨ball_subset_closedBall hx.1, ball_subset_closedBall hx.2⟩
  have h := B.hK.trans B.hKs
  refine ⟨0, interior_maximal hb (isOpen_ball.inter isOpen_ball) ?_⟩
  simp [mem_ball, leftCenter, rightCenter, h]

/-- At order eight the second site may lie anywhere, including off the core. -/
theorem pairSeparated_eight_active (hu : overlapSuperRadius 8 8 < r)
    (hp : p ∈ activeCore 8 8 r) (hne : p ≠ q) : PairSeparated 8 r p q := by
  have hn : Admissible 8 8 := admissible_of_seven_le (by decide) (by decide)
  rcases le_total r 2 with h | h
  · exact pairSeparated_of_annulus hn hu (Annulus.bounds_eight hu h) hp hne
  exact pairSeparated_of_allDense_two hn allDense_two_eight h
    (activeCore_subset_closedUnion _ _ _ hp) hne

theorem pairSeparated_twelve_active (hu : overlapSuperRadius 12 12 < r)
    (hp : p ∈ activeCore 12 12 r) (hne : p ≠ q) : PairSeparated 12 r p q := by
  have hn : Admissible 12 12 := admissible_of_seven_le (by decide) (by decide)
  rcases le_total r 2 with h | h
  · exact pairSeparated_of_annulus hn hu (Annulus.bounds_twelve hu h) hp hne
  exact pairSeparated_of_allDense_two hn allDense_two_twelve h
    (activeCore_subset_closedUnion _ _ _ hp) hne

end TDCSG.Supercritical

namespace TDCSG.SpinKL

variable {n : ℕ} {r : ℝ} {ι : Type*} [Nontrivial ι] {C : ι → Site} {p : ℂ}

theorem KL.zero_of_pairSeparated {hn : n ≠ 0} {hr : 0 < r} (h : KL hn hr C)
    (hp : ∀ q, p ≠ q → PairSeparated n r p q) (i : ι) : C i p = 0 :=
  h.zero_of_unique (fun q hne he ↦ (hp q hne).1 he.subset) i

/-- Even without a support hypothesis, a code cannot occupy the active
core at order eight above its overlap threshold. -/
theorem KL.zero_eight_active {hr : 0 < r} (h : KL (by decide : 8 ≠ 0) hr C)
    (hu : overlapSuperRadius 8 8 < r) (hp : p ∈ activeCore 8 8 r) (i : ι) :
    C i p = 0 :=
  h.zero_of_pairSeparated (fun _ ↦ pairSeparated_eight_active hu hp) i

theorem KL.zero_twelve_active {hr : 0 < r} (h : KL (by decide : 12 ≠ 0) hr C)
    (hu : overlapSuperRadius 12 12 < r) (hp : p ∈ activeCore 12 12 r) (i : ι) :
    C i p = 0 :=
  h.zero_of_pairSeparated (fun _ ↦ pairSeparated_twelve_active hu hp) i

/-- The upper obstruction needs no restriction on the alphabet size. -/
theorem not_existsCode_of_allDense_two (ι : Type*) [Nontrivial ι]
    (hn : Admissible n n) (hd : AllDense n n 2 (closedUnion 2))
    (hr : 0 < r) (h : 2 ≤ r) :
    ¬ ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr := by
  rintro ⟨D, hs, hkl⟩
  refine not_kl_of_injOn hs ?_ hkl
  intro p hp q _ he
  exact by_contra fun hne ↦ (pairSeparated_of_allDense_two hn hd h hp hne).1 he.subset

theorem existsCode_iff_of_allDense_two (hn : Admissible n n)
    (hd : AllDense n n 2 (closedUnion 2)) (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr ↔ r < 2 :=
  ⟨fun h ↦ lt_of_not_ge fun he ↦ not_existsCode_of_allDense_two ι hn hd hr he h,
    fun h ↦ existsCode_of_lt_superRadius hn hr (h.trans_le (two_le_superRadius hn)) e⟩

theorem existsCode_iff_of_overlapSuperRadius_lt_two (hn : Admissible n n)
    (hu : overlapSuperRadius n n < 2) (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by linarith [hn.left_le] : n ≠ 0) hr ↔ r < 2 :=
  existsCode_iff_of_allDense_two hn (allDense_two_of_overlapSuperRadius_lt hn hu) hr e

theorem existsCode_iff_of_large_order (hn : 110 ≤ n) (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by omega : n ≠ 0) hr ↔ r < 2 :=
  existsCode_iff_of_allDense_two (admissible_of_seven_le (by omega) (by omega))
    (allDense_two_of_large_orders hn hn) hr e

theorem existsCode_iff_eight (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by decide : 8 ≠ 0) hr ↔ r < 2 :=
  existsCode_iff_of_allDense_two (admissible_of_seven_le (by decide) (by decide))
    allDense_two_eight hr e

theorem existsCode_iff_twelve (hr : 0 < r) (e : ι ↪ ℂ) :
    ExistsCode ι (by decide : 12 ≠ 0) hr ↔ r < 2 :=
  existsCode_iff_of_allDense_two (admissible_of_seven_le (by decide) (by decide))
    allDense_two_twelve hr e

end TDCSG.SpinKL

namespace TDCSG.Suborbit

variable {n k d : ℕ} {r : ℝ} {P : Fin k ↪ ℂ} {C : Matrix (Fin k) (Fin d) ℂ}

/-- The cycle component of pair separation constrains support even for
the unweighted permutation action. -/
theorem KL.support_bound_of_pairSeparated (h : KL (GG n n r r) P C) (hd : 1 < d)
    (hn : 1 < n) (hp : ∀ i j, i ≠ j → PairSeparated n r (P i) (P j)) :
    n * d * (d - 1) < k * (k - 1) := by
  refine h.support_bound (separated_of_powers ?_) hn hd
  intro i j hij
  obtain ⟨g, -, hg, -, hi⟩ := (hp i j hij).2
  exact ⟨g, hg, hi⟩

theorem KL.support_bound_of_allDense_two (h : KL (GG n n r r) P C) (hd : 1 < d)
    (hn : Admissible n n) (ha : AllDense n n 2 (closedUnion 2))
    (hr : 2 ≤ r) (hp : ∀ i, P i ∈ closedUnion r) :
    n * d * (d - 1) < k * (k - 1) :=
  h.support_bound_of_pairSeparated hd (by linarith [hn.left_le]) fun i _ hij ↦
    pairSeparated_of_allDense_two hn ha hr (hp i) (P.injective.ne hij)

theorem KL.support_bound_eight (h : KL (GG 8 8 r r) P C) (hd : 1 < d)
    (hr : overlapSuperRadius 8 8 < r) (hp : ∀ i, P i ∈ activeCore 8 8 r) :
    8 * d * (d - 1) < k * (k - 1) :=
  h.support_bound_of_pairSeparated hd (by decide) fun i _ hij ↦
    pairSeparated_eight_active hr (hp i) (P.injective.ne hij)

theorem KL.support_bound_twelve (h : KL (GG 12 12 r r) P C) (hd : 1 < d)
    (hr : overlapSuperRadius 12 12 < r) (hp : ∀ i, P i ∈ activeCore 12 12 r) :
    12 * d * (d - 1) < k * (k - 1) :=
  h.support_bound_of_pairSeparated hd (by decide) fun i _ hij ↦
    pairSeparated_twelve_active hr (hp i) (P.injective.ne hij)

end TDCSG.Suborbit
