/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Thresholds
public import TDCSG.Walls.FiniteErrors
public import TDCSG.Walls.MeasureTransport
import TDCSG.Supercritical.OtherOrders
import TDCSG.DiskUnion

/-!
# Positive-area point codes for arbitrary disk words

The threshold for an open disk of point labels with a common error syndrome
is the first radius where every orbit in the union is infinite. The same
threshold holds for measurable label sets of positive area.

For the local construction, choose a regular point in the open set of finite orbits.
On one disk around it all words are affine isometries. A second point in that disk
distinguishes rotations fixing the first point. The two finite orbits give the
spacing needed to separate the images of a smaller disk uniformly over all words.
-/

@[expose] public section

open Equiv Filter MeasureTheory Metric Set Topology
open scoped ENNReal Function

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {A U : Set ℂ} {p : ℂ}

/-- A collision between two corrupted point labels identifies the logical point.
Whether the two words agree is then independent of the chosen label. -/
def SyndromeSet (m n : ℕ) (r : ℝ) (A : Set ℂ) : Prop :=
  ∀ (g h : GG m n r r), ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    g.val x = h.val y ↔ x = y ∧ g.val z = h.val z

/-- The common syndrome condition is equivalent to Knill–Laflamme on the same
point labels for every finite family of permutation errors. -/
theorem syndromeSet_iff_kl :
    SyndromeSet m n r A ↔
      ∀ E : Finset (GG m n r r), FiniteErrors.KL E (Subtype.val : A → ℂ) := by
  classical
  constructor
  · intro hs E
    obtain hA | ⟨z, hz⟩ := A.eq_empty_or_nonempty
    · subst A
      exact ⟨0, fun _ _ _ _ i ↦ i.property.elim⟩
    apply FiniteErrors.kl_of_common_syndrome (p := z)
    intro g _ h _ x y
    exact (hs g h x x.property y y.property z hz).trans
      (and_congr_left' Subtype.val_injective.eq_iff)
  · intro h g k x hx y hy z hz
    have hs := (FiniteErrors.kl_iff_common_syndrome (⟨z, hz⟩ : A)).mp (h {g, k})
    exact (hs g (by simp) k (by simp) ⟨x, hx⟩ ⟨y, hy⟩).trans
      (and_congr_left' Subtype.val_injective.eq_iff.symm)

/-- Distinct images of one reference label give disjoint images of the entire code. -/
theorem SyndromeSet.disjoint (hs : SyndromeSet m n r A) (hp : p ∈ A)
    {g h : GG m n r r} (hne : g.val p ≠ h.val p) : Disjoint (g.val '' A) (h.val '' A) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact hne ((hs g h x hx y hy p hp).mp hxy.symm).2

/-- In the bounded union there is room for only finitely many disjoint
images of a measurable code with positive area. -/
theorem SyndromeSet.finite_orbit (hs : SyndromeSet m n r A) (hA : MeasurableSet A)
    (hv : 0 < volume A) (hsub : A ⊆ closedUnion r) (hp : p ∈ A) :
    (orbit m n r r p).Finite := by
  by_contra hi
  let y := Set.Infinite.natEmbedding _ hi
  have hmove (k : ℕ) : ∃ g : GG m n r r, g.val p = (y k).val := by
    obtain ⟨g, hg, he⟩ := (y k).property
    exact ⟨⟨g, hg⟩, he⟩
  choose g hg using hmove
  let B (k : ℕ) := (g k).val '' A
  have hd : Pairwise (Disjoint on B) := by
    intro j k hne
    refine hs.disjoint hp ?_
    rw [hg, hg]
    exact fun he ↦ hne (y.injective (Subtype.ext he))
  have he (k : ℕ) : B k = (g k)⁻¹.val ⁻¹' A := (g k).val.image_eq_preimage_symm A
  have hm (k : ℕ) : MeasurableSet (B k) := by
    rw [he]
    exact (measurePreserving_GG (g k)⁻¹.property).measurable hA
  have hvol (k : ℕ) : volume (B k) = volume A := by
    rw [he]
    exact (measurePreserving_GG (g k)⁻¹.property).measure_preimage hA.nullMeasurableSet
  have hB : (⋃ k, B k) ⊆ closedUnion r := by
    apply iUnion_subset
    rintro k _ ⟨x, hx, rfl⟩
    exact apply_mem_diskUnion (g k).property (hsub hx)
  have hK : IsCompact (closedUnion r) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have hlt : volume (⋃ k, B k) < ∞ := (measure_mono hB).trans_lt hK.measure_lt_top
  rw [measure_iUnion hd hm] at hlt
  simp_rw [hvol] at hlt
  exact hlt.ne (ENNReal.tsum_const_eq_top_of_ne_zero hv.ne')

namespace SyndromeBall

/-- A typical point misses both boundary circles under every word. -/
private theorem regular_in_open (hm : m ≠ 0) (hn : n ≠ 0)
    (hU : IsOpen U) (hne : U.Nonempty) (r : ℝ) :
    ∃ p ∈ U, ∀ x ∈ orbit m n r r p, dist x leftCenter ≠ r ∧ dist x rightCenter ≠ r := by
  let := countable_GG (m.lcm n) r
  have hL := Nat.lcm_ne_zero hm hn
  let hle := GG_le_of_dvd (Nat.dvd_lcm_left m n) (Nat.dvd_lcm_right m n) hL hL r r
  let C := sphere leftCenter r ∪ sphere rightCenter r
  let B := ⋃ g : GG (m.lcm n) (m.lcm n) r r, g.val ⁻¹' C
  have hC : volume C = 0 :=
    measure_union_null (Measure.addHaar_sphere _ _ _) (Measure.addHaar_sphere _ _ _)
  have hB : volume B = 0 := measure_iUnion_null fun g ↦
    (measurePreserving_GG g.property).quasiMeasurePreserving.preimage_null hC
  have hnsub : ¬ U ⊆ B := fun h ↦ (hU.measure_pos volume hne).ne' (measure_mono_null h hB)
  obtain ⟨q, hq, hqB⟩ := Set.not_subset.mp hnsub
  refine ⟨q, hq, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hx : g q ∉ C := fun h ↦ hqB (mem_iUnion.mpr ⟨⟨g, hle hg⟩, h⟩)
  exact ⟨fun h ↦ hx (Or.inl h), fun h ↦ hx (Or.inr h)⟩

private theorem uniform_gap {r : ℝ} {O : Set ℂ} (hO : O.Finite)
    (ha : ∀ x ∈ O, dist x leftCenter ≠ r ∧ dist x rightCenter ≠ r) :
    ∃ δ > (0 : ℝ), (∀ x ∈ O, δ < |dist x leftCenter - r| ∧ δ < |dist x rightCenter - r|) := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ x ∈ O, δ < |dist x leftCenter - r| ∧ δ < |dist x rightCenter - r| := by
    apply (eventually_all_finite hO).mpr
    intro x hx
    exact ((gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (ha x hx).1))).filter_mono
      nhdsWithin_le_nhds).and
        ((gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (ha x hx).2))).filter_mono
          nhdsWithin_le_nhds)
  exact (eventually_mem_nhdsWithin.and h₁).exists

private theorem separation {O : Set ℂ} (hO : O.Finite) :
    ∃ δ > (0 : ℝ), ∀ x ∈ O, ∀ y ∈ O, x ≠ y → 2 * δ < dist x y := by
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ O, ∀ y ∈ O, x ≠ y → 2 * δ < dist x y := by
    apply (eventually_all_finite hO).mpr
    intro x _
    apply (eventually_all_finite hO).mpr
    intro y _
    by_cases he : x = y
    · exact Eventually.of_forall fun _ h ↦ (h he).elim
    · have h : ∀ᶠ δ : ℝ in 𝓝 0, δ < dist x y / 2 := gt_mem_nhds (half_pos (dist_pos.mpr he))
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with δ hδ _
      linarith
  exact (eventually_mem_nhdsWithin.and h₂).exists

/-- On the open ball the word is a single affine rotation or translation. -/
private def RigidAt (δ : ℝ) (g : Perm ℂ) (x : ℂ) : Prop :=
  ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < δ → g (x + z) = g x + v * z

private theorem rigid_turn {k : ℕ} {r δ : ℝ} {x c : ℂ} (h : δ < |dist x c - r|) :
    RigidAt δ (diskPerm k c r) x := by
  have hd (z : ℂ) : dist (x + z) x = ‖z‖ := by simp [dist_eq_norm]
  rcases le_or_gt (dist x c) r with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    refine ⟨_, norm_exp_rotationAngle k, fun z hz ↦ ?_⟩
    have hm : x + z ∈ closedBall c r := mem_closedBall.mpr (by
      linarith [dist_triangle (x + z) x c, hd z])
    change diskRotation k c r (x + z) = diskRotation k c r x + _
    rw [diskRotation_of_mem hm, diskRotation_of_mem (mem_closedBall.mpr he), rotation, rotation]
    ring
  · rw [abs_of_pos (sub_pos.mpr he)] at h
    refine ⟨1, norm_one, fun z hz ↦ ?_⟩
    have hm : x + z ∉ closedBall c r := fun ha ↦ by
      linarith [dist_triangle x (x + z) c, dist_comm x (x + z), hd z, mem_closedBall.mp ha]
    change diskRotation k c r (x + z) = diskRotation k c r x + _
    rw [diskRotation_of_notMem hm, diskRotation_of_notMem (mt mem_closedBall.mp he.not_ge),
      one_mul]

private theorem rigid_word {r δ : ℝ} {p : ℂ}
    (ha : ∀ x ∈ orbit m n r r p, δ < |dist x leftCenter - r| ∧ δ < |dist x rightCenter - r|)
    {g : Perm ℂ} (hg : g ∈ GG m n r r) :
    ∀ x ∈ orbit m n r r p, RigidAt δ g x := by
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    intro x hx
    rcases hg with rfl | rfl
    · exact rigid_turn (ha x hx).1
    · exact rigid_turn (ha x hx).2
  | one => exact fun x _ ↦ ⟨1, norm_one, fun z _ ↦ by simp⟩
  | mul g h _ hh ihg ihh =>
    rw [← GG_eq_closure] at hh
    intro x hx
    obtain ⟨v, hv, hv'⟩ := ihh x hx
    obtain ⟨w, hw, hw'⟩ := ihg _ (apply_mem_orbit hh hx)
    refine ⟨w * v, by simp [hw, hv], fun z hz ↦ ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, hv' z hz, hw' _ (by simpa [norm_mul, hv] using hz),
      mul_assoc]
  | inv g hg ih =>
    rw [← GG_eq_closure] at hg
    intro x hx
    obtain ⟨v, hv, hv'⟩ := ih _ (apply_mem_orbit (inv_mem hg) hx)
    have hv₀ : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
    refine ⟨v⁻¹, by simp [hv], fun z hz ↦ ?_⟩
    rw [Perm.inv_eq_iff_eq, hv' _ (by simpa [norm_mul, hv] using hz)]
    simp [mul_inv_cancel_left₀ hv₀]

private theorem rigid_ball {δ : ℝ} {g : Perm ℂ} (h : RigidAt δ g p) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x ∈ ball p δ, g x = g p + v * (x - p) := by
  obtain ⟨v, hv, he⟩ := h
  refine ⟨v, hv, fun x hx ↦ ?_⟩
  simpa only [add_sub_cancel] using he (x - p) (by rwa [← dist_eq_norm])

private theorem rigid_dist {δ : ℝ} {g : Perm ℂ} (h : RigidAt δ g p)
    {x y : ℂ} (hx : x ∈ ball p δ) (hy : y ∈ ball p δ) :
    dist (g x) (g y) = dist x y := by
  obtain ⟨v, hv, he⟩ := rigid_ball h
  rw [he x hx, he y hy, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, norm_mul, hv, one_mul, dist_eq_norm]

/-- Images of nearby points can meet only when their respective centre images agree. -/
private theorem center_eq {δ : ℝ} {g h : GG m n r r} {x y : ℂ}
    (hs : ∀ a ∈ orbit m n r r p, ∀ b ∈ orbit m n r r p, a ≠ b → 2 * δ < dist a b)
    (hx : dist (g.val p) (g.val x) < δ) (hy : dist (h.val p) (h.val y) < δ)
    (he : g.val x = h.val y) : g.val p = h.val p := by
  by_contra hne
  have hsep := hs (g.val p) ⟨g.val, g.property, rfl⟩ (h.val p) ⟨h.val, h.property, rfl⟩ hne
  rw [he] at hx
  linarith [dist_triangle_right (g.val p) (h.val p) (h.val y)]

/-- A second point resolves the rotations that fix the first point.
Finite orbits at both points give a uniform separation for all words. -/
private theorem small_ball {q : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hrigid : ∀ g : GG m n r r, RigidAt δ g.val q)
    (hs : ∀ a ∈ orbit m n r r q, ∀ b ∈ orbit m n r r q, a ≠ b → 2 * δ < dist a b)
    (ht : p ∈ ball q δ) (hne : p ≠ q) (hf : (orbit m n r r p).Finite) :
    ∃ ε > 0, ball p ε ⊆ ball q δ ∧ SyndromeSet m n r (ball p ε) := by
  obtain ⟨d, hd', hsub⟩ := exists_ball_subset_ball ht
  obtain ⟨ρ, hρ, hsep⟩ := separation hf
  have hsub' : ball p (min d ρ) ⊆ ball q δ := (ball_subset_ball (min_le_left _ _)).trans hsub
  refine ⟨_, lt_min hd' hρ, hsub', ?_⟩
  intro g h x hx y hy z hz
  have hnear (g : GG m n r r) {x : ℂ} (hx : x ∈ ball p (min d ρ)) :
      dist (g.val p) (g.val x) < ρ := by
    rw [rigid_dist (hrigid g) ht (hsub' hx), dist_comm]
    exact (mem_ball.mp hx).trans_le (min_le_right _ _)
  have heq (he : g.val p = h.val p) : EqOn g.val h.val (ball q δ) := by
    have hclose (g : GG m n r r) : dist (g.val q) (g.val p) < δ := by
      rw [rigid_dist (hrigid g) (mem_ball_self hd) ht, dist_comm]
      exact mem_ball.mp ht
    have he' := center_eq hs (hclose g) (hclose h) he
    obtain ⟨v, _, hv⟩ := rigid_ball (hrigid g)
    obtain ⟨w, _, hw⟩ := rigid_ball (hrigid h)
    rw [hv p ht, hw p ht, he'] at he
    have hvw := mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel he)
    intro t ht'
    rw [hv t ht', hw t ht', he', hvw]
  constructor
  · intro he
    have hsame := heq (center_eq hsep (hnear g hx) (hnear h hy) he)
    exact ⟨g.val.injective (he.trans (hsame (hsub' hy)).symm), hsame (hsub' hz)⟩
  · rintro ⟨rfl, he⟩
    exact heq (center_eq hsep (hnear g hz) (hnear h hz) he) (hsub' hx)

end SyndromeBall

open SyndromeBall

/-- Every open neighborhood of a finite orbit seed contains a ball of point
labels with a common syndrome for all words. -/
theorem exists_syndrome_ball_of_finite (hm : m ≠ 0) (hn : n ≠ 0)
    (hU : IsOpen U) (hp : p ∈ U) (hf : (orbit m n r r p).Finite) :
    ∃ z : ℂ, ∃ δ > 0, ball z δ ⊆ U ∧ SyndromeSet m n r (ball z δ) := by
  let V := U ∩ {z | (orbit m n r r z).Finite}
  have hV : IsOpen V := by
    apply hU.inter
    have he : {z | (orbit m n r r z).Finite} = {z | (orbit m n r r z).Infinite}ᶜ := by
      ext z
      simp
    rw [he]
    exact (isClosed_setOf_infinite_orbit m n r).isOpen_compl
  obtain ⟨q, hq, ha⟩ := regular_in_open hm hn hV ⟨p, hp, hf⟩ r
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hV q hq
  obtain ⟨ρ, hρ, hgap⟩ := uniform_gap hq.2 ha
  obtain ⟨s, hs, hsep⟩ := separation hq.2
  let δ := min d (min ρ s)
  have hδ : 0 < δ := lt_min hd (lt_min hρ hs)
  have hsub : ball q δ ⊆ V := (ball_subset_ball (min_le_left _ _)).trans hball
  have hrigid (g : GG m n r r) : RigidAt δ g.val q := by
    have hle : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
    apply rigid_word _ g.property q (mem_orbit_self _ _ _ _ _)
    intro x hx
    exact ⟨hle.trans_lt (hgap x hx).1, hle.trans_lt (hgap x hx).2⟩
  have hsep' (x : ℂ) (hx : x ∈ orbit m n r r q)
      (y : ℂ) (hy : y ∈ orbit m n r r q) (hne : x ≠ y) : 2 * δ < dist x y := by
    have hle : δ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hsep x hx y hy hne]
  let t := q + ((δ / 2 : ℝ) : ℂ)
  have hdist : dist t q = δ / 2 := by simp [t, dist_eq_norm, hδ.le]
  have ht : t ∈ ball q δ := mem_ball.mpr (hdist.trans_lt (half_lt_self hδ))
  have hne : t ≠ q := dist_pos.mp ((half_pos hδ).trans_eq hdist.symm)
  obtain ⟨ε, hε, hb, hsy⟩ := small_ball hδ hrigid hsep' ht hne (hsub ht).2
  exact ⟨t, ε, hε, fun _ h ↦ (hsub (hb h)).1, hsy⟩

/-- A positive-area code can only occur strictly below the union threshold. -/
theorem SyndromeSet.lt_superRadius (hs : SyndromeSet m n r A) (h : Admissible m n)
    (hA : MeasurableSet A) (hv : 0 < volume A) (hsub : A ⊆ closedUnion r) :
    r < superRadius m n := by
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hv.ne'
  exact lt_of_not_ge fun hle ↦
    ((allInfinite_closedUnion_iff h).mpr hle).2 x (hsub hx) (hs.finite_orbit hA hv hsub hx)

/-- An open ball in the disk union corrects every unknown word precisely below
the threshold for infinitude of all orbits. -/
theorem exists_syndrome_ball_iff (h : Admissible m n) (hr : 0 < r) :
    (∃ z : ℂ, ∃ δ > 0, ball z δ ⊆ openUnion r ∧ SyndromeSet m n r (ball z δ)) ↔
      r < superRadius m n := by
  constructor
  · rintro ⟨z, δ, hδ, hb, hs⟩
    exact hs.lt_superRadius h measurableSet_ball (measure_ball_pos _ z hδ)
      (hb.trans (openUnion_subset_closedUnion r))
  · intro hlt
    have hf : ¬ ∀ p ∈ openUnion r, (orbit m n r r p).Infinite := fun hi ↦
      hlt.not_ge ((allInfinite_openUnion_iff h).mp
        ⟨⟨leftCenter, Or.inl (mem_ball_self hr)⟩, hi⟩)
    push Not at hf
    obtain ⟨p, hp, hfin⟩ := hf
    exact exists_syndrome_ball_of_finite (by linarith [h.left_le]) (by linarith [h.right_le])
      (isOpen_ball.union isOpen_ball) hp hfin

/-- Allowing measurable point codes of positive planar area in the closed union
gives exactly the same range of radii. -/
theorem exists_pos_volume_syndrome_iff (h : Admissible m n) (hr : 0 < r) :
    (∃ A ⊆ closedUnion r, MeasurableSet A ∧ 0 < volume A ∧ SyndromeSet m n r A) ↔
      r < superRadius m n := by
  refine ⟨fun ⟨_, ha, hm, hv, hs⟩ ↦ hs.lt_superRadius h hm hv ha, fun hlt ↦ ?_⟩
  obtain ⟨z, δ, hδ, hb, hs⟩ := (exists_syndrome_ball_iff h hr).mpr hlt
  exact ⟨_, hb.trans (openUnion_subset_closedUnion r), measurableSet_ball,
    measure_ball_pos _ z hδ, hs⟩

end TDCSG.Supercritical
