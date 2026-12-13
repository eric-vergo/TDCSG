/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetWalkRadii
public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.CriticalRadius.Strip
public import Mathlib.Topology.Perfect
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.StripPaths

/-!
# Three critical contacts from a normalized walk in finitely many cosets

Fix a finite union of cosets of a dense subgroup with a proper integer height. At the least
radius allowing a switch walk with infinitely many distinct centres in this union, three
distinct points of twice the integral rotation ring lie on a circle of that radius.
In particular, if such a walk exists at the critical radius, that radius is algebraic.
-/

@[expose] public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG.CriticalRadius

local notation "O[" n "]" => Algebra.adjoin ℤ ({Letter.factor n Letter.a} : Set ℂ)

/-- The additive subgroup obtained by multiplying every element of the integral rotation
ring by two. -/
def twiceRotationRing (n : ℕ) : AddSubgroup ℂ where
  carrier := {z | ∃ a ∈ O[n], z = 2 * a}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, (mul_add 2 a b).symm⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, neg_mem ha, (mul_neg 2 a).symm⟩

/-- Membership in the doubled integral rotation ring. -/
theorem mem_twiceRotationRing_iff {n : ℕ} {z : ℂ} :
    z ∈ twiceRotationRing n ↔ ∃ a ∈ O[n], z = 2 * a := Iff.rfl

/-- The doubled integral rotation ring lies in the rotation field. -/
theorem mem_cyclotomicField_of_mem_twiceRotationRing {n : ℕ} {z : ℂ}
    (hz : z ∈ twiceRotationRing n) : z ∈ cyclotomicField n := by
  obtain ⟨a, ha, rfl⟩ := mem_twiceRotationRing_iff.1 hz
  have hring : O[n] ≤ (cyclotomicField n).toSubalgebra.restrictScalars ℤ := by
    apply Algebra.adjoin_le
    exact singleton_subset_iff.mpr (IntermediateField.subset_adjoin _ _ (mem_singleton _))
  exact mul_mem (by exact natCast_mem _ 2) (hring ha)

namespace CosetWalk

/-- The centre of a physical disk in the matching two-disk model. -/
abbrev DiskCenter := ({leftCenter, rightCenter} : Set ℂ)

/-- A coset representative, an offset in the subgroup, and a physical disk centre. -/
abbrev Vertex (A : Finset ℂ) (H : AddSubgroup ℂ) :=
  ↥A × H × DiskCenter

/-- The pulled-back centre given by the coset representative and subgroup offset. -/
def center {A : Finset ℂ} {H : AddSubgroup ℂ} (v : Vertex A H) : ℂ :=
  (v.1 : ℂ) + (v.2.1 : ℂ)

/-- The edge equation makes the two evaluations agree after the same number of turns about
their respective physical disk centres. -/
def Adj (n : ℕ) {A : Finset ℂ} {H : AddSubgroup ℂ}
    (u v : Vertex A H) : Prop :=
  ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (center v - center u) =
    (v.2.2 : ℂ) - (u.2.2 : ℂ)

/-- A switch changes the pulled-back centre by an element of the doubled rotation ring. -/
theorem sub_mem_twiceRotationRing_of_switch {n : ℕ} (hn : n ≠ 0) {a b c d : ℂ}
    (hc : c ∈ DiskCenter) (hd : d ∈ DiskCenter)
    {k : ℕ} (hk : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    b - a ∈ twiceRotationRing n := by
  let q := Letter.factor n .a
  have hq : q ^ (n - 1) * q = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    exact exp_rotationAngle_pow_self hn
  have hinv : (q ^ (n - 1)) ^ k * (q ^ k * (b - a)) = b - a := by
    rw [← mul_assoc, ← mul_pow, hq, one_pow, one_mul]
  obtain ⟨e, he, heq⟩ : ∃ e ∈ O[n], d - c = 2 * e := by
    rcases mem_insert_iff.1 hc with hc | hc <;> rcases mem_insert_iff.1 hd with hd | hd
    · exact ⟨0, zero_mem _, by simp [hc, hd]⟩
    · exact ⟨1, one_mem _, by norm_num [hc, mem_singleton_iff.1 hd, leftCenter, rightCenter]⟩
    · exact ⟨-1, neg_mem (one_mem _),
        by norm_num [mem_singleton_iff.1 hc, hd, leftCenter, rightCenter]⟩
    · exact ⟨0, zero_mem _, by simp [mem_singleton_iff.1 hc, mem_singleton_iff.1 hd]⟩
  have hqmem : q ∈ O[n] := Algebra.self_mem_adjoin_singleton ℤ q
  refine ⟨(q ^ (n - 1)) ^ k * e, mul_mem (pow_mem (pow_mem hqmem _) _) he, ?_⟩
  change q ^ k * (b - a) = _ at hk
  rw [← hinv, hk, heq]
  ring

/-- The centres of a normalized switch walk lie in the doubled rotation ring after
subtracting the first centre. -/
theorem sub_first_mem_twiceRotationRing {n : ℕ} (hn : n ≠ 0) {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ DiskCenter)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i)
    (i : ℕ) : a i - a 0 ∈ twiceRotationRing n := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨m, hm⟩ := hstep i
    have hdiff := sub_mem_twiceRotationRing_of_switch hn (hcenter i) (hcenter (i + 1)) hm
    simpa only [sub_add_sub_cancel] using add_mem hdiff ih

/-- The finite set of possible offset changes bounds the height increase of every edge. -/
theorem exists_step {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) {H : AddSubgroup ℂ}
    (h : H →+ ℤ) :
    ∃ M : ℤ, 0 < M ∧ ∀ ⦃u v : Vertex A H⦄, Adj n u v →
      h v.2.1 ≤ h u.2.1 + M := by
  let U := ↥(nthRootsFinset n (1 : ℂ))
  let f : ↥A × ↥A × DiskCenter × DiskCenter × U → ℂ :=
    fun (a, b, c, d, q) ↦ (q : ℂ)⁻¹ * ((d : ℂ) - (c : ℂ)) - (b : ℂ) + (a : ℂ)
  let S : Set H := {z | ∃ u v : Vertex A H, Adj n u v ∧ v.2.1 - u.2.1 = z}
  have hf : (range f).Finite := finite_range f
  have hS : S.Finite := by
    refine Finite.of_finite_image (f := fun z : H ↦ (z : ℂ)) (hf.subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨_, ⟨u, v, ⟨k, hk⟩, rfl⟩, rfl⟩
    let q := exp (-(2 * π * I / n)) ^ k
    have hq : q ∈ nthRootsFinset n (1 : ℂ) :=
      (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 (by
        rw [show q = _ ^ k from rfl, pow_right_comm, exp_rotationAngle_pow_self hn, one_pow])
    have hq0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hq
    refine ⟨⟨u.1, v.1, u.2.2, v.2.2, ⟨q, hq⟩⟩, ?_⟩
    have heq : center v - center u =
        q⁻¹ * ((v.2.2 : ℂ) - (u.2.2 : ℂ)) := by
      rw [← hk, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    change q⁻¹ * ((v.2.2 : ℂ) - (u.2.2 : ℂ)) - (v.1 : ℂ) + (u.1 : ℂ) =
      (v.2.1 : ℂ) - (u.2.1 : ℂ)
    rw [← heq, center, center]
    ring
  obtain ⟨M, hM⟩ := (hS.image h).bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun u v huv ↦ ?_⟩
  have hb := (hM ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩).trans (le_max_right 1 M)
  rw [map_sub] at hb
  linarith

/-- Proper offsets give finitely many vertices in a bounded height and phase window. -/
theorem finite_vertices_of_bounded_offset {E : Type} [NormedAddCommGroup E]
    (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ) (e : ℂ → E) (g : H → E)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite)
    (l L : ℤ) (x : E) (r : ℝ) :
    {v : Vertex A H | l ≤ h v.2.1 ∧ h v.2.1 ≤ L ∧ dist x (e v.1 + g v.2.1) ≤ r}.Finite := by
  obtain ⟨M, hM⟩ := ((A.finite_toSet).image fun b ↦ ‖e b‖).bddAbove
  refine (finite_univ.prod ((hproper (max (-l) L) (r + ‖x‖ + M)).prod finite_univ)).subset ?_
  rintro v ⟨hl, hL, hv⟩
  refine ⟨mem_univ _, ⟨abs_le.2 ⟨?_, hL.trans (le_max_right ..)⟩, ?_⟩, mem_univ _⟩
  · exact (neg_le_neg (le_max_left (-l) L)).trans (by simpa using hl)
  have hrb : ‖e v.1‖ ≤ M := hM ⟨_, v.1.2, rfl⟩
  have hdist : ‖e v.1 + g v.2.1 - x‖ ≤ r := by
    simpa only [dist_comm x, dist_eq_norm] using hv
  calc
    ‖g v.2.1‖ = ‖(e v.1 + g v.2.1 - x) + x - e v.1‖ := by
      rw [sub_add_cancel, add_sub_cancel_left]
    _ ≤ ‖(e v.1 + g v.2.1 - x) + x‖ + ‖e v.1‖ := norm_sub_le _ _
    _ ≤ (r + ‖x‖) + M := add_le_add ((norm_add_le _ _).trans (add_le_add_left hdist _)) hrb

/-- Properness of the subgroup height gives finiteness in any bounded height and phase window. -/
theorem finite_vertices (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (l L : ℤ) (x : ℂ) (r : ℝ) :
    {v : Vertex A H | l ≤ h v.2.1 ∧ h v.2.1 ≤ L ∧ dist x (center v) ≤ r}.Finite :=
  finite_vertices_of_bounded_offset A h id Subtype.val hproper l L x r

/-- A dense image with a jointly proper height contains points of arbitrarily large positive
height arbitrarily close to every point. -/
theorem exists_large_height_near {E : Type} [NormedAddCommGroup E] [PerfectSpace E]
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (g : H →+ E) (hdense : DenseRange g)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite)
    (x : E) {ε : ℝ} (hε : 0 < ε) (m : ℤ) :
    ∃ w : H, dist (g w) x < ε ∧ m ≤ h w := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨v, hvx⟩ := hdense.exists_dist_lt x hε₂
  let S : Set H := {w | |h w| ≤ m - h v ∧ ‖g w‖ ≤ ε / 2}
  let T : Set E := g '' S
  have hT : T.Finite := (hproper _ _).image _
  have hb : (ball (0 : E) (ε / 2)).Infinite :=
    infinite_of_mem_nhds _ (ball_mem_nhds _ hε₂)
  have hNT : (ball (0 : E) (ε / 2) \ T).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun he ↦ hb (hT.subset ?_)
    exact sdiff_eq_empty.1 he
  obtain ⟨w, hw, hwT⟩ := hdense.exists_mem_open (isOpen_ball.sdiff hT.isClosed) hNT
  have hwn : ‖g w‖ < ε / 2 := by simpa only [mem_ball, dist_zero_right] using hw
  have hh : m - h v < |h w| :=
    lt_of_not_ge fun hh ↦ hwT ⟨w, ⟨hh, hwn.le⟩, rfl⟩
  let u : H := if 0 ≤ h w then w else -w
  have hu : h u = |h w| := by
    by_cases hh' : 0 ≤ h w
    · simp [u, hh', abs_of_nonneg hh']
    · simp [u, hh', abs_of_neg (lt_of_not_ge hh')]
  have hun : ‖g u‖ = ‖g w‖ := by
    by_cases hh' : 0 ≤ h w <;> simp [u, hh']
  refine ⟨v + u, ?_, ?_⟩
  · rw [map_add]
    calc
      dist (g v + g u) x ≤ dist (g v + g u) (g v) + dist (g v) x := dist_triangle _ _ _
      _ = ‖g w‖ + dist (g v) x := by rw [dist_eq_norm, add_sub_cancel_left, hun]
      _ < ε := by linarith [dist_comm (g v) x ▸ hvx]
  · rw [map_add, hu]
    linarith

/-- The strip graph whose centres are the sum of the representative and offset images
in a phase space. Its edges retain the complex switch equation. -/
noncomputable def stripGraphOf {n : ℕ} (hn : n ≠ 0) {E : Type} [NormedAddCommGroup E]
    (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ) (e : ℂ → E) (g : H →+ E)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite) :
    StripGraph (Vertex A H) E where
  center v := e v.1 + g v.2.1
  height v := h v.2.1
  Adj := Adj n
  step := (exists_step hn A h).choose
  step_pos := (exists_step hn A h).choose_spec.1
  height_le := (exists_step hn A h).choose_spec.2
  finite_vertices := finite_vertices_of_bounded_offset A h e g hproper

/-- The strip graph of pulled-back centres in the given cosets, measured by `h`. -/
noncomputable def stripGraph {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) {H : AddSubgroup ℂ}
    (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    StripGraph (Vertex A H) :=
  stripGraphOf hn A h id H.subtype hproper

private theorem not_bddAbove_neg_of_infinite_walk {V : Type*}
    (height : V → ℤ) (P : V → Prop)
    (hfinite : ∀ l L, {u | l ≤ height u ∧ height u ≤ L ∧ P u}.Finite)
    (v : ℕ → V) (hinf : (range v).Infinite) (hv : ∀ i, P (v i))
    (hhigh : BddAbove (range fun i ↦ height (v i))) :
    ¬ BddAbove (range fun i ↦ -height (v i)) := by
  rintro ⟨L, hL⟩
  obtain ⟨M, hM⟩ := hhigh
  refine hinf ((hfinite (-L) M).subset ?_)
  rintro _ ⟨i, rfl⟩
  have hlo : -L ≤ height (v i) := by simpa only [neg_le] using hL (mem_range_self i)
  exact ⟨hlo, hM (mem_range_self i), hv i⟩

/-- An active walk visiting infinitely many vertices has heights unbounded in at least one
direction. -/
theorem not_bddAbove_neg_height_of_active_walk {V : Type*} {E : Type} [NormedAddCommGroup E]
    (G : StripGraph V E) {p : E} {r : ℝ} (v : ℕ → V) (hinf : (range v).Infinite)
    (hactive : ∀ i, G.Active p r (v i))
    (hhigh : BddAbove (range fun i ↦ G.height (v i))) :
    ¬ BddAbove (range fun i ↦ -G.height (v i)) :=
  not_bddAbove_neg_of_infinite_walk G.height (G.Active p r)
    (fun l L ↦ G.finite_vertices l L p r) v hinf hactive hhigh

/-- The height or its negation is jointly proper and unbounded above along an active walk
with infinitely many vertices. -/
theorem exists_height_of_infinite_active_walk {n : ℕ} (hn : n ≠ 0) {E : Type}
    [NormedAddCommGroup E] (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (e : ℂ → E) (g : H →+ E)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite)
    {p : E} {r : ℝ} (v : ℕ → Vertex A H) (hinf : (range v).Infinite)
    (hactive : ∀ i, (stripGraphOf hn A h e g hproper).Active p r (v i)) :
    ∃ h' : H →+ ℤ, (∀ (L : ℤ) (R : ℝ), {z : H | |h' z| ≤ L ∧ ‖g z‖ ≤ R}.Finite) ∧
      ¬ BddAbove (range fun i ↦ h' (v i).2.1) := by
  by_cases hhigh : BddAbove (range fun i ↦ h (v i).2.1)
  · refine ⟨-h, fun L R ↦ by simpa using hproper L R, ?_⟩
    exact not_bddAbove_neg_height_of_active_walk (stripGraphOf hn A h e g hproper)
      v hinf hactive hhigh
  · exact ⟨h, hproper, hhigh⟩

/-- If an active walk with infinitely many centres is bounded above in height, its
negated heights are unbounded above. -/
theorem not_bddAbove_neg_height_of_walk {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} (v : ℕ → Vertex A H) (hinf : (range fun i ↦ center (v i)).Infinite)
    (hactive : ∀ i, dist p (center (v i)) ≤ r)
    (hhigh : BddAbove (range fun i ↦ h (v i).2.1)) :
    ¬ BddAbove (range fun i ↦ (-h) (v i).2.1) := by
  change ¬ BddAbove (range fun i ↦ -h (v i).2.1)
  have hv : (range v).Infinite := fun hfin ↦
    hinf (by simpa only [range_comp'] using hfin.image center)
  exact not_bddAbove_neg_of_infinite_walk (fun u ↦ h u.2.1) (fun u ↦ dist p (center u) ≤ r)
    (fun l L ↦ finite_vertices A h hproper l L p r) v hv hactive hhigh

private theorem exists_center_sub_eq_two_mul_of_path {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} {E : Type} [NormedAddCommGroup E]
    {G : StripGraph (Vertex A H) E} (hAdj : G.Adj = Adj n)
    {P : Vertex A H → Prop} {u v : Vertex A H} (hp : G.Path P u v) :
    ∃ a ∈ O[n], center v - center u = 2 * a := by
  induction hp with
  | nil => exact ⟨0, zero_mem _, by rw [sub_self, mul_zero]⟩
  | @cons u v _ _ huv _ ih =>
    obtain ⟨k, hk⟩ := hAdj ▸ huv
    obtain ⟨a, ha, heq₁⟩ := mem_twiceRotationRing_iff.1
      (sub_mem_twiceRotationRing_of_switch hn u.2.2.2 v.2.2.2 hk)
    obtain ⟨b, hb, heq₂⟩ := ih
    exact ⟨a + b, add_mem ha hb, by linear_combination heq₁ + heq₂⟩

/-- Adding an offset translates the phase centres and heights of the strip graph. -/
noncomputable def translationOf {n : ℕ} (hn : n ≠ 0) {E : Type}
    [NormedAddCommGroup E] (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (e : ℂ → E) (g : H →+ E)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite)
    (w : H) : (stripGraphOf hn A h e g hproper).Translation where
  equiv := {
    toFun := fun v ↦ (v.1, v.2.1 + w, v.2.2)
    invFun := fun v ↦ (v.1, v.2.1 - w, v.2.2)
    left_inv := fun v ↦ by simp
    right_inv := fun v ↦ by simp }
  shift := g w
  rise := h w
  center_apply := fun v ↦ by simp [stripGraphOf, map_add, add_assoc]
  height_apply := fun v ↦ map_add h v.2.1 w
  adj_iff := by
    intro u v
    change Adj n (u.1, u.2.1 + w, u.2.2) (v.1, v.2.1 + w, v.2.2) ↔ Adj n u v
    have hadd (a : Vertex A H) : center (a.1, a.2.1 + w, a.2.2) = center a + (w : ℂ) := by
      simp [center, add_assoc]
    simp only [hadd, add_sub_add_right_eq_sub, Adj]

/-- Adding a subgroup element translates the pulled-back centres and their heights. -/
noncomputable def translation {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (w : H) : (stripGraph hn A h hproper).Translation :=
  translationOf hn A h id H.subtype hproper w

/-- A dense offset image with proper height gives translations of arbitrarily large
positive height near every displacement. -/
theorem hasTranslationsOf {n : ℕ} (hn : n ≠ 0) {E : Type}
    [NormedAddCommGroup E] [PerfectSpace E] (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (e : ℂ → E) (g : H →+ E) (hdense : DenseRange g)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite) :
    (stripGraphOf hn A h e g hproper).HasTranslations := by
  intro x ε hε m
  obtain ⟨w, hw, hm⟩ := exists_large_height_near h g hdense hproper x hε m
  exact ⟨translationOf hn A h e g hproper w, hw, hm⟩

/-- For a dense subgroup with proper integer height, shifts of arbitrarily large height
approximate every complex displacement. -/
theorem hasTranslations {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    (stripGraph hn A h hproper).HasTranslations := by
  apply hasTranslationsOf hn A h id H.subtype _ hproper
  change Dense (range ((↑) : H → ℂ))
  rwa [Subtype.range_coe]

/-- Evaluate a normalized vertex at a phase, before choosing a cumulative rotation. -/
def eval {A : Finset ℂ} {H : AddSubgroup ℂ}
    (x : ℂ) (v : Vertex A H) : ℂ :=
  (v.2.2 : ℂ) + (x - center v)

/-- The phase, the physical point, and the two finite labels determine the subgroup offset. -/
theorem finite_eval_fiber (A : Finset ℂ) (H : AddSubgroup ℂ) (x y : ℂ) :
    {v : Vertex A H | eval x v = y}.Finite := by
  let f (v : Vertex A H) : ↥A × DiskCenter := (v.1, v.2.2)
  refine Finite.of_finite_image (f := f) (Set.toFinite _) ?_
  rintro ⟨a, z, c⟩ hu ⟨b, w, d⟩ hv h
  change (a, c) = (b, d) at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have hz : (z : ℂ) = (w : ℂ) := by
    change (c : ℂ) + (x - ((a : ℂ) + (z : ℂ))) = y at hu
    change (c : ℂ) + (x - ((a : ℂ) + (w : ℂ))) = y at hv
    linear_combination hv - hu
  rw [Subtype.ext hz]

/-- Rotating the physical points of two active switch states by their common switch turn
about their respective centres gives the same point. -/
theorem diskPerm_pow_switch_eq {n : ℕ} {r : ℝ} {p a b c d : ℂ}
    (ha : dist p a ≤ r) (hb : dist p b ≤ r)
    {k : ℕ} (hstep : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    (diskPerm n c r ^ k) (c + (p - a)) = (diskPerm n d r ^ k) (d + (p - b)) := by
  have hturn {a c : ℂ} (ha : dist p a ≤ r) :
      (diskPerm n c r ^ k) (c + (p - a)) = c + exp (-(2 * π * I / n)) ^ k * (p - a) := by
    have ha' : c + (p - a) ∈ closedBall c r := by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using ha
    rw [Equiv.Perm.coe_pow, show (diskPerm n c r : ℂ → ℂ) = diskRotation n c r from rfl,
      iterate_diskRotation_of_mem ha', iterate_rotation, add_sub_cancel_left]
  rw [hturn ha, hturn hb]
  linear_combination hstep

/-- Two active switch states give points in the same physical orbit. -/
theorem switch_eval_mem_orbit {n : ℕ} {r : ℝ} {p a b c d : ℂ}
    (hc : c ∈ DiskCenter) (hd : d ∈ DiskCenter) (ha : dist p a ≤ r) (hb : dist p b ≤ r)
    {k : ℕ} (hstep : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    d + (p - b) ∈ orbit n n r r (c + (p - a)) := by
  have hmem {c : ℂ} (hc : c ∈ DiskCenter) (a : ℂ) :
      (diskPerm n c r ^ k) (c + (p - a)) ∈ orbit n n r r (c + (p - a)) :=
    ⟨_, pow_mem (diskPerm_mem_GG_of_mem_centers hc) _, rfl⟩
  rw [← orbit_eq_of_mem (hmem hc a), diskPerm_pow_switch_eq ha hb hstep,
    orbit_eq_of_mem (hmem hd b)]
  exact mem_orbit_self _ _ _ _ _

/-- An edge between active vertices preserves the physical orbit at the same phase and radius. -/
theorem eval_mem_orbit {n : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ}
    (x : ℂ) (s : ℝ) {u v : Vertex A H} (hu : dist x (center u) ≤ s)
    (hv : dist x (center v) ≤ s) (huv : Adj n u v) :
    eval x v ∈ orbit n n s s (eval x u) := by
  obtain ⟨k, hk⟩ := huv
  exact switch_eval_mem_orbit u.2.2.2 v.2.2.2 hu hv hk

/-- A walk in active vertices with heights unbounded above gives unbounded active reach from
its first vertex. -/
theorem reachesUnbounded_of_walk {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} (v : ℕ → Vertex A H) (hv : ∀ i, dist p (center (v i)) ≤ r)
    (hstep : ∀ i, Adj n (v i) (v (i + 1)))
    (hunbounded : ¬ BddAbove (range fun i ↦ h (v i).2.1)) :
    (stripGraph hn A h hproper).ReachesUnbounded p r (v 0) :=
  (stripGraph hn A h hproper).reachesUnbounded_of_walk v hv hstep hunbounded

/-- Three distinct complex centres at equal distance from a phase, reached by switches
from a common source, give three points of the doubled rotation ring on a translated circle. -/
theorem exists_three_contacts_of_paths {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} {E : Type} [NormedAddCommGroup E]
    {G : StripGraph (Vertex A H) E} (hAdj : G.Adj = Adj n)
    {u a b c : Vertex A H} (hua : G.Path (fun _ ↦ True) u a)
    (hub : G.Path (fun _ ↦ True) u b) (huc : G.Path (fun _ ↦ True) u c)
    (hab : center a ≠ center b) (hac : center a ≠ center c) (hbc : center b ≠ center c)
    {p : ℂ} {r : ℝ} (ha : dist p (center a) = r) (hb : dist p (center b) = r)
    (hc : dist p (center c) = r) :
    ∃ p a b : ℂ, a ∈ O[n] ∧ b ∈ O[n] ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ‖p‖ = r ∧ ‖p - 2 * a‖ = r ∧ ‖p - 2 * b‖ = r := by
  obtain ⟨a', ha', hea⟩ := exists_center_sub_eq_two_mul_of_path hn hAdj hua
  obtain ⟨b', hb', heb⟩ := exists_center_sub_eq_two_mul_of_path hn hAdj hub
  obtain ⟨c', hc', hec⟩ := exists_center_sub_eq_two_mul_of_path hn hAdj huc
  have he₁ : 2 * (b' - a') = center b - center a := by linear_combination hea - heb
  have he₂ : 2 * (c' - a') = center c - center a := by linear_combination hea - hec
  refine ⟨p - center a, b' - a', c' - a', sub_mem hb' ha', sub_mem hc' ha', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hab (by linear_combination he₁ - 2 * h)
  · intro h
    exact hac (by linear_combination he₂ - 2 * h)
  · intro h
    exact hbc (by linear_combination 2 * h - he₁ + he₂)
  · rwa [← dist_eq_norm]
  · rwa [he₁, sub_sub_sub_cancel_right, ← dist_eq_norm]
  · rwa [he₂, sub_sub_sub_cancel_right, ← dist_eq_norm]

/-- Unbounded active reach gives a switch walk in the prescribed cosets. The active
vertices may be measured in a different phase space, provided they satisfy the disk bound. -/
theorem mem_cosetWalkRadii_of_reachesUnbounded {n : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ}
    {E : Type} [NormedAddCommGroup E] {G : StripGraph (Vertex A H) E} (hAdj : G.Adj = Adj n)
    {x : E} {s r : ℝ} {u : Vertex A H} (hu : G.ReachesUnbounded x s u)
    (p : ℂ) (hactive : ∀ v, G.Active x s v → dist p (center v) ≤ r) :
    r ∈ cosetWalkRadii n A H := by
  have hrefl : ∀ a, G.Adj a a := by
    rw [hAdj]
    exact fun _ ↦ ⟨0, by simp⟩
  have hsymm : ∀ ⦃a b⦄, G.Adj a b → G.Adj b a := by
    rw [hAdj]
    rintro a b ⟨k, hk⟩
    exact ⟨k, by rw [← neg_sub (center b), mul_neg, hk, neg_sub]⟩
  obtain ⟨v, hinf, hv, hstep⟩ := hu.exists_infinite_walk hrefl hsymm
  rw [hAdj] at hstep
  refine ⟨p, fun i ↦ center (v i), fun i ↦ (v i).2.2, ?_,
    fun i ↦ ⟨(v i).1, (v i).1.2, (v i).2.1, rfl⟩, fun i ↦ (v i).2.2.2,
    fun i ↦ hactive _ (hv i), hstep⟩
  -- The centre, the representative and the physical label determine the whole vertex.
  intro hfin
  let f (v : Vertex A H) := (center v, v.1, v.2.2)
  refine hinf (Finite.of_finite_image (f := f) ((hfin.prod finite_univ).subset ?_) ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨mem_range_self i, mem_univ _⟩
  · rintro ⟨a, z, c⟩ _ ⟨b, w, d⟩ _ he
    change ((a : ℂ) + (z : ℂ), a, c) = ((b : ℂ) + (w : ℂ), b, d) at he
    obtain ⟨heq, hlabels⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlabels
    rw [Subtype.ext (add_left_cancel heq)]

/-- A switch walk with infinitely many distinct centres reaches unbounded heights
after choosing the sign of a proper height. -/
theorem exists_reachesUnbounded_of_mem_cosetWalkRadii {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : r ∈ cosetWalkRadii n A H) :
    ∃ (k : H →+ ℤ) (hk : ∀ (B : ℤ) (R : ℝ), {z : H | |k z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite),
      ∃ p u, (stripGraph hn A k hk).ReachesUnbounded p r u := by
  obtain ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩ := hr
  choose b hb z hz using hcoset
  let v (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a i := (hz i).symm
  have hactive' (i : ℕ) : dist p (center (v i)) ≤ r := by rw [hv]; exact hactive i
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by
    simpa only [Adj, hv] using hstep i
  have hvinf : (range v).Infinite := by
    intro hfin
    exact hinf (by simpa only [← range_comp', hv] using hfin.image center)
  obtain ⟨k, hk, hhigh⟩ :=
    exists_height_of_infinite_active_walk hn A h id H.subtype hproper v hvinf hactive'
  exact ⟨k, hk, p, v 0, reachesUnbounded_of_walk hn A k hk v hactive' hstep' hhigh⟩

/-- A circle through zero and two distinct nonzero doubled rotation ring elements has
algebraic radius. -/
theorem isAlgebraic_radius_of_rotation_contacts {n : ℕ} {r : ℝ} {q b d : ℂ}
    (hb : b ∈ O[n]) (hd : d ∈ O[n]) (hb₀ : b ≠ 0) (hd₀ : d ≠ 0) (hbd : b ≠ d)
    (hq : ‖q‖ = r) (hqb : ‖q - 2 * b‖ = r) (hqd : ‖q - 2 * d‖ = r) :
    IsAlgebraic ℚ r := by
  have hdouble {z : ℂ} (hz : z ∈ O[n]) : IsAlgebraic ℚ (2 * z) :=
    isAlgebraic_of_mem_cyclotomicField (mem_cyclotomicField_of_mem_twiceRotationRing ⟨z, hz, rfl⟩)
  exact isAlgebraic_radius_of_three_points isAlgebraic_zero
    (hdouble hb) (hdouble hd)
    (by simpa [mul_eq_zero] using hb₀) (by simpa [mul_eq_zero] using hd₀)
    (fun he ↦ hbd (mul_left_cancel₀ (by norm_num) he))
    (by simpa [mem_sphere, dist_comm (0 : ℂ)] using hq)
    (by simpa only [mem_sphere, dist_comm (2 * b), dist_eq_norm] using hqb)
    (by simpa only [mem_sphere, dist_comm (2 * d), dist_eq_norm] using hqd)

end CosetWalk

open CosetWalk

/-- A switch walk in a fixed cover with a proper height gives an infinite disk group. -/
theorem cosetWalkRadii_subset_infiniteRadii {n : ℕ} (hn : n ≠ 0) {A : Finset ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    cosetWalkRadii n A H ⊆ infiniteRadii n := by
  intro r hr
  obtain ⟨_, _, p, _, hu⟩ := exists_reachesUnbounded_of_mem_cosetWalkRadii hn h hproper hr
  exact hu.infinite_GG n (eval p) (finite_eval_fiber A H p)
    (fun _ _ ↦ eval_mem_orbit p r)

/-- The critical radius is least for any prescribed cover that supports a walk there. -/
theorem isLeast_cosetWalkRadii_of_mem_criticalRadius {n : ℕ} (hn : n ≠ 0) {A : Finset ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : criticalRadius n ∈ cosetWalkRadii n A H) :
    IsLeast (cosetWalkRadii n A H) (criticalRadius n) :=
  ⟨hr, fun _ hs ↦ criticalRadius_le (cosetWalkRadii_subset_infiniteRadii hn h hproper hs)⟩

/-- At the least radius for a fixed cover by cosets of a dense subgroup with a proper
height, a circle of that radius contains three distinct doubled rotation ring elements. -/
theorem exists_three_contacts_of_isLeast_cosetWalkRadii {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {r : ℝ} (hr : IsLeast (cosetWalkRadii n A H) r) :
    ∃ p a b : ℂ, a ∈ O[n] ∧ b ∈ O[n] ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ‖p‖ = r ∧ ‖p - 2 * a‖ = r ∧ ‖p - 2 * b‖ = r := by
  obtain ⟨k, hk, hreach⟩ := exists_reachesUnbounded_of_mem_cosetWalkRadii hn h hproper hr.1
  let G := stripGraph hn A k hk
  have havoid : ¬ G.CanAvoidContacts r := by
    intro havoid
    obtain ⟨s, hs, x, u, hu⟩ :=
      G.exists_lt_reachesUnbounded (hasTranslations hn A k hdense hk) havoid hreach
    exact hs.not_ge (hr.2 (mem_cosetWalkRadii_of_reachesUnbounded rfl hu x fun _ hv ↦ hv))
  obtain ⟨_, _, _, _, _, hua, hub, huc, hab, hac, hbc, ha, hb, hc⟩ :=
    G.exists_three_reachable_contacts havoid
  exact exists_three_contacts_of_paths hn rfl hua hub huc hab hac hbc ha hb hc

/-- An infinite normalized switch walk at the critical radius, covered by finitely many
cosets of a dense subgroup with a proper integer height, forces a circle of that radius
through three distinct points of twice the integral rotation ring. -/
theorem exists_three_contacts_criticalRadius_of_coset_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ p a b : ℂ, a ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ) ∧
      b ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ‖p‖ = criticalRadius n ∧
      ‖p - 2 * a‖ = criticalRadius n ∧ ‖p - 2 * b‖ = criticalRadius n :=
  exists_three_contacts_of_isLeast_cosetWalkRadii hn h hdense hproper
    (isLeast_cosetWalkRadii_of_mem_criticalRadius hn h hproper
      (A := A) ⟨p, a, c, hinf, hcoset, hcenter, hactive, hstep⟩)

/-- An infinite normalized switch walk at the critical radius forces that radius to be
algebraic when its pulled-back centres lie in finitely many cosets of a dense additive subgroup
with a proper integer height. -/
theorem isAlgebraic_criticalRadius_of_coset_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
    exists_three_contacts_criticalRadius_of_coset_walk hn A H h hdense hproper hinf hcoset
      hcenter hactive hstep
  exact isAlgebraic_radius_of_rotation_contacts hb hd hb₀ hd₀ hbd hq hqb hqd

end TDCSG.CriticalRadius
