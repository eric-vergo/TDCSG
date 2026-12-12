/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.CriticalRadius.Strip
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Three critical contacts from a normalized walk in finitely many cosets

A normalized switch walk visits pulled-back disk centres within the critical radius of a
common phase. If infinitely many centres occur in a finite union of cosets of a dense subgroup
with a proper integer height, there is a circle of the critical radius through three distinct
points of twice the integral rotation ring. In particular, the critical radius is algebraic.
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

/-- Properness of the subgroup height gives finiteness in any bounded height and phase window. -/
theorem finite_vertices (A : Finset ℂ) {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (l L : ℤ) (x : ℂ) (r : ℝ) :
    {v : Vertex A H | l ≤ h v.2.1 ∧ h v.2.1 ≤ L ∧ dist x (center v) ≤ r}.Finite := by
  obtain ⟨M, hM⟩ := ((A.finite_toSet).image fun b ↦ ‖b‖).bddAbove
  refine (finite_univ.prod ((hproper (max (-l) L) (r + ‖x‖ + M)).prod finite_univ)).subset ?_
  rintro v ⟨hl, hL, hv⟩
  refine ⟨mem_univ _, ⟨abs_le.2 ⟨?_, hL.trans (le_max_right ..)⟩, ?_⟩, mem_univ _⟩
  · exact (neg_le_neg (le_max_left (-l) L)).trans (by simpa using hl)
  have hrb : ‖(v.1 : ℂ)‖ ≤ M := hM ⟨_, v.1.2, rfl⟩
  have hdist : ‖center v - x‖ ≤ r := by simpa [dist_comm x, dist_eq_norm] using hv
  calc
    ‖(v.2.1 : ℂ)‖ = ‖(center v - x) + x - (v.1 : ℂ)‖ := by
      rw [sub_add_cancel, center, add_sub_cancel_left]
    _ ≤ ‖(center v - x) + x‖ + ‖(v.1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (r + ‖x‖) + M := add_le_add ((norm_add_le _ _).trans (add_le_add_left hdist _)) hrb

/-- If an active walk with infinitely many centres is bounded above in height, its
negated heights are unbounded above. -/
theorem not_bddAbove_neg_height_of_walk {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} (v : ℕ → Vertex A H) (hinf : (range fun i ↦ center (v i)).Infinite)
    (hactive : ∀ i, dist p (center (v i)) ≤ r)
    (hhigh : BddAbove (range fun i ↦ h (v i).2.1)) :
    ¬ BddAbove (range fun i ↦ (-h) (v i).2.1) := by
  rintro ⟨L, hL⟩
  obtain ⟨M, hM⟩ := hhigh
  have hfin := finite_vertices A h hproper (-L) M p r
  refine hinf ((hfin.image center).subset ?_)
  rintro _ ⟨i, rfl⟩
  have hlo : -L ≤ h (v i).2.1 := by simpa [neg_le] using hL (mem_range_self i)
  exact ⟨v i, ⟨hlo, hM (mem_range_self i), hactive i⟩, rfl⟩

private theorem exists_large_height_near {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (x : ℂ) {ε : ℝ} (hε : 0 < ε) (m : ℤ) :
    ∃ w : H, dist (w : ℂ) x < ε ∧ m ≤ h w := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨z, hz, hzx⟩ := hdense.exists_dist_lt x hε₂
  let v : H := ⟨z, hz⟩
  let S : Set H := {w | |h w| ≤ m - h v ∧ ‖(w : ℂ)‖ ≤ ε / 2}
  let T : Set ℂ := (fun w : H ↦ (w : ℂ)) '' S
  have hT : T.Finite := (hproper _ _).image _
  have hb : (ball (0 : ℂ) (ε / 2)).Infinite :=
    infinite_of_mem_nhds _ (ball_mem_nhds _ hε₂)
  have hNT : (ball (0 : ℂ) (ε / 2) \ T).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h ↦ hb (hT.subset ?_)
    exact sdiff_eq_empty.1 h
  obtain ⟨w, hwH, hw, hwT⟩ := hdense.exists_mem_open (isOpen_ball.sdiff hT.isClosed) hNT
  let w' : H := ⟨w, hwH⟩
  have hwn : ‖w‖ < ε / 2 := by simpa [mem_ball, dist_zero_right] using hw
  have hh : m - h v < |h w'| :=
    lt_of_not_ge fun hh ↦ hwT ⟨w', ⟨hh, hwn.le⟩, rfl⟩
  let u : H := if 0 ≤ h w' then w' else -w'
  have hu : h u = |h w'| := by
    by_cases hh' : 0 ≤ h w'
    · simp [u, hh', abs_of_nonneg hh']
    · simp [u, hh', abs_of_neg (lt_of_not_ge hh')]
  have hun : ‖(u : ℂ)‖ = ‖w‖ := by
    by_cases hh' : 0 ≤ h w' <;> simp [u, hh', w']
  refine ⟨v + u, ?_, ?_⟩
  · rw [AddSubgroup.coe_add]
    calc
      dist ((v : ℂ) + (u : ℂ)) x ≤ dist ((v : ℂ) + (u : ℂ)) v + dist (v : ℂ) x :=
        dist_triangle _ _ _
      _ = ‖w‖ + dist z x := by rw [dist_eq_norm, add_sub_cancel_left, hun]
      _ < ε := by linarith [dist_comm z x ▸ hzx]
  · rw [map_add, hu]
    linarith

/-- The strip graph of pulled-back centres in the given cosets, measured by `h`. -/
noncomputable def stripGraph {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ) {H : AddSubgroup ℂ}
    (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    StripGraph (Vertex A H) where
  center := center
  height v := h v.2.1
  Adj := Adj n
  step := (exists_step hn A h).choose
  step_pos := (exists_step hn A h).choose_spec.1
  height_le := (exists_step hn A h).choose_spec.2
  finite_vertices := finite_vertices A h hproper

private theorem exists_center_sub_eq_two_mul_of_path {n : ℕ} (hn : n ≠ 0)
    {A : Finset ℂ} {H : AddSubgroup ℂ} {h : H →+ ℤ}
    {hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite}
    {P : Vertex A H → Prop} {u v : Vertex A H} (hp : (stripGraph hn A h hproper).Path P u v) :
    ∃ a ∈ O[n], center v - center u = 2 * a := by
  induction hp with
  | nil => exact ⟨0, zero_mem _, by rw [sub_self, mul_zero]⟩
  | @cons u v _ _ huv _ ih =>
    obtain ⟨k, hk⟩ := huv
    obtain ⟨a, ha, heq₁⟩ := mem_twiceRotationRing_iff.1
      (sub_mem_twiceRotationRing_of_switch hn u.2.2.2 v.2.2.2 hk)
    obtain ⟨b, hb, heq₂⟩ := ih
    exact ⟨a + b, add_mem ha hb, by linear_combination heq₁ + heq₂⟩

/-- Adding a subgroup element translates the pulled-back centres and their heights. -/
noncomputable def translation {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (w : H) : (stripGraph hn A h hproper).Translation where
  equiv := {
    toFun := fun v ↦ (v.1, v.2.1 + w, v.2.2)
    invFun := fun v ↦ (v.1, v.2.1 - w, v.2.2)
    left_inv := fun v ↦ by simp
    right_inv := fun v ↦ by simp }
  shift := w
  rise := h w
  center_apply := fun v ↦ by simp [stripGraph, center, add_assoc]
  height_apply := fun v ↦ map_add h v.2.1 w
  adj_iff := by
    intro u v
    change Adj n (u.1, u.2.1 + w, u.2.2) (v.1, v.2.1 + w, v.2.2) ↔ Adj n u v
    have hadd (a : Vertex A H) : center (a.1, a.2.1 + w, a.2.2) = center a + (w : ℂ) := by
      simp [center, add_assoc]
    simp only [hadd, add_sub_add_right_eq_sub, Adj]

/-- For a dense subgroup with proper integer height, shifts of arbitrarily large height
approximate every complex displacement. -/
theorem hasTranslations {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    (stripGraph hn A h hproper).HasTranslations := by
  intro x ε hε m
  obtain ⟨w, hw, hm⟩ := exists_large_height_near h hdense hproper x hε m
  exact ⟨translation hn A h hproper w, hw, hm⟩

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

/-- Two active switch states give points in the same physical orbit. -/
theorem switch_eval_mem_orbit {n : ℕ} {r : ℝ} {p a b c d : ℂ}
    (hc : c ∈ DiskCenter) (hd : d ∈ DiskCenter) (ha : dist p a ≤ r) (hb : dist p b ≤ r)
    {k : ℕ} (hstep : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    d + (p - b) ∈ orbit n n r r (c + (p - a)) := by
  have hturn {a c : ℂ} (ha : dist p a ≤ r) :
      (diskPerm n c r ^ k) (c + (p - a)) = c + exp (-(2 * π * I / n)) ^ k * (p - a) := by
    have ha' : c + (p - a) ∈ closedBall c r := by
      simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using ha
    rw [Equiv.Perm.coe_pow, show (diskPerm n c r : ℂ → ℂ) = diskRotation n c r from rfl,
      iterate_diskRotation_of_mem ha', iterate_rotation, add_sub_cancel_left]
  have hmem {c : ℂ} (hc : c ∈ DiskCenter) (a : ℂ) :
      (diskPerm n c r ^ k) (c + (p - a)) ∈ orbit n n r r (c + (p - a)) :=
    ⟨_, pow_mem (diskPerm_mem_GG_of_mem_centers hc) _, rfl⟩
  have heq : (diskPerm n c r ^ k) (c + (p - a)) = (diskPerm n d r ^ k) (d + (p - b)) := by
    rw [hturn ha, hturn hb]
    linear_combination hstep
  rw [← orbit_eq_of_mem (hmem hc a), heq, orbit_eq_of_mem (hmem hd b)]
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

private theorem exists_three_contacts_of_unbounded {n : ℕ} (hn : n ≠ 0) (A : Finset ℂ)
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} (v : ℕ → Vertex A H) (hv : ∀ i, dist p (center (v i)) ≤ criticalRadius n)
    (hstep : ∀ i, Adj n (v i) (v (i + 1)))
    (hunbounded : ¬ BddAbove (range fun i ↦ h (v i).2.1)) :
    ∃ p a b : ℂ, a ∈ O[n] ∧ b ∈ O[n] ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n ∧
      ‖p - 2 * b‖ = criticalRadius n := by
  let G := stripGraph hn A h hproper
  have havoid : ¬ G.CanAvoidContacts (criticalRadius n) :=
    G.not_canAvoidContacts_criticalRadius (hasTranslations hn A h hdense hproper) n eval
      (finite_eval_fiber A H) eval_mem_orbit
      ⟨p, v 0, reachesUnbounded_of_walk hn A h hproper v hv hstep hunbounded⟩
  obtain ⟨u, p', a, b, c, hua, hub, huc, hab, hac, hbc, ha, hb, hc⟩ :=
    G.exists_three_reachable_contacts havoid
  change center a ≠ center b at hab
  change center a ≠ center c at hac
  change center b ≠ center c at hbc
  obtain ⟨a', ha', hea⟩ := exists_center_sub_eq_two_mul_of_path hn hua
  obtain ⟨b', hb', heb⟩ := exists_center_sub_eq_two_mul_of_path hn hub
  obtain ⟨c', hc', hec⟩ := exists_center_sub_eq_two_mul_of_path hn huc
  have he₁ : 2 * (b' - a') = center b - center a := by linear_combination hea - heb
  have he₂ : 2 * (c' - a') = center c - center a := by linear_combination hea - hec
  refine ⟨p' - center a, b' - a', c' - a', sub_mem hb' ha', sub_mem hc' ha', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hab (by linear_combination he₁ - 2 * h)
  · intro h
    exact hac (by linear_combination he₂ - 2 * h)
  · intro h
    exact hbc (by linear_combination 2 * h - he₁ + he₂)
  · rwa [← dist_eq_norm]
  · rwa [he₁, sub_sub_sub_cancel_right, ← dist_eq_norm]
  · rwa [he₂, sub_sub_sub_cancel_right, ← dist_eq_norm]

end CosetWalk

open CosetWalk in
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
      ‖p - 2 * a‖ = criticalRadius n ∧ ‖p - 2 * b‖ = criticalRadius n := by
  choose b hb z hz using hcoset
  let v (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a i := (hz i).symm
  have hactive' (i : ℕ) : dist p (center (v i)) ≤ criticalRadius n := by
    simpa only [hv] using hactive i
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by
    simpa only [Adj, hv] using hstep i
  by_cases hhigh : BddAbove (range fun i ↦ h (z i))
  · refine exists_three_contacts_of_unbounded hn A (-h) hdense
      (fun B R ↦ by simpa using hproper B R) v hactive' hstep'
      (not_bddAbove_neg_height_of_walk h hproper v ?_ hactive' hhigh)
    simpa only [hv] using hinf
  · exact exists_three_contacts_of_unbounded hn A h hdense hproper v hactive' hstep' hhigh

open CosetWalk in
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
  have hdouble {z : ℂ} (hz : z ∈ O[n]) : IsAlgebraic ℚ (2 * z) :=
    isAlgebraic_of_mem_cyclotomicField (mem_cyclotomicField_of_mem_twiceRotationRing ⟨z, hz, rfl⟩)
  exact isAlgebraic_radius_of_three_points isAlgebraic_zero
    (hdouble hb) (hdouble hd)
    (by simpa [mul_eq_zero] using hb₀) (by simpa [mul_eq_zero] using hd₀)
    (fun he ↦ hbd (mul_left_cancel₀ (by norm_num) he))
    (by simpa [mem_sphere, dist_comm (0 : ℂ)] using hq)
    (by simpa only [mem_sphere, dist_comm (2 * b), dist_eq_norm] using hqb)
    (by simpa only [mem_sphere, dist_comm (2 * d), dist_eq_norm] using hqd)

end TDCSG.CriticalRadius
