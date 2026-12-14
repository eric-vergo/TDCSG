/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PhaseSeparation
public import TDCSG.Family.SignatureOrbit
import all TDCSG.Family.SignatureOrbit
import all TDCSG.Walls.BlockCone
import all TDCSG.CriticalRadius.ChordReach
import TDCSG.DiskUnion
import TDCSG.CriticalRadius.QuarticCosets
import Mathlib.Topology.Baire.Lemmas

/-!
# Point separation from interior of the orbit closure

A word witnessing membership in the first orbit can be trimmed by ignoring
turns that fix its current site. If every noncentral active test transfers
to the companion, the trimmed itinerary carries both sites through closed
disks. A displacement in a narrow cone would allow this itinerary to be
repeated as a translation, contradicting boundedness.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius TDCSG.Family TDCSG.Five.Label

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p q : ℂ}

namespace PairCone

variable {x v δ a : ℂ} {l : Letter}

/-- Keep the first endpoint and the displacement. Each retained letter must
be active on both sites, including the cases of a rim or a stationary centre. -/
private inductive Trace (n : ℕ) (r : ℝ) (p q : ℂ) : ℂ → ℂ → Prop
  | start : Trace n r p q p (q - p)
  | turn {x v : ℂ} (l : Letter) (h : Trace n r p q x v)
      (hx : x ∈ closedBall l.center r) (hy : x + v ∈ closedBall l.center r) :
      Trace n r p q (l.perm n r x) (l.factor n * v)

private theorem offset (n : ℕ) (hx : x ∈ closedBall l.center r)
    (hy : x + v ∈ closedBall l.center r) :
    l.perm n r (x + v) = l.perm n r x + l.factor n * v := by
  rw [Letter.perm_apply_of_mem hy, Letter.perm_apply_of_mem hx]
  unfold Letter.glob
  ring

private theorem Trace.realize (h : Trace n r p q x v) :
    ∃ g : GG n n r r, g.val p = x ∧ g.val q = x + v := by
  induction h with
  | start => exact ⟨1, by simp⟩
  | @turn x v l h hx hy ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    let s : GG n n r r := ⟨_, l.perm_mem_GG n r⟩
    exact ⟨s * g, congrArg s.val hg, (congrArg s.val hg').trans (offset n hx hy)⟩

private theorem Trace.bound (h : Trace n r p q x v) :
    x ∈ closedBall 0 (max ‖p‖ (1 + r)) := by
  rw [mem_closedBall_zero_iff]
  obtain ⟨g, rfl, -⟩ := h.realize
  by_cases hp : p ∈ diskUnion r r
  · have hb := norm_le_of_mem_diskUnion (apply_mem_diskUnion g.property hp)
    rw [max_self] at hb
    exact hb.trans (le_max_right ..)
  · rw [apply_eq_of_notMem_diskUnion g.property hp]
    exact le_max_left ..

private def Follows (n : ℕ) (r : ℝ) (p q : ℂ) : Prop :=
  ∀ g : GG n n r r, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
    g.val p ∈ closedBall c r → g.val p ≠ c → g.val q ∈ closedBall c r

private theorem Trace.inside (h : Trace n r p q x v) (hf : Follows n r p q)
    (hx : x ∈ closedBall l.center r) (hne : x ≠ l.center) : x + v ∈ closedBall l.center r := by
  obtain ⟨g, rfl, he⟩ := h.realize
  rw [← he]
  exact hf g _ (by cases l <;> simp [Letter.center]) hx hne

private theorem cover_word (hf : Follows n r p q) (w : List Letter)
    (h : Trace n r p q x v) : ∃ u, Trace n r p q (applyWord n r w x) u := by
  induction w generalizing x v with
  | nil => exact ⟨v, h⟩
  | cons l w ih =>
    rw [applyWord]
    by_cases hs : l.perm n r x = x
    · rw [hs]
      exact ih h
    have hx : x ∈ closedBall l.center r := by
      by_contra hm
      have he : diskPerm n l.center r x = x := diskRotation_of_notMem hm
      apply hs
      cases l
      exacts [he, Perm.inv_eq_iff_eq.mpr he.symm, he, Perm.inv_eq_iff_eq.mpr he.symm]
    have hne : x ≠ l.center := by
      intro he
      rw [Letter.perm_apply_of_mem hx, Letter.glob, he, sub_self, mul_zero, add_zero] at hs
      exact hs rfl
    exact ih (h.turn l hx (h.inside hf hx hne))

private theorem Trace.pow (hn : n ≠ 0) (h : Trace n r p q x v) :
    v ^ n = (q - p) ^ n := by
  induction h with
  | start => rfl
  | @turn x v l h hx hy ih =>
    have he : l.factor n ^ n = 1 := by
      have ha := (isPrimitiveRoot_factor hn).pow_eq_one
      have hb : Letter.factor n .aInv ^ n = 1 := by
        rw [Letter.factor, ← inv_inv (Complex.exp _), ← Complex.exp_neg, inv_pow]
        change (Letter.factor n .a ^ n)⁻¹ = 1
        rw [ha, inv_one]
      cases l
      exacts [ha, hb, ha, hb]
    rw [mul_pow, he, one_mul, ih]

/-- A cone shift of the first endpoint is strictly inside the disk. If it
lands at the centre, the shortness condition keeps its companion inside. -/
private theorem shifted_turn (hf : Follows n r p q)
    (hx : x ∈ closedBall l.center r) (hy : x + v ∈ closedBall l.center r)
    (hc : ChordCone r v (a * v)) (h : Trace n r p q (x + a * v) v) :
    Trace n r p q (l.perm n r x + a * (l.factor n * v)) (l.factor n * v) := by
  have h₁ : ‖x - l.center‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have h₂ : ‖x - l.center + v‖ ≤ r := by
    simpa [mem_closedBall, dist_eq_norm, add_sub_right_comm x v] using hy
  have hx' : x + a * v ∈ closedBall l.center r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
    exact (hc.interior h₁ h₂).le
  have hy' : x + a * v + v ∈ closedBall l.center r := by
    by_cases he : x + a * v = l.center
    · rw [mem_closedBall, dist_eq_norm, he, add_sub_cancel_left]
      by_contra! ht
      have hh := norm_add_le (x - l.center + v) (a * v)
      rw [show x - l.center + v + a * v = v by rw [← he]; abel] at hh
      linarith [hc.1 ht]
    · exact h.inside hf hx' he
  rw [mul_left_comm a, ← offset n hx hx']
  exact h.turn l hx' hy'

private theorem shift_iff (hf : Follows n r p q)
    (hx : x ∈ closedBall l.center r) (hy : x + v ∈ closedBall l.center r)
    (hc : ChordCone r v (a * v)) :
    Trace n r p q (l.perm n r x + a * (l.factor n * v)) (l.factor n * v) ↔
      Trace n r p q (x + a * v) v := by
  refine ⟨fun h ↦ ?_, shifted_turn hf hx hy hc⟩
  have hi (y : ℂ) (hm : y ∈ closedBall l.center r) :
      l.perm n r y ∈ closedBall (CriticalRadius.inverseLetter l).center r := by
    have he : (CriticalRadius.inverseLetter l).center = l.center := by cases l <;> rfl
    rwa [he, Letter.perm_apply_of_mem hm, mem_closedBall, Letter.dist_glob, ← mem_closedBall]
  have hh : l.perm n r x + l.factor n * v ∈
      closedBall (CriticalRadius.inverseLetter l).center r := by
    rw [← offset n hx hy]
    exact hi _ hy
  have hc' := hc.rotate (l.norm_factor n)
  rw [mul_left_comm (l.factor n) a] at hc'
  have h' := shifted_turn hf (hi _ hx) hh hc' h
  have he := offset n (hi _ hx) hh
  have hi' (t : ℂ) : (l.perm n r)⁻¹ (l.perm n r t) = t := (l.perm n r).symm_apply_apply t
  rw [← offset n hx hy, perm_inverseLetter, hi', hi'] at he
  rwa [perm_inverseLetter, hi', ← add_left_cancel he] at h'

/-- The ability to shift a traced pair by a fixed complex multiple of its
displacement is unchanged along a trace. -/
private theorem Trace.replay (h : Trace n r p q x v) (hf : Follows n r p q)
    (hc : ChordCone r v (a * v)) :
    Trace n r p q (x + a * v) v ↔ Trace n r p q (p + a * (q - p)) (q - p) := by
  induction h with
  | start => rfl
  | @turn x v l h hx hy ih =>
    have he : l.factor n ≠ 0 := norm_ne_zero_iff.mp (by rw [l.norm_factor]; exact one_ne_zero)
    have hc' := hc.rotate (u := (l.factor n)⁻¹) (by rw [norm_inv, l.norm_factor, inv_one])
    rw [mul_left_comm _ a, inv_mul_cancel_left₀ he] at hc'
    exact (shift_iff hf hx hy hc').trans (ih hc')

private theorem no_cone (hf : Follows n r p q) (hv : v ≠ 0) (hc : ChordCone r v δ)
    (h : Trace n r p q x v) (h' : Trace n r p q (x + δ) v) : δ = 0 := by
  let a := δ / v
  have he : a * v = δ := div_mul_cancel₀ δ hv
  rw [← he] at hc h'
  have hbase := (h.replay hf hc).mp h'
  apply eq_zero_of_mapsTo_add (X := {y | Trace n r p q y v}) (p := x) h
    (fun _ ht ↦ Trace.bound ht)
  intro y hy
  rw [← he]
  exact (Trace.replay hy hf hc).mpr hbase

private theorem cone_in_open {S : Set ℂ} (hv : v ≠ 0)
    (hs : (interior (closure S)).Nonempty) (r : ℝ) :
    ∃ x ∈ S, ∃ δ ≠ 0, x + δ ∈ S ∧ ChordCone r v δ := by
  obtain ⟨w, hw⟩ := hs
  obtain ⟨x, hx, hxs⟩ := (_root_.mem_closure_iff.mp (interior_subset hw))
    (interior (closure S)) isOpen_interior hw
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let d := if r < ‖v‖ then min ε (‖v‖ - r) else ε
  have hd : 0 < d := by unfold d; split <;> simp_all [sub_pos]
  have hdε : d ≤ ε := by unfold d; split <;> simp
  have hv' := norm_pos_iff.mpr hv
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
    (div_pos hd hv'))
  obtain ⟨hu, hu'⟩ := lt_min_iff.mp ht'
  let z := x + (t : ℂ) * v
  have hz : ‖z - x‖ < d := by
    rw [show z - x = (t : ℂ) * v by unfold z; abel, norm_mul, Complex.norm_of_nonneg ht.le]
    exact (lt_div_iff₀ hv').mp hu'
  have hz' : z ∈ closure S := hb (mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_le hdε))
  let U : Set ℂ := {y | y - x ≠ 0} ∩ ({y | ‖y - x‖ < d} ∩
    {y | 4 * (|r| + 1) * ‖y - x - (t : ℂ) * v‖ < t * ‖v‖ ^ 2})
  have hop : IsOpen U := by
    unfold U
    apply IsOpen.inter
    · exact isOpen_ne_fun (by fun_prop) (by fun_prop)
    · exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hm : z ∈ U := by
    have hzx : z - x = (t : ℂ) * v := add_sub_cancel_left _ _
    refine ⟨?_, hz, ?_⟩
    · change z - x ≠ 0
      rw [hzx]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hv
    · simp only [mem_ofPred_eq, hzx, sub_self, norm_zero, mul_zero]
      positivity
  obtain ⟨y, ⟨hy, hy', he⟩, hys⟩ := (_root_.mem_closure_iff.mp hz') U hop hm
  refine ⟨x, hxs, y - x, hy, by rwa [add_sub_cancel], ?_, t, ht, hu, he⟩
  intro hlt
  have hdy : ‖y - x‖ < d := hy'
  rw [show d = min ε (‖v‖ - r) from ite_eq_left hlt] at hdy
  exact (lt_min_iff.mp hdy).2

/-- Fixed displacement gives a nowhere dense set of first coordinates.
There are only finitely many displacements. -/
private theorem empty_interior (hn : n ≠ 0) (hf : Follows n r p q) (hne : p ≠ q) :
    interior (closure (orbit n n r r p)) = ∅ := by
  let V : Set ℂ := Polynomial.nthRootsFinset n ((q - p) ^ n)
  let F (v : ℂ) := {x | Trace n r p q x v}
  have hV : V.Finite := Finset.finite_toSet _
  have hcover : orbit n n r r p ⊆ ⋃ v ∈ V, closure (F v) := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨w, hw⟩ := exists_applyWord_eq hg
    obtain ⟨u, hu⟩ := cover_word hf w .start
    rw [hw] at hu
    exact mem_iUnion₂.mpr ⟨u, (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr
      (hu.pow hn), subset_closure hu⟩
  have hnd (v : ℂ) (hv : v ∈ V) : IsNowhereDense (closure (F v)) := by
    have he : v ^ n = (q - p) ^ n :=
      (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mp hv
    have hv' : v ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at he
      exact pow_ne_zero n (sub_ne_zero.mpr hne.symm) he.symm
    rw [IsNowhereDense, closure_closure]
    by_contra h
    obtain ⟨x, hx, δ, hδ, hx', hc⟩ := cone_in_open hv' (nonempty_iff_ne_empty.mpr h) r
    exact hδ (no_cone hf hv' hc hx hx')
  have hi := interior_mono (closure_minimal hcover (hV.isClosed_biUnion fun _ _ ↦ isClosed_closure))
  rw [interior_biUnion_of_isClosed (fun _ _ ↦ isClosed_closure) hV.countable hnd] at hi
  exact subset_empty_iff.mp hi

end PairCone

open PairCone

/-- If the first orbit closure has interior, one transported disk contains the
first point away from its centre and misses the second point altogether. -/
theorem exists_separating_test_of_interior (hn : n ≠ 0)
    (hp : (interior (closure (orbit n n r r p))).Nonempty) (hne : p ≠ q) :
    ∃ g : GG n n r r, ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      g.val p ∈ closedBall c r ∧ g.val p ≠ c ∧ g.val q ∉ closedBall c r := by
  by_contra! h
  exact hp.ne_empty (empty_interior hn (fun g c hc hx he ↦ h g c hc hx he) hne)

/-- Signature separation in the whole plane, with a positive answer at the first site. -/
theorem diskTestSignature_not_subset_of_interior (hn : n ≠ 0)
    (hp : (interior (closure (orbit n n r r p))).Nonempty) (hne : p ≠ q) :
    ¬diskTestSignature n r p ⊆ diskTestSignature n r q := by
  obtain ⟨g, c, hc, hx, -, hy⟩ := exists_separating_test_of_interior hn hp hne
  exact fun h ↦ hy (h (a := (g, ⟨c, hc⟩)) hx)

theorem diskTestSignature_ne_of_interior (hn : n ≠ 0)
    (hp : (interior (closure (orbit n n r r p))).Nonempty) (hne : p ≠ q) :
    diskTestSignature n r p ≠ diskTestSignature n r q :=
  fun h ↦ diskTestSignature_not_subset_of_interior hn hp hne h.subset

/-- A conjugated generator fixes any distinct comparison point and cycles
the original point through the full order. -/
theorem exists_conjugate_cycle_of_interior (hn : 1 < n)
    (hp : (interior (closure (orbit n n r r p))).Nonempty) (hne : p ≠ q) :
    ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p) := by
  have hn' : n ≠ 0 := by omega
  obtain ⟨f, c, hc, hx, he, hy⟩ := exists_separating_test_of_interior hn' hp hne
  let s : GG n n r r := ⟨_, diskPerm_mem_GG_of_mem_centers hc⟩
  let g := f⁻¹ * s * f
  have hg : IsConjugateTurn g := ⟨f, c, hc, rfl⟩
  have hm : g.val p ≠ p := by
    change f.val⁻¹ (diskPerm n c r (f.val p)) ≠ p
    rw [Ne, Perm.inv_eq_iff_eq, diskPerm_apply, diskRotation_of_mem hx, rotation]
    intro h
    apply mul_ne_zero (sub_ne_zero.mpr ((isPrimitiveRoot_factor hn').ne_one hn))
      (sub_ne_zero.mpr he)
    unfold Letter.factor
    linear_combination h
  exact ⟨g, hg, Perm.inv_eq_iff_eq.mpr (diskRotation_of_notMem hy), hm, hg.injective_pow hn' hm⟩

end TDCSG.Supercritical
