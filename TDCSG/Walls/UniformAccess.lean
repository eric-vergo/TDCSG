/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Five
import TDCSG.Walls.BranchExceptions
import TDCSG.SmallRadii
import TDCSG.DiskUnion
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Access to open seeds for a varying input

* `AllInfinite.uniform_access` says that for any finite set `E` and any ultrafilter of
  seeds in the closed union, some single group element sends those seeds to a family
  converging to a point in the open union outside `E`.
* `allInfinite_iff_finite_access` characterizes infinite orbits throughout a nonempty
  closed union by finite families of moves with uniform positive clearance.
* `uniform_access_five` applies this to the eight exceptional seeds of the fivefold
  threshold, including the threshold itself.

The turns can be discontinuous. We keep the affine motion on the selected branch,
so coincident limits with different linear parts remain distinct.
-/

@[expose] public section

open Set Metric Filter Topology Equiv TDCSG.Continuation

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {I : Type*}

/-- Compactness on the seed domain, with arbitrary indexing. -/
theorem closedUnion_ultralimit (U : Ultrafilter I) (x : I → ℂ)
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r) :
    ∃ p ∈ closedUnion r, Tendsto x (U : Filter I) (𝓝 p) := by
  have hc : IsCompact (closedUnion r) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  exact hc.ultrafilter_le_nhds' (U.map x) hx

namespace UniformAccess

/-- Each seed starts a finite rotation cycle in each disk that contains it. -/
private noncomputable def cycles (n : ℕ) (r : ℝ) (B : Set ℂ) : Set ℂ :=
  B ∪ (leftDisk r ∩ ⋃ b ∈ B, rotOrbit n leftCenter b) ∪
    (rightDisk r ∩ ⋃ b ∈ B, rotOrbit n rightCenter b)

private theorem finite_cycles {B : Set ℂ} (hB : B.Finite) : (cycles n r B).Finite :=
  (hB.union ((hB.biUnion fun _ _ ↦ finite_rotOrbit _ _ _).inter_of_right _)).union
    ((hB.biUnion fun _ _ ↦ finite_rotOrbit _ _ _).inter_of_right _)

/-- A change of disk can occur only at a seed if all reachable overlap points
are seeds. -/
private theorem turn_mem_cycles {B : Set ℂ} {c y : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hy : y ∈ cycles n r B)
    (hcy : y ∈ closedBall c r) (ho : y ∈ overlap r → y ∈ B) :
    rotation n c y ∈ cycles n r B := by
  have turn (d : ℂ) (h : y ∈ closedBall d r)
      (hb : y ∈ B ∨ y ∈ ⋃ b ∈ B, rotOrbit n d b) :
      rotation n d y ∈ closedBall d r ∩ ⋃ b ∈ B, rotOrbit n d b := by
    refine ⟨mem_closedBall.mpr ((dist_rotation _ _ _).trans_le h), ?_⟩
    rcases hb with hb | hb
    · exact mem_iUnion₂.mpr ⟨y, hb, rotation_mem_rotOrbit (mem_rotOrbit_self ..)⟩
    obtain ⟨b, hb, he⟩ := mem_iUnion₂.mp hb
    exact mem_iUnion₂.mpr ⟨b, hb, rotation_mem_rotOrbit he⟩
  rcases hc with rfl | rfl
  · refine .inl (.inr (turn _ hcy ?_))
    rcases hy with (h | h) | h
    · exact .inl h
    · exact .inr h.2
    · exact .inl (ho ⟨hcy, h.1⟩)
  · refine .inr (turn _ hcy ?_)
    rcases hy with (h | h) | h
    · exact .inl h
    · exact .inl (ho ⟨h.1, hcy⟩)
    · exact .inr h.2

/-- Evaluate an affine branch from its limiting value and its linear part.
The input is the displacement from the limiting seed. -/
private def eval (d : ℂ) (a : ℂ × ℂ) : ℂ := a.1 + a.2 * d

private noncomputable def turn (n : ℕ) (c : ℂ) (a : ℂ × ℂ) : ℂ × ℂ :=
  (rotation n c a.1, rotation n 0 a.2)

private theorem eval_turn (n : ℕ) (c d : ℂ) (a : ℂ × ℂ) :
    eval d (turn n c a) = rotation n c (eval d a) := by
  simp only [eval, turn, rotation]
  ring

variable {U : Ultrafilter I} {x : I → ℂ} {p : ℂ}

private def realized (U : Ultrafilter I) (x : I → ℂ) (p : ℂ) (n : ℕ) (r : ℝ) :
    Set (ℂ × ℂ) :=
  {a | ∃ g : GG n n r r, ∀ᶠ i in (U : Filter I), g.val (x i) = eval (x i - p) a}

private theorem eval_tendsto (hp : Tendsto x (U : Filter I) (𝓝 p)) (a : ℂ × ℂ) :
    Tendsto (fun i ↦ eval (x i - p) a) (U : Filter I) (𝓝 a.1) := by
  simpa only [eval, sub_self, mul_zero, add_zero] using
    (tendsto_const_nhds (x := a.1)).add
      ((tendsto_const_nhds (x := a.2)).mul (hp.sub (tendsto_const_nhds (x := p))))

private theorem realized_turn {a : ℂ × ℂ} {c : ℂ}
    (ha : a ∈ realized U x p n r) (hg : diskPerm n c r ∈ GG n n r r)
    (hc : ∀ᶠ i in (U : Filter I), eval (x i - p) a ∈ closedBall c r) :
    turn n c a ∈ realized U x p n r := by
  obtain ⟨g, he⟩ := ha
  refine ⟨⟨diskPerm n c r * g.val, Subgroup.mul_mem _ hg g.property⟩, ?_⟩
  filter_upwards [he, hc] with i hi hm
  rw [Perm.mul_apply, hi, diskPerm_apply, diskRotation_of_mem hm, eval_turn]

/-- A finite collection of realized branches closed under all eventual active
turns yields a finite orbit at some index. -/
private theorem finite_orbit_of_branches (U : Ultrafilter I)
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r) {A : Set (ℂ × ℂ)}
    (hf : A.Finite) (h₁ : (p, 1) ∈ A)
    (hs : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ a ∈ A,
      (∀ᶠ i in (U : Filter I), eval (x i - p) a ∈ closedBall c r) → turn n c a ∈ A) :
    ∃ z ∈ closedUnion r, (orbit n n r r z).Finite := by
  have step (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      ∀ᶠ i in (U : Filter I), diskPerm n c r ∈ preserving (eval (x i - p) '' A) := by
    have h : ∀ᶠ i in (U : Filter I), ∀ a ∈ A,
        eval (x i - p) a ∈ closedBall c r → turn n c a ∈ A := by
      apply (eventually_all_finite hf).mpr
      intro a ha
      rcases U.em (fun i ↦ eval (x i - p) a ∈ closedBall c r) with h | h
      · exact Eventually.of_forall fun _ _ ↦ hs c hc a ha h
      exact h.mono fun _ hi hm ↦ (hi hm).elim
    filter_upwards [h] with i hi
    apply diskPerm_mem_preserving_of_finite (hf.image _)
    rintro _ ⟨a, ha, rfl⟩ hm
    exact ⟨_, hi a ha hm, eval_turn ..⟩
  obtain ⟨i, hi, hl, hr⟩ := (hx.and ((step _ (.inl rfl)).and (step _ (.inr rfl)))).exists
  refine ⟨x i, hi, (hf.image _).subset (orbit_subset ?_ hl hr)⟩
  exact ⟨_, h₁, by simp [eval]⟩

end UniformAccess

open UniformAccess in
/-- As long as all orbits in the closed union are infinite, one fixed word can
move a varying seed to an open limit outside any prescribed finite set. -/
theorem AllInfinite.uniform_access (h : AllInfinite n n r (closedUnion r))
    (U : Ultrafilter I) (x : I → ℂ) (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r)
    {E : Set ℂ} (hE : E.Finite) :
    ∃ g : GG n n r r, ∃ z ∈ openUnion r, z ∉ E ∧
      Tendsto (fun i ↦ g.val (x i)) (U : Filter I) (𝓝 z) := by
  obtain ⟨p, _, hp⟩ := closedUnion_ultralimit U x hx
  by_contra! hn
  let B := insert p (E ∪ (sphere leftCenter r ∩ sphere rightCenter r))
  have hB : B.Finite := (hE.union (Exterior.Branch.finite_crossing
    (by norm_num [leftCenter, rightCenter] : leftCenter ≠ rightCenter) r)).insert _
  have overlap_seed (a : ℂ × ℂ) (ha : a ∈ realized U x p n r) (ho : a.1 ∈ overlap r) :
      a.1 ∈ B := by
    by_cases he : a.1 ∈ E
    · exact .inr (.inl he)
    obtain ⟨g, hg⟩ := ha
    have hno : a.1 ∉ openUnion r := fun hm ↦
      hn g a.1 hm he ((eval_tendsto hp a).congr' (EventuallyEq.symm hg))
    refine .inr (.inr ⟨mem_sphere.mpr ?_, mem_sphere.mpr ?_⟩)
    · exact (mem_closedBall.mp ho.1).antisymm
        (le_of_not_gt fun hlt ↦ hno (.inl (mem_ball.mpr hlt)))
    exact (mem_closedBall.mp ho.2).antisymm
      (le_of_not_gt fun hlt ↦ hno (.inr (mem_ball.mpr hlt)))
  let A := (cycles n r B ×ˢ rotOrbit n 0 1) ∩ realized U x p n r
  have hf : A.Finite := ((finite_cycles hB).prod (finite_rotOrbit _ _ _)).inter_of_left _
  have h₁ : (p, 1) ∈ A :=
    ⟨⟨.inl (.inl (mem_insert _ _)), mem_rotOrbit_self ..⟩,
      1, Eventually.of_forall fun i ↦ by simp [eval]⟩
  suffices ∃ z ∈ closedUnion r, (orbit n n r r z).Finite by
    obtain ⟨z, hz, hfz⟩ := this
    exact h.2 z hz hfz
  refine finite_orbit_of_branches U hx hf h₁ ?_
  intro c hc a ha hm
  have hc' : diskPerm n c r ∈ GG n n r r := by
    rcases hc with rfl | rfl
    · exact permA_mem_GG n n r r
    exact permB_mem_GG n n r r
  exact ⟨⟨turn_mem_cycles hc ha.1.1
    (isClosed_closedBall.mem_of_tendsto (eval_tendsto hp a) hm) (overlap_seed a ha.2),
    rotation_mem_rotOrbit ha.1.2⟩, realized_turn ha.2 hc' hm⟩

/-- A fixed group element brings a varying seed to a limit where the strict
orbit is dense, including at the fivefold threshold. -/
theorem uniform_access_five (hr : necklaceRadius 5 ≤ r)
    (U : Ultrafilter I) (x : I → ℂ) (hx : ∀ᶠ i in (U : Filter I), x i ∈ closedUnion r) :
    ∃ g : GG 5 5 r r, ∃ z ∈ openUnion r, (r = necklaceRadius 5 → z ∉ fiveNecklace) ∧
      Tendsto (fun i ↦ g.val (x i)) (U : Filter I) (𝓝 z) := by
  have hd := allDense_necklaceRadius_five.mono_radius five_admissible.left_le
    five_admissible.right_le five_admissible.orders two_lt_necklaceRadius_five.le hr
  have hi := hd.allInfinite (by linarith [two_lt_necklaceRadius_five])
  obtain ⟨g, z, hz, hn, ht⟩ := hi.uniform_access U x hx fiveNecklace_finite
  exact ⟨g, z, hz, fun _ ↦ hn, ht⟩

/-- Infinite orbits throughout the closed union are equivalent to a finite choice
of moves into smaller disks, uniformly separated from any prescribed finite set.
The moves act at the original radius. -/
theorem allInfinite_iff_finite_access :
    AllInfinite n n r (closedUnion r) ↔
      (closedUnion r).Nonempty ∧ ∀ E : Set ℂ, E.Finite →
        ∃ F : Finset (GG n n r r), ∃ δ > (0 : ℝ), ∀ x ∈ closedUnion r,
          ∃ g ∈ F, g.val x ∈ closedUnion (r - δ) ∧ ∀ e ∈ E, δ ≤ dist (g.val x) e := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun E hE ↦ ?_⟩
    by_contra! hn
    let J := Finset (GG n n r r) × ℝ
    choose! x hx hbad using fun j : J ↦ hn j.1 j.2
    obtain ⟨U, hu⟩ := Ultrafilter.exists_le
      ((atTop : Filter (Finset (GG n n r r))) ×ˢ 𝓝[>] (0 : ℝ))
    have hF : Tendsto Prod.fst (U : Filter J) atTop := tendsto_fst.mono_left hu
    have ht : Tendsto Prod.snd (U : Filter J) (𝓝[>] (0 : ℝ)) := tendsto_snd.mono_left hu
    have ht₀ := ht.mono_right nhdsWithin_le_nhds
    have hpos : ∀ᶠ j in (U : Filter J), 0 < j.2 := ht.eventually self_mem_nhdsWithin
    obtain ⟨g, z, hz, hne, hg⟩ :=
      h.uniform_access U x (hpos.mono fun j hj ↦ hx j hj) hE
    have avoid : ∀ᶠ j in (U : Filter J), ∀ e ∈ E, j.2 ≤ dist (g.val (x j)) e := by
      apply (eventually_all_finite hE).mpr
      intro e he
      exact (ht₀.eventually_lt (hg.dist tendsto_const_nhds)
        (dist_pos.mpr (show z ≠ e from fun eq ↦ hne (eq.symm ▸ he)))).mono fun _ hj ↦ hj.le
    have inside (c : ℂ) (hc : z ∈ ball c r) :
        ∀ᶠ j in (U : Filter J), g.val (x j) ∈ closedBall c (r - j.2) := by
      have hm := (hg.dist (tendsto_const_nhds (x := c))).eventually_lt
        ((tendsto_const_nhds (x := r)).sub ht₀) (by simpa using mem_ball.mp hc)
      exact hm.mono fun _ hj ↦ mem_closedBall.mpr hj.le
    have move : ∀ᶠ j in (U : Filter J), g.val (x j) ∈ closedUnion (r - j.2) := by
      rcases hz with hl | hr
      · exact (inside _ hl).mono fun _ hj ↦ .inl hj
      exact (inside _ hr).mono fun _ hj ↦ .inr hj
    obtain ⟨j, hj, hmem, hmove, hsep⟩ :=
      (hpos.and ((hF.eventually (eventually_finset_mem_atTop g)).and (move.and avoid))).exists
    obtain ⟨e, he, hlt⟩ := hbad j hj g hmem hmove
    exact hlt.not_ge (hsep e he)
  rintro ⟨hne, h⟩
  refine ⟨hne, fun x hx hf ↦ ?_⟩
  obtain ⟨_, δ, hδ, hmove⟩ := h _ hf
  obtain ⟨g, _, _, hsep⟩ := hmove x hx
  exact hδ.not_ge ((hsep _ ⟨g.val, g.property, rfl⟩).trans_eq (dist_self _))

end TDCSG.Supercritical

end
