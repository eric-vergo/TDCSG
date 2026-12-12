/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ThreeReflections

/-!
# Interval walks with finitely many lengths

Subtracting the shortest positive length from the width and from every other length
preserves the existence of an infinite component. The reduced walk lifts on the smaller
interval. If the component of zero is finite, it strictly shrinks under reduction.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Relation Set

/-- Reachability by moves of lengths in `S` between points of `[0, w]`. -/
def Reach (S : Finset ℝ) (w : ℝ) : ℝ → ℝ → Prop :=
  ReachOn (Icc 0 w) (fun x y ↦ |x - y| ∈ S)

/-- Some point of `[0, w]` reaches infinitely many points. -/
def HasInfiniteComponent (S : Finset ℝ) (w : ℝ) : Prop :=
  ∃ x ∈ Icc 0 w, {y | Reach S w x y}.Infinite

/-- Keep the shortest length `m` and subtract it from every other length. -/
noncomputable def reduce (S : Finset ℝ) (m : ℝ) : Finset ℝ := by
  classical
  exact insert m ((S.erase m).image (fun d ↦ d - m))

variable {S T : Finset ℝ} {m w u x y d : ℝ}

theorem mem_reduce_iff : d ∈ reduce S m ↔ d = m ∨ ∃ e, (e ≠ m ∧ e ∈ S) ∧ e - m = d := by
  classical
  simp only [reduce, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]

theorem reach_of_step (hx : x ∈ Icc 0 w) (hy : y ∈ Icc 0 w) (hxy : |x - y| ∈ S) :
    Reach S w x y := by
  exact ReflTransGen.single ⟨hx, hy, hxy⟩

theorem Reach.symm (hxy : Reach S w x y) : Reach S w y x := by
  induction hxy with
  | refl => exact .refl
  | @tail a b _ hstep ih =>
    refine ReflTransGen.head ⟨hstep.2.1, hstep.1, ?_⟩ ih
    simpa only [abs_sub_comm b a] using hstep.2.2

theorem Reach.mono (hxy : Reach S w x y) (hST : S ⊆ T) (hwu : w ≤ u) : Reach T u x y := by
  have hI := Icc_subset_Icc (le_refl (0 : ℝ)) hwu
  exact ReflTransGen.mono (fun _ _ hstep ↦ ⟨hI hstep.1, hI hstep.2.1, hST hstep.2.2⟩) x y hxy

theorem HasInfiniteComponent.mono (h : HasInfiniteComponent S w) (hST : S ⊆ T) (hwu : w ≤ u) :
    HasInfiniteComponent T u := by
  obtain ⟨z, hz, hinf⟩ := h
  exact ⟨z, ⟨hz.1, hz.2.trans hwu⟩, hinf.mono fun _ hy ↦ Reach.mono hy hST hwu⟩

theorem HasInfiniteComponent.nonempty (h : HasInfiniteComponent S w) : S.Nonempty := by
  obtain ⟨z, _, hinf⟩ := h
  obtain ⟨a, hza, hne⟩ := hinf.exists_notMem_finite (finite_singleton z)
  change Reach S w z a at hza
  cases hza with
  | refl => exact (hne (mem_singleton z)).elim
  | tail _ hstep => exact ⟨_, hstep.2.2⟩

theorem HasInfiniteComponent.width_nonneg (h : HasInfiniteComponent S w) : 0 ≤ w := by
  obtain ⟨z, hz, _⟩ := h
  exact hz.1.trans hz.2

/-- A length greater than the width cannot occur in a path. -/
theorem reach_filter_le_iff [DecidablePred (· ≤ w)] :
    Reach (S.filter (· ≤ w)) w x y ↔ Reach S w x y := by
  refine ⟨fun h ↦ h.mono (Finset.filter_subset _ _) le_rfl, ?_⟩
  apply ReflTransGen.mono
  intro a b ⟨ha, hb, hab⟩
  have hle : |a - b| ≤ w := abs_le.2
    ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩
  exact ⟨ha, hb, Finset.mem_filter.2 ⟨hab, hle⟩⟩

theorem hasInfiniteComponent_filter_le_iff [DecidablePred (· ≤ w)] :
    HasInfiniteComponent (S.filter (· ≤ w)) w ↔ HasInfiniteComponent S w := by
  simp only [HasInfiniteComponent, reach_filter_le_iff]

/-- The only possible edge of length `w` joins the endpoints. Removing it preserves the
existence of an infinite component. -/
theorem hasInfiniteComponent_erase_width_iff [DecidableEq ℝ] :
    HasInfiniteComponent (S.erase w) w ↔ HasInfiniteComponent S w := by
  refine ⟨fun h ↦ h.mono (Finset.erase_subset _ _) le_rfl, ?_⟩
  intro h
  obtain ⟨z, hz, hinf⟩ := h
  have hw := hz.1.trans hz.2
  by_contra hn
  have hfinite (a : ℝ) (ha : a ∈ Icc 0 w) : {b | Reach (S.erase w) w a b}.Finite :=
    not_not.mp fun hinf' ↦ hn ⟨a, ha, hinf'⟩
  have hsub : {b | Reach S w z b} ⊆
      {b | Reach (S.erase w) w z b} ∪ {b | Reach (S.erase w) w 0 b} ∪
        {b | Reach (S.erase w) w w b} := by
    intro b hzb
    change Reach S w z b at hzb
    induction hzb with
    | refl => exact Or.inl (Or.inl ReflTransGen.refl)
    | @tail a b _ hstep ih =>
      obtain ⟨ha, hb, hab⟩ := hstep
      by_cases heq : |a - b| = w
      · rcases le_total a b with hle | hle
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at heq
          have hbw : b = w := by linarith only [heq, ha.1, hb.2]
          exact Or.inr (hbw ▸ ReflTransGen.refl)
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at heq
          have hb0 : b = 0 := by linarith only [heq, ha.2, hb.1]
          exact Or.inl (Or.inr (hb0 ▸ ReflTransGen.refl))
      · have hstep' := reach_of_step ha hb (Finset.mem_erase.2 ⟨heq, hab⟩)
        rcases ih with (hza | h0a) | hwa
        · exact Or.inl (Or.inl (ReflTransGen.trans hza hstep'))
        · exact Or.inl (Or.inr (ReflTransGen.trans h0a hstep'))
        · exact Or.inr (ReflTransGen.trans hwa hstep')
  exact hinf ((((hfinite z hz).union (hfinite 0 ⟨le_rfl, hw⟩)).union
    (hfinite w ⟨hw, le_rfl⟩)).subset hsub)

private theorem reach_of_reduce_step (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m)
    (hx : x ∈ Icc 0 (w - m)) (hy : y ∈ Icc 0 (w - m)) (hxy : x ≤ y)
    (hstep : y - x ∈ reduce S m) : Reach S w x y := by
  have hx' : x ∈ Icc 0 w := ⟨hx.1, by linarith only [hx.2, hm₀]⟩
  have hy' : y ∈ Icc 0 w := ⟨hy.1, by linarith only [hy.2, hm₀]⟩
  rcases mem_reduce_iff.1 hstep with heq | ⟨d, ⟨_, hd⟩, heq⟩
  · apply reach_of_step hx' hy'
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), heq]
    exact hm.1
  · have hd₀ : 0 < d := hm₀.trans_le (hm.2 hd)
    have hxd : x + d = y + m := by linarith only [heq]
    have hmem : x + d ∈ Icc 0 w := by
      rw [hxd]
      exact ⟨by linarith only [hy.1, hm₀], by linarith only [hy.2]⟩
    refine ReflTransGen.trans (reach_of_step hx' hmem ?_) (reach_of_step hmem hy' ?_)
    · rw [abs_sub_comm, show x + d - x = d by ring, abs_of_pos hd₀]
      exact hd
    · rw [hxd, show y + m - y = m by ring, abs_of_pos hm₀]
      exact hm.1

/-- Every reduced path lifts to a path between the same endpoints before reduction. -/
theorem reach_of_reduce (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m)
    (hxy : Reach (reduce S m) (w - m) x y) : Reach S w x y := by
  induction hxy with
  | refl => exact .refl
  | @tail a b _ hstep ih =>
    obtain ⟨ha, hb, hab⟩ := hstep
    refine ReflTransGen.trans ih ?_
    rcases le_total a b with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hab
      exact reach_of_reduce_step hm hm₀ ha hb hle hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hab
      exact (reach_of_reduce_step hm hm₀ hb ha hle hab).symm

private noncomputable def project (w m x : ℝ) : ℝ :=
  if x ≤ w - m then x else x - m

private theorem reach_project_step (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m)
    (hx : x ∈ Icc 0 w) (hy : y ∈ Icc 0 w) (hd : y - x ∈ S) :
    Reach (reduce S m) (w - m) (project w m x) (project w m y) := by
  have hmin : m ≤ y - x := hm.2 hd
  have hx' : x ∈ Icc 0 (w - m) := ⟨hx.1, by linarith only [hy.2, hmin]⟩
  have hy' : y - m ∈ Icc 0 (w - m) :=
    ⟨by linarith only [hx.1, hmin], by linarith only [hy.2]⟩
  have hreach : Reach (reduce S m) (w - m) x (y - m) := by
    by_cases heq : y - x = m
    · rw [show y - m = x by linarith only [heq]]
      exact .refl
    · apply reach_of_step hx' hy'
      rw [abs_sub_comm, show y - m - x = (y - x) - m by ring,
        abs_of_nonneg (sub_nonneg.mpr hmin)]
      exact mem_reduce_iff.2 (.inr ⟨_, ⟨heq, hd⟩, rfl⟩)
  rw [show project w m x = x from ite_eq_left hx'.2]
  by_cases hyw : y ≤ w - m
  · rw [show project w m y = y from ite_eq_left hyw]
    refine ReflTransGen.trans hreach (reach_of_step hy' ⟨hy.1, hyw⟩ ?_)
    rw [abs_sub_comm, show y - (y - m) = m by ring, abs_of_pos hm₀]
    exact mem_reduce_iff.2 (.inl rfl)
  · rw [show project w m y = y - m from ite_eq_right hyw]
    exact hreach

private theorem reach_project (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m)
    (hxy : Reach S w x y) : Reach (reduce S m) (w - m) (project w m x) (project w m y) := by
  induction hxy with
  | refl => exact .refl
  | @tail a b _ hstep ih =>
    obtain ⟨ha, hb, hab⟩ := hstep
    refine ReflTransGen.trans ih ?_
    rcases le_total a b with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hab
      exact reach_project_step hm hm₀ ha hb hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hab
      exact (reach_project_step hm hm₀ hb ha hab).symm

/-- Reduction preserves the existence of an infinite component. -/
theorem hasInfiniteComponent_reduce_iff (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m) :
    HasInfiniteComponent S w ↔ HasInfiniteComponent (reduce S m) (w - m) := by
  constructor
  · rintro ⟨z, _, hinf⟩
    let B := {b | Reach (reduce S m) (w - m) (project w m z) b}
    have hB : B.Infinite := by
      intro hfin
      -- A vertex is either its projection or lies `m` above it.
      apply hinf ((hfin.union (hfin.image (fun b ↦ b + m))).subset ?_)
      intro b hb
      have hb' : project w m b ∈ B := reach_project hm hm₀ hb
      by_cases hbw : b ≤ w - m
      · exact Or.inl ((show project w m b = b from ite_eq_left hbw) ▸ hb')
      · exact Or.inr ⟨project w m b, hb', by
          change project w m b + m = b
          rw [show project w m b = b - m from ite_eq_right hbw, sub_add_cancel]⟩
    obtain ⟨b, hb, hbne⟩ := hB.exists_notMem_finite (finite_singleton (project w m z))
    change Reach (reduce S m) (w - m) (project w m z) b at hb
    rcases ReflTransGen.cases_head_iff.mp hb with heq | ⟨_, hstep, _⟩
    · exact (hbne (mem_singleton_iff.2 heq.symm)).elim
    · exact ⟨project w m z, hstep.1, hB⟩
  · rintro ⟨z, hz, hinf⟩
    exact ⟨z, ⟨hz.1, by linarith only [hz.2, hm₀]⟩, hinf.mono fun _ hb ↦ reach_of_reduce hm hm₀ hb⟩

/-- The reachable set of zero stays finite after reduction. -/
theorem finite_reachable_reduce (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m)
    (hfin : {y | Reach S w 0 y}.Finite) : {y | Reach (reduce S m) (w - m) 0 y}.Finite := by
  exact hfin.subset fun _ hy ↦ reach_of_reduce hm hm₀ hy

/-- For a finite component of zero, reduction strictly decreases its cardinality. -/
theorem ncard_reachable_reduce_lt (hm : IsLeast (S : Set ℝ) m) (hm₀ : 0 < m) (hmw : m ≤ w)
    (hfin : {y | Reach S w 0 y}.Finite) :
    {y | Reach (reduce S m) (w - m) 0 y}.ncard < {y | Reach S w 0 y}.ncard := by
  have hsmall := finite_reachable_reduce hm hm₀ hfin
  obtain ⟨z, hz, hmax⟩ := hsmall.toFinset.exists_max_image id
    ⟨0, hsmall.mem_toFinset.2 ReflTransGen.refl⟩
  simp only [Finite.mem_toFinset, id_eq] at hz hmax
  have hzI := ReachOn.mem hz ⟨le_rfl, sub_nonneg.mpr hmw⟩
  have hzI' : z ∈ Icc 0 w := ⟨hzI.1, by linarith only [hzI.2, hm₀]⟩
  have hzmI : z + m ∈ Icc 0 w := ⟨by linarith only [hzI.1, hm₀], by linarith only [hzI.2]⟩
  have hzm : Reach S w 0 (z + m) := by
    refine ReflTransGen.trans (reach_of_reduce hm hm₀ hz) (reach_of_step hzI' hzmI ?_)
    rw [abs_sub_comm, show z + m - z = m by ring, abs_of_pos hm₀]
    exact hm.1
  refine ncard_lt_ncard (ssubset_iff_subset_not_subset.2 ⟨?_, ?_⟩) hfin
  · exact fun _ hy ↦ reach_of_reduce hm hm₀ hy
  · intro hsub
    have hle := hmax (z + m) (hsub hzm)
    linarith only [hm₀, hle]

end TDCSG.CriticalRadius.IntervalWalk
