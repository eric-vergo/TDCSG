/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BoundedCosets
public import TDCSG.CriticalRadius.RecurrentRay
import Mathlib.Order.Interval.Set.Nat

/-!
# Local escape from bounded families of cosets

At a transcendental critical radius, some finite length defeats every cover of a given
size by cosets of subgroups with proper integer heights. The subgroups may vary both
between cosets and between prefixes.

Every state in the closure of a recurrent limit ray has a stronger local property. In each
neighbourhood, arbitrarily late blocks of the original ray of a fixed length have visits
escaping every family of a given size. In particular this holds simultaneously on a compact
set of split contacts enclosing the origin. On the recurrent ray itself, every block of
a suitable fixed length has such a visit.
-/

@[expose] public section

open Complex Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

/-- A switch prefix through vertex `m` covered by `M` cosets, each with its own subgroup
and proper integer height. -/
def HasBoundedFamilyCosetSwitchPrefix (n M m : ℕ) (r : ℝ) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ) (H : Fin M → AddSubgroup ℂ) (b : Fin M → ℂ) (f : ∀ i, H i →+ ℤ),
    (∀ (i : Fin M) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
    InjOn (fun i ↦ (a i, c i)) (Iic m) ∧
    (∀ i ≤ m, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
    (∀ i ≤ m, dist p (a i) ≤ r) ∧
    (∀ i < m, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    ∀ i ≤ m, ∃ l, a i - b l ∈ H l

/-- The allowed displacements over at most `B` steps form a finite set independent of
the switch prefix. -/
private theorem exists_finite_switch_displacements {n : ℕ} (hn : n ≠ 0) (B : ℕ) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ {m : ℕ} {a c : ℕ → ℂ},
      (∀ i ≤ m, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) →
      (∀ i < m, ∃ k : ℕ,
        exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) →
      ∀ j k, k ≤ B → j + k ≤ m → a (j + k) - a j ∈ D := by
  induction B with
  | zero =>
    refine ⟨{0}, finite_singleton _, fun _ _ j k hk _ ↦ ?_⟩
    simp [Nat.eq_zero_of_le_zero hk]
  | succ B ih =>
    obtain ⟨D, hD, hmem⟩ := ih
    let E (x : ℂ) := Prod.fst '' {v : ℂ × ℂ | v.2 ∈ CosetWalk.DiskCenter ∧
      ∃ l : ℕ, Letter.factor n .a ^ l * (v.1 - 0) = v.2 - x}
    have hE (x : ℂ) : (E x).Finite := (SwitchWalk.finite_targets hn (0, x)).image _
    let S := ⋃ x ∈ CosetWalk.DiskCenter, E x
    have hS : S.Finite := ((finite_singleton rightCenter).insert leftCenter).biUnion
      fun x _ ↦ hE x
    refine ⟨D ∪ image2 (· + ·) S D, hD.union (hS.image2 _ hD), ?_⟩
    intro m a c hc hs j k hk hj
    cases k with
    | zero => exact .inl (hmem hc hs j 0 (Nat.zero_le _) hj)
    | succ k =>
      have hj' : j + k < m := hj
      have he : a (j + k + 1) - a (j + k) ∈ S := by
        obtain ⟨l, hl⟩ := hs (j + k) hj'
        refine mem_iUnion₂.mpr ⟨_, hc (j + k) hj'.le,
          (a (j + k + 1) - a (j + k), c (j + k + 1)), ⟨hc _ hj', l, ?_⟩, rfl⟩
        simpa only [sub_zero, Letter.factor] using hl
      exact .inr ⟨_, he, _, hmem hc hs j k (Nat.le_of_succ_le_succ hk) hj'.le,
        sub_add_sub_cancel _ _ _⟩

private theorem enlarged_radius_le (r : ℝ) {m k : ℕ} (h : m ≤ k) :
    r + 1 / ((k : ℝ) + 1) ≤ r + 1 / ((m : ℝ) + 1) := by
  gcongr

/-- At a transcendental critical radius, a single length rules out every family of `M`
cosets with proper integer heights, even at a slightly enlarged radius. -/
theorem exists_not_bounded_family_coset_switch_prefix {n : ℕ} (hn : n ≠ 0)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (M : ℕ) :
    ∃ m, ¬ HasBoundedFamilyCosetSwitchPrefix n M m (criticalRadius n + 1 / ((m : ℝ) + 1)) := by
  classical
  induction M with
  | zero =>
    refine ⟨0, ?_⟩
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, hcover⟩
    obtain ⟨i, _⟩ := hcover 0 le_rfl
    exact Fin.elim0 i
  | succ M ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨D, hD, hmem⟩ := exists_finite_switch_displacements hn L
    let : Finite D := hD.to_subtype
    let e := Finite.equivFin D
    have hsingle : ¬ ∀ m, HasBoundedCosetSwitchPrefix n (Nat.card D) m
        (criticalRadius n + 1 / ((m : ℝ) + 1)) :=
      fun h ↦ htr (isAlgebraic_criticalRadius_of_bounded_coset_prefixes hn h)
    obtain ⟨m, hm⟩ := not_forall.mp hsingle
    refine ⟨m + L, ?_⟩
    rintro ⟨p, a, c, H, b, f, hproper, hinj, hc, ha, hs, hcover⟩
    -- A window missing coset zero would be covered by the other M cosets.
    have hgap (j : ℕ) (hj : j ≤ m) : ∃ k ≤ L, a (j + k) - b 0 ∈ H 0 := by
      by_contra! hmiss
      refine hL ⟨p, fun i ↦ a (j + i), fun i ↦ c (j + i), fun i ↦ H i.succ,
        fun i ↦ b i.succ, fun i ↦ f i.succ, fun i ↦ hproper i.succ,
        fun i hi k hk he ↦ Nat.add_left_cancel (hinj (Nat.add_le_add hj hi)
          (Nat.add_le_add hj hk) he), fun i hi ↦ hc _ (Nat.add_le_add hj hi),
        fun i hi ↦ (ha _ (Nat.add_le_add hj hi)).trans (enlarged_radius_le _ (Nat.le_add_left _ _)),
        fun i hi ↦ hs _ (Nat.add_lt_add_of_le_of_lt hj hi), fun i hi ↦ ?_⟩
      obtain ⟨l, hl⟩ := hcover (j + i) (Nat.add_le_add hj hi)
      cases l using Fin.cases with
      | zero => exact (hmiss i hi hl).elim
      | succ l => exact ⟨l, hl⟩
    -- Pull coset zero back by each possible short displacement.
    let b' (i : Fin (Nat.card D)) := b 0 - (e.symm i : ℂ)
    have hlabel (j : ℕ) (hj : j ≤ m) : ∃ i, a j - b' i ∈ H 0 := by
      obtain ⟨k, hk, hkj⟩ := hgap j hj
      let v : D := ⟨_, hmem hc hs j k hk (Nat.add_le_add hj hk)⟩
      refine ⟨e v, ?_⟩
      rw [show b' (e v) = b 0 - (a (j + k) - a j) by unfold b'; rw [e.symm_apply_apply],
        show a j - (b 0 - (a (j + k) - a j)) = a (j + k) - b 0 by abel]
      exact hkj
    obtain ⟨u, _⟩ := hlabel 0 (Nat.zero_le _)
    let : Nonempty (Fin (Nat.card D)) := ⟨u⟩
    choose! label hlabel using hlabel
    have hle := Nat.le_add_right m L
    exact hm ⟨p, a, c, label, H 0, f 0, b', hproper 0, hinj.mono (Iic_subset_Iic.mpr hle),
      fun i hi ↦ hc _ (hi.trans hle), fun i hi ↦ (ha _ (hi.trans hle)).trans
        (enlarged_radius_le _ hle), fun i hi ↦ hs _ (hi.trans_le hle), hlabel⟩

/-- Every neighbourhood of the state `z` receives visits in arbitrarily late blocks
that escape all families of `M` cosets. The length is fixed before choosing the block
and the block is fixed before choosing the cosets. -/
def EscapesLocalCosets (p : ℂ) (a c : ℕ → ℂ) (z : ℂ × ℂ) : Prop :=
  ∀ U ∈ 𝓝 z, ∀ M : ℕ, ∃ L : ℕ, ∀ N, ∃ j ≥ N, ∀ (H : Fin M → AddSubgroup ℂ)
    (b : Fin M → ℂ) (f : ∀ i, H i →+ ℤ),
    (∀ (i : Fin M) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
    ∃ k ≤ L, (p - a (j + k), c (j + k)) ∈ U ∧ ∀ i, a (j + k) - b i ∉ H i

/-- Visits near this state escape each finite family of cosets arbitrarily late. -/
theorem EscapesLocalCosets.exists_visit {p : ℂ} {a c : ℕ → ℂ} {z : ℂ × ℂ}
    (h : EscapesLocalCosets p a c z) {U : Set (ℂ × ℂ)} (hU : U ∈ 𝓝 z)
    {ι : Type*} [Finite ι] (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (f : ∀ i, H i →+ ℤ)
    (hproper : ∀ (i : ι) (B : ℤ) (R : ℝ), {w : H i | |f i w| ≤ B ∧ ‖(w : ℂ)‖ ≤ R}.Finite)
    (N : ℕ) : ∃ j ≥ N, (p - a j, c j) ∈ U ∧ ∀ i, a j - b i ∉ H i := by
  obtain ⟨L, hL⟩ := h U hU (Nat.card ι)
  obtain ⟨j, hj, hblock⟩ := hL N
  let e := Finite.equivFin ι
  obtain ⟨k, _, hk, havoid⟩ :=
    hblock (H ∘ e.symm) (b ∘ e.symm) (fun i ↦ f (e.symm i)) (fun i ↦ hproper (e.symm i))
  exact ⟨j + k, hj.trans (Nat.le_add_right _ _), hk, fun i ↦ by simpa using havoid (e i)⟩

/-- Every block of a fixed length on any injective critical ray escapes each family of
the given size. The family can depend on the block. -/
theorem exists_window_escaping_family_cosets {n : ℕ} (hn : n ≠ 0)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (ι : Type*) [Finite ι] :
    ∃ m : ℕ, ∀ {p : ℂ} {a c : ℕ → ℂ}, IsSwitchRay n (criticalRadius n) p a c →
      ∀ (j : ℕ) (H : ι → AddSubgroup ℂ) (b : ι → ℂ) (f : ∀ i, H i →+ ℤ),
      (∀ (i : ι) (B : ℤ) (R : ℝ), {z : H i | |f i z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
      ∃ k ≤ m, ∀ i, a (j + k) - b i ∉ H i := by
  obtain ⟨m, hm⟩ := exists_not_bounded_family_coset_switch_prefix hn htr (Nat.card ι)
  refine ⟨m, ?_⟩
  intro p a c h j H b f hproper
  by_contra! hcover
  let e := Finite.equivFin ι
  refine hm ⟨p, fun i ↦ a (j + i), fun i ↦ c (j + i), H ∘ e.symm, b ∘ e.symm,
    fun i ↦ f (e.symm i), fun i ↦ hproper (e.symm i),
    fun _ _ _ _ he ↦ Nat.add_left_cancel (h.injective he), fun i _ ↦ h.center (j + i),
    fun i _ ↦ (h.active (j + i)).trans (le_add_of_nonneg_right (by positivity)),
    fun i _ ↦ h.step (j + i), fun i hi ↦ ?_⟩
  obtain ⟨l, hl⟩ := hcover i hi
  exact ⟨e l, by simpa using hl⟩

/-- If the indices satisfying a predicate have bounded forward gaps on a block of
sufficient length, their centres escape every family of a given size on that block. -/
theorem exists_window_escaping_family_cosets_of_bounded_gap {n : ℕ} (hn : n ≠ 0)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (B : ℕ) (ι : Type*) [Finite ι] :
    ∃ m : ℕ, ∀ {p : ℂ} {a c : ℕ → ℂ}, IsSwitchRay n (criticalRadius n) p a c →
      ∀ (j : ℕ) (P : ℕ → Prop), (∀ i ≤ m, ∃ k ≤ B, P (j + (i + k))) →
      ∀ (H : ι → AddSubgroup ℂ) (u : ι → ℂ) (f : ∀ i, H i →+ ℤ),
      (∀ (i : ι) (C : ℤ) (R : ℝ), {z : H i | |f i z| ≤ C ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
      ∃ k ≤ m + B, P (j + k) ∧ ∀ i, a (j + k) - u i ∉ H i := by
  obtain ⟨D, hD, hmem⟩ := exists_finite_switch_displacements hn B
  let : Finite D := hD.to_subtype
  obtain ⟨m, hm⟩ := exists_window_escaping_family_cosets hn htr (ι × D)
  refine ⟨m, ?_⟩
  intro p a c h j P hgap H u f hproper
  -- Escape from all short translates forces the next return to escape.
  obtain ⟨i, hi, havoid⟩ := hm h j (fun t ↦ H t.1) (fun t ↦ u t.1 - (t.2 : ℂ))
    (fun t ↦ f t.1) (fun t ↦ hproper t.1)
  obtain ⟨k, hk, hP⟩ := hgap i hi
  refine ⟨i + k, Nat.add_le_add hi hk, hP, fun l ↦ ?_⟩
  have hv : a (j + i + k) - a (j + i) ∈ D :=
    hmem (m := j + i + k) (fun i _ ↦ h.center i) (fun i _ ↦ h.step i)
      (j + i) k hk le_rfl
  have ha := havoid (l, ⟨_, hv⟩)
  change a (j + i) - (u l - (a (j + i + k) - a (j + i))) ∉ H l at ha
  rwa [show a (j + i) - (u l - (a (j + i + k) - a (j + i))) =
    a (j + (i + k)) - u l by rw [← Nat.add_assoc]; abel] at ha

/-- On a recurrent ray, visits near a state in its closure escape every family of a given
size within every block of a fixed length. The family can vary with the block. -/
theorem IsRecurrentSwitchRay.exists_window_escaping_family_cosets {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (hr : IsRecurrentSwitchRay a c)
    (h : IsSwitchRay n (criticalRadius n) p a c) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    {z : ℂ × ℂ} (hz : z ∈ closure (range fun i ↦ (p - a i, c i)))
    {U : Set (ℂ × ℂ)} (hU : U ∈ 𝓝 z) (ι : Type*) [Finite ι] :
    ∃ L : ℕ, ∀ (j : ℕ) (H : ι → AddSubgroup ℂ) (u : ι → ℂ) (f : ∀ i, H i →+ ℤ),
      (∀ (i : ι) (B : ℤ) (R : ℝ), {w : H i | |f i w| ≤ B ∧ ‖(w : ℂ)‖ ≤ R}.Finite) →
      ∃ k ≤ L, (p - a (j + k), c (j + k)) ∈ U ∧ ∀ i, a (j + k) - u i ∉ H i := by
  obtain ⟨V, hsub, hV, hzV⟩ := mem_nhds_iff.mp hU
  obtain ⟨B, hB⟩ := hr.bounded_gap_state hV hz hzV
  obtain ⟨m, hm⟩ := exists_window_escaping_family_cosets_of_bounded_gap hn htr B ι
  refine ⟨m + B, fun j ↦ hm h j (fun i ↦ (p - a i, c i) ∈ U) (fun i _ ↦ ?_)⟩
  obtain ⟨k, hk, hvisit⟩ := hB (j + i)
  exact ⟨k, hk, by rw [← Nat.add_assoc]; exact hsub hvisit⟩

/-- Every labelled offset limit on a recurrent limit ray has local escape on the
original ray. -/
theorem IsSwitchRayLimit.escapesLocalCosets {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c b d : ℕ → ℂ} (hl : IsSwitchRayLimit a c b d)
    (hr : IsRecurrentSwitchRay b d) (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) {z : ℂ × ℂ}
    (hz : z ∈ closure (range fun i ↦ (p - b i, d i))) : EscapesLocalCosets p a c z := by
  intro U hU M
  obtain ⟨V, hsub, hV, hzV⟩ := mem_nhds_iff.mp hU
  obtain ⟨B, hB⟩ := hr.bounded_gap_state hV hz hzV
  choose k hk hvisit using hB
  obtain ⟨m, hm⟩ := exists_window_escaping_family_cosets_of_bounded_gap hn htr B (Fin M)
  refine ⟨m + B, fun N ↦ ?_⟩
  -- The first m + 1 chosen returns persist in an open set of sequences.
  let W (i : ℕ) := (fun x : ℕ → ℂ × ℂ ↦ (p - (x (i + k i)).1, (x (i + k i)).2)) ⁻¹' V
  have hopen : IsOpen (⋂ i ∈ Iic m, W i) :=
    (finite_Iic m).isOpen_biInter fun i _ ↦ hV.preimage
      ((continuous_const.sub (continuous_apply _).fst).prodMk (continuous_apply _).snd)
  obtain ⟨_, hw, j, hj, rfl⟩ := mem_closure_iff.mp (hl N) _ hopen
    (mem_iInter₂.mpr fun i _ ↦ hvisit i)
  refine ⟨j, hj, hm h j (fun i ↦ (p - a i, c i) ∈ U) (fun i hi ↦ ?_)⟩
  exact ⟨k i, hk i, hsub (mem_iInter₂.mp hw i hi)⟩

/-- A recurrent ray is a limit of its own late shifts. -/
theorem IsRecurrentSwitchRay.isSwitchRayLimit {a c : ℕ → ℂ}
    (hr : IsRecurrentSwitchRay a c) : IsSwitchRayLimit a c a c := by
  intro j
  refine mem_closure_iff.mpr fun U hU hu ↦ ?_
  have hzero : (fun i ↦ (a i, c i)) ∈ range (switchRayShift a c) :=
    ⟨0, funext fun i ↦ by simp [switchRayShift]⟩
  obtain ⟨B, hB⟩ := hr hU ⟨_, hu, subset_closure hzero⟩
  obtain ⟨k, _, hk⟩ := hB j
  exact ⟨_, hk, j + k, Nat.le_add_right _ _, rfl⟩

/-- On a recurrent critical ray at a transcendental radius, local escape holds at
every state in the closure of this same ray. -/
theorem IsRecurrentSwitchRay.escapesLocalCosets {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (hr : IsRecurrentSwitchRay a c)
    (h : IsSwitchRay n (criticalRadius n) p a c) (htr : ¬ IsAlgebraic ℚ (criticalRadius n))
    {z : ℂ × ℂ} (hz : z ∈ closure (range fun i ↦ (p - a i, c i))) :
    EscapesLocalCosets p a c z := by
  exact hr.isSwitchRayLimit.escapesLocalCosets hn hr h htr hz

/-- At a transcendental critical radius, a switch ray has a recurrent limit ray
whose entire state closure has local escape on the original ray. -/
theorem IsSwitchRay.exists_recurrent_escaping_local_cosets {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ b d : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p b d ∧ IsSwitchRayLimit a c b d ∧
      IsRecurrentSwitchRay b d ∧
      ∀ z ∈ closure (range fun i ↦ (p - b i, d i)), EscapesLocalCosets p a c z := by
  obtain ⟨b, d, hb, hl, hr⟩ := h.exists_recurrent hn
  exact ⟨b, d, hb, hl, hr, fun _ hz ↦ hl.escapesLocalCosets hn hr h htr hz⟩

/-- A single compact family of split contacts of the original ray encloses the origin.
Each contact has a splitting state with local escape from bounded families of cosets. -/
theorem IsSwitchRay.exists_isCompact_subset_raySplitContacts_escaping_local_cosets
    {n : ℕ} (hn : n ≠ 0) {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ E : Set ℂ, IsCompact E ∧ E ⊆ raySplitContacts n (criticalRadius n) p a c ∧
      (∀ v : ℂ, ∃ z ∈ E, ∀ t : ℝ, 0 ≤ t → criticalRadius n ≤ ‖z + t • v‖) ∧
      ∀ z ∈ E, ∃ d : ℂ, HasStrictSplit n (criticalRadius n) (d + z) ∧
        EscapesLocalCosets p a c (z, d) := by
  obtain ⟨b, d, hb, hl, _, hescape⟩ := h.exists_recurrent_escaping_local_cosets hn htr
  obtain ⟨E, hE, hsub, hdir⟩ := hb.exists_isCompact_subset_raySplitContacts
    (fun hr ↦ htr (TDCSG.Family.isAlgebraic_of_mem_infiniteIsolationRadii hr))
  have hstate (z : ℂ) (hz : z ∈ E) : ∃ w : ℂ, HasStrictSplit n (criticalRadius n) (w + z) ∧
      (z, w) ∈ closure (range fun i ↦ (p - b i, d i)) := by
    obtain ⟨_, w, hw, hsplit⟩ := hsub hz
    exact ⟨w, hsplit, closure_mono (image_subset_range _ _) (hw 0)⟩
  refine ⟨E, hE, fun z hz ↦ ?_, hdir, fun z hz ↦ ?_⟩
  · obtain ⟨w, hs, hw⟩ := hstate z hz
    exact ⟨(hsub hz).1, w, fun j ↦ hl.states_subset p j hw, hs⟩
  · obtain ⟨w, hs, hw⟩ := hstate z hz
    exact ⟨w, hs, hescape _ hw⟩

end TDCSG.CriticalRadius

end
