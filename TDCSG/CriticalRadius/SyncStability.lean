/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SyncGenerators
public import TDCSG.CriticalRadius.UniformSync
import TDCSG.CriticalRadius.RayFork
import TDCSG.ForMathlib.LagDisplacements

/-!
# A stable patch from uniform synchronization

For a recurrent ray let `K` be the closure of the centres with the initial physical label.
For each small difference observed between centres with this label, uniform synchronization
matches that difference within a bounded number of switches of every sufficiently late
centre. By taking closures, a fixed finite union of translates of `K` covers every translate
by a small element of `K - K`. Near zero this difference set is then closed under addition.
One translate of `K` contains a relatively open piece of the difference set, giving a patch
of `K` stable under all small differences.
-/

public section

open Complex Filter Metric Set
open scoped Pointwise Topology

namespace TDCSG.CriticalRadius

section Translates

variable {E : Type*} [NormedAddCommGroup E] {K F : Set E} {ε : ℝ}

/-- Near a point, only those members of a finite family of closed translates containing
the point can occur. -/
private theorem eventually_mem_translate (hK : IsClosed K) (hF : F.Finite) (x : E) :
    ∀ᶠ y in 𝓝 x, ∀ f ∈ F, y - f ∈ K → x - f ∈ K := by
  refine hF.eventually_all.mpr fun f _ ↦ ?_
  by_cases hx : x - f ∈ K
  · exact Eventually.of_forall fun _ _ ↦ hx
  have hev : ∀ᶠ y in 𝓝 x, y - f ∉ K :=
    (hK.isOpen_compl.preimage (continuous_id.sub continuous_const)).mem_nhds hx
  exact hev.mono fun _ hy hy' ↦ (hy hy').elim

/-- If adding any small difference to a closed set lands in a fixed finite union of its
translates, then the sum of any two sufficiently small differences is a difference. -/
theorem exists_add_mem_sub_of_finite_translates (hne : K.Nonempty) (hK : IsClosed K)
    (hF : F.Finite) (hε : 0 < ε)
    (hcover : ∀ x ∈ K, ∀ z ∈ K - K, ‖z‖ < ε → x + z ∈ K + F) :
    ∃ δ > 0, ∀ y ∈ K - K, ‖y‖ < δ → ∀ z ∈ K - K, ‖z‖ < δ → y + z ∈ K - K := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.mp
    (eventually_mem_translate hK (hF.add hF) x)
  refine ⟨min ε (ρ / 2), lt_min hε (half_pos hρ), fun y hy hy' z hz hz' ↦ ?_⟩
  obtain ⟨hyε, hyρ⟩ := lt_min_iff.mp hy'
  obtain ⟨hzε, hzρ⟩ := lt_min_iff.mp hz'
  -- Two successive translations land in a translate by a member of F + F.
  obtain ⟨u, hu, f, hf, he⟩ := mem_add.mp (hcover x hx y hy hyε)
  obtain ⟨v, hv, g, hg, he'⟩ := mem_add.mp (hcover u hu z hz hzε)
  have hdist : dist (x + (y + z)) x < ρ := by
    rw [add_comm, dist_add_self_left]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hv' : x + (y + z) - (f + g) = v := by
    rw [← add_assoc, ← he, add_right_comm, ← he']
    abel
  have hx' := hnear hdist (f + g) (add_mem_add hf hg) (hv'.symm ▸ hv)
  exact mem_sub.mpr ⟨v, hv, _, hx', by rw [← hv']; abel⟩

/-- Under the finite translate hypothesis a relatively open patch of the set itself
is stable under all sufficiently small differences. -/
theorem exists_stable_patch_of_finite_translates (hne : K.Nonempty) (hK : IsClosed K)
    (hF : F.Finite) (hε : 0 < ε)
    (hcover : ∀ x ∈ K, ∀ z ∈ K - K, ‖z‖ < ε → x + z ∈ K + F) :
    ∃ x ∈ K, ∃ η > 0, ∀ y ∈ K, dist y x < η → ∀ z ∈ K - K, ‖z‖ < η → y + z ∈ K := by
  obtain ⟨δ, hδ, hadd⟩ := exists_add_mem_sub_of_finite_translates hne hK hF hε hcover
  obtain ⟨o, ho⟩ := hne
  -- Choose a point of the translated difference set lying in a minimal family of translates.
  let S := {x | x - o ∈ K - K ∧ ‖x - o‖ < min ε δ}
  let P (x : E) := {f ∈ F | x - f ∈ K}
  have hS : o ∈ S := ⟨sub_mem_sub ho ho, by rw [sub_self, norm_zero]; exact lt_min hε hδ⟩
  have hP : (P '' S).Finite := hF.powerset.subset (by
    rintro _ ⟨x, -, rfl⟩
    exact fun _ hf ↦ hf.1)
  obtain ⟨_, ⟨x, ⟨hx, hx'⟩, rfl⟩, hmin⟩ := hP.exists_minimal ⟨_, o, hS, rfl⟩
  have hxF : x ∈ K + F := by
    simpa only [add_sub_cancel] using hcover o ho _ hx (hx'.trans_le (min_le_left _ _))
  obtain ⟨a, ha, f, hf, he⟩ := mem_add.mp hxF
  have hev : ∀ᶠ y in 𝓝 x, ‖y - o‖ < min ε δ ∧ P y ⊆ P x := by
    have hsmall : ∀ᶠ y in 𝓝 x, ‖y - o‖ < min ε δ :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hx'
    exact hsmall.and ((eventually_mem_translate hK hF x).mono fun _ hy _ hg ↦
      ⟨hg.1, hy _ hg.1 hg.2⟩)
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨a, ha, (min δ ρ) / 2, half_pos (lt_min hδ hρ), fun y hy hy' z hz hz' ↦ ?_⟩
  let w := y - a + z
  rw [dist_eq_norm] at hy'
  have hw : ‖w‖ < min δ ρ := (norm_add_le _ _).trans_lt (by linarith)
  have hwD : w ∈ K - K :=
    hadd _ (sub_mem_sub hy ha) (by linarith [min_le_left δ ρ]) _ hz (by linarith [min_le_left δ ρ])
  obtain ⟨hsmall, hsub⟩ := hnear (y := x + w)
    (by rw [add_comm, dist_add_self_left]; exact hw.trans_le (min_le_right _ _))
  have hmem : x + w ∈ S := by
    refine ⟨?_, hsmall⟩
    rw [add_sub_right_comm]
    exact hadd _ hx (hx'.trans_le (min_le_right _ _)) _ hwD (hw.trans_le (min_le_left _ _))
  -- Minimality forces all the same translates to occur, in particular the one indexed by f.
  have hrev : P x ⊆ P (x + w) := hmin ⟨_, hmem, rfl⟩ hsub
  have hf' : f ∈ P x := ⟨hf, by rw [← he, add_sub_cancel_right]; exact ha⟩
  have hshift : x + w - f = y + z := by rw [← he]; dsimp [w]; abel
  exact hshift ▸ (hrev hf').2

end Translates

variable {n : ℕ} {r ε : ℝ} {p : ℂ} {a c : ℕ → ℂ} {M N : ℕ}

private theorem IsSwitchRay.exists_initial_label (h : IsSwitchRay n r p a c) (i : ℕ) :
    ∃ l ≤ 1, c (i + l) = c 0 := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _, rfl⟩
  | succ i ih =>
    obtain ⟨l, hl, he⟩ := ih
    interval_cases l
    · exact ⟨1, le_rfl, by rw [h.center_succ, h.center_succ, neg_neg]; exact he⟩
    · exact ⟨0, Nat.zero_le _, he⟩

/-- A fixed finite union of translates of the initial label closure covers every translate
by a sufficiently small difference of two of its points. -/
theorem IsSwitchRay.exists_finite_sync_translates (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (hs : UniformRaySyncAt a c ε M N) :
    let K := closure (a '' {i | c i = c 0})
    ∃ F : Set ℂ, F.Finite ∧ ∀ x ∈ K, ∀ z ∈ K - K, ‖z‖ < ε → x + z ∈ K + F := by
  intro K
  let L := ⋃ l ∈ Iic (M + 1), lagDisplacements a l
  have hL : L.Finite := (finite_Iic _).biUnion fun l _ ↦
    finite_lagDisplacements (finite_range_switch_displacement hn h.center h.step) l
  have hlag (i l : ℕ) (hl : l ≤ M + 1) : a (i + l) - a i ∈ L :=
    mem_iUnion₂.mpr ⟨l, hl, mem_range_self i⟩
  -- Subtract the displacement to the matching endpoint and the step restoring the label.
  let F := -(L + L)
  have hF : F.Finite := (hL.add hL).neg
  have hclosed : IsClosed (K + F) := isClosed_closure.add_right_of_isCompact hF.isCompact
  refine ⟨F, hF, fun x hx z hz hz' ↦ ?_⟩
  -- Both ends of the difference can be approximated by centres on the synchronized tail.
  let A := a '' {i | N ≤ i ∧ c i = c 0}
  let U := {t : ℂ × ℂ | ‖t.1 - t.2‖ < ε}
  have hU : IsOpen U := isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const
  obtain ⟨v, hv, u, hu, rfl⟩ := mem_sub.mp hz
  have ht : (v, u) ∈ closure (U ∩ (A ×ˢ A)) := by
    refine hU.inter_closure ⟨hz', ?_⟩
    rw [closure_prod_eq]
    exact ⟨h.label_closure_subset_tail hn hr N hv, h.label_closure_subset_tail hn hr N hu⟩
  refine closure_minimal (t := (fun t : ℂ × ℂ ↦ x + (t.1 - t.2)) ⁻¹' (K + F)) ?_
    (hclosed.preimage (continuous_const.add (continuous_fst.sub continuous_snd))) ht
  rintro ⟨_, _⟩ ⟨hsmall, ⟨j, ⟨hj, hcj⟩, rfl⟩, ⟨i, ⟨hi, hci⟩, rfl⟩⟩
  -- For a realized difference, approximate the base point by visits after its first endpoint.
  refine closure_minimal (t := (fun y ↦ y + (a j - a i)) ⁻¹' (K + F)) ?_
    (hclosed.preimage (continuous_id.add continuous_const)) (h.label_closure_subset_tail hn hr i hx)
  rintro _ ⟨t, ⟨hit, -⟩, rfl⟩
  obtain ⟨s, ⟨hts, hst⟩, w, _, _, _, he⟩ :=
    hs.advance_near hi hj (hci.trans hcj.symm) rfl hsmall hit (Nat.le_add_left t i)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hts
  -- One further step suffices to bring the partner back to the initial label.
  obtain ⟨k, hk, hc⟩ := h.exists_initial_label w
  refine mem_add.mpr ⟨a (w + k), subset_closure ⟨w + k, hc, rfl⟩, _,
    neg_mem_neg.mpr (add_mem_add (hlag t l (by omega)) (hlag w k (by omega))), ?_⟩
  change a (w + k) + -(a (t + l) - a t + (a (w + k) - a w)) = a t + (a j - a i)
  linear_combination he

/-- On a recurrent uniformly synchronized ray, some relatively open patch of the initial
label closure admits every sufficiently small translation between matching blocks. -/
theorem IsSwitchRay.exists_stable_sync_patch (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (hs : UniformRaySyncAt a c ε M N) (hε : 0 < ε) :
    ∃ x ∈ closure (a '' {i | c i = c 0}), ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ closure (a '' {i | c i = c 0}), dist y x < η →
      ∀ z : ℂ, ‖z‖ < η → IsSwitchBlockTranslation a c (M + 1) z →
        y + z ∈ closure (a '' {i | c i = c 0}) := by
  obtain ⟨F, hF, hcover⟩ := h.exists_finite_sync_translates hn hr hs
  obtain ⟨x, hx, η, hη, hpatch⟩ := exists_stable_patch_of_finite_translates
    (K := closure (a '' {i | c i = c 0})) ⟨a 0, subset_closure ⟨0, rfl, rfl⟩⟩
    isClosed_closure hF hε hcover
  refine ⟨x, hx, η, hη, fun y hy hy' z hz hblock ↦ hpatch y hy hy' z ?_ hz⟩
  obtain ⟨i, j, hij⟩ := hblock
  obtain ⟨l, hl, hc⟩ := h.exists_initial_label i
  obtain ⟨he, ha⟩ := hij l (by omega)
  exact mem_sub.mpr ⟨_, subset_closure ⟨j + l, he.symm.trans hc, rfl⟩,
    _, subset_closure ⟨i + l, hc, rfl⟩, ha⟩

end TDCSG.CriticalRadius
