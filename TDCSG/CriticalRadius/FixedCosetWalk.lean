/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RaySplit
public import TDCSG.CriticalRadius.StableShifts
public import TDCSG.CriticalRadius.SupercriticalCosets
import TDCSG.CriticalRadius.SmallFrameRank

/-!
# A single subgroup for all enlarged radii

A normalized switch ray in finitely many cosets gives arbitrarily short frame shifts
inside the same subgroup. Conversely a triple of stable shifts whose integer span
contains arbitrarily short nonzero vectors gives such rays at all larger radii.
The subgroup and seed stay fixed, while the finite set of cosets can change.

The stable space is constant just to the right of any radius. This gives a criterion
for a prescribed subgroup to work at every larger radius. At an infinite orbit we
can choose the subgroup with a proper integer height.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)

/-- A normalized injective ray starting at the specified physical centre and covered by
finitely many cosets of the specified subgroup. -/
def HasCosetSwitchRay (n : ℕ) (s : ℝ) (p c₀ : ℂ) (H : AddSubgroup ℂ) : Prop :=
  ∃ (a c : ℕ → ℂ) (A : Finset ℂ), a 0 = c₀ ∧ c 0 = c₀ ∧ IsSwitchRay n s p a c ∧
    ∀ i, ∃ b ∈ A, a i - b ∈ H

variable {n : ℕ} {r s : ℝ} {p c₀ v w d : ℂ} {H : AddSubgroup ℂ}

/-- A normalized ray witnesses an infinite orbit of the original seed. -/
theorem HasCosetSwitchRay.infinite_orbit (h : HasCosetSwitchRay n r p c₀ H) :
    (orbit n n r r p).Infinite := by
  obtain ⟨_, _, _, ha, hc, hray, -⟩ := h
  simpa only [ha, hc, add_sub_cancel] using hray.infinite_orbit

private theorem exists_nearby_pair {α β : Type*} [Infinite α]
    (f : α → ℂ) (g : α → β) (hf : ∀ i, dist p (f i) ≤ r) (hg : (range g).Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i j, i ≠ j ∧ g i = g j ∧ ‖f i - f j‖ < ε := by
  obtain ⟨B, -, hB, hcover⟩ := (isCompact_closedBall p r).finite_cover_balls (half_pos hε)
  have hball (i : α) : ∃ x ∈ B, f i ∈ ball x (ε / 2) := by
    obtain ⟨x, hx, hmem⟩ := mem_iUnion₂.mp (hcover (mem_closedBall'.mpr (hf i)))
    exact ⟨x, hx, hmem⟩
  choose x hx hxa using hball
  obtain ⟨i, -, j, -, hne, heq⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun i ↦ (x i, g i)) (t := B ×ˢ range g)
    (fun i _ ↦ ⟨hx i, mem_range_self i⟩) (hB.prod hg)
  obtain ⟨hij, hlabels⟩ := Prod.mk.inj heq
  refine ⟨i, j, hne, hlabels, ?_⟩
  rw [← dist_eq_norm]
  apply (dist_triangle_right (f i) (f j) (x j)).trans_lt
  rw [← add_halves ε]
  exact add_lt_add (hij ▸ mem_ball.mp (hxa i)) (mem_ball.mp (hxa j))

/-- A tile generates a nondiscrete subgroup, even if its two sides are collinear. -/
theorem FrameTile.exists_small_mem_closure (ht : FrameTile n r p v w d) (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ AddSubgroup.closure ({v, w, d} : Set ℂ), x ≠ 0 ∧ ‖x‖ < ε := by
  let J := AddSubgroup.closure ({v, w, d} : Set ℂ)
  have hv : v ∈ J := AddSubgroup.subset_closure (by simp)
  have hw : w ∈ J := AddSubgroup.subset_closure (by simp)
  have hd : d ∈ J := AddSubgroup.subset_closure (by simp)
  let R := 2 * (‖v‖ + ‖w‖)
  let T := {x : ℂ | x ∈ J ∧ ‖x‖ ≤ R}
  have hinf : T.Infinite := ht.infinite_of_closed_under_shifts le_rfl
    ⟨J.zero_mem, by rw [norm_zero]; unfold R; positivity⟩
    (fun _ _ h hx ↦ ⟨J.sub_mem hx.1 hv, h⟩)
    (fun _ _ h hx ↦ ⟨J.sub_mem hx.1 hw, h⟩)
    (fun _ _ h hx ↦ ⟨J.add_mem hx.1 hd, h⟩)
  let _ := hinf.to_subtype
  obtain ⟨x, y, hne, -, hlt⟩ := exists_nearby_pair (p := 0) (r := R)
    (fun x : T ↦ (x : ℂ)) (fun _ ↦ ()) (fun x ↦ by rw [dist_zero_left]; exact x.2.2)
    (finite_univ.subset (subset_univ _)) hε
  exact ⟨↑x - ↑y, J.sub_mem x.2.1 y.2.1, sub_ne_zero.mpr (fun he ↦ hne (Subtype.ext he)), hlt⟩

/-- A close pair of vertices in the same coset and with the same label gives a small
nonzero shift in the subgroup. -/
theorem HasCosetSwitchRay.exists_small_frameShift_mem (h : HasCosetSwitchRay n r p c₀ H)
    (hn : n ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ H, FrameShift n r p x ∧ x ≠ 0 ∧ ‖x‖ < ε := by
  obtain ⟨a, c, A, ha, hc, hray, hcover⟩ := h
  choose b hb hbH using hcover
  have hlabels : (range fun i ↦ (b i, c i)).Finite := by
    refine (A.finite_toSet.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨hb i, hray.center i⟩
  obtain ⟨i, j, hne, heq, hlt⟩ := exists_nearby_pair a _ hray.active hlabels hε
  obtain ⟨hb', hc'⟩ := Prod.mk.inj heq
  have hf := reachableFrame_of_normalized_switch_walk hn (ha.trans hc.symm)
    hray.center hray.active hray.step
  refine ⟨a i - a j, ?_, ⟨1, c i - a i, hf i, ?_⟩, ?_, hlt⟩
  · simpa only [hb', sub_sub_sub_cancel_right] using H.sub_mem (hbH i) (hbH j)
  · rw [hc', one_mul, sub_add_sub_cancel]
    exact hf j
  · exact sub_ne_zero.mpr fun he ↦ hne (hray.injective (Prod.ext he hc'))

/-- Take a tile below the scale where all individual shifts are stable, keeping all three
shifts in a prescribed subgroup. -/
theorem exists_frameTile_mem_stableShiftSpace (hn : n ≠ 0)
    (hsmall : ∀ ε > 0, ∃ x ∈ H, FrameShift n r p x ∧ x ≠ 0 ∧ ‖x‖ < ε) :
    ∃ v w d : ℂ, FrameTile n r p v w d ∧
      v ∈ stableShiftSpace n r p ∧ w ∈ stableShiftSpace n r p ∧ d ∈ stableShiftSpace n r p ∧
      v ∈ H ∧ w ∈ H ∧ d ∈ H ∧
      ∃ (J : AddSubgroup ℂ) (h : J →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : J | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        v ∈ J ∧ w ∈ J ∧ d ∈ J := by
  obtain ⟨δ, hδ, hstable⟩ := exists_mem_stableShiftSpace_of_small hn r p
  let G := H ⊓ (stableShiftSpace n r p).toAddSubgroup
  have hG : ∀ ε > 0, ∃ x ∈ G, FrameShift n r p x ∧ x ≠ 0 ∧ ‖x‖ < ε := by
    intro ε hε
    obtain ⟨x, hx, hs, hne, hlt⟩ := hsmall _ (lt_min hδ hε)
    exact ⟨x, ⟨hx, hstable hs (lt_min_iff.mp hlt).1⟩, hs, hne, (lt_min_iff.mp hlt).2⟩
  obtain ⟨v, w, d, ht, -, -, hv, hw, hd, hJ⟩ :=
    exists_frameTile_of_small_frameShift_mem hn hG zero_lt_one
  exact ⟨v, w, d, ht, hv.2, hw.2, hd.2, hv.1, hw.1, hd.1, hJ⟩

/-- A normalized ray covered by finitely many cosets gives a stable triple in the
subgroup whose integer span contains arbitrarily short nonzero vectors. -/
theorem HasCosetSwitchRay.exists_mem_stableShiftSpace (h : HasCosetSwitchRay n r p c₀ H)
    (hn : n ≠ 0) :
    ∃ v w d : ℂ, v ∈ stableShiftSpace n r p ∧ w ∈ stableShiftSpace n r p ∧
      d ∈ stableShiftSpace n r p ∧ v ∈ H ∧ w ∈ H ∧ d ∈ H ∧
      ∀ ε > 0, ∃ x ∈ AddSubgroup.closure ({v, w, d} : Set ℂ), x ≠ 0 ∧ ‖x‖ < ε := by
  obtain ⟨v, w, d, ht, hv, hw, hd, hvH, hwH, hdH, -⟩ :=
    exists_frameTile_mem_stableShiftSpace hn (h.exists_small_frameShift_mem hn)
  exact ⟨v, w, d, hv, hw, hd, hvH, hwH, hdH, ht.exists_small_mem_closure⟩

/-- Clearing denominators on a stable triple preserves nondiscreteness and puts
arbitrarily short nonzero frame shifts in the original subgroup at any larger radius. -/
theorem exists_small_frameShift_mem_of_mem_stableShiftSpace (hn : n ≠ 0) (hrs : r < s)
    (hv : v ∈ stableShiftSpace n r p) (hw : w ∈ stableShiftSpace n r p)
    (hd : d ∈ stableShiftSpace n r p) (hvH : v ∈ H) (hwH : w ∈ H) (hdH : d ∈ H)
    (hsmall : ∀ ε > 0, ∃ x ∈ AddSubgroup.closure ({v, w, d} : Set ℂ), x ≠ 0 ∧ ‖x‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ x ∈ H, FrameShift n s p x ∧ x ≠ 0 ∧ ‖x‖ < ε := by
  obtain ⟨m, hm, hshift⟩ := exists_nsmul_frameShift_of_mem_stableShiftSpace hn hrs hv hw hd
  let G := AddSubgroup.closure ({m • v, m • w, m • d} : Set ℂ)
  have hGH : G ≤ H := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ (rfl | rfl | rfl)
    · exact H.nsmul_mem hvH m
    · exact H.nsmul_mem hwH m
    · exact H.nsmul_mem hdH m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hδ : 0 < (s - r) / 4 := by linarith
  obtain ⟨x, hx, hx₀, hxδ⟩ := hsmall _ (div_pos (lt_min hδ hε) hm')
  have hmx : m • x ∈ G := by
    clear hx₀ hxδ
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      apply AddSubgroup.subset_closure
      rcases hy with rfl | rfl | rfl <;> simp
    | zero => rw [smul_zero]; exact G.zero_mem
    | add _ _ _ _ ha hb => rw [smul_add]; exact G.add_mem ha hb
    | neg _ _ ha => rw [smul_neg]; exact G.neg_mem ha
  have hnorm : ‖m • x‖ < min ((s - r) / 4) ε := by
    rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_comm]
    exact (lt_div_iff₀ hm').mp hxδ
  obtain ⟨hbound, hlt⟩ := lt_min_iff.mp hnorm
  refine ⟨m • x, hGH hmx, hshift hmx hbound.le, ?_, hlt⟩
  rw [nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast hm.ne') hx₀

private theorem infinite_orbit_of_small_frameShift_mem (hn : n ≠ 0)
    (hsmall : ∀ ε > 0, ∃ x ∈ H, FrameShift n r p x ∧ x ≠ 0 ∧ ‖x‖ < ε) :
    (orbit n n r r p).Infinite := by
  refine (infinite_orbit_iff_exists_small_frameTile hn).mpr fun _ hε ↦ ?_
  obtain ⟨v, w, d, ht, hv, hw, -⟩ := exists_frameTile_of_small_frameShift_mem hn hsmall hε
  exact ⟨v, w, d, ht, hv, hw⟩

/-- A nondiscrete triple of stable vectors gives a normalized ray from any centre
active at the enlarged radius. -/
theorem hasCosetSwitchRay_of_mem_stableShiftSpace (hn : n ≠ 0) (hrs : r < s)
    {c : DiskCenter} (hc : dist p (c : ℂ) ≤ s)
    (hv : v ∈ stableShiftSpace n r p) (hw : w ∈ stableShiftSpace n r p)
    (hd : d ∈ stableShiftSpace n r p) (hvH : v ∈ H) (hwH : w ∈ H) (hdH : d ∈ H)
    (hsmall : ∀ ε > 0, ∃ x ∈ AddSubgroup.closure ({v, w, d} : Set ℂ), x ≠ 0 ∧ ‖x‖ < ε) :
    HasCosetSwitchRay n s p c H := by
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  have hshift :=
    exists_small_frameShift_mem_of_mem_stableShiftSpace hn hrt hv hw hd hvH hwH hdH hsmall
  obtain ⟨c', hc'⟩ := SwitchWalk.exists_active_center_of_infinite_orbit
    (infinite_orbit_of_small_frameShift_mem hn hshift)
  obtain ⟨x, y, z, ht, hx, hy, hxH, hyH, hzH, -⟩ :=
    exists_frameTile_of_small_frameShift_mem hn hshift (show 0 < (s - t) / 4 by linarith)
  obtain ⟨a, b, A, ha, hb, hinj, -, hcenter, hactive, hstep, -, hcover⟩ :=
    ht.exists_infinite_switch_walk_with_finite_coset_cover hn
      (r := s) (by linarith only [hx, hy]) hxH hyH hzH hc' hc
  exact ⟨a, b, A, ha, hb, ⟨hinj, hcenter, hactive, hstep⟩, hcover⟩

/-- A stable triple generating a dense subgroup suffices at every enlarged radius. -/
theorem hasCosetSwitchRay_of_dense_of_mem_stableShiftSpace (hn : n ≠ 0) (hrs : r < s)
    {c : DiskCenter} (hc : dist p (c : ℂ) ≤ s)
    (hv : v ∈ stableShiftSpace n r p) (hw : w ∈ stableShiftSpace n r p)
    (hd : d ∈ stableShiftSpace n r p) (hvH : v ∈ H) (hwH : w ∈ H) (hdH : d ∈ H)
    (hdense : Dense (AddSubgroup.closure ({v, w, d} : Set ℂ) : Set ℂ)) :
    HasCosetSwitchRay n s p c H := by
  refine hasCosetSwitchRay_of_mem_stableShiftSpace hn hrs hc hv hw hd hvH hwH hdH fun ε hε ↦ ?_
  have hinf : (ball (0 : ℂ) ε).Infinite := infinite_of_mem_nhds _ (ball_mem_nhds _ hε)
  obtain ⟨x, hx, hball, hne⟩ := hdense.exists_mem_open (isOpen_ball.sdiff isClosed_singleton)
    (hinf.sdiff (finite_singleton 0)).nonempty
  exact ⟨x, hx, hne, mem_ball_zero_iff.mp hball⟩

/-- A ray at one seed supplies rays for the same subgroup at another seed if the latter
stable space contains the former and the target radius allows a positive margin. -/
theorem HasCosetSwitchRay.of_stableShiftSpace_le {t : ℝ} {q : ℂ} (h : HasCosetSwitchRay n t p c₀ H)
    (hn : n ≠ 0) (hrs : r < s) (hle : stableShiftSpace n t p ≤ stableShiftSpace n r q)
    {c : DiskCenter} (hc : dist q (c : ℂ) ≤ s) : HasCosetSwitchRay n s q c H := by
  obtain ⟨_, _, _, hv, hw, hd, hvH, hwH, hdH, hsmall⟩ := h.exists_mem_stableShiftSpace hn
  exact hasCosetSwitchRay_of_mem_stableShiftSpace hn hrs hc
    (hle hv) (hle hw) (hle hd) hvH hwH hdH hsmall

/-- Stable space inclusion suffices even if no active centre is specified in advance. -/
theorem HasCosetSwitchRay.exists_of_stableShiftSpace_le {t : ℝ} {q : ℂ}
    (h : HasCosetSwitchRay n t p c₀ H) (hn : n ≠ 0) (hrs : r < s)
    (hle : stableShiftSpace n t p ≤ stableShiftSpace n r q) :
    ∃ c : ℂ, HasCosetSwitchRay n s q c H := by
  obtain ⟨_, _, _, hv, hw, hd, hvH, hwH, hdH, hsmall⟩ := h.exists_mem_stableShiftSpace hn
  have hshift := exists_small_frameShift_mem_of_mem_stableShiftSpace hn hrs
    (hle hv) (hle hw) (hle hd) hvH hwH hdH hsmall
  obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit
    (infinite_orbit_of_small_frameShift_mem hn hshift)
  exact ⟨c, h.of_stableShiftSpace_le hn hrs hle hc⟩

/-- A prescribed subgroup works at every larger radius precisely when it contains
one nondiscrete triple stable at every larger radius. -/
theorem forall_gt_hasCosetSwitchRay_iff_exists_mem_stableShiftSpace (hn : n ≠ 0) :
    (∀ s > r, ∃ c : ℂ, HasCosetSwitchRay n s p c H) ↔
      ∃ v w d : ℂ, v ∈ H ∧ w ∈ H ∧ d ∈ H ∧
        (∀ s > r, v ∈ stableShiftSpace n s p ∧ w ∈ stableShiftSpace n s p ∧
          d ∈ stableShiftSpace n s p) ∧
        ∀ ε > 0, ∃ x ∈ AddSubgroup.closure ({v, w, d} : Set ℂ), x ≠ 0 ∧ ‖x‖ < ε := by
  constructor
  · intro h
    obtain ⟨t, ht, hconst⟩ := exists_stableShiftSpace_eq_right hn r p
    obtain ⟨c, hc⟩ := h t ht
    obtain ⟨v, w, d, hv, hw, hd, hvH, hwH, hdH, hsmall⟩ := hc.exists_mem_stableShiftSpace hn
    refine ⟨v, w, d, hvH, hwH, hdH, fun s hs ↦ ?_, hsmall⟩
    have hle : stableShiftSpace n t p ≤ stableShiftSpace n s p := by
      rcases le_total t s with hts | hst
      · exact stableShiftSpace_mono hts
      · exact (hconst s ⟨hs, hst⟩).ge
    exact ⟨hle hv, hle hw, hle hd⟩
  · rintro ⟨v, w, d, hvH, hwH, hdH, hstable, hsmall⟩ s hs
    obtain ⟨t, hrt, hts⟩ := exists_between hs
    obtain ⟨hv, hw, hd⟩ := hstable t hrt
    have hshift :=
      exists_small_frameShift_mem_of_mem_stableShiftSpace hn hts hv hw hd hvH hwH hdH hsmall
    obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit
      (infinite_orbit_of_small_frameShift_mem hn hshift)
    exact ⟨c, hasCosetSwitchRay_of_mem_stableShiftSpace hn hts hc hv hw hd hvH hwH hdH hsmall⟩

/-- At any nonzero order, an infinite orbit is equivalent to the existence of a single
subgroup with a proper height supporting normalized rays from the same seed at every
larger radius. Every centre active at the enlarged radius is an allowed initial label. -/
theorem infinite_orbit_iff_exists_fixed_coset_switch_ray (hn : n ≠ 0) :
    (orbit n n r r p).Infinite ↔
      ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        (∃ c : DiskCenter, dist p (c : ℂ) ≤ r) ∧
        ∀ s > r, ∀ c : DiskCenter, dist p (c : ℂ) ≤ s → HasCosetSwitchRay n s p c H := by
  constructor
  · intro hp
    have hsmall : ∀ ε > 0, ∃ x ∈ (⊤ : AddSubgroup ℂ),
        FrameShift n r p x ∧ x ≠ 0 ∧ ‖x‖ < ε := by
      intro ε hε
      obtain ⟨x, hx⟩ := exists_nonzero_frameShift_norm_lt hn hp hε
      exact ⟨x, AddSubgroup.mem_top _, hx⟩
    obtain ⟨_, _, _, ht, hv, hw, hd, -, -, -, H, h, hproper, hvH, hwH, hdH⟩ :=
      exists_frameTile_mem_stableShiftSpace hn hsmall
    exact ⟨H, h, hproper, SwitchWalk.exists_active_center_of_infinite_orbit hp, fun _ hs _ hc ↦
      hasCosetSwitchRay_of_mem_stableShiftSpace hn hs hc hv hw hd hvH hwH hdH
        ht.exists_small_mem_closure⟩
  · rintro ⟨_, _, -, ⟨c, hc⟩, hrays⟩ hfin
    obtain ⟨ε, hε, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hfin
    have hs : r < r + ε := lt_add_of_pos_right r hε
    exact (hrays _ hs c (hc.trans hs.le)).infinite_orbit
      (finite_of_encard_le_coe (hN p (mem_ball_self hε) (r + ε) le_rfl))

end TDCSG.CriticalRadius

end
