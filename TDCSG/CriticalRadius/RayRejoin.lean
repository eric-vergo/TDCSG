/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredSwitch
public import TDCSG.CriticalRadius.RayFork

/-!
# Boundary contacts when preferred switch rays rejoin

If two limiting branches rejoin, the shorter path, with ties settled by the first
displacement, must have an interior boundary contact. A competing path with strictly
active interior states could otherwise be translated to replace a block of the original ray.
The argument also works when the graph is restricted to finitely many parallel lines.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius

/-- A closed set in which a sufficiently small translation between two points preserves
membership of every point of the set. -/
structure IsSwitchRayRestriction (S : Set ℂ) : Prop where
  /-- Limits of allowed centres are allowed. -/
  isClosed : IsClosed S
  /-- A small translation between two allowed centres preserves the restriction. -/
  exists_translation_radius :
    ∃ ε > (0 : ℝ), ∀ v : ℂ, ‖v‖ < ε →
      (∃ z ∈ S, z + v ∈ S) → ∀ w ∈ S, w + v ∈ S

/-- The full plane is an allowed restriction. -/
theorem isSwitchRayRestriction_univ : IsSwitchRayRestriction (univ : Set ℂ) := by
  exact ⟨isClosed_univ, 1, one_pos, fun _ _ _ _ _ ↦ mem_univ _⟩

private theorem translated_height (p V x v : ℂ) :
    ((x + v - p) / V).im = ((x - p) / V).im + (v / V).im := by
  rw [show x + v - p = (x - p) + v by abel, add_div, add_im]

/-- A sufficiently small translation between two centres on finitely many parallel lines
has zero transverse component. -/
theorem exists_translation_radius_of_finite_heights (p V : ℂ) {H : Set ℝ} (hH : H.Finite) :
    ∃ ε > 0, ∀ {z v : ℂ}, ‖v‖ < ε → ((z - p) / V).im ∈ H →
      ((z + v - p) / V).im ∈ H → (v / V).im = 0 := by
  let D : Set ℝ := ((fun x : ℝ × ℝ ↦ x.2 - x.1) '' (H ×ˢ H)) \ {0}
  have hD : D.Finite := ((hH.prod hH).image _).sdiff
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD.isClosed.isOpen_compl 0 (by simp [D])
  refine ⟨δ / (‖V⁻¹‖ + 1), by positivity, ?_⟩
  intro z v hv hz hzv
  by_contra hne
  have hmem : (v / V).im ∈ D := by
    refine ⟨⟨(_, _), ⟨hz, hzv⟩, ?_⟩, fun h ↦ hne (mem_singleton_iff.mp h)⟩
    change ((z + v - p) / V).im - ((z - p) / V).im = (v / V).im
    rw [translated_height, add_sub_cancel_left]
  apply hball ?_ hmem
  rw [mem_ball, Real.dist_eq, sub_zero]
  refine (abs_im_le_norm _).trans_lt ?_
  rw [div_eq_mul_inv, norm_mul]
  calc
    ‖v‖ * ‖V⁻¹‖ ≤ ‖v‖ * (‖V⁻¹‖ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < δ := (lt_div_iff₀ (by positivity)).mp hv

/-- A finite family of parallel lines is an allowed restriction. -/
theorem isSwitchRayRestriction_of_finite_heights (p V : ℂ) {H : Set ℝ} (hH : H.Finite) :
    IsSwitchRayRestriction {z : ℂ | ((z - p) / V).im ∈ H} := by
  have hheight_cont : Continuous (fun z : ℂ ↦ ((z - p) / V).im) :=
    continuous_im.comp ((continuous_id.sub continuous_const).div_const V)
  obtain ⟨ε, hε, hclose⟩ := exists_translation_radius_of_finite_heights p V hH
  refine ⟨hH.isClosed.preimage hheight_cont, ε, hε, ?_⟩
  rintro v hv ⟨z, hz, hzv⟩ w hw
  change ((w - p) / V).im ∈ H at hw
  change ((w + v - p) / V).im ∈ H
  rw [translated_height, hclose hv hz hzv, add_zero]
  exact hw

variable {n : ℕ} {r : ℝ} {p : ℂ} {S : Set ℂ} {order : LinearOrder ℂ}
  {a c b d e f : ℕ → ℂ}

/-- Limits stay inside a closed restriction on the pulled-back centres. -/
theorem IsSwitchRayLimit.mem_allowed (hl : IsSwitchRayLimit a c b d)
    (hS : IsClosed S) (ha : ∀ i, a i ∈ S) (i : ℕ) : b i ∈ S := by
  exact closure_minimal (image_subset_iff.mpr fun j _ ↦ ha j) hS
    (hl.closure_subset continuous_fst 0 (subset_closure (mem_range_self i)))

/-- A competing block transfers if each translated centre is allowed and is either
strictly active or already visited by the comparison block. -/
private theorem IsPreferredSwitchRay.exists_translated_competitor
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    {w : ℂ} {i j m k : ℕ} (hallowed : ∀ l ≤ k, e (j + l) + w ∈ S)
    (hactive : ∀ l ≤ k, dist p (e (j + l) + w) < r ∨
      ∃ t ≤ m, e (j + l) + w = b (i + t)) :
    ∃ q : ℕ, ∃ v : ℂ,
      (∀ l ≤ m, a (q + l) = b (i + l) + v ∧ c (q + l) = d (i + l)) ∧
      ∀ l ≤ k, e (j + l) + w + v ∈ S ∧ dist p (e (j + l) + w + v) ≤ r := by
  let T : Set ℕ := {l | l ≤ k ∧ dist p (e (j + l) + w) < r}
  have hT : T.Finite := (finite_Iic k).subset fun _ hl ↦ hl.1
  have hopen (l : ℕ) : IsOpen {v : ℂ | dist p (e (j + l) + w + v) < r} :=
    isOpen_lt (continuous_const.dist (continuous_const.add continuous_id)) continuous_const
  have hnear : ∀ᶠ v : ℂ in 𝓝 0, ∀ l ∈ T, dist p (e (j + l) + w + v) < r :=
    hT.eventually_all.mpr fun l hl ↦ (hopen l).mem_nhds (by simpa using hl.2)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨δ, hδ, htranslate⟩ := hS.exists_translation_radius
  obtain ⟨q, -, v, hv, hblock⟩ :=
    hb.exists_block hn h.toIsSwitchRay i m 0 (lt_min hδ hε)
  have hSv : ∀ w ∈ S, w + v ∈ S :=
    htranslate v (hv.trans_le (min_le_left _ _))
      ⟨b i, hb.mem_allowed hS.isClosed h.mem_allowed i, by
        have hq : a q = b i + v := by simpa only [Nat.add_zero] using (hblock 0 (Nat.zero_le m)).1
        exact hq ▸ h.mem_allowed q⟩
  refine ⟨q, v, hblock, fun l hl ↦ ⟨hSv _ (hallowed l hl), ?_⟩⟩
  rcases hactive l hl with hlt | ⟨t, ht, he⟩
  · exact (hnear (by simpa only [dist_zero_right] using hv.trans_le (min_le_right _ _))
      l ⟨hl, hlt⟩).le
  · rw [he, ← (hblock t ht).1]
    exact h.active _

/-- One translated competitor suffices for comparisons after every shared state. -/
private theorem IsPreferredSwitchRay.compare_suffixes
    (h : IsPreferredSwitchRay n r p S order a c) (he : IsSwitchRay n r p e f)
    {w : ℂ} {i j m k : ℕ}
    (hend : (b (i + m), d (i + m)) = (e (j + k) + w, f (j + k)))
    (hcopy : ∃ q : ℕ, ∃ v : ℂ,
      (∀ l ≤ m, a (q + l) = b (i + l) + v ∧ c (q + l) = d (i + l)) ∧
      ∀ l ≤ k, e (j + l) + w + v ∈ S ∧ dist p (e (j + l) + w + v) ≤ r) :
    ∀ l ≤ m, l ≤ k → (b (i + l), d (i + l)) = (e (j + l) + w, f (j + l)) →
      m ≤ k ∧ (m = k → l < m →
        order.le (b (i + (l + 1)) - b (i + l)) (e (j + (l + 1)) - e (j + l))) := by
  obtain ⟨q, v, hblock, hvertex⟩ := hcopy
  let z (t : ℕ) : ℂ × ℂ := (e (j + t) + w + v, f (j + t))
  have hz (t : ℕ) (ht : t ≤ k) :
      (z t).1 ∈ S ∧ dist p (z t).1 ≤ r ∧ (z t).2 ∈ CosetWalk.DiskCenter :=
    ⟨(hvertex t ht).1, (hvertex t ht).2, he.center _⟩
  have hmatch (l t : ℕ) (hl : l ≤ m)
      (hlt : (b (i + l), d (i + l)) = (e (j + t) + w, f (j + t))) :
      z t = (a (q + l), c (q + l)) := by
    obtain ⟨ha, hc⟩ := Prod.mk.inj hlt
    simpa only [z, ← ha, ← hc] using (Prod.ext (hblock l hl).1 (hblock l hl).2).symm
  intro l hlm hlk hl
  let y (t : ℕ) := z (l + t)
  have hy (t : ℕ) (ht : t < k - l) : SwitchWalk.restrictedAdj n r p S (y t) (y (t + 1)) := by
    refine ⟨hz (l + t) (by omega), hz (l + (t + 1)) (by omega), ?_⟩
    simpa only [y, z, Nat.add_assoc, add_sub_add_right_eq_sub] using he.step (j + (l + t))
  have hy₀ : y 0 = (a (q + l), c (q + l)) := by
    simpa only [y, Nat.add_zero] using hmatch l l hlm hl
  have hyend : y (k - l) = (a (q + l + (m - l)), c (q + l + (m - l))) := by
    simpa only [y, show l + (k - l) = k by omega, show q + l + (m - l) = q + m by omega] using
      hmatch m k le_rfl hend
  have hp := h.preferred (q + l) (m - l) (k - l) y hy hy₀ hyend
  refine ⟨by omega, fun hmk hlt ↦ ?_⟩
  have hdisp := hp.2 (by omega) (by omega)
  rw [show q + l + 1 = q + (l + 1) by omega,
    (hblock (l + 1) (by omega)).1, (hblock l hlm).1] at hdisp
  simpa only [y, z, Nat.add_zero, add_sub_add_right_eq_sub] using hdisp

/-- Boundary centres of a competing limit block may match the first block at any index. -/
private theorem IsPreferredSwitchRay.exists_translated_competitor_of_boundary_subset
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) {i j m k : ℕ}
    (hboundary : ∀ l ≤ k, dist p (e (j + l)) = r → ∃ t ≤ m, e (j + l) = b (i + t)) :
    ∃ q : ℕ, ∃ v : ℂ,
      (∀ l ≤ m, a (q + l) = b (i + l) + v ∧ c (q + l) = d (i + l)) ∧
      ∀ l ≤ k, e (j + l) + 0 + v ∈ S ∧ dist p (e (j + l) + 0 + v) ≤ r := by
  refine h.exists_translated_competitor hn hS hb
    (fun l _ ↦ by simpa only [add_zero] using he.mem_allowed hS.isClosed h.mem_allowed (j + l))
    (fun l hl ↦ ?_)
  rw [add_zero]
  have hle := (he.isSwitchRay hn h.toIsSwitchRay).active (j + l)
  exact (lt_or_eq_of_le hle).imp id (hboundary l hl)

/-- A competing limiting block with the same endpoints and no new boundary centres is at
least as long. At equal positive length its first displacement is at least as large. -/
theorem IsPreferredSwitchRay.le_length_of_rejoin
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) {i j m k : ℕ}
    (hstart : (b i, d i) = (e j, f j)) (hend : (b (i + m), d (i + m)) = (e (j + k), f (j + k)))
    (hboundary : ∀ l ≤ k, dist p (e (j + l)) = r → ∃ t ≤ m, e (j + l) = b (i + t)) :
    m ≤ k ∧ (m = k → 0 < m → order.le (b (i + 1) - b i) (e (j + 1) - e j)) := by
  have h₀ : (b (i + 0), d (i + 0)) = (e (j + 0) + 0, f (j + 0)) := by
    simpa only [Nat.add_zero, add_zero] using hstart
  have hend' : (b (i + m), d (i + m)) = (e (j + k) + 0, f (j + k)) := by
    simpa only [add_zero] using hend
  simpa only [Nat.add_zero, Nat.zero_add] using
    h.compare_suffixes (he.isSwitchRay hn h.toIsSwitchRay) hend'
      (h.exists_translated_competitor_of_boundary_subset hn hS hb he hboundary)
      0 (Nat.zero_le m) (Nat.zero_le k) h₀

private theorem symm_aligned_state {x y c d w : ℂ}
    (h : (x, c) = (y + w, d)) : (y, d) = (x + -w, c) := by
  obtain ⟨hx, hc⟩ := Prod.mk.inj h
  exact Prod.ext (by linear_combination -hx) hc.symm

/-- Two admissible translated competitors uniquely determine their common block. -/
theorem IsPreferredSwitchRay.eq_of_aligned_competitors
    (h : IsPreferredSwitchRay n r p S order a c) (hb : IsSwitchRay n r p b d)
    (he : IsSwitchRay n r p e f) {w : ℂ} {i j m k : ℕ}
    (hstart : (b i, d i) = (e j + w, f j))
    (hend : (b (i + m), d (i + m)) = (e (j + k) + w, f (j + k)))
    (hbe : ∃ q : ℕ, ∃ v : ℂ,
      (∀ l ≤ m, a (q + l) = b (i + l) + v ∧ c (q + l) = d (i + l)) ∧
      ∀ l ≤ k, e (j + l) + w + v ∈ S ∧ dist p (e (j + l) + w + v) ≤ r)
    (heb : ∃ q : ℕ, ∃ v : ℂ,
      (∀ l ≤ k, a (q + l) = e (j + l) + v ∧ c (q + l) = f (j + l)) ∧
      ∀ l ≤ m, b (i + l) + -w + v ∈ S ∧ dist p (b (i + l) + -w + v) ≤ r) :
    m = k ∧ ∀ l ≤ m, (b (i + l), d (i + l)) = (e (j + l) + w, f (j + l)) := by
  let _ : LinearOrder ℂ := order
  have hforward := h.compare_suffixes he hend hbe
  have hback := h.compare_suffixes hb (symm_aligned_state hend) heb
  have h₀ : (b (i + 0), d (i + 0)) = (e (j + 0) + w, f (j + 0)) := by simpa using hstart
  have hmk := le_antisymm (hforward 0 (Nat.zero_le _) (Nat.zero_le _) h₀).1
    (hback 0 (Nat.zero_le _) (Nat.zero_le _) (symm_aligned_state h₀)).1
  refine ⟨hmk, fun l hl ↦ ?_⟩
  induction l with
  | zero => exact h₀
  | succ l ih =>
    have hlm : l < m := hl
    have hlk : l < k := hmk ▸ hlm
    have hstate := ih hlm.le
    have hstep := le_antisymm ((hforward l hlm.le hlk.le hstate).2 hmk hlm)
      ((hback l hlk.le hlm.le (symm_aligned_state hstate)).2 hmk.symm hlk)
    obtain ⟨hcenter, hlabel⟩ := Prod.mk.inj hstate
    have hd := hb.center_succ (i + l)
    have hf := he.center_succ (j + l)
    rw [Nat.add_assoc] at hd hf
    exact Prod.ext (by linear_combination hstep + hcenter)
      (hd.trans ((congrArg Neg.neg hlabel).trans hf.symm))

/-- Limiting blocks whose endpoints align under translation agree if each block, moved
to the other start, is strictly active and lies in the allowed set. -/
theorem IsPreferredSwitchRay.eq_of_aligned_strict_blocks
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) {w : ℂ} {i j m k : ℕ}
    (hstart : (b i, d i) = (e j + w, f j))
    (hend : (b (i + m), d (i + m)) = (e (j + k) + w, f (j + k)))
    (hbe : ∀ l ≤ k, e (j + l) + w ∈ S ∧ dist p (e (j + l) + w) < r)
    (heb : ∀ l ≤ m, b (i + l) + -w ∈ S ∧ dist p (b (i + l) + -w) < r) :
    m = k ∧ ∀ l ≤ m, (b (i + l), d (i + l)) = (e (j + l) + w, f (j + l)) :=
  h.eq_of_aligned_competitors (hb.isSwitchRay hn h.toIsSwitchRay)
    (he.isSwitchRay hn h.toIsSwitchRay) hstart hend
    (h.exists_translated_competitor hn hS hb (fun l hl ↦ (hbe l hl).1)
      (fun l hl ↦ Or.inl (hbe l hl).2))
    (h.exists_translated_competitor hn hS he (fun l hl ↦ (heb l hl).1)
      (fun l hl ↦ Or.inl (heb l hl).2))

/-- Two limiting blocks with the same endpoints and the same set of boundary centres
have the same length and agree at every state. The boundary centres may initially be
matched without regard to their physical labels. -/
theorem IsPreferredSwitchRay.eq_of_rejoin_of_boundary_eq
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) {i j m k : ℕ}
    (hstart : (b i, d i) = (e j, f j)) (hend : (b (i + m), d (i + m)) = (e (j + k), f (j + k)))
    (hbe : ∀ l ≤ k, dist p (e (j + l)) = r → ∃ t ≤ m, e (j + l) = b (i + t))
    (heb : ∀ l ≤ m, dist p (b (i + l)) = r → ∃ t ≤ k, b (i + l) = e (j + t)) :
    m = k ∧ ∀ l ≤ m, (b (i + l), d (i + l)) = (e (j + l), f (j + l)) := by
  have hstart' : (b i, d i) = (e j + 0, f j) := by simpa only [add_zero] using hstart
  have hend' : (b (i + m), d (i + m)) = (e (j + k) + 0, f (j + k)) := by
    simpa only [add_zero] using hend
  have hbe' := h.exists_translated_competitor_of_boundary_subset hn hS hb he hbe
  have heb' := h.exists_translated_competitor_of_boundary_subset hn hS he hb heb
  simpa only [add_zero] using h.eq_of_aligned_competitors
    (hb.isSwitchRay hn h.toIsSwitchRay) (he.isSwitchRay hn h.toIsSwitchRay) hstart' hend'
    hbe' (by simpa only [neg_zero] using heb')

/-- If two distinct forward steps lead to the same labelled state, one branch hits the
boundary strictly between the fork and the rejoin. -/
theorem IsPreferredSwitchRay.exists_boundary_of_rejoin
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) (hb : IsSwitchRayLimit a c b d)
    (he : IsSwitchRayLimit a c e f) {m k : ℕ} (hm : 0 < m)
    (hstart : (b 0, d 0) = (e 0, f 0)) (hne : b 1 ≠ e 1)
    (hend : (b m, d m) = (e k, f k)) :
    (∃ j ∈ Ioo 0 m, dist p (b j) = r) ∨ (∃ j ∈ Ioo 0 k, dist p (e j) = r) := by
  by_contra! hnoboundary
  have hsubset {x z : ℕ → ℂ} {s t : ℕ} (h₀ : x 0 = z 0) (h₁ : x s = z t)
      (hno : ∀ l ∈ Ioo 0 s, dist p (x l) ≠ r) :
      ∀ l ≤ s, dist p (x l) = r → ∃ q ≤ t, x l = z q := by
    intro l hl hr
    by_cases hzero : l = 0
    · exact ⟨0, Nat.zero_le _, hzero ▸ h₀⟩
    by_cases hlast : l = s
    · exact ⟨t, le_rfl, hlast ▸ h₁⟩
    exact (hno l ⟨by omega, lt_of_le_of_ne hl hlast⟩ hr).elim
  obtain ⟨hstart', -⟩ := Prod.mk.inj hstart
  obtain ⟨hend', -⟩ := Prod.mk.inj hend
  have hbe : ∀ l ≤ k, dist p (e (0 + l)) = r → ∃ t ≤ m, e (0 + l) = b (0 + t) := by
    simpa only [Nat.zero_add] using hsubset hstart'.symm hend'.symm hnoboundary.2
  have heb : ∀ l ≤ m, dist p (b (0 + l)) = r → ∃ t ≤ k, b (0 + l) = e (0 + t) := by
    simpa only [Nat.zero_add] using hsubset hstart' hend' hnoboundary.1
  have hend₀ : (b (0 + m), d (0 + m)) = (e (0 + k), f (0 + k)) := by simpa using hend
  have hsame := (h.eq_of_rejoin_of_boundary_eq hn hS hb he hstart hend₀ hbe heb).2 1 hm
  exact hne (by simpa only [Nat.zero_add] using congrArg Prod.fst hsame)

/-- A two-sided limiting fork of a preferred ray. Its forward tails are disjoint as
labelled states, or one branch hits the boundary strictly before a forward rejoin. -/
theorem IsPreferredSwitchRay.exists_two_sided_fork
    (h : IsPreferredSwitchRay n r p S order a c) (hn : n ≠ 0)
    (hS : IsSwitchRayRestriction S) :
    ∃ b d e : ℤ → ℂ,
      (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ b (j + i)) (fun i ↦ d (j + i)) ∧
        IsSwitchRayLimit a c (fun i ↦ e (j + i)) (fun i ↦ d (j + i))) ∧
      (∀ j ≤ 0, b j = e j) ∧ b 1 ≠ e 1 ∧
      (Disjoint (range fun i : ℕ ↦ (b (i + 1), d (i + 1)))
        (range fun i : ℕ ↦ (e (i + 1), d (i + 1))) ∨
        ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ (b m, d m) = (e k, d k) ∧
          ((∃ j ∈ Ioo 0 m, dist p (b j) = r) ∨ (∃ j ∈ Ioo 0 k, dist p (e j) = r))) := by
  obtain ⟨b, d, e, hlim, hpast, hnext⟩ := h.toIsSwitchRay.exists_two_sided_fork hn
  refine ⟨b, d, e, hlim, hpast, hnext, ?_⟩
  by_cases hd : Disjoint (range fun i : ℕ ↦ (b (i + 1), d (i + 1)))
      (range fun i : ℕ ↦ (e (i + 1), d (i + 1)))
  · exact Or.inl hd
  obtain ⟨z, ⟨i, hi⟩, k, hk⟩ := Set.not_disjoint_iff.mp hd
  have hrejoin : (b ((i + 1 : ℕ) : ℤ), d ((i + 1 : ℕ) : ℤ)) =
      (e ((k + 1 : ℕ) : ℤ), d ((k + 1 : ℕ) : ℤ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hi.trans hk.symm
  have ⟨hb, he⟩ := hlim 0
  simp only [zero_add] at hb he
  have hstart : (b (0 : ℤ), d (0 : ℤ)) = (e (0 : ℤ), d (0 : ℤ)) :=
    Prod.ext (hpast 0 le_rfl) rfl
  exact Or.inr ⟨i + 1, k + 1, Nat.succ_pos _, Nat.succ_pos _, hrejoin,
    h.exists_boundary_of_rejoin hn hS hb he (Nat.succ_pos _)
      hstart hnext hrejoin⟩

end TDCSG.CriticalRadius
