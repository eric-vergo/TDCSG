/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairGeneralFrame
public import TDCSG.Walls.PairGeneralShift
public import TDCSG.Walls.PermutationKLDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Suborbits with interior in their closures

For sufficiently large radius and admissible equal orders, the stabilizer of
one point moves every other point of the closed union densely in some open
ball. At order ten the same conclusion holds already at radius forty.
These infinite suborbits obstruct exact correction of permutation errors on
one register, including codes with infinite support.
-/

public section

open Set Metric Equiv TDCSG.Family TDCSG.Supercritical
open scoped Topology

namespace TDCSG.Supercritical.PairFrame

variable {n : ℕ} {r : ℝ} {p q b : ℂ}

/-- Returning the second output to its input can be done by a plane
isometry on some subball, even if the entire inverse word is discontinuous. -/
theorem interior_suborbit_of_fibre
    (h : (interior (closure {x : ℂ | ∃ g : GG n n r r, g.val q = b ∧ g.val p = x})).Nonempty) :
    (interior (closure {x : ℂ | ∃ g : GG n n r r, g.val q = q ∧ g.val p = x})).Nonempty := by
  let F := {x : ℂ | ∃ g : GG n n r r, g.val q = b ∧ g.val p = x}
  obtain ⟨x, hx⟩ := h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨_, ⟨f, hf, -⟩, -⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure F from interior_subset hx) 1 one_pos
  obtain ⟨y, δ, hδ, hy, e, he⟩ := FiniteErrors.exists_isometric_subball f⁻¹ hε
  have hop := e.toHomeomorph.isOpenMap (ball y δ) isOpen_ball
  refine ⟨e y, interior_maximal ?_ hop ⟨y, mem_ball_self hδ, rfl⟩⟩
  have hc : ball y δ ⊆ closure (ball y δ ∩ F) :=
    fun _ hz ↦ isOpen_ball.inter_closure ⟨hz, hsub (hy hz)⟩
  refine (image_mono hc).trans ((image_closure_subset_closure_image e.continuous).trans
    (closure_mono ?_))
  rintro _ ⟨_, ⟨hz, g, hg, rfl⟩, rfl⟩
  refine ⟨f⁻¹ * g, ?_, he hz⟩
  change f.val.symm (g.val q) = q
  rw [hg, ← hf, Equiv.symm_apply_apply]

/-- At order ten this uses the shorter construction with two half turns. -/
theorem interior_suborbit_ten (hr : 40 ≤ r) (hp : p ∈ closedUnion r)
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    (interior (closure {x : ℂ | ∃ g : GG 10 10 r r, g.val q = q ∧ g.val p = x})).Nonempty := by
  obtain ⟨_, h⟩ := interior_fibre_ten hr hp hq hne
  exact interior_suborbit_of_fibre h

private theorem affine_fibre {T S : Set ℂ} {a c : ℂ} (hT : IsOpen T) (h₀ : (0 : ℂ) ∈ T)
    (hS : T ⊆ closure S) (hc : c ≠ 0)
    (h : ∀ t ∈ T ∩ S, ∃ g : GG n n r r, g.val q = b ∧ g.val p = a + c * t) :
    (interior (closure {x : ℂ | ∃ g : GG n n r r, g.val q = b ∧ g.val p = x})).Nonempty := by
  let f : ℂ → ℂ := fun t ↦ a + c * t
  have hop : IsOpenMap f := (isOpenMap_add_left a).comp (Homeomorph.mulLeft₀ _ hc).isOpenMap
  refine ⟨f 0, interior_maximal ?_ (hop T hT) ⟨0, h₀, rfl⟩⟩
  have hd : T ⊆ closure (T ∩ S) := fun _ ht ↦ hT.inter_closure ⟨ht, hS ht⟩
  refine (image_mono hd).trans
    ((image_closure_subset_closure_image (show Continuous f by unfold f; fun_prop)).trans
      (closure_mono ?_))
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- A local family of split motions with distinct slopes gives suborbit
interior. The split words themselves are allowed to vary with the perturbation. -/
theorem interior_suborbit_of_split (hn : Admissible n n) {g : GG n n r r}
    {m v u w ζ X Z : ℂ} (hgp : g.val p = m + v) (hgq : g.val q = m - v)
    (hR : superRadius n n < r - ‖v‖) (hm : m ∈ closedUnion (r - ‖v‖))
    (hu : u ^ n = 1) (hζ : ζ ^ n = 1) (hζ' : ζ ≠ 1) (hw : ‖w - 1‖ < r - ‖v‖)
    (hsplit : ∀ᶠ t in 𝓝 (0 : ℂ), ‖X + t‖ < r - (superRadius n n + 1) ∧
      ‖Z + ζ * t‖ < r - (superRadius n n + 1) ∧
      ∃ l : GG n n r r, l.val (w + t + u * v) = X + t ∧ l.val (w + t - u * v) = Z + ζ * t) :
    (interior (closure {x : ℂ | ∃ f : GG n n r r, f.val q = q ∧ f.val p = x})).Nonempty := by
  let S := {t : ℂ | w + t ∈ frameEndpoints n (r - ‖v‖) m u}
  have hS : closure S ∈ 𝓝 (0 : ℂ) := perturbation_nhds hn hR hm hu hw
  obtain ⟨T, hT, ho, h₀⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hS (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))
      hsplit)
  have hsub : T ⊆ closure S := fun _ ht ↦ (hT ht).1.1
  have hsmall (t : ℂ) (ht : t ∈ T) : ‖t‖ < 1 / 2 :=
    mem_ball_zero_iff.mp (hT ht).1.2
  obtain ⟨t₀, ⟨ht₀, hs₀⟩, -⟩ := Metric.mem_closure_iff.mp
    (ho.inter_closure (show (0 : ℂ) ∈ T ∩ closure S from ⟨h₀, hsub h₀⟩)) 1 one_pos
  refine interior_suborbit_of_fibre (b := Z + ζ * t₀)
    (affine_fibre (a := X + ζ * t₀) ho h₀ hsub (sub_ne_zero.mpr hζ'.symm) ?_)
  rintro t ⟨ht, hs⟩
  obtain ⟨hX, hZ, l, hlp, hlq⟩ := (hT ht).2
  obtain ⟨f, hfp, hfq⟩ := move_endpoints (by linarith [hn.left_le] : n ≠ 0) hs
  have hb : ‖t₀ - t‖ ≤ 1 :=
    (norm_sub_le _ _).trans (by linarith [hsmall t₀ ht₀, hsmall t ht])
  obtain ⟨e, he⟩ := correct_difference hn hζ hs hs₀ hb r
  refine ⟨e * l * f * g, ?_, ?_⟩
  · change e.val (l.val (f.val (g.val q))) = _
    rw [hgq, hfq, hlq, he _ hZ.le]
    ring
  · change e.val (l.val (f.val (g.val p))) = _
    rw [hgp, hfp, hlp, he _ hX.le]
    ring

/-- For all admissible equal orders at sufficiently large radius, each
point stabilizer has a suborbit with interior in its closure through every
other point of the closed union. -/
theorem interior_suborbit_of_large_radius (hn : Admissible n n)
    (hr : 100 * ((⌈4 * (superRadius n n + 10)⌉₊ : ℝ) + 1) ≤ r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    (interior (closure {x : ℂ | ∃ g : GG n n r r, g.val q = q ∧ g.val p = x})).Nonempty := by
  have hb := Nat.le_ceil (4 * (superRadius n n + 10))
  have ht := two_le_superRadius hn
  have hlarge : superRadius n n < r := by linarith
  obtain ⟨g, m, v, hgp, hgq, hm, hv, hd⟩ :=
    init_of_dense hn.left_le (by linarith) hp ((allDense_of_superRadius_lt hn hlarge).2 q hq) hne
  obtain ⟨u, w, ζ, X, Z, hu, hζ, hζ', hw, hsplit⟩ :=
    exists_pair_general hn hr (norm_pos_iff.mp hv) hd
  exact interior_suborbit_of_split hn hgp hgq (by linarith) hm hu hζ hζ' hw hsplit

/-- In particular all these off-diagonal suborbits are infinite. -/
theorem infinite_suborbit_of_large_radius (hn : Admissible n n)
    (hr : 100 * ((⌈4 * (superRadius n n + 10)⌉₊ : ℝ) + 1) ≤ r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    {x : ℂ | ∃ g : GG n n r r, g.val q = q ∧ g.val p = x}.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := interior_suborbit_of_large_radius hn hr hp hq hne
  rw [hfin.isClosed.closure_eq] at hx
  exact infinite_of_mem_nhds x (mem_interior_iff_mem_nhds.mp hx) hfin

open Complex in
private theorem contraction_bound (h : 7 ≤ n) : ‖1 - contraction n‖ ≤ 0.9 := by
  rw [contraction, ite_eq_right (by omega), norm_sub_rev,
    show -(2 * Real.pi * I / n) = I * ((-(2 * Real.pi / n) : ℝ) : ℂ) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  linarith [Real.pi_lt_d2, show (7 : ℝ) ≤ n by exact_mod_cast h]

/-- One bound for the large-radius hypothesis, independent of the equal order. -/
theorem uniform_radius (hn : Admissible n n) :
    100 * ((⌈4 * (superRadius n n + 10)⌉₊ : ℝ) + 1) ≤ 47700 := by
  have ht : superRadius n n ≤ 109 := by
    have hl := hn.lcm
    rw [Nat.lcm_self] at hl
    rcases hl with rfl | hl
    · rw [superRadius_five]
      have hs := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr
        (show 4 - Real.sqrt 5 < 2 ^ 2 by linarith [show 0 < Real.sqrt 5 by positivity])
      linarith
    refine (superRadius_le_upperBound hn).trans ?_
    rw [upperBound, Nat.lcm_self]
    have hc := contraction_bound hl
    have hd : 0 < 1 - ‖1 - contraction n‖ := by linarith
    linarith [(div_le_iff₀ hd).mpr (show (8 : ℝ) ≤ 80 * (1 - ‖1 - contraction n‖) by linarith)]
  have hk : ⌈4 * (superRadius n n + 10)⌉₊ ≤ 476 :=
    Nat.ceil_le.mpr (by push_cast; linarith)
  linarith [show (⌈4 * (superRadius n n + 10)⌉₊ : ℝ) ≤ 476 by exact_mod_cast hk]

theorem interior_suborbit_uniform (hn : Admissible n n) (hr : 47700 ≤ r)
    (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    (interior (closure {x : ℂ | ∃ g : GG n n r r, g.val q = q ∧ g.val p = x})).Nonempty :=
  interior_suborbit_of_large_radius hn ((uniform_radius hn).trans hr) hp hq hne

end TDCSG.Supercritical.PairFrame

namespace TDCSG.PermutationKL

variable {n : ℕ} {r : ℝ}

/-- The phase-free Knill–Laflamme equations on a single register fail for
any two or more columns, including those with infinite support. -/
theorem not_kl_of_large_radius {ι : Type*} [Nontrivial ι] {C : ι → SpinKL.Site}
    (hn : Admissible n n) (hr : 100 * ((⌈4 * (superRadius n n + 10)⌉₊ : ℝ) + 1) ≤ r)
    (hs : SpinKL.Supported (closedUnion r) C) : ¬ KL (GG n n r r) C :=
  not_kl_of_infinite_suborbits hs fun _ hq _ hp ↦
    PairFrame.infinite_suborbit_of_large_radius hn hr hp hq

theorem not_existsCode_of_large_radius (ι : Type*) [Nontrivial ι] (hn : Admissible n n)
    (hr : 100 * ((⌈4 * (superRadius n n + 10)⌉₊ : ℝ) + 1) ≤ r) :
    ¬ ExistsCode ι n n r := by
  rintro ⟨_, hs, h⟩
  exact not_kl_of_large_radius hn hr hs h

/-- A single sufficient radius works for all admissible equal orders. -/
theorem not_existsCode_uniform (ι : Type*) [Nontrivial ι] (hn : Admissible n n) (hr : 47700 ≤ r) :
    ¬ ExistsCode ι n n r :=
  not_existsCode_of_large_radius ι hn ((PairFrame.uniform_radius hn).trans hr)

end TDCSG.PermutationKL
