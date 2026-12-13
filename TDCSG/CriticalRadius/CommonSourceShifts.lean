/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetWalk
public import TDCSG.CriticalRadius.ShortHeightTile
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TDCSG.CriticalRadius.SourceBridges
import TDCSG.ForMathlib.SmallSubgroup

/-!
# Common source shifts for bounded transverse walks

An infinite switch walk in finitely many cosets with bounded transverse offsets gives
three tile shifts usable from a common finite source set. A single finite vertex pool
works for all phases translated by the tile sides with coefficients in `[0, 2]`.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- A bounded sequence of lifts with unbounded heights yields differences of arbitrarily
small norm and arbitrarily large positive height. -/
private theorem exists_small_norm_of_bounded_unbounded_height {H : AddSubgroup ℂ} {E : Type}
    [NormedAddCommGroup E] [ProperSpace E] (h : H →+ ℤ) (F : H →+ E) (z : ℕ → H)
    (hbounded : Bornology.IsBounded (range fun i ↦ F (z i)))
    (hunbounded : ¬ BddAbove (range fun i ↦ h (z i))) :
    ∀ ε > 0, ∀ L : ℤ, ∃ g : H, L ≤ h g ∧ ‖F g‖ < ε := by
  intro ε hε L
  classical
  obtain ⟨T, hT, hTfin, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hbounded.isCompact_closure hε
  have hrep (t : T) : ∃ i, F (z i) = (t : E) := hT t.property
  choose i hi using hrep
  let : Fintype T := hTfin.fintype
  -- Fix one lift from each ball before choosing a lift of sufficiently large height.
  obtain ⟨M, hM⟩ := (finite_range (fun t : T ↦ h (z (i t)))).bddAbove
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.1 hunbounded (M + L)
  change M + L < h (z j) at hj
  obtain ⟨t, ht, hd⟩ := mem_iUnion₂.1 (hcover (mem_range_self j))
  let u : T := ⟨t, ht⟩
  have hle : h (z (i u)) ≤ M := hM (mem_range_self u)
  refine ⟨z j - z (i u), ?_, ?_⟩
  · rw [map_sub]
    omega
  · simpa only [map_sub, ← dist_eq_norm, hi u] using (mem_ball.1 hd :
      dist (F (z j)) (u : E) < ε)

open CosetWalk in
/-- A bounded-transverse switch walk gives short tile shifts that can be realized by
paths from a common finite source set through a fixed finite pool. The paths are
active in the plane at the phase displaced by any pair of tile coefficients in
`[0, 2]`. -/
theorem exists_common_source_shifts_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {r : ℝ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ DiskCenter) (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ (G : StripGraph (Vertex A H) (ℂ × (Fin k → ℝ))) (x : ℂ)
      (S C : Set (Vertex A H)) (v w d : H),
      G.Adj = Adj n ∧ S.Nonempty ∧ S.Finite ∧ C.Finite ∧ S ⊆ C ∧
      (∃ (h' : H →+ ℤ) (F : H →+ (ℂ × (Fin k → ℝ))) (ε : ℝ),
        ShortHeightTile h' F ε G.step v w d) ∧
      ∀ α ∈ Icc (0 : ℝ) 2, ∀ β ∈ Icc (0 : ℝ) 2, ∀ u ∈ S, ∀ g ∈ ({-v, -w, d} : Set H),
        ∃ u' ∈ S,
          G.Path (fun i ↦ i ∈ C ∧ dist (x - (α • (v : ℂ) + β • (w : ℂ))) (center i) ≤ r)
            u (u'.1, u'.2.1 + g, u'.2.2) := by
  classical
  have hr : 0 < r := by
    refine lt_of_not_ge fun hr ↦ hinf ((finite_singleton p).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_singleton_iff.2 (dist_le_zero.1 ((hactive i).trans hr)).symm
  let t := r / (max B 0 + 1)
  have hdpos : 0 < max B 0 + 1 :=
    add_pos_of_nonneg_of_pos (le_max_right B 0) zero_lt_one
  have ht : 0 < t := div_pos hr hdpos
  have htB : t * B < r := calc
    t * B ≤ t * max B 0 := mul_le_mul_of_nonneg_left (le_max_left ..) ht.le
    _ < t * (max B 0 + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht
    _ = r := div_mul_cancel₀ r hdpos.ne'
  let E := ℂ × (Fin k → ℝ)
  let : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (ℂ × (Fin k → ℝ)))
  let F : H →+ E := H.subtype.prod ((AddMonoidHom.smul t).comp w)
  let e (b : ℂ) : E := (b, 0)
  have hproper' (L : ℤ) (R : ℝ) : {z : H | |h z| ≤ L ∧ ‖F z‖ ≤ R}.Finite := by
    refine (hproper L (max R (R / t))).subset ?_
    rintro z ⟨hz, hRz⟩
    change max ‖(z : ℂ)‖ ‖t • w z‖ ≤ R at hRz
    obtain ⟨hc, hw⟩ := max_le_iff.1 hRz
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm] at hw
    exact ⟨hz, hc.trans (le_max_left ..), ((le_div_iff₀ ht).2 hw).trans (le_max_right ..)⟩
  choose b hb z hz hzb using hcoset
  let u (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hu (i : ℕ) : center (u i) = a i := (hz i).symm
  have huinf : (range u).Infinite := fun hfin ↦
    hinf (by simpa only [← range_comp', hu] using hfin.image center)
  have hstep' (i : ℕ) : Adj n (u i) (u (i + 1)) := by
    simpa only [Adj, hu] using hstep i
  have hactive' (i : ℕ) : dist (p, 0) (e (u i).1 + F (u i).2.1) ≤ r := by
    change max (dist p (center (u i))) (dist 0 (0 + t • w (z i))) ≤ r
    rw [hu, zero_add, dist_zero_left, norm_smul, Real.norm_of_nonneg ht.le, max_le_iff]
    exact ⟨hactive i, ((mul_le_mul_of_nonneg_left (hzb i) ht.le).trans_lt htB).le⟩
  obtain ⟨h', hproper'', hunbounded⟩ :=
    exists_height_of_infinite_active_walk hn A h e F hproper' u huinf hactive'
  let G := stripGraphOf hn A h' e F hproper''
  let T (g : H) : G.Translation := translationOf hn A h' e F hproper'' g
  have hreach := G.reachesUnbounded_of_walk u hactive' hstep' hunbounded
  obtain ⟨M, hM⟩ := (A.finite_toSet.image fun b : ℂ ↦ ‖b‖).bddAbove
  have hbounded : Bornology.IsBounded (range fun i ↦ F (z i)) := by
    refine (isBounded_closedBall (x := (0 : E)) (r := max (r + ‖p‖ + M) (t * B))).subset ?_
    rintro _ ⟨i, rfl⟩
    apply mem_closedBall_zero_iff.2
    change max ‖(z i : ℂ)‖ ‖t • w (z i)‖ ≤ _
    refine max_le_iff.2 ⟨?_, ?_⟩
    · have hlocal : ‖a i - p‖ ≤ r := by
        rw [← dist_eq_norm, dist_comm]
        exact hactive i
      rw [show (z i : ℂ) = (a i - p) + p - b i by rw [hz i]; abel]
      calc
        ‖a i - p + p - b i‖ ≤ ‖a i - p + p‖ + ‖b i‖ := norm_sub_le _ _
        _ ≤ (‖a i - p‖ + ‖p‖) + ‖b i‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ r + ‖p‖ + M := add_le_add (add_le_add hlocal le_rfl) (hM ⟨b i, hb i, rfl⟩)
        _ ≤ _ := le_max_left ..
    · rw [norm_smul, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (hzb i) ht.le).trans (le_max_right ..)
  have hsmall := exists_small_norm_of_bounded_unbounded_height h' F z hbounded hunbounded
  obtain ⟨W, δ, hδ, hW, hdense⟩ := F.exists_submodule_of_small_norm
  have hT (y : W) (ε : ℝ) (hε : 0 < ε) (L : ℤ) :
      ∃ T : G.Translation, dist T.shift (y : E) < ε ∧ L ≤ T.rise := by
    obtain ⟨g, _, hg⟩ := hdense y y.property (ε / 2) (half_pos hε)
    obtain ⟨j, hj, hjn⟩ := hsmall (ε / 2) (half_pos hε) (L - h' g)
    refine ⟨T (g + j), ?_, ?_⟩
    · change dist (F (g + j)) (y : E) < ε
      rw [map_add, dist_eq_norm, add_sub_right_comm]
      rw [dist_eq_norm] at hg
      exact (norm_add_le _ _).trans_lt (by linarith)
    · change L ≤ h' (g + j)
      rw [map_add]
      omega
  obtain ⟨x, ε, S, hε, hS, hSfin, _, hbridge⟩ :=
    G.exists_finite_source_bridges W hT hreach
  let η := min δ (ε / 6)
  have hη : 0 < η := lt_min hδ (by positivity)
  have hnorm (g : H) : ‖(g : ℂ)‖ ≤ ‖F g‖ := le_max_left ..
  obtain ⟨v, w₀, d, htile⟩ := exists_shortHeightTile h' F hnorm hsmall hη G.step_pos
  have hηδ : η ≤ δ := min_le_left ..
  have hηε : η ≤ ε / 6 := min_le_right ..
  let P (g : H) (C : Set (Vertex A H)) : Prop :=
    C.Finite ∧ S ⊆ C ∧
      ∀ (Z : E), Z ∈ W → ‖Z‖ < ε → ∀ u ∈ S, ∃ u' ∈ S,
        G.Path (fun i ↦ i ∈ C ∧ G.Active (x - Z) r i) u (u'.1, u'.2.1 + g, u'.2.2)
  have hpool (g : H) (hg : G.step ≤ h' g) (hgn : ‖F g‖ < η) : ∃ C, P g C :=
    hbridge (T g) hg (hW g (hgn.trans_le hηδ)) (by
      change ‖F g‖ < ε
      linarith only [hgn, hηε, hε])
  obtain ⟨Cv, hv⟩ := hpool (-v) htile.height_neg_v (by simpa using htile.norm_v_lt)
  obtain ⟨Cw, hw⟩ : ∃ C, P (-w₀) C := by
    rcases htile.height_neg_w with hzero | hw
    · refine ⟨Cv, hv.1, hv.2.1, fun Z hZW hZn u hu ↦ ⟨u, hu, ?_⟩⟩
      obtain ⟨_, _, hp⟩ := hv.2.2 Z hZW hZn u hu
      rw [hzero, neg_zero, add_zero]
      exact .nil hp.source
    · exact hpool (-w₀) hw (by simpa using htile.norm_w_lt)
  obtain ⟨Cd, hd⟩ := hpool d htile.height_d htile.norm_d_lt
  let C := Cv ∪ Cw ∪ Cd
  refine ⟨G, x.1, S, C, v, w₀, d, rfl, hS, hSfin, (hv.1.union hw.1).union hd.1,
    hv.2.1.trans ((subset_union_left).trans subset_union_left), ⟨h', F, η, htile⟩, ?_⟩
  intro α hα β hβ u hu g hg
  let Z := α • F v + β • F w₀
  have hZW : Z ∈ W :=
    W.add_mem (W.smul_mem _ (hW v (htile.norm_v_lt.trans_le hηδ)))
      (W.smul_mem _ (hW w₀ (htile.norm_w_lt.trans_le hηδ)))
  have hZnorm : ‖Z‖ < ε := by
    have hle (a : ℝ) (ha : a ∈ Icc 0 2) (g : H) :
        ‖a • F g‖ ≤ 2 * ‖F g‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha.1]
      exact mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)
    refine (norm_add_le _ _).trans_lt ?_
    linarith only [hle α hα v, hle β hβ w₀, htile.norm_v_lt, htile.norm_w_lt, hηε, hε]
  have hproject (C₀ : Set (Vertex A H)) (hc : C₀ ⊆ C) (hp : P g C₀) :
      ∃ u' ∈ S,
        G.Path (fun i ↦ i ∈ C ∧ dist (x.1 - (α • (v : ℂ) + β • (w₀ : ℂ))) (center i) ≤ r)
          u (u'.1, u'.2.1 + g, u'.2.2) := by
    obtain ⟨u', hu', hpath⟩ := hp.2.2 Z hZW hZnorm u hu
    refine ⟨u', hu', hpath.mono fun i hi ↦ ⟨hc hi.1, ?_⟩⟩
    exact (le_max_left ..).trans hi.2
  rcases mem_insert_iff.1 hg with rfl | hg
  · exact hproject Cv (subset_union_left.trans subset_union_left) hv
  rcases mem_insert_iff.1 hg with rfl | hg
  · exact hproject Cw (subset_union_right.trans subset_union_left) hw
  obtain rfl := mem_singleton_iff.1 hg
  exact hproject Cd subset_union_right hd

end TDCSG.CriticalRadius
