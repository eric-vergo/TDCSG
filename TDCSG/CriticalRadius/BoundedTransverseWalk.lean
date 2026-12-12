/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineWalk
public import TDCSG.CriticalRadius.TransverseWalk
import TDCSG.CriticalRadius.TransverseLineStrip
import TDCSG.CriticalRadius.TransverseReduction

/-!
# Critical-radius algebraicity from a bounded transverse cover

A finite coset cover with bounded auxiliary offsets and a jointly proper integer height
forces the critical radius to be algebraic. The cover can be refined to one whose offset
image is dense jointly in the auxiliary space and either a physical plane or a line.
-/

@[expose] public section

open Complex Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

local notation "O[" n "]" => Algebra.adjoin ℤ ({Letter.factor n Letter.a} : Set ℂ)

open CosetWalk in
private theorem not_movable_of_transverse_line_walk {n : ℕ} (hn : n ≠ 0) {d : ℂ}
    (hd : d ≠ 0) (T : Finset ℂ) {J : AddSubgroup ℂ} (h : J →+ ℤ) {k : ℕ}
    (w : J →+ (Fin k → ℝ)) (B : ℝ) (hT : ∀ b ∈ T, b ∈ twiceRotationRing n)
    (hJ : J ≤ twiceRotationRing n) (him : ∀ z : J, ((z : ℂ) / d).im = 0)
    (hdense : DenseRange (fun z : J ↦ (((z : ℂ) / d).re, w z)))
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : J | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ T, ∃ z : J, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ DiskCenter) (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    ¬ ∃ δ : ℝ, Movable ((fun z : ℂ ↦ z / d) '' (twiceRotationRing n : Set ℂ))
      (p / d).im (criticalRadius n / ‖d‖) δ := by
  classical
  have hr : 0 < criticalRadius n := by
    refine lt_of_not_ge fun hr ↦ hinf ((finite_singleton p).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact mem_singleton_iff.2 (dist_le_zero.1 ((hactive i).trans hr)).symm
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  let r := criticalRadius n / ‖d‖
  have hr' : 0 < r := div_pos hr hdpos
  let _ : Countable J := countable_of_joint_proper h w hproper
  obtain ⟨t, ht, htB, hsep⟩ := exists_pos_smul_lt_avoiding_coordinate_contacts w hr' B
  let q : J →+ ℂ := {
    toFun := fun z ↦ (z : ℂ) / d
    map_zero' := by simp
    map_add' := fun x y ↦ add_div (x : ℂ) (y : ℂ) d }
  let wt : J →+ (Fin k → ℝ) := (AddMonoidHom.smul t).comp w
  let e (b : ℂ) : ℂ × (Fin k → ℝ) := (b / d, 0)
  let g := q.prod wt
  let f := (Complex.reAddGroupHom.comp q).prod wt
  let F := (Homeomorph.refl ℝ).prodCongr (Homeomorph.smulOfNeZero (α := Fin k → ℝ) t ht.ne')
  have hdense' : DenseRange f := F.surjective.denseRange.comp hdense F.continuous
  have hproper' (L : ℤ) (R : ℝ) : {z : J | |h z| ≤ L ∧ ‖g z‖ ≤ R}.Finite := by
    refine (hproper L (max (R * ‖d‖) (R / t))).subset ?_
    rintro z ⟨hz, hRz⟩
    change max ‖(z : ℂ) / d‖ ‖t • w z‖ ≤ R at hRz
    obtain ⟨hc, hw⟩ := max_le_iff.1 hRz
    rw [norm_div] at hc
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm] at hw
    exact ⟨hz, ((div_le_iff₀ hdpos).1 hc).trans (le_max_left ..),
      ((le_div_iff₀ ht).2 hw).trans (le_max_right ..)⟩
  have hnorm (z : J) : ‖f z‖ = ‖g z‖ := by
    change max |(q z).re| ‖wt z‖ = max ‖q z‖ ‖wt z‖
    rw [Complex.abs_re_eq_norm.2 (show (q z).im = 0 from him z)]
  choose b hb z hz hzb using hcoset
  let v (i : ℕ) : Vertex T J := (⟨b i, hb i⟩, z i, ⟨c i, hcenter i⟩)
  have hv (i : ℕ) : center (v i) = a i := (hz i).symm
  have hvinf : (range v).Infinite := fun hfin ↦
    hinf (by simpa only [← range_comp', hv] using hfin.image center)
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by
    simpa only [Adj, hv] using hstep i
  have hphys (u : Vertex T J) : (e u.1 + g u.2.1).1 = center u / d :=
    (add_div _ _ _).symm
  have hactive' (i : ℕ) : dist (p / d, 0) (e (v i).1 + g (v i).2.1) ≤ r := by
    rw [Prod.dist_eq, hphys, hv, max_le_iff]
    refine ⟨?_, ?_⟩
    · apply (le_div_iff₀ hdpos).2
      rw [← dist_mul_eq_dist_div_mul _ _ hd, div_mul_cancel₀ _ hd]
      exact hactive i
    · change dist 0 (0 + t • w (z i)) ≤ r
      rw [zero_add, dist_zero_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact ((mul_le_mul_of_nonneg_left (hzb i) ht.le).trans_lt htB).le
  obtain ⟨h', hproper'', hunbounded⟩ :=
    exists_height_of_infinite_active_walk hn T h e g hproper' v hvinf hactive'
  let G := stripGraphOf hn T h' e g hproper''
  have htrans (x : ℝ × (Fin k → ℝ)) (ε : ℝ) (hε : 0 < ε) (m : ℤ) :
      ∃ U : G.Translation, U.shift.1.im = 0 ∧ dist (U.shift.1.re, U.shift.2) x < ε ∧
        m ≤ U.rise := by
    have hproper_f (L : ℤ) (R : ℝ) : {z : J | |h' z| ≤ L ∧ ‖f z‖ ≤ R}.Finite := by
      simpa only [hnorm] using hproper'' L R
    obtain ⟨u, hu, hm⟩ := exists_large_height_near h' f hdense' hproper_f x hε m
    exact ⟨translationOf hn T h' e g hproper'' u, him u, hu, hm⟩
  have hsubset : (range fun u ↦ (G.center u).1) ⊆
      (fun z : ℂ ↦ z / d) '' (twiceRotationRing n : Set ℂ) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨center u, add_mem (hT _ u.1.2) (hJ u.2.1.2), (hphys u).symm⟩
  have hline : linePoint (p / d).re (p / d).im = p / d := re_add_im _
  rintro ⟨δ, hmove⟩
  obtain ⟨s, hs, x, u, hu⟩ := G.exists_lt_reachesUnbounded_of_movable_prod hr'
    (fun u v j ↦ by
      change (0 + t • w u.2.1) j - (0 + t • w v.2.1) j ≠ 2 * r
      simpa only [zero_add] using hsep u.2.1 v.2.1 j)
    htrans (hmove.mono hsubset)
    ⟨((p / d).re, 0), v 0, by
      rw [hline]
      exact G.reachesUnbounded_of_walk v hactive' hstep' hunbounded⟩
  have hscaled (v : Vertex T J) (hv : G.Active x s v) : dist (x.1 * d) (center v) ≤ s * ‖d‖ := by
    have hx : dist x.1 ((e v.1 + g v.2.1).1) ≤ s := (le_max_left ..).trans hv
    rw [hphys] at hx
    rw [dist_mul_eq_dist_div_mul _ _ hd]
    exact mul_le_mul_of_nonneg_right hx hdpos.le
  have hinfinite : Infinite (GG n n (s * ‖d‖) (s * ‖d‖)) :=
    hu.infinite_GG n (eval (x.1 * d)) (finite_eval_fiber T J (x.1 * d))
      (fun u v hu hv huv ↦ eval_mem_orbit _ _ (hscaled u hu) (hscaled v hv) huv)
  exact ((lt_div_iff₀ hdpos).1 hs).not_ge (criticalRadius_le hinfinite)

open CosetWalk in
/-- An infinite normalized switch walk at the critical radius with bounded auxiliary offsets
and a jointly proper height gives either three critical contacts or a rescaling and a
horizontal phase line with no common transverse direction of movement. -/
theorem exists_three_contacts_or_not_movable_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    (∃ p a b : ℂ, a ∈ O[n] ∧ b ∈ O[n] ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      ‖p‖ = criticalRadius n ∧ ‖p - 2 * a‖ = criticalRadius n ∧
      ‖p - 2 * b‖ = criticalRadius n) ∨
    ∃ w ∈ twiceRotationRing n, w ≠ 0 ∧ ∃ y : ℝ,
      ¬ ∃ d : ℝ, Movable ((fun z : ℂ ↦ z / w) '' (twiceRotationRing n : Set ℂ))
        y (criticalRadius n / ‖w‖) d := by
  classical
  let a' (i : ℕ) := a i - a 0
  let p' := p - a 0
  have ha' : range a' ⊆ twiceRotationRing n := by
    rintro _ ⟨i, rfl⟩
    exact sub_first_mem_twiceRotationRing hn hcenter hstep i
  have hinf' : (range a').Infinite := by
    rw [show range a' = (fun z : ℂ ↦ z - a 0) '' range a from range_comp' (· - a 0) a]
    exact hinf.image sub_left_injective.injOn
  have hactive' (i : ℕ) : dist p' (a' i) ≤ criticalRadius n := by
    simpa only [a', p', dist_eq_norm, sub_sub_sub_cancel_right] using hactive i
  have hbounded : Bornology.IsBounded (range a') :=
    isBounded_closedBall.subset (by
      rintro _ ⟨i, rfl⟩
      exact mem_closedBall.2 (by rw [dist_comm]; exact hactive' i))
  let A' := A.image (fun z : ℂ ↦ z - a 0)
  have hcoset' (x : ℂ) (hx : x ∈ range a') :
      ∃ b ∈ A', ∃ z : H, x = b + (z : ℂ) ∧ ‖w z‖ ≤ B := by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨b, hb, z, hz, hw⟩ := hcoset i
    refine ⟨b - a 0, Finset.mem_image_of_mem _ hb, z, ?_, hw⟩
    dsimp only [a']
    rw [hz, add_sub_right_comm]
  have hstep' (i : ℕ) :
      ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a' (i + 1) - a' i) = c (i + 1) - c i := by
    simpa only [a', sub_sub_sub_cancel_right] using hstep i
  obtain ⟨J, T, h', _, v, C, hJ, hT, hproper', hcover, hdense | ⟨d, hdD, hd, him, hdense⟩⟩ :=
    exists_dense_transverse_cover ha' hinf' hbounded A' h w B hproper hcoset'
  · exact Or.inl (exists_three_contacts_criticalRadius_of_transverse_walk hn T J h' v C
      hdense hproper' hinf' (fun i ↦ hcover _ (mem_range_self i)) hcenter hactive' hstep')
  · exact Or.inr ⟨d, hdD, hd, (p' / d).im, not_movable_of_transverse_line_walk hn hd T h' v C
      hT hJ him hdense hproper' hinf' (fun i ↦ hcover _ (mem_range_self i)) hcenter hactive' hstep'⟩

/-- An infinite normalized switch walk at the critical radius forces algebraicity if a
finite coset cover has bounded auxiliary offsets and a jointly proper integer height. -/
theorem isAlgebraic_criticalRadius_of_bounded_transverse_walk {n : ℕ} (hn : n ≠ 0)
    (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ) {k : ℕ} (w : H →+ (Fin k → ℝ))
    (B : ℝ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R ∧ ‖w z‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) ∧ ‖w z‖ ≤ B)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ m : ℕ, exp (-(2 * π * I / n)) ^ m * (a (i + 1) - a i) = c (i + 1) - c i) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ | ⟨d, hdD, hd, y, hy⟩ :=
    exists_three_contacts_or_not_movable_of_bounded_transverse_walk hn A H h w B hproper
      hinf hcoset hcenter hactive hstep
  · exact CosetWalk.isAlgebraic_radius_of_rotation_contacts hb hd hb₀ hd₀ hbd hq hqb hqd
  · exact isAlgebraic_radius_of_not_movable_twiceRotationRing hdD hd hy

end TDCSG.CriticalRadius
