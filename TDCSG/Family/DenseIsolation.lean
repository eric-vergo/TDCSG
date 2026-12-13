/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DenseCosetOrders
public import TDCSG.Family.InfiniteIsolation
import TDCSG.Family.StripIsolation

/-!
# Isolated infinite orbits from dense coset walks

At the critical radius, a dense coset walk gives an unbounded strip component with finitely
many contacts that determine its phase. The corresponding physical seed has an infinite orbit,
and the disk tests along paths to the contacts isolate it.
-/

@[expose] public section

open Equiv Metric Set
open scoped Real

namespace TDCSG.CriticalRadius

open CosetWalk TDCSG.Family

private theorem eval_mem_closedBall_iff {A : Finset ℂ} {H : AddSubgroup ℂ}
    {y : ℂ} {v : Vertex A H} {r : ℝ} :
    eval y v ∈ closedBall (v.2.2 : ℂ) r ↔ dist y (center v) ≤ r := by
  simp only [eval, mem_closedBall, dist_eq_norm, add_sub_cancel_left]

private theorem switch_mem_closedBall_iff {n : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ}
    {y : ℂ} {u v : Vertex A H} {r : ℝ} (hu : dist y (center u) ≤ r) {k : ℕ}
    (hk : Complex.exp (-(2 * π * Complex.I / n)) ^ k * (center v - center u) =
      (v.2.2 : ℂ) - (u.2.2 : ℂ)) :
    (diskPerm n (u.2.2 : ℂ) r ^ k) (eval y u) ∈ closedBall (v.2.2 : ℂ) r ↔
      dist y (center v) ≤ r := by
  let q := Complex.exp (-(2 * π * Complex.I / n)) ^ k
  change q * (center v - center u) = (v.2.2 : ℂ) - (u.2.2 : ℂ) at hk
  rw [Perm.coe_pow]
  change (diskRotation n (u.2.2 : ℂ) r)^[k] (eval y u) ∈ _ ↔ _
  rw [iterate_diskRotation_of_mem (eval_mem_closedBall_iff.2 hu), iterate_rotation]
  change (u.2.2 : ℂ) + q * (eval y u - u.2.2) ∈ _ ↔ _
  have he : (u.2.2 : ℂ) + q * (eval y u - u.2.2) - v.2.2 = q * (y - center v) := by
    simp only [eval, add_sub_cancel_left]
    linear_combination hk
  rw [mem_closedBall, dist_eq_norm, he, norm_mul,
    show ‖q‖ = 1 by simp only [q, norm_pow, norm_exp_rotationAngle, one_pow],
    one_mul, ← dist_eq_norm]

private theorem exists_path_tests {n : ℕ} {A : Finset ℂ} {H : AddSubgroup ℂ}
    {G : StripGraph (Vertex A H)} (hAdj : G.Adj = Adj n) {x : ℂ} {r : ℝ} {u v : Vertex A H}
    (hpath : G.Path (fun w ↦ dist x (center w) ≤ r) u v) :
    ∃ T : Finset (GG n n r r × DiskCenter),
      (∀ t ∈ T, t ∈ diskTestSignature n r (eval x u)) ∧
      ∀ y : ℂ, (∀ t ∈ T, t ∈ diskTestSignature n r (eval y u)) →
        dist y (center v) ≤ r := by
  classical
  induction hpath with
  | @nil u hu =>
    let t : GG n n r r × DiskCenter := (1, u.2.2)
    refine ⟨{t}, ?_, fun y hy ↦ eval_mem_closedBall_iff.1 (hy t (by simp))⟩
    intro s hs
    rw [Finset.mem_singleton.1 hs]
    exact eval_mem_closedBall_iff.2 hu
  | @cons u v w hu huv htail ih =>
    obtain ⟨T, hTx, hTy⟩ := ih
    have hv := htail.source
    rw [hAdj] at huv
    obtain ⟨k, hk⟩ := huv
    let g : GG n n r r :=
      ⟨diskPerm n (u.2.2 : ℂ) r ^ k, pow_mem (diskPerm_mem_GG_of_mem_centers u.2.2.2) k⟩
    let g' : GG n n r r :=
      ⟨diskPerm n (v.2.2 : ℂ) r ^ k, pow_mem (diskPerm_mem_GG_of_mem_centers v.2.2.2) k⟩
    let f := g'⁻¹ * g
    let pull (t : GG n n r r × DiskCenter) : GG n n r r × DiskCenter := (t.1 * f, t.2)
    let t₀ : GG n n r r × DiskCenter := (1, u.2.2)
    let t₁ : GG n n r r × DiskCenter := (g, v.2.2)
    have hf (y : ℂ) (hu' : dist y (center u) ≤ r) (hv' : dist y (center v) ≤ r) :
        (f : Perm ℂ) (eval y u) = eval y v := by
      change (((g' : Perm ℂ)⁻¹) * (g : Perm ℂ)) (eval y u) = eval y v
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
      exact diskPerm_pow_switch_eq hu' hv' hk
    have hpull (y : ℂ) (hy : (f : Perm ℂ) (eval y u) = eval y v)
        (s : GG n n r r × DiskCenter) :
        pull s ∈ diskTestSignature n r (eval y u) ↔ s ∈ diskTestSignature n r (eval y v) := by
      change ((s.1 : Perm ℂ) * (f : Perm ℂ)) (eval y u) ∈ closedBall (s.2 : ℂ) r ↔
        (s.1 : Perm ℂ) (eval y v) ∈ closedBall (s.2 : ℂ) r
      rw [Perm.mul_apply, hy]
    refine ⟨insert t₀ (insert t₁ (T.image pull)), ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.1 ht with he | ht
      · rw [he]
        exact eval_mem_closedBall_iff.2 hu
      rcases Finset.mem_insert.1 ht with he | ht
      · rw [he]
        exact (switch_mem_closedBall_iff hu hk).2 hv
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact (hpull x (hf x hu hv) s).2 (hTx s hs)
    · intro y hy
      have huy := eval_mem_closedBall_iff.1 (hy t₀ (by simp))
      have hvy := (switch_mem_closedBall_iff huy hk).1 (hy t₁ (by simp))
      apply hTy y
      intro s hs
      exact (hpull y (hf y huy hvy) s).1 (hy (pull s)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pull hs))))

/-- A dense coset walk at the critical radius gives a finitely isolated point in an infinite
orbit at that radius. -/
theorem HasDenseCosetWalk.criticalRadius_mem_infiniteIsolationRadii {n : ℕ}
    (h : HasDenseCosetWalk n (criticalRadius n)) :
    criticalRadius n ∈ TDCSG.Family.infiniteIsolationRadii n := by
  classical
  let r := criticalRadius n
  have hn := h.order_ne_zero
  obtain ⟨p, a, c, A, H, f, hdense, hproper, hinf, hcoset, hc, hactive, hstep⟩ := h
  choose b hb hz using hcoset
  let v (i : ℕ) : Vertex A H := (⟨b i, hb i⟩, ⟨a i - b i, hz i⟩, ⟨c i, hc i⟩)
  have hv (i : ℕ) : center (v i) = a i := add_sub_cancel _ _
  have hvinf : (range v).Infinite := fun hfin ↦ hinf (by
    simpa only [← range_comp', hv] using hfin.image center)
  have hactive' (i : ℕ) : dist p (center (v i)) ≤ r := by simpa only [hv] using hactive i
  have hstep' (i : ℕ) : Adj n (v i) (v (i + 1)) := by simpa only [Adj, hv] using hstep i
  obtain ⟨f', hproper', hhigh⟩ :=
    exists_height_of_infinite_active_walk hn A f id H.subtype hproper v hvinf hactive'
  let G := stripGraph hn A f' hproper'
  have hedge (q : ℂ) (s : ℝ) ⦃u v : Vertex A H⦄ (hu : G.Active q s u)
      (hv : G.Active q s v) (huv : G.Adj u v) : eval q v ∈ orbit n n s s (eval q u) :=
    eval_mem_orbit q s hu hv huv
  have hreach : ∃ x u, G.ReachesUnbounded x r u :=
    ⟨p, v 0, reachesUnbounded_of_walk hn A f' hproper' v hactive' hstep' hhigh⟩
  have hmin (s : ℝ) (hs : s < r) : ¬ ∃ x u, G.ReachesUnbounded x s u := by
    rintro ⟨x, u, hu⟩
    exact hs.not_ge (criticalRadius_le
      (hu.infinite_GG n (eval x) (finite_eval_fiber A H x) (hedge x s)))
  obtain ⟨x, u, hu, D, hD, hphase⟩ :=
    G.exists_finite_isolating_contacts (hasTranslations hn A f' hdense hproper') hreach hmin
  have hedges (w : D) : G.Path (fun z ↦ dist x (center z) ≤ r) u w :=
    (hD w w.2).1
  choose T hTx hTy using fun w : D ↦ exists_path_tests (G := G) (n := n) rfl (hedges w)
  let U := Finset.univ.biUnion T
  refine ⟨eval x u, ⟨U, ?_⟩,
    hu.infinite_orbit n (eval x) (finite_eval_fiber A H x) (hedge x r)⟩
  intro q hq
  let y := q - (u.2.2 : ℂ) + center u
  have hy : eval y u = q := by simp only [eval, y]; ring
  have hey : y = x := by
    apply hphase
    intro w hw
    apply hTy ⟨w, hw⟩ y
    intro t ht
    have htu : t ∈ U := Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_univ _, ht⟩
    rw [hy]
    exact (hq t htu).1 (hTx ⟨w, hw⟩ t ht)
  rw [← hy, hey]

end TDCSG.CriticalRadius

end
