/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FiniteTests
public import TDCSG.Family.FrameSet

/-!
# Finitely many isolation radii below a finite radius

The reachable frames of a finite two-disk group give a finite set of pulled-back centres.
At every smaller radius their disk tests determine the conjugate disk signatures. If
the tests isolate a point, the radius is the minimum enclosing radius of its active centres.
-/

@[expose] public section

open Complex Equiv Filter Metric Set
open TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Family

private theorem diskTestSignature_eq_of_agree_on_frames {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} {p q : ℂ}
    (h : ∀ f, ReachableFrame n r p f → ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ),
      f.1 * p + f.2 ∈ closedBall c r ↔ f.1 * q + f.2 ∈ closedBall c r) :
    diskTestSignature n r p = diskTestSignature n r q := by
  let S := (fun f : ℂ × ℂ ↦ (f.1 * p + f.2, f.1 * q + f.2)) '' reachableFrames n r p
  let onPair (g : Perm ℂ) (x : ℂ × ℂ) := (g x.1, g x.2)
  let H : Subgroup (Perm ℂ) :=
    { carrier := {g | MapsTo (onPair g) S S ∧ MapsTo (onPair g⁻¹) S S}
      one_mem' := ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
      mul_mem' := by
        rintro g k ⟨hg, hgi⟩ ⟨hk, hki⟩
        refine ⟨hg.comp hk, ?_⟩
        change MapsTo (onPair (g * k)⁻¹) S S
        rw [mul_inv_rev]
        exact hki.comp hgi
      inv_mem' := by
        rintro g ⟨hg, hgi⟩
        exact ⟨hgi, by simpa only [inv_inv] using hg⟩ }
  have hmaps {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      MapsTo (onPair (diskPerm n c r)) S S := by
    rintro _ ⟨⟨u, b⟩, hf, rfl⟩
    by_cases hmem : u * p + b ∈ closedBall c r
    · have hmem' : u * q + b ∈ closedBall c r := (h (u, b) hf c hc).1 hmem
      refine ⟨_, ReachableFrame.step hf hc hmem, ?_⟩
      change (_, _) = (diskPerm n c r (u * p + b), diskPerm n c r (u * q + b))
      rw [diskPerm_apply, diskPerm_apply, diskRotation_of_mem hmem, diskRotation_of_mem hmem']
      apply Prod.ext <;> simp only [rotation, Letter.factor] <;> ring
    · have hmem' : u * q + b ∉ closedBall c r := (h (u, b) hf c hc).not.1 hmem
      refine ⟨(u, b), hf, ?_⟩
      change (_, _) = (diskPerm n c r (u * p + b), diskPerm n c r (u * q + b))
      rw [diskPerm_apply, diskPerm_apply, diskRotation_of_notMem hmem,
        diskRotation_of_notMem hmem']
  have hgen {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      diskPerm n c r ∈ H := by
    refine ⟨hmaps hc, ?_⟩
    let d := diskPerm n c r
    have hpow : d ^ n = 1 := by
      apply Perm.ext
      intro z
      change (d ^ n) z = z
      rw [Perm.coe_pow]
      change (diskRotation n c r)^[n] z = z
      rw [iterate_diskRotation_self hn]
      rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hinv : d⁻¹ = d ^ m :=
      (eq_inv_of_mul_eq_one_left (by simpa only [hm, pow_succ] using hpow)).symm
    have hmaps_pow (k : ℕ) : MapsTo (onPair (d ^ k)) S S := by
      induction k with
      | zero =>
        rw [pow_zero]
        exact fun _ hx ↦ hx
      | succ k ih =>
        rw [pow_succ]
        exact ih.comp (hmaps hc)
    change MapsTo (onPair d⁻¹) S S
    rw [hinv]
    exact hmaps_pow m
  have hle : GG n n r r ≤ H := by
    rw [GG_eq_closure, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact hgen (c := leftCenter) (by simp)
    · exact hgen (c := rightCenter) (by simp)
  ext t
  obtain ⟨f, hf, he⟩ := (hle t.1.property).1
    (show (p, q) ∈ S from ⟨(1, 0), ReachableFrame.one, by simp⟩)
  change (t.1 : Perm ℂ) p ∈ closedBall ↑t.2 r ↔ (t.1 : Perm ℂ) q ∈ closedBall ↑t.2 r
  rw [← show f.1 * p + f.2 = (t.1 : Perm ℂ) p from congrArg Prod.fst he,
    ← show f.1 * q + f.2 = (t.1 : Perm ℂ) q from congrArg Prod.snd he]
  exact h f hf t.2 t.2.property

private theorem isLeast_enclosing_radius_of_isolated_by_centers {A : Set ℂ} (hA : A.Finite)
    {r : ℝ} {p : ℂ} (h : ∀ q : ℂ,
      (∀ c ∈ A, p ∈ closedBall c r ↔ q ∈ closedBall c r) → q = p) :
    IsLeast {s : ℝ | ∃ q : ℂ, {c ∈ A | p ∈ closedBall c r} ⊆ closedBall q s} r := by
  let D := {c ∈ A | p ∈ closedBall c r}
  have hd : D ⊆ closedBall p r := fun _ hc ↦ mem_closedBall_comm.1 hc.2
  refine ⟨⟨p, hd⟩, ?_⟩
  rintro t ⟨b, hb⟩
  by_contra! hlt
  have hinactive : ∀ᶠ q in 𝓝 p, ∀ c ∈ A \ D, q ∉ closedBall c r := by
    refine ((hA.sdiff (t := D)).eventually_all).2 fun c hc ↦ ?_
    exact isClosed_closedBall.isOpen_compl.mem_nhds
      (show p ∉ closedBall c r from fun hpc ↦ hc.2 ⟨hc.1, hpc⟩)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.1 hinactive
  obtain ⟨q, hq, hqp, hDq⟩ := exists_nearby_enclosing_center hd hb hlt hε
  apply hqp (h q fun c hc ↦ ?_)
  by_cases hpc : p ∈ closedBall c r
  · exact iff_of_true hpc (mem_closedBall_comm.1 (hDq ⟨hc, hpc⟩))
  · exact iff_of_false hpc (hnear q hq c ⟨hc, fun hD ↦ hpc hD.2⟩)

/-- At or below any radius with a finite group, there are only finitely many positive
radii at which finitely many conjugate disk tests isolate a point. -/
theorem finite_isolatedRadii_le_of_finite {n : ℕ} (hn : n ≠ 0) {s : ℝ}
    (hf : Finite (GG n n s s)) : {r : ℝ | r ≤ s ∧ 0 < r ∧ ∃ p, FinitelyIsolated n r p}.Finite := by
  let C : Set ℂ := {leftCenter, rightCenter}
  let F := ⋃ p : ℂ, reachableFrames n s p
  let A := (fun t : (ℂ × ℂ) × ℂ ↦ (t.2 - t.1.2) / t.1.1) '' (F ×ˢ C)
  have hC : C.Finite := (finite_singleton rightCenter).insert leftCenter
  have hA : A.Finite := ((finite_all_reachableFrames hn hf).prod hC).image _
  let R (D : Set ℂ) : ℝ := sInf {r : ℝ | ∃ q : ℂ, D ⊆ closedBall q r}
  refine (hA.powerset.image R).subset ?_
  rintro r ⟨hrs, _, p, T, hT⟩
  have hisolate (q : ℂ) (hag : ∀ c ∈ A, p ∈ closedBall c r ↔ q ∈ closedBall c r) : q = p := by
    have hsig := diskTestSignature_eq_of_agree_on_frames hn (r := r) (p := p) (q := q) ?_
    · exact hT q fun t _ ↦ iff_of_eq (congrArg (fun P ↦ t ∈ P) hsig)
    · intro f hframe c hc
      have hu := norm_eq_one_of_pow_eq_one (hframe.pow_fst_eq_one hn) hn
      have hm : (c - f.2) / f.1 ∈ A :=
        ⟨(f, c), ⟨mem_iUnion.2 ⟨p, hframe.mono hrs⟩, hc⟩, rfl⟩
      simp only [mem_closedBall, dist_affine_eq_dist_pullback hu]
      exact hag _ hm
  let D := {c ∈ A | p ∈ closedBall c r}
  have hm : IsLeast {t : ℝ | ∃ q : ℂ, D ⊆ closedBall q t} r :=
    isLeast_enclosing_radius_of_isolated_by_centers hA hisolate
  exact ⟨D, fun _ hc ↦ hc.1, hm.csInf_eq⟩

end TDCSG.Family

end
