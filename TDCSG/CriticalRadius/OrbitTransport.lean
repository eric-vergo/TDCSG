/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameCollision

/-!
# Transport of an orbit with injective frame evaluation

When reachable frames evaluate injectively, each orbit point is represented by a unique frame.
Evaluating these frames at a nearby seed transports strict moves to nearby radii.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

/-- An evaluation at new seeds of the affine maps representing the points of the original
orbit. Its rotation identity also applies to rotations that are active exactly at the boundary. -/
structure OrbitTransport (n : ℕ) (r : ℝ) (p : ℂ) where
  /-- `toFun q x` is the image of the orbit point `x` when the seed `p` moves to `q`. -/
  toFun : ℂ → ℂ → ℂ
  /-- The transport sends the original seed to the new seed. -/
  apply_seed (q : ℂ) : toFun q p = q
  /-- Each orbit point moves by the same distance as the seed. -/
  dist_apply {x : ℂ} (hx : x ∈ orbit n n r r p) (q : ℂ) : dist (toFun q x) x = dist q p
  /-- The transport commutes with any rotation active on the original orbit. -/
  apply_rotation {x c : ℂ} (hx : x ∈ orbit n n r r p)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hxc : x ∈ closedBall c r) (q : ℂ) :
    toFun q (rotation n c x) = rotation n c (toFun q x)
  /-- A frame connecting two points by strict moves also connects their transports at nearby
  seeds and radii. -/
  eventually_reachableFrame {x y : ℂ} (hx : x ∈ orbit n n r r p) (hy : y ∈ strictOrbit n r x) :
    ∃ f : ℂ × ℂ, (∀ q, toFun q y = f.1 * toFun q x + f.2) ∧
      ∃ δ > 0, ∀ q ∈ ball p δ, ∀ s, r - δ ≤ s → ReachableFrame n s (toFun q x) f

/-- Each strict move remains available for sufficiently small changes to the seed and radius. -/
theorem OrbitTransport.eventually_mem_orbit {n : ℕ} {r : ℝ} {p x y : ℂ}
    (F : OrbitTransport n r p) (hx : x ∈ orbit n n r r p) (hy : y ∈ strictOrbit n r x) :
    ∃ δ > 0, ∀ q ∈ ball p δ, ∀ s, r - δ ≤ s → F.toFun q y ∈ orbit n n s s (F.toFun q x) := by
  obtain ⟨f, hf, δ, hδ, hreach⟩ := F.eventually_reachableFrame hx hy
  exact ⟨δ, hδ, fun q hq s hs ↦ hf q ▸ (hreach q hq s hs).eval_mem_orbit⟩

/-- An orbit with injective frame evaluation admits a transport to nearby seeds and radii. -/
theorem nonempty_orbitTransport_of_not_hasFrameCollision {n : ℕ} {r : ℝ} {p : ℂ}
    (hn : n ≠ 0) (hp : ¬ HasFrameCollision n r p) : Nonempty (OrbitTransport n r p) := by
  classical
  have hinj : (reachableFrames n r p).InjOn (fun f : ℂ × ℂ ↦ f.1 * p + f.2) := not_not.1 hp
  have hexists (x : ℂ) : ∃ f : ℂ × ℂ, x ∈ orbit n n r r p →
      ReachableFrame n r p f ∧ f.1 * p + f.2 = x := by
    by_cases hx : x ∈ orbit n n r r p
    · rw [← image_reachableFrames_eq_orbit hn] at hx
      obtain ⟨f, hf, heq⟩ := hx
      exact ⟨f, fun _ ↦ ⟨hf, heq⟩⟩
    · exact ⟨(1, 0), fun h ↦ (hx h).elim⟩
  choose f hf using hexists
  let F : ℂ → ℂ → ℂ := fun q x ↦ (f x).1 * q + (f x).2
  have happly {x u b : ℂ} (hx : x ∈ orbit n n r r p)
      (hg : ReachableFrame n r p (u, b)) (heq : u * p + b = x) (q : ℂ) :
      F q x = u * q + b := by
    obtain ⟨hframe, heval⟩ := hf x hx
    have he : f x = (u, b) := hinj hframe hg (heval.trans heq.symm)
    simp only [F, he]
  have hdist {x : ℂ} (hx : x ∈ orbit n n r r p) (q : ℂ) : dist (F q x) x = dist q p := by
    obtain ⟨hframe, heval⟩ := hf x hx
    calc
      dist (F q x) x = dist ((f x).1 * q + (f x).2) ((f x).1 * p + (f x).2) :=
        congrArg (dist (F q x)) heval.symm
      _ = dist q p := by
        rw [dist_eq_norm,
          show (f x).1 * q + (f x).2 - ((f x).1 * p + (f x).2) = (f x).1 * (q - p) by ring,
          norm_mul, norm_eq_one_of_pow_eq_one (hframe.pow_fst_eq_one hn) hn, one_mul,
          ← dist_eq_norm]
  refine ⟨⟨F, fun q ↦ ?_, @hdist, ?_, ?_⟩⟩
  · simpa only [one_mul, add_zero] using
      happly (mem_orbit_self n n r r p) ReachableFrame.one (by simp) q
  · intro x c hx hc hxc q
    obtain ⟨hframe, heval⟩ := hf x hx
    have hstep := hframe.step hc (heval.symm ▸ hxc)
    have hrotation (z : ℂ) :
        (Letter.factor n .a * (f x).1) * z + (c + Letter.factor n .a * ((f x).2 - c)) =
          rotation n c ((f x).1 * z + (f x).2) := by
      simp only [rotation, Letter.factor]
      ring
    have heq := (hrotation p).trans (congrArg (rotation n c) heval)
    have hmem := heq ▸ hstep.eval_mem_orbit
    rw [happly hmem hstep heq, hrotation]
  · intro x y hx hy
    obtain ⟨t, ht, hyt⟩ := hy
    have hyr := (orbit_eq_of_mem hx).subset (orbit_mono n n ht.le ht.le x hyt)
    rw [← image_reachableFrames_eq_orbit hn] at hyt
    obtain ⟨⟨u, b⟩, hg, heval⟩ := hyt
    obtain ⟨A, _, hsub, hreach⟩ := ReachableFrame.exists_finite_support hg hn
    obtain ⟨hframe, hevalx⟩ := hf x hx
    refine ⟨(u, b), ?_, (r - t) / 2, by linarith, fun q hq s hs ↦ ?_⟩
    · intro q
      have hg' : ReachableFrame n r ((f x).1 * p + (f x).2) (u, b) :=
        hevalx.symm ▸ hg.mono ht.le
      have heq : (u * (f x).1) * p + (u * (f x).2 + b) = y := calc
        _ = u * ((f x).1 * p + (f x).2) + b := by ring
        _ = y := (congrArg (fun z ↦ u * z + b) hevalx).trans heval
      rw [happly hyr (hframe.comp hg') heq]
      dsimp [F]
      ring
    · apply hreach
      intro a ha
      have hax := mem_closedBall.1 (hsub ha)
      have htri := dist_triangle a x (F q x)
      rw [dist_comm x (F q x), hdist hx q] at htri
      exact mem_closedBall.2 (by linarith [mem_ball.1 hq])

/-- Any orbit based at a transcendental point admits a transport to nearby seeds and radii. -/
theorem nonempty_orbitTransport {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (hp : ¬ IsAlgebraic ℚ p) : Nonempty (OrbitTransport n r p) :=
  nonempty_orbitTransport_of_not_hasFrameCollision hn
    (fun h ↦ hp (isAlgebraic_of_mem_cyclotomicField h.mem_cyclotomicField))

end TDCSG.CriticalRadius

end
