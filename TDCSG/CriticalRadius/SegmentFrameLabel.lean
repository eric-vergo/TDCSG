/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.StrictThickening
public import TDCSG.Family.FrameOverlap

/-!
# Frame labels on a minimal strict set

When the limiting frame factors do not overlap, a finite closed cover labels the
set by roots of unity. If each boundary point can be approached from inside the
active disk, the labels transform under all disk moves, including boundary moves.
-/

@[expose] public section

open Complex Metric Polynomial Set TDCSG.Family

namespace TDCSG.CriticalRadius

/-- A uniformly locally constant frame factor, measured from the seed `p`, on a set
preserved by full moves. Every point has dense full orbit in the set. -/
structure IsSegmentFrameLabel (n : ℕ) (r : ℝ) (K : Set ℂ) (p : ℂ) (f : ℂ → ℂ) : Prop where
  eq_iff : ∀ z ∈ K, ∀ α, f z = α ↔ z ∈ closure (frameEndpoints n r p α)
  pow : ∀ z ∈ K, f z ^ n = 1
  uniform : ∃ ε > 0, ∀ z ∈ K, ∀ y ∈ K, dist z y < ε → f z = f y
  transport : ∀ z ∈ K, ∀ β y, y ∈ frameEndpoints n r z β → y ∈ K ∧ f y = β * f z
  dense : ∀ z ∈ K, closure (orbit n n r r z) = K

variable {n : ℕ} {r : ℝ} {K : Set ℂ} {p : ℂ} {f : ℂ → ℂ}

private theorem uniform_frame_factor (hK : IsMinimalStrictSet n r K)
    (he : ∀ z ∈ K, ∀ α, f z = α ↔ z ∈ closure (frameEndpoints n r p α)) :
    ∃ ε > 0, ∀ z ∈ K, ∀ y ∈ K, dist z y < ε → f z = f y := by
  classical
  let U := nthRootsFinset n (1 : ℂ)
  let W (α : ℂ) := (⋃ β ∈ U.erase α, closure (frameEndpoints n r p β))ᶜ
  have hopen (α : ℂ) : IsOpen (W α) :=
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl
  have hcover : K ⊆ ⋃ α, W α := by
    intro z hz
    refine mem_iUnion.mpr ⟨f z, fun h ↦ ?_⟩
    obtain ⟨β, hβ, hb⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_erase.mp hβ).1 ((he z hz β).mpr hb).symm
  have hlabel (z : ℂ) (hz : z ∈ K) (α : ℂ) (hw : z ∈ W α) : f z = α := by
    by_contra hne
    have h := (he z hz (f z)).mp rfl
    have hroot : f z ∈ U := (mem_nthRootsFinset (Nat.pos_of_ne_zero hK.order_ne_zero) _).mpr
      (pow_eq_one_of_mem_closure_frameEndpoints hK.order_ne_zero h)
    exact hw (mem_iUnion₂.mpr ⟨f z, Finset.mem_erase.mpr ⟨hne, hroot⟩, h⟩)
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric hK.compact hopen hcover
  refine ⟨ε, hε, fun z hz y hy hzy ↦ ?_⟩
  obtain ⟨α, hα⟩ := hball y hy
  exact (hlabel z hz _ (hα hzy)).trans (hlabel y hy _ (hα (mem_ball_self hε))).symm

private theorem rotation_mem_frameEndpoints {z c α : ℂ} (hn : n ≠ 0)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hzc : z ∈ closedBall c r)
    (hz : z ∈ frameEndpoints n r p α) :
    rotation n c z ∈ frameEndpoints n r p (Letter.factor n .a * α) := by
  rw [mem_frameEndpoints_iff_reachableFrame hn] at hz ⊢
  convert hz.step hc (by simpa only [add_sub_cancel] using hzc) using 1
  refine Prod.ext rfl ?_
  simp only [rotation, Letter.factor]
  ring

private theorem transport_frame_factor (hK : IsMinimalStrictSet n r K)
    (he : ∀ z ∈ K, ∀ α, f z = α ↔ z ∈ closure (frameEndpoints n r p α))
    (hentry : ∀ z ∈ K, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), dist z c = r →
      z ∈ closure (K ∩ ball c r)) {z : ℂ} (hz : z ∈ K) {g : ℂ × ℂ}
    (hg : ReachableFrame n r z g) :
    g.1 * z + g.2 ∈ K ∧ f (g.1 * z + g.2) = g.1 * f z := by
  obtain ⟨ε, hε, hnear⟩ := uniform_frame_factor hK he
  induction hg with
  | one => simpa using hz
  | @step α b c _ hc hmem ih =>
    let x := α * z + b
    have hx : x ∈ K := ih.1
    have hxc : x ∈ closure (K ∩ ball c r) := by
      rcases (mem_closedBall.mp hmem).lt_or_eq with h | h
      · exact subset_closure ⟨hx, h⟩
      · exact hentry x hx c hc h
    have hcont : Continuous (rotation n c) := by unfold rotation; fun_prop
    have hinv : MapsTo (rotation n c) (K ∩ ball c r) K :=
      fun y hy ↦ hK.invariant y hy.1 (rotation_mem_strictOrbit_of_mem_ball hc hy.2)
    have hrot : rotation n c x ∈ K := hK.compact.isClosed.closure_eq.subset
      (hinv.closure hcont hxc)
    -- Nearby interior points have the same label. Appending the turn to frames
    -- approximating them then approximates the boundary turn as well.
    have hlim : x ∈ closure (ball c r ∩ frameEndpoints n r p (f x)) := by
      refine closure_minimal ?_ isClosed_closure
        (isOpen_ball.inter_closure ⟨mem_ball_self hε, hxc⟩)
      rintro y ⟨hy, hyK, hyc⟩
      exact isOpen_ball.inter_closure ⟨hyc, (he y hyK _).mp (hnear y hyK x hx hy)⟩
    have hmap : MapsTo (rotation n c) (ball c r ∩ frameEndpoints n r p (f x))
        (frameEndpoints n r p (Letter.factor n .a * f x)) :=
      fun _ hy ↦ rotation_mem_frameEndpoints hK.order_ne_zero hc (ball_subset_closedBall hy.1) hy.2
    have hf := (he _ hrot _).mpr (hmap.closure hcont hlim)
    have hstep : (Letter.factor n .a * α) * z + (c + Letter.factor n .a * (b - c)) =
        rotation n c x := by simp only [rotation, Letter.factor, x]; ring
    dsimp only
    rw [hstep, hf, show f x = α * f z from ih.2, mul_assoc]
    exact ⟨hrot, rfl⟩

/-- Disjoint limiting frame factors and approach from inside each active disk
give full invariance, dense full orbits and a uniform frame label. -/
theorem IsMinimalStrictSet.exists_segmentFrameLabel_of_disjoint
    (hK : IsMinimalStrictSet n r K) (hsub : K ⊆ closure (orbit n n r r p))
    (hdisj : ∀ z ∈ K, ∀ α β, z ∈ closure (frameEndpoints n r p α) →
      z ∈ closure (frameEndpoints n r p β) → α = β)
    (hentry : ∀ z ∈ K, ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), dist z c = r →
      z ∈ closure (K ∩ ball c r)) :
    ∃ f, IsSegmentFrameLabel n r K p f := by
  classical
  have hn := hK.order_ne_zero
  have hex : ∀ z ∈ K, ∃ α, z ∈ closure (frameEndpoints n r p α) := by
    let U := nthRootsFinset n (1 : ℂ)
    have hcover : closure (orbit n n r r p) ⊆ ⋃ α ∈ U, closure (frameEndpoints n r p α) := by
      refine closure_minimal ?_ (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure)
      rw [← image_reachableFrames_eq_orbit hn]
      rintro _ ⟨⟨α, b⟩, hg, rfl⟩
      have hα : α ∈ U := (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr
        (ReachableFrame.pow_fst_eq_one hg hn)
      refine mem_iUnion₂.mpr ⟨α, hα,
        subset_closure ((mem_frameEndpoints_iff_reachableFrame hn).mpr ?_)⟩
      simpa only [add_sub_cancel_left] using (show ReachableFrame n r p (α, b) from hg)
    intro z hz
    obtain ⟨α, -, hα⟩ := mem_iUnion₂.mp (hcover (hsub hz))
    exact ⟨α, hα⟩
  choose! f hf using hex
  have he (z : ℂ) (hz : z ∈ K) (α : ℂ) : f z = α ↔ z ∈ closure (frameEndpoints n r p α) :=
    ⟨fun h ↦ h ▸ hf z hz, hdisj z hz _ _ (hf z hz)⟩
  refine ⟨f, he, fun z hz ↦ pow_eq_one_of_mem_closure_frameEndpoints hn (hf z hz),
    uniform_frame_factor hK he, ?_, ?_⟩
  · intro z hz β y hy
    simpa only [add_sub_cancel] using transport_frame_factor hK he hentry hz
      ((mem_frameEndpoints_iff_reachableFrame hn).mp hy)
  · intro z hz
    refine (closure_minimal ?_ hK.compact.isClosed).antisymm (hK.subset_closure_orbit hz)
    rw [← image_reachableFrames_eq_orbit hn]
    rintro _ ⟨g, hg, rfl⟩
    exact (transport_frame_factor hK he hentry hz hg).1

/-- A uniform neighborhood of each point excludes returns with nonidentity factor. -/
theorem IsSegmentFrameLabel.exists_near_frame_eq_one (hF : IsSegmentFrameLabel n r K p f)
    (hn : n ≠ 0) :
    ∃ η > 0, ∀ x ∈ K, ∀ α y, y ∈ frameEndpoints n r x α → dist x y < η → α = 1 := by
  obtain ⟨η, hη, hu⟩ := hF.uniform
  refine ⟨η, hη, fun x hx α y hy hxy ↦ ?_⟩
  obtain ⟨hyK, he⟩ := hF.transport x hx α y hy
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp
    ((norm_eq_one_of_pow_eq_one (hF.pow x hx) hn).trans_ne one_ne_zero))
    (he.symm.trans ((hu x hx y hyK hxy).symm.trans (one_mul _).symm))

end TDCSG.CriticalRadius

end
