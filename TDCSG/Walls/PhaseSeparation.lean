/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Obstructions
public import TDCSG.Family.FrameReturn
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.QuarticCosets

/-!
# Point separation by active words with prescribed rotation

Dense access to a centre with dense strict orbit allows any rotation factor
to be prescribed without losing density. In particular the active translations
alone have dense endpoints. A single conjugated disk turn can fix one point
and move the other through a full cycle. A second criterion uses translations
dense in the overlap, even when neither centre is accessible.
-/

public section

open Complex Set Metric Equiv TDCSG.CriticalRadius TDCSG.Family

namespace TDCSG.Supercritical

variable {n : ℕ} {r : ℝ} {p q α : ℂ}

/-- At the left centre, every allowed rotation can be realized at zero radius. -/
private theorem frame_at_center (hn : n ≠ 0) (hα : α ^ n = 1) :
    ReachableFrame n 0 leftCenter (α, leftCenter - α * leftCenter) := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨k, hk, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hα
  clear hk hα
  induction k with
  | zero => simpa using (ReachableFrame.one (n := n) (r := 0) (p := leftCenter))
  | succ k ih =>
    have h := ih.step (c := leftCenter) (by simp) (by simp)
    convert h using 1
    rw [pow_succ']
    congr 1
    ring

/-- At the centre a strict path may begin with a turn cancelling any unwanted
rotation factor, without changing the endpoint. -/
private theorem prescribe_at_center {y : ℂ} (hn : n ≠ 0) (hr : 0 ≤ r)
    (hy : y ∈ orbit n n r r leftCenter) (hα : α ^ n = 1) :
    ReachableFrame n r leftCenter (α, y - α * leftCenter) := by
  rw [← image_reachableFrames_eq_orbit hn] at hy
  obtain ⟨⟨v, b⟩, hv, rfl⟩ := hy
  change ReachableFrame n r leftCenter (v, b) at hv
  have hv' : v ^ n = 1 := hv.pow_fst_eq_one hn
  have hne : v ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one hv' hn).trans_ne one_ne_zero)
  have h := (frame_at_center hn (show (α / v) ^ n = 1 by rw [div_pow, hα, hv', div_one])).mono
    hr
  have hc := h.comp (g := (v, b)) (by simpa using hv)
  convert hc using 1
  ext1 <;> dsimp <;> field_simp; ring

/-- Dense access to the left centre and its strict orbit gives dense active
endpoints for each prescribed rotation, including pure translations. -/
theorem dense_frameEndpoints_of_dense_center (hn : n ≠ 0) (hr : 0 < r)
    (hp : leftCenter ∈ closure (orbit n n r r p))
    (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hα : α ^ n = 1) : closedUnion r ⊆ closure (frameEndpoints n r p α) := by
  refine hc.trans (closure_minimal ?_ isClosed_closure)
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs, hy⟩ := hy
  have ht := max_lt hs hr
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hp _ (lt_min hε (sub_pos.mpr ht))
  rw [← image_reachableFrames_eq_orbit hn] at hz
  obtain ⟨⟨u, a⟩, hf, rfl⟩ := hz
  change ReachableFrame n r p (u, a) at hf
  have hu : u ^ n = 1 := hf.pow_fst_eq_one hn
  have hne : u ≠ 0 := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one hu hn).trans_ne one_ne_zero)
  have hg := prescribe_at_center hn (le_max_right s 0)
    (orbit_mono n n (le_max_left s 0) (le_max_left s 0) leftCenter hy)
    (show (α / u) ^ n = 1 by rw [div_pow, hα, hu, div_one])
  change dist leftCenter (u * p + a) < _ at hd
  have hh := hf.comp (hg.of_dist_le (by rw [dist_comm]; exact (lt_min_iff.mp hd).2.le))
  let w := α / u * (u * p + a) + (y - α / u * leftCenter)
  refine ⟨w, (mem_frameEndpoints_iff_reachableFrame hn).mpr ?_, ?_⟩
  · convert hh using 1
    ext1 <;> dsimp [w] <;> field_simp; ring
  · have hα' := norm_eq_one_of_pow_eq_one hα hn
    have hu' := norm_eq_one_of_pow_eq_one hu hn
    rw [dist_eq_norm, show y - w = α / u * (leftCenter - (u * p + a)) by unfold w; ring,
      norm_mul, norm_div, hα', hu', div_one, one_mul, ← dist_eq_norm]
    exact (lt_min_iff.mp hd).1

/-- In particular the endpoints of active translations alone are dense. -/
theorem dense_translations_of_dense_center (hn : n ≠ 0) (hr : 0 < r)
    (hp : leftCenter ∈ closure (orbit n n r r p))
    (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter)) :
    closedUnion r ⊆ closure (frameEndpoints n r p 1) :=
  dense_frameEndpoints_of_dense_center hn hr hp hc (one_pow _)

/-- A disk generator transported by a common word. -/
@[expose] def IsConjugateTurn (g : GG n n r r) : Prop :=
  ∃ h : GG n n r r, ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
    g.val = h.val⁻¹ * diskPerm n c r * h.val

/-- A point moved by a transported disk turn runs through a full cycle. -/
theorem IsConjugateTurn.injective_pow {g : GG n n r r} (hg : IsConjugateTurn g)
    (hn : n ≠ 0) (hp : g.val p ≠ p) :
    Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p) := by
  obtain ⟨h, c, -, he⟩ := hg
  rw [he, Perm.mul_apply, Perm.mul_apply, Ne, Perm.inv_eq_iff_eq] at hp
  have hm : h.val p ∈ closedBall c r := by
    by_contra hmem
    exact hp (diskRotation_of_notMem hmem)
  have hc : h.val p ≠ c := by
    intro hc
    rw [diskPerm_apply, diskRotation_of_mem hm, hc, rotation_self] at hp
    exact hp rfl
  have hpow (k : ℕ) : (g ^ k).val = h.val⁻¹ * diskPerm n c r ^ k * h.val := by
    rw [Subgroup.coe_pow, he]
    simpa only [inv_inv] using (conj_pow (a := h.val⁻¹) (b := diskPerm n c r) (i := k))
  intro i j hij
  simp only [hpow, Perm.mul_apply, Equiv.apply_eq_iff_eq] at hij
  rw [Perm.coe_pow, Perm.coe_pow, show ⇑(diskPerm n c r) = diskRotation n c r from rfl,
    iterate_diskRotation_of_mem hm, iterate_diskRotation_of_mem hm,
    iterate_rotation, iterate_rotation, add_right_inj] at hij
  exact Fin.ext ((isPrimitiveRoot_factor hn).pow_inj i.isLt j.isLt
    (mul_right_cancel₀ (sub_ne_zero.mpr hc) hij))

namespace PhaseSeparation

/-- Every conjugate of a generator moving the first seed moves the second. -/
private def Sync (n : ℕ) (r : ℝ) (p q : ℂ) : Prop :=
  ∀ g : GG n n r r, IsConjugateTurn g → g.val q = q → g.val p = p

variable {c : ℂ}

private theorem cycle_of_not_sync (hn : 1 < n) (h : ¬ Sync n r p q) :
    ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p) := by
  unfold Sync at h
  push Not at h
  obtain ⟨g, hg, hq, hp⟩ := h
  exact ⟨g, hg, hq, hp, hg.injective_pow (by omega) hp⟩

private theorem Sync.step (h : Sync n r p q) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    Sync n r (diskPerm n c r p) (diskPerm n c r q) := by
  let s : GG n n r r := ⟨_, diskPerm_mem_GG_of_mem_centers hc⟩
  rintro g ⟨u, d, hd, hg⟩
  have hh := h (s⁻¹ * g * s) ⟨u * s, d, hd, by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hg, mul_inv_rev, mul_assoc]⟩
  change (s.val⁻¹ (g.val (s.val q)) = q → s.val⁻¹ (g.val (s.val p)) = p) at hh
  rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq] at hh
  exact hh

private theorem Sync.inside (h : Sync n r p q) (hn : 1 < n)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : p ∈ closedBall c r)
    (hne : p ≠ c) : q ∈ closedBall c r := by
  by_contra hq
  have he : diskPerm n c r p = p :=
    h ⟨_, diskPerm_mem_GG_of_mem_centers hc⟩ ⟨1, c, hc, by simp⟩ (diskRotation_of_notMem hq)
  rw [diskPerm_apply, diskRotation_of_mem hp, rotation] at he
  apply mul_ne_zero (sub_ne_zero.mpr ((isPrimitiveRoot_factor (by omega : n ≠ 0)).ne_one hn))
    (sub_ne_zero.mpr hne)
  unfold Letter.factor
  linear_combination he

private theorem Sync.dist_step (h : Sync n r p q) (hn : 1 < n)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hp : p ∈ closedBall c r) :
    dist (diskPerm n c r p) (diskPerm n c r q) = dist p q := by
  rw [diskPerm_apply, diskPerm_apply, diskRotation_of_mem hp]
  by_cases hq : q ∈ closedBall c r
  · rw [diskRotation_of_mem hq, rotation, rotation, dist_eq_norm,
      add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_exp_rotationAngle,
      one_mul, sub_sub_sub_cancel_right, dist_eq_norm]
  have he : p = c := by_contra fun hne ↦ hq (h.inside hn hc hp hne)
  rw [diskRotation_of_notMem hq, he]
  simp [rotation]

private theorem eval_step {u b : ℂ} (h : u * p + b ∈ closedBall c r) :
    diskPerm n c r (u * p + b) =
      (Letter.factor n .a * u) * p + (c + Letter.factor n .a * (b - c)) := by
  rw [diskPerm_apply, diskRotation_of_mem h, rotation]
  simp only [Letter.factor]
  ring

/-- Following active turns preserves the initial distance. A centre turn
still preserves this distance when the second seed is outside the disk.
Replaying the full frame only requires a distance bound if a centre is reachable. -/
private theorem Sync.follow (h : Sync n r p q) (hn : 1 < n) {f : ℂ × ℂ}
    (hf : ReachableFrame n r p f) :
    ∃ z, Sync n r (f.1 * p + f.2) z ∧ dist (f.1 * p + f.2) z = dist p q ∧
      ((∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), c ∈ orbit n n r r p → dist p q ≤ r) →
        ReachableFrame n r q f ∧ z = f.1 * q + f.2) := by
  induction hf with
  | one =>
    refine ⟨q, by simpa using h, by simp, fun _ ↦ .intro .one (by simp)⟩
  | @step u b c hf hc hm ih =>
    obtain ⟨z, hs, hd, hz⟩ := ih
    refine ⟨diskPerm n c r z, ?_, ?_, ?_⟩
    · rw [← eval_step hm]
      exact hs.step hc
    · rw [← eval_step hm]
      exact (hs.dist_step hn hc hm).trans hd
    · intro hle
      have hmem : z ∈ closedBall c r := by
        by_cases he : u * p + b = c
        · rw [mem_closedBall, ← he, dist_comm]
          exact hd.trans_le (hle c hc (he ▸ hf.eval_mem_orbit))
        exact hs.inside hn hc hm he
      obtain ⟨hf', rfl⟩ := hz hle
      exact ⟨hf'.step hc hmem, eval_step hmem⟩

/-- A punctured neighbourhood of the centre forces the second point to lie
within one radius of the first. -/
private theorem Sync.bound (h : Sync n r p q) (hn : 1 < n) (hr : 0 < r)
    (hp : DenseOrbit n n r p) : dist p q ≤ r := by
  by_contra! hlt
  let ε := min (r / 2) ((dist p q - r) / 3)
  have he : 0 < ε := lt_min (by positivity) (by linarith)
  have he' : ε ≤ r / 2 := min_le_left ..
  have he'' : ε ≤ (dist p q - r) / 3 := min_le_right ..
  let y := leftCenter + (ε : ℂ)
  have hy : dist y leftCenter = ε := by
    rw [dist_eq_norm, show y - leftCenter = (ε : ℂ) by unfold y; ring,
      Complex.norm_real, Real.norm_of_nonneg he.le]
  have hym : y ∈ closedUnion r := .inl (mem_closedBall.mpr (by linarith))
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (hp hym) ε he
  have hne : x ≠ leftCenter := by rintro rfl; linarith
  have hx' : dist x leftCenter < 2 * ε := by
    linarith [dist_triangle x y leftCenter, dist_comm y x]
  rw [← image_reachableFrames_eq_orbit (by omega : n ≠ 0)] at hx
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨z, hs, hd, _⟩ := h.follow hn hf
  have hz := mem_closedBall.mp (hs.inside hn (by simp) (mem_closedBall.mpr (by linarith)) hne)
  linarith [dist_triangle_right (f.1 * p + f.2) z leftCenter]

private theorem eq_of_translate {K : Set ℂ} (hu : IsCompact K) (hne : K.Nonempty)
    (ht : K ⊆ (fun x ↦ x + (q - p)) ⁻¹' K) : p = q := by
  let f : ℂ → ℝ := fun z ↦ (z * star (q - p)).re
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x, hx, hm⟩ := hu.exists_isMaxOn hne hf.continuousOn
  have hb : f (x + (q - p)) ≤ f x := hm (ht hx)
  unfold f at hb
  rw [add_mul, Complex.add_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hb
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - p)] :
    ‖q - p‖ = 0))).symm

end PhaseSeparation

open PhaseSeparation

/-- Dense access to a centre with dense strict orbit gives a full cycle of the
first point under a conjugated generator fixing the second point. -/
theorem exists_conjugate_cycle_of_dense (hn : 1 < n) (hr : 0 < r)
    (hp : DenseOrbit n n r p) (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p) := by
  apply cycle_of_not_sync hn
  intro hs
  have hn' : n ≠ 0 := by omega
  have hd := hs.bound hn hr hp
  have ht : closedUnion r ⊆ (fun x ↦ x + (q - p)) ⁻¹' closedUnion r := by
    refine (dense_translations_of_dense_center hn' hr (hp (.inl (mem_closedBall_self hr.le)))
      hc).trans (closure_minimal ?_ ((isClosed_closedUnion r).preimage (by fun_prop)))
    intro y hy
    have hf := (mem_frameEndpoints_iff_reachableFrame hn').mp hy
    obtain ⟨_, _, _, hq'⟩ := hs.follow hn hf
    have hm := closure_orbit_subset_closedUnion hq
      (subset_closure (hq' fun _ _ _ ↦ hd).1.eval_mem_orbit)
    change y + (q - p) ∈ closedUnion r
    rwa [show y + (q - p) = 1 * q + (y - 1 * p) by ring]
  have hu : IsCompact (closedUnion r) :=
    (isCompact_closedBall leftCenter r).union (isCompact_closedBall rightCenter r)
  exact hne (eq_of_translate hu ⟨q, hq⟩ ht)

/-- Translations landing densely in the overlap suffice for separation if the
first orbit is dense or avoids the centres. The second point can be anywhere. -/
theorem exists_conjugate_cycle_of_overlap (hn : 1 < n) (hr : 1 < r)
    (hp : DenseOrbit n n r p ∨ ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), c ∉ orbit n n r r p)
    (ht : overlap r ⊆ closure (overlap r ∩ frameEndpoints n r p 1)) (hne : p ≠ q) :
    ∃ g : GG n n r r, IsConjugateTurn g ∧ g.val q = q ∧ g.val p ≠ p ∧
      Function.Injective (fun i : Fin n ↦ (g ^ i.val).val p) := by
  apply cycle_of_not_sync hn
  intro hs
  have hd (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hm : c ∈ orbit n n r r p) :
      dist p q ≤ r := hp.elim (hs.bound hn (by linarith)) fun ha ↦ (ha c hc hm).elim
  have hk : IsCompact (overlap r) := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hz : 0 ∈ overlap r := by
    simp [overlap, leftDisk, rightDisk, leftCenter, rightCenter, hr.le]
  apply hne
  refine eq_of_translate hk ⟨0, hz⟩ (ht.trans (closure_minimal ?_
    (hk.isClosed.preimage (by fun_prop))))
  rintro y ⟨hy, hy'⟩
  have hf := (mem_frameEndpoints_iff_reachableFrame (by omega : n ≠ 0)).mp hy'
  obtain ⟨z, hs', he, hh⟩ := hs.follow hn hf
  obtain ⟨-, rfl⟩ := hh hd
  have ho := hf.eval_mem_orbit
  simp only [one_mul, add_sub_cancel,
    show q + (y - p) = y + (q - p) by ring] at hs' he ho
  have inside (c : ℂ) (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (h : y ∈ closedBall c r) :
      y + (q - p) ∈ closedBall c r := by
    by_cases hcy : y = c
    · rw [mem_closedBall, ← hcy, dist_comm, he]
      exact hd c hc (hcy ▸ ho)
    exact hs'.inside hn hc h hcy
  exact ⟨inside _ (by simp) hy.1, inside _ (by simp) hy.2⟩

/-- One-way inclusion of point stabilizers forces equality whenever the first
orbit is dense and the left centre has dense strict orbit. -/
theorem eq_of_stabilizer_inclusion_of_dense (hn : 1 < n) (hr : 0 < r)
    (hp : DenseOrbit n n r p) (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hq : q ∈ closedUnion r) (h : ∀ g : GG n n r r, g.val q = q → g.val p = p) :
    p = q := by
  by_contra hne
  obtain ⟨g, -, hg, hm, -⟩ := exists_conjugate_cycle_of_dense hn hr hp hc hq hne
  exact hm (h g hg)

/-- A single permutation can be required to fix the second site while moving
the first. -/
theorem exists_fix_move_of_dense (hn : 1 < n) (hr : 0 < r)
    (hp : DenseOrbit n n r p) (hc : closedUnion r ⊆ closure (strictOrbit n r leftCenter))
    (hq : q ∈ closedUnion r) (hne : p ≠ q) :
    ∃ g : GG n n r r, g.val q = q ∧ g.val p ≠ p := by
  by_contra! h
  exact hne (eq_of_stabilizer_inclusion_of_dense hn hr hp hc hq h)

end TDCSG.Supercritical
