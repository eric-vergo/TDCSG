/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Renormalization of folded switch walks

Negating the right-layer coordinates of a normalized two-disk walk puts both layers in the
same disk. A switch acts on the folded disk by `z ↦ ζ ^ k - z`, where `ζ` is the positive
rotation factor. Folded switches, rotations, and conjugation stay in the union of the physical
orbits of the seed and its images under negation and conjugation.

A family of folded return words carries offsets in prescribed convex polygons to new offsets.
If each return rescaled by `x ↦ -e • conj x` is a composition of returns, the same holds at
every scale. The domain and substitution hypotheses can be checked just at the vertices.
-/

@[expose] public section

open Complex Metric Set
open scoped Real ComplexConjugate

namespace TDCSG.CriticalRadius.FoldedWalk

/-- The rotation factor `exp (2πi / n)`. -/
noncomputable def zeta (n : ℕ) : ℂ := Letter.factor n .aInv

theorem zeta_eq_exp (n : ℕ) : zeta n = exp (2 * π * I / n) := rfl

/-- A switch between the two disks after folding both layers onto the left disk. -/
noncomputable def step (n k : ℕ) : ℂ →ᵃ[ℝ] ℂ :=
  AffineMap.const ℝ ℂ (zeta n ^ k) - AffineMap.id ℝ ℂ

@[simp]
theorem step_apply (n k : ℕ) (z : ℂ) : step n k z = zeta n ^ k - z := rfl

/-- A word of folded switches read left to right. -/
noncomputable def word (n : ℕ) : List ℕ → ℂ →ᵃ[ℝ] ℂ
  | [] => AffineMap.id ℝ ℂ
  | k :: w => (word n w).comp (step n k)

@[simp]
theorem word_nil (n : ℕ) (z : ℂ) : word n [] z = z := rfl

@[simp]
theorem word_cons (n k : ℕ) (w : List ℕ) (z : ℂ) :
    word n (k :: w) z = word n w (step n k z) := rfl

/-- A folded word is valid if every intermediate point, including both endpoints, belongs
to the closed disk of radius `R` about zero. -/
def WordValid (n : ℕ) (R : ℝ) : List ℕ → ℂ → Prop
  | [], z => ‖z‖ ≤ R
  | k :: w, z => ‖z‖ ≤ R ∧ WordValid n R w (step n k z)

@[simp]
theorem wordValid_nil {n : ℕ} {R : ℝ} {z : ℂ} :
    WordValid n R [] z ↔ ‖z‖ ≤ R := Iff.rfl

@[simp]
theorem wordValid_cons {n k : ℕ} {R : ℝ} {w : List ℕ} {z : ℂ} :
    WordValid n R (k :: w) z ↔ ‖z‖ ≤ R ∧ WordValid n R w (step n k z) := Iff.rfl

/-- The final change of coordinates is a rotation followed by optional conjugation. -/
noncomputable def post (n k : ℕ) (c : Bool) : ℂ →ᵃ[ℝ] ℂ :=
  let f := (LinearMap.mulLeft ℝ (zeta n ^ k)).toAffineMap
  if c then Complex.conjAe.toLinearMap.toAffineMap.comp f else f

@[simp]
theorem post_apply (n k : ℕ) (c : Bool) (z : ℂ) :
    post n k c z = if c then conj (zeta n ^ k * z) else zeta n ^ k * z := by
  cases c <;> rfl

/-- The map on offsets at the seed `u` induced by a folded word and its final change of
coordinates. -/
noncomputable def offset (n : ℕ) (u : ℂ) (w : List ℕ) (k : ℕ) (c : Bool) : ℂ →ᵃ[ℝ] ℂ :=
  (post n k c).comp ((word n w).comp (AffineMap.const ℝ ℂ u + AffineMap.id ℝ ℂ)) -
    AffineMap.const ℝ ℂ u

@[simp]
theorem offset_apply (n : ℕ) (u : ℂ) (w : List ℕ) (k : ℕ) (c : Bool) (x : ℂ) :
    offset n u w k c x = post n k c (word n w (u + x)) - u := rfl

/-- The rescaling of offsets by a negative real factor and conjugation. -/
noncomputable def scale (e : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  (-e • Complex.conjAe.toLinearMap).toAffineMap

@[simp]
theorem scale_apply (e : ℝ) (x : ℂ) : scale e x = -e • conj x := rfl

/-- The convex polygon with the given vertices. -/
noncomputable def polygon (V : List ℂ) : Set ℂ := convexHull ℝ {x | x ∈ V}

/-- Following the listed maps from `x` ends at `y`, and each map is applied in its polygon. -/
def IsComposite {ι : Type*} (F : ι → ℂ →ᵃ[ℝ] ℂ) (V : ι → List ℂ) :
    List ι → ℂ → ℂ → Prop
  | [], x, y => x = y
  | i :: l, x, y => x ∈ polygon (V i) ∧ IsComposite F V l (F i x) y

@[simp]
theorem isComposite_nil {ι : Type*} {F : ι → ℂ →ᵃ[ℝ] ℂ} {V : ι → List ℂ} {x y : ℂ} :
    IsComposite F V [] x y ↔ x = y := Iff.rfl

@[simp]
theorem isComposite_cons {ι : Type*} {F : ι → ℂ →ᵃ[ℝ] ℂ} {V : ι → List ℂ}
    {i : ι} {l : List ι} {x y : ℂ} :
    IsComposite F V (i :: l) x y ↔ x ∈ polygon (V i) ∧ IsComposite F V l (F i x) y :=
  Iff.rfl

/-- The determinant of `b - a` and `q - a` in the standard real coordinates on `ℂ`. -/
def orientedArea (a b q : ℂ) : ℝ := (conj (b - a) * (q - a)).im

theorem orientedArea_eq (a b q : ℂ) :
    orientedArea a b q = (b.re - a.re) * (q.im - a.im) - (b.im - a.im) * (q.re - a.re) := by
  simp only [orientedArea, mul_im, conj_re, conj_im, sub_re, sub_im]
  ring

/-- A point to the left of or on all three sides of a positively oriented triangle lies in
the convex hull of any set containing its vertices. -/
theorem mem_convexHull_of_orientedArea {s : Set ℂ} {a b c q : ℂ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (habc : 0 < orientedArea a b c)
    (hab : 0 ≤ orientedArea a b q) (hbc : 0 ≤ orientedArea b c q)
    (hca : 0 ≤ orientedArea c a q) : q ∈ convexHull ℝ s := by
  let d := orientedArea a b c
  have hd : 0 < d := habc
  refine mem_convexHull_of_exists_fintype
    ![orientedArea b c q / d, orientedArea c a q / d, orientedArea a b q / d] ![a, b, c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    exacts [div_nonneg hbc hd.le, div_nonneg hca hd.le, div_nonneg hab hd.le]
  · rw [Fin.sum_univ_three]
    change orientedArea b c q / d + orientedArea c a q / d + orientedArea a b q / d = 1
    field_simp [hd.ne']
    simp only [d, orientedArea_eq]
    ring
  · intro i
    fin_cases i
    exacts [ha, hb, hc]
  · rw [Fin.sum_univ_three]
    change (orientedArea b c q / d) • a + (orientedArea c a q / d) • b +
      (orientedArea a b q / d) • c = q
    apply Complex.ext <;>
      simp only [add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
        sub_zero] <;>
      field_simp [hd.ne'] <;>
      simp only [d, orientedArea_eq] <;> ring

/-- A positively oriented triangle of vertices certifies membership in the polygon. -/
theorem mem_polygon_of_orientedArea {V : List ℂ} {a b c q : ℂ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (habc : 0 < orientedArea a b c)
    (hab : 0 ≤ orientedArea a b q) (hbc : 0 ≤ orientedArea b c q)
    (hca : 0 ≤ orientedArea c a q) : q ∈ polygon V :=
  mem_convexHull_of_orientedArea (s := {x | x ∈ V}) ha hb hc habc hab hbc hca

private theorem convex_wordValid (n : ℕ) (R : ℝ) (w : List ℕ) :
    Convex ℝ {z | WordValid n R w z} := by
  have hdisk : Convex ℝ {z : ℂ | ‖z‖ ≤ R} := by
    simpa only [← mem_closedBall_zero_iff] using! (convex_closedBall (0 : ℂ) R)
  induction w with
  | nil => exact hdisk
  | cons k w ih => exact hdisk.inter (ih.affine_preimage (step n k))

private theorem convex_isComposite {ι : Type*} (F : ι → ℂ →ᵃ[ℝ] ℂ) (V : ι → List ℂ)
    (l : List ι) (f g : ℂ →ᵃ[ℝ] ℂ) : Convex ℝ {x | IsComposite F V l (f x) (g x)} := by
  induction l generalizing f g with
  | nil =>
    have h := (convex_singleton (𝕜 := ℝ) (0 : ℂ)).affine_preimage (f - g)
    simpa only [Set.preimage, Set.mem_singleton_iff, sub_apply, sub_eq_zero, isComposite_nil]
      using h
  | cons i l ih =>
    exact ((convex_convexHull ℝ _).affine_preimage f).inter (ih ((F i).comp f) g)

/-- The physical point represented by the folded coordinate `z` in the left disk’s chart. -/
def physical (z : ℂ) : ℂ := 2 * z - 1

/-- The physical orbits of the seed and its images under negation and conjugation. -/
def symmetrizedOrbit (n : ℕ) (r : ℝ) (p : ℂ) : Set ℂ :=
  ⋃ q ∈ ({p, -p, conj p, -conj p} : Set ℂ), orbit n n r r q

/-- Membership in the physical left disk is a norm bound in the folded chart. -/
theorem physical_mem_leftDisk {r : ℝ} {z : ℂ} :
    physical z ∈ leftDisk r ↔ ‖z‖ ≤ r / 2 := by
  change dist (2 * z - 1) (-1) ≤ r ↔ ‖z‖ ≤ r / 2
  simp only [dist_eq_norm, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_ofNat]
  constructor <;> intro h <;> linarith only [h]

private theorem factor_mul_zeta (n : ℕ) : Letter.factor n .a * zeta n = 1 := by
  simp only [zeta, Letter.factor, ← exp_add, neg_add_cancel, exp_zero]

/-- Conjugation exchanges the generating rotation factor and the positive rotation factor. -/
theorem conj_factor_a (n : ℕ) : conj (Letter.factor n .a) = zeta n := by
  rw [zeta, Letter.factor, Letter.factor, ← exp_conj]
  congr 1
  simp [conj_ofReal, map_ofNat, map_natCast]
  ring

theorem zeta_pow_order {n : ℕ} (hn : n ≠ 0) : zeta n ^ n = 1 := by
  rw [← conj_factor_a, ← map_pow]
  change conj (exp (-(2 * π * I / n)) ^ n) = 1
  rw [exp_rotationAngle_pow_self hn, map_one]

/-- Negating the plane exchanges disk rotations about opposite centers. -/
theorem neg_diskPerm (n : ℕ) (r : ℝ) (c z : ℂ) :
    -(diskPerm n c r z) = diskPerm n (-c) r (-z) := by
  have hd : -z ∈ closedBall (-c) r ↔ z ∈ closedBall c r := by
    simp only [mem_closedBall, dist_neg_neg]
  by_cases hz : z ∈ closedBall c r
  · simp only [diskPerm_apply, diskRotation_of_mem hz, diskRotation_of_mem (hd.2 hz), rotation]
    ring
  · simp only [diskPerm_apply, diskRotation_of_notMem hz, diskRotation_of_notMem (hd.not.2 hz)]

private theorem conj_diskPerm (n : ℕ) (r : ℝ) {c : ℂ} (hc : conj c = c) (z : ℂ) :
    conj (diskPerm n c r z) = (diskPerm n c r)⁻¹ (conj z) := by
  symm
  rw [Equiv.Perm.inv_eq_iff_eq]
  symm
  have hball (y : ℂ) : conj y ∈ closedBall c r ↔ y ∈ closedBall c r := by
    have hd : dist (conj y) c = dist y c := calc
      _ = dist (conj y) (conj c) := by rw [hc]
      _ = _ := by rw [dist_eq_norm, ← map_sub, norm_conj, ← dist_eq_norm]
    simp only [mem_closedBall, hd]
  by_cases hz : z ∈ closedBall c r
  · have hcz : conj (rotation n c z) ∈ closedBall c r := by
      rw [← diskRotation_of_mem (n := n) hz]
      exact (hball _).2 (mapsTo_diskRotation n c r hz)
    simp only [diskPerm_apply]
    rw [diskRotation_of_mem hz, diskRotation_of_mem hcz]
    change c + Letter.factor n .a * (conj (c + Letter.factor n .a * (z - c)) - c) = conj z
    rw [map_add, hc, add_sub_cancel_left, map_mul, conj_factor_a, ← mul_assoc, factor_mul_zeta,
      one_mul, map_sub, hc, add_sub_cancel]
  · simp only [diskPerm_apply, diskRotation_of_notMem hz,
      diskRotation_of_notMem ((hball z).not.2 hz)]

private theorem map_mem_orbit {n : ℕ} {r : ℝ} (hn : n ≠ 0) (σ : ℂ → ℂ)
    {gA gB : Equiv.Perm ℂ} (hgA : gA ∈ GG n n r r) (hgB : gB ∈ GG n n r r)
    (hA : ∀ x, σ (permA n r x) = gA (σ x)) (hB : ∀ x, σ (permB n r x) = gB (σ x))
    {p x : ℂ} (hx : x ∈ orbit n n r r p) :
    σ x ∈ orbit n n r r (σ p) := by
  refine orbit_subset (S := σ ⁻¹' orbit n n r r (σ p)) (mem_orbit_self n n r r _) ?_ ?_ hx
  · refine mem_preserving_of_mapsTo hn (iterate_genA_self hn r) fun y hy ↦ ?_
    change σ (permA n r y) ∈ orbit n n r r (σ p)
    rw [hA]
    exact apply_mem_orbit hgA hy
  · refine mem_preserving_of_mapsTo hn (iterate_genB_self hn r) fun y hy ↦ ?_
    change σ (permB n r y) ∈ orbit n n r r (σ p)
    rw [hB]
    exact apply_mem_orbit hgB hy

/-- Negation exchanges the two equal disks and transports their orbits. -/
theorem neg_mem_orbit {n : ℕ} {r : ℝ} {p x : ℂ} (hn : n ≠ 0)
    (hx : x ∈ orbit n n r r p) : -x ∈ orbit n n r r (-p) := by
  refine map_mem_orbit hn Neg.neg (permB_mem_GG n n r r) (permA_mem_GG n n r r) ?_ ?_ hx
  · have hcenter : -leftCenter = rightCenter := by simp [leftCenter, rightCenter]
    simpa only [hcenter, permA, permB] using neg_diskPerm n r leftCenter
  · have hcenter : -rightCenter = leftCenter := by simp [leftCenter, rightCenter]
    simpa only [hcenter, permA, permB] using neg_diskPerm n r rightCenter

/-- Conjugation reverses the two turns and transports their orbits. -/
theorem conj_mem_orbit {n : ℕ} {r : ℝ} {p x : ℂ} (hn : n ≠ 0)
    (hx : x ∈ orbit n n r r p) : conj x ∈ orbit n n r r (conj p) := by
  refine map_mem_orbit hn conj (inv_mem (permA_mem_GG n n r r))
    (inv_mem (permB_mem_GG n n r r)) (conj_diskPerm n r ?_) (conj_diskPerm n r ?_) hx
  · simp [leftCenter]
  · simp [rightCenter]

/-- Negation preserves the symmetrized orbit. -/
theorem neg_mem_symmetrizedOrbit {n : ℕ} {r : ℝ} {p x : ℂ} (hn : n ≠ 0)
    (hx : x ∈ symmetrizedOrbit n r p) : -x ∈ symmetrizedOrbit n r p := by
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨-q, ?_, neg_mem_orbit hn hx⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg _)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (neg_neg _)))

/-- Conjugation preserves the symmetrized orbit. -/
theorem conj_mem_symmetrizedOrbit {n : ℕ} {r : ℝ} {p x : ℂ} (hn : n ≠ 0)
    (hx : x ∈ symmetrizedOrbit n r p) : conj x ∈ symmetrizedOrbit n r p := by
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨conj q, ?_, conj_mem_orbit hn hx⟩
  · simp only [mem_insert_iff, mem_singleton_iff] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (map_neg _ _)))
    · exact Or.inl (conj_conj _)
    · exact Or.inr (Or.inl (by rw [map_neg, conj_conj]))

private theorem apply_mem_symmetrizedOrbit {n : ℕ} {r : ℝ} {p x : ℂ} {g : Equiv.Perm ℂ}
    (hg : g ∈ GG n n r r) (hx : x ∈ symmetrizedOrbit n r p) :
    g x ∈ symmetrizedOrbit n r p := by
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion₂.2 ⟨q, hq, apply_mem_orbit hg hx⟩

/-- Powers of the left generator act by rotation in folded coordinates. -/
theorem permA_pow_physical {n k : ℕ} {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r / 2) :
    (permA n r ^ k) (physical z) = physical (Letter.factor n .a ^ k * z) := by
  rw [Equiv.Perm.coe_pow, show (permA n r : ℂ → ℂ) = diskRotation n leftCenter r from rfl,
    iterate_diskRotation_of_mem (physical_mem_leftDisk.2 hz), iterate_rotation]
  change -1 + Letter.factor n .a ^ k * ((2 * z - 1) - (-1)) = 2 * (Letter.factor n .a ^ k * z) - 1
  ring

/-- Opposite powers of the rotation factor cancel. -/
theorem factor_pow_mul_zeta_pow (n k : ℕ) :
    Letter.factor n .a ^ k * zeta n ^ k = 1 := by
  rw [← mul_pow, factor_mul_zeta, one_pow]

/-- In the frame of the corresponding disk rotation, a valid switch is negation. -/
theorem permA_pow_physical_step {n k : ℕ} {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r / 2)
    (hw : ‖step n k z‖ ≤ r / 2) :
    (permA n r ^ k) (physical (step n k z)) = -(permA n r ^ k) (physical z) := by
  rw [permA_pow_physical hz, permA_pow_physical hw, step_apply, mul_sub,
    factor_pow_mul_zeta_pow]
  unfold physical
  ring

/-- A folded switch with both endpoints in the disk preserves the symmetrized orbit. -/
theorem step_mem_symmetrizedOrbit {n k : ℕ} {r : ℝ} {p z : ℂ} (hn : n ≠ 0)
    (hz : ‖z‖ ≤ r / 2) (hw : ‖step n k z‖ ≤ r / 2)
    (h : physical z ∈ symmetrizedOrbit n r p) :
    physical (step n k z) ∈ symmetrizedOrbit n r p := by
  let g := permA n r ^ k
  have hg : g ∈ GG n n r r := pow_mem (permA_mem_GG n n r r) k
  have he : g (physical (step n k z)) = -g (physical z) := permA_pow_physical_step hz hw
  have hm := apply_mem_symmetrizedOrbit (inv_mem hg)
    (neg_mem_symmetrizedOrbit hn (apply_mem_symmetrizedOrbit hg h))
  rw [← he] at hm
  simpa using hm

/-- The initial point of a valid word is in the folded disk. -/
theorem WordValid.norm_le {n : ℕ} {R : ℝ} {z : ℂ} {w : List ℕ}
    (h : WordValid n R w z) : ‖z‖ ≤ R := by
  cases w
  · exact h
  · exact h.1

/-- A valid folded word preserves membership in the symmetrized orbit in both directions. -/
theorem word_mem_symmetrizedOrbit_iff {n : ℕ} {r : ℝ} {p z : ℂ} {w : List ℕ} (hn : n ≠ 0)
    (hw : WordValid n (r / 2) w z) :
    physical (word n w z) ∈ symmetrizedOrbit n r p ↔ physical z ∈ symmetrizedOrbit n r p := by
  induction w generalizing z with
  | nil => rfl
  | cons k w ih =>
    rw [word_cons, ih hw.2]
    refine ⟨fun h ↦ ?_, step_mem_symmetrizedOrbit hn hw.1 hw.2.norm_le⟩
    have hstep : step n k (step n k z) = z := by simp only [step_apply]; ring
    have hz : ‖step n k (step n k z)‖ ≤ r / 2 := hstep.symm ▸ hw.1
    simpa only [hstep] using step_mem_symmetrizedOrbit hn hw.2.norm_le hz h

/-- A valid folded word preserves the symmetrized orbit. -/
theorem word_mem_symmetrizedOrbit {n : ℕ} {r : ℝ} {p z : ℂ} {w : List ℕ} (hn : n ≠ 0)
    (hw : WordValid n (r / 2) w z) (hz : physical z ∈ symmetrizedOrbit n r p) :
    physical (word n w z) ∈ symmetrizedOrbit n r p :=
  (word_mem_symmetrizedOrbit_iff hn hw).2 hz

private theorem norm_word_le {n : ℕ} {R : ℝ} {z : ℂ} {w : List ℕ}
    (h : WordValid n R w z) : ‖word n w z‖ ≤ R := by
  induction w generalizing z with
  | nil => exact h
  | cons k w ih => exact ih h.2

/-- A rotation in the folded disk preserves membership in the symmetrized orbit in both
directions. -/
theorem rotate_mem_symmetrizedOrbit_iff {n k : ℕ} {r : ℝ} {p z : ℂ}
    (hz : ‖z‖ ≤ r / 2) :
    physical (zeta n ^ k * z) ∈ symmetrizedOrbit n r p ↔
      physical z ∈ symmetrizedOrbit n r p := by
  have hw : ‖zeta n ^ k * z‖ ≤ r / 2 := by
    simpa only [norm_mul, norm_pow, zeta, Letter.norm_factor, one_pow, one_mul] using hz
  let g := permA n r ^ k
  have hg : g ∈ GG n n r r := pow_mem (permA_mem_GG n n r r) k
  have he : g (physical (zeta n ^ k * z)) = physical z := by
    rw [show g (physical (zeta n ^ k * z)) = _ from permA_pow_physical hw, ← mul_assoc,
      factor_pow_mul_zeta_pow, one_mul]
  refine ⟨fun h ↦ he ▸ apply_mem_symmetrizedOrbit hg h, fun h ↦ ?_⟩
  have hm := apply_mem_symmetrizedOrbit (inv_mem hg) h
  rw [← he] at hm
  simpa using hm

/-- The final change of folded coordinates preserves the symmetrized orbit inside the disk. -/
theorem post_mem_symmetrizedOrbit {n k : ℕ} {r : ℝ} {p z : ℂ} {c : Bool} (hn : n ≠ 0)
    (hz : ‖z‖ ≤ r / 2) (h : physical z ∈ symmetrizedOrbit n r p) :
    physical (post n k c z) ∈ symmetrizedOrbit n r p := by
  have hrot : physical (zeta n ^ k * z) ∈ symmetrizedOrbit n r p :=
    (rotate_mem_symmetrizedOrbit_iff hz).2 h
  cases c
  · exact hrot
  · simpa only [post_apply, Bool.true_eq, ite_true, physical, map_sub, map_mul, map_ofNat, map_one]
      using! (conj_mem_symmetrizedOrbit hn hrot)

/-- A finite physical orbit has finite symmetrized orbit. -/
theorem finite_symmetrizedOrbit {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (hp : (orbit n n r r p).Finite) : (symmetrizedOrbit n r p).Finite := by
  have hneg {q : ℂ} (h : (orbit n n r r q).Finite) : (orbit n n r r (-q)).Finite := by
    refine (h.image Neg.neg).subset fun x hx ↦ ⟨-x, ?_, neg_neg _⟩
    simpa only [neg_neg] using neg_mem_orbit hn hx
  have hconj {q : ℂ} (h : (orbit n n r r q).Finite) : (orbit n n r r (conj q)).Finite := by
    refine (h.image conj).subset fun x hx ↦ ⟨conj x, ?_, conj_conj _⟩
    simpa only [conj_conj] using conj_mem_orbit hn hx
  have hs : ({p, -p, conj p, -conj p} : Set ℂ).Finite :=
    (((finite_singleton (-conj p)).insert (conj p)).insert (-p)).insert p
  refine hs.biUnion fun q hq ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl
  exacts [hp, hneg hp, hconj hp, hneg (hconj hp)]

private theorem renormalize {ι : Type*} (F : ι → ℂ →ᵃ[ℝ] ℂ) (V : ι → List ℂ) (l : ι → List ι)
    (S : ℂ → ℂ) (R : ℂ → ℂ → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hreal : ∀ i x, x ∈ polygon (V i) → R x (F i x))
    (hsub : ∀ i x, x ∈ polygon (V i) → IsComposite F V (l i) (S x) (S (F i x))) (m : ℕ) :
    ∀ i x, x ∈ polygon (V i) → R (S^[m] x) (S^[m] (F i x)) := by
  induction m with
  | zero => exact hreal
  | succ m ih =>
    have hchain : ∀ l x y, IsComposite F V l x y → R (S^[m] x) (S^[m] y) := by
      intro l
      induction l with
      | nil => rintro x _ rfl; exact hrefl _
      | cons i l ihl =>
        rintro x y ⟨hx, hrest⟩
        exact htrans (ih i x hx) (ihl (F i x) y hrest)
    intro i x hx
    simpa only [Function.iterate_succ_apply] using hchain _ _ _ (hsub i x hx)

private theorem iterate_scale_zero (e : ℝ) (m : ℕ) : (scale e)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, scale_apply, map_zero, smul_zero]

private theorem norm_iterate_scale {e : ℝ} (he : 0 ≤ e) (m : ℕ) (x : ℂ) :
    ‖(scale e)^[m] x‖ = e ^ m * ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', scale_apply, norm_smul, norm_neg, Real.norm_of_nonneg he,
      norm_conj, ih, pow_succ']
    ring

/-- A folded-return certificate proves that the physical seed has an infinite orbit.
Each word is valid at the vertices of its polygon, and the corresponding substitution there
realizes the return at the smaller scale. One nonzero return from zero supplies infinitely many
distinct endpoints. -/
theorem infinite_orbit_of_certificate {ι : Type*} {n : ℕ} {r e : ℝ} {u : ℂ}
    (hn : n ≠ 0) (he : 0 < e) (he₁ : e < 1) (w : ι → List ℕ) (k : ι → ℕ) (c : ι → Bool)
    (V : ι → List ℂ) (l : ι → List ι)
    (hw : ∀ i x, x ∈ V i → WordValid n (r / 2) (w i) (u + x))
    (hsub : let F := fun i ↦ offset n u (w i) (k i) (c i)
      ∀ i x, x ∈ V i → IsComposite F V (l i) (scale e x) (scale e (F i x)))
    {A : ι} (hzero : 0 ∈ V A) (hne : offset n u (w A) (k A) (c A) 0 ≠ 0) :
    (orbit n n r r (physical u)).Infinite := by
  let F := fun i ↦ offset n u (w i) (k i) (c i)
  let S := symmetrizedOrbit n r (physical u)
  let R := fun x y : ℂ ↦ physical (u + x) ∈ S → physical (u + y) ∈ S
  have hreal (i : ι) (x : ℂ) (hx : x ∈ polygon (V i)) : R x (F i x) := by
    have hvalid : WordValid n (r / 2) (w i) (u + x) := by
      let f := AffineMap.const ℝ ℂ u + AffineMap.id ℝ ℂ
      exact convexHull_min (fun v hv ↦ hw i v hv)
        ((convex_wordValid n (r / 2) (w i)).affine_preimage f) hx
    intro hxS
    have h := post_mem_symmetrizedOrbit (k := k i) (c := c i) hn (norm_word_le hvalid)
      (word_mem_symmetrizedOrbit hn hvalid hxS)
    have heq : u + F i x = post n (k i) (c i) (word n (w i) (u + x)) := by
      rw [show F i x = _ from offset_apply n u (w i) (k i) (c i) x]
      abel
    rwa [heq]
  have hclos (i : ι) (x : ℂ) (hx : x ∈ polygon (V i)) :
      IsComposite F V (l i) (scale e x) (scale e (F i x)) :=
    convexHull_min (fun v hv ↦ hsub i v hv)
      (convex_isComposite F V (l i) (scale e) ((scale e).comp (F i))) hx
  have hstart : physical (u + 0) ∈ S := by
    rw [add_zero]
    exact mem_iUnion₂.2 ⟨_, mem_insert _ _, mem_orbit_self n n r r _⟩
  have hend (m : ℕ) : physical (u + (scale e)^[m] (F A 0)) ∈ S := by
    have hm := renormalize F V l (scale e) R (fun _ h ↦ h) (fun h₁ h₂ h ↦ h₂ (h₁ h))
      hreal hclos m A 0 (subset_convexHull ℝ {x | x ∈ V A} hzero)
    apply hm
    rwa [iterate_scale_zero]
  have hinj : Function.Injective (fun m : ℕ ↦ physical (u + (scale e)^[m] (F A 0))) := by
    intro m j h
    have hs : (scale e)^[m] (F A 0) = (scale e)^[j] (F A 0) := by
      dsimp only [physical] at h
      linear_combination (1 / 2 : ℂ) * h
    have hnorm := congrArg norm hs
    rw [norm_iterate_scale he.le, norm_iterate_scale he.le] at hnorm
    exact (pow_right_strictAnti₀ he he₁).injective
      (mul_right_cancel₀ (norm_ne_zero_iff.2 hne) hnorm)
  intro hfin
  exact infinite_range_of_injective hinj ((finite_symmetrizedOrbit hn hfin).subset
    (by rintro _ ⟨m, rfl⟩; exact hend m))

/-- A folded-return certificate proves that the matching two-disk group is infinite. -/
theorem infinite_GG_of_certificate {ι : Type*} {n : ℕ} {r e : ℝ} {u : ℂ}
    (hn : n ≠ 0) (he : 0 < e) (he₁ : e < 1) (w : ι → List ℕ) (k : ι → ℕ) (c : ι → Bool)
    (V : ι → List ℂ) (l : ι → List ι)
    (hw : ∀ i x, x ∈ V i → WordValid n (r / 2) (w i) (u + x))
    (hsub : let F := fun i ↦ offset n u (w i) (k i) (c i)
      ∀ i x, x ∈ V i → IsComposite F V (l i) (scale e x) (scale e (F i x)))
    {A : ι} (hzero : 0 ∈ V A) (hne : offset n u (w A) (k A) (c A) 0 ≠ 0) :
    Infinite (GG n n r r) :=
  infinite_GG_of_infinite_orbit
    (infinite_orbit_of_certificate hn he he₁ w k c V l hw hsub hzero hne)

/-- The matching critical radius is at most the radius of a folded-return certificate. -/
theorem criticalRadius_le_of_certificate {ι : Type*} {n : ℕ} {r e : ℝ} {u : ℂ}
    (hn : n ≠ 0) (he : 0 < e) (he₁ : e < 1) (w : ι → List ℕ) (k : ι → ℕ) (c : ι → Bool)
    (V : ι → List ℂ) (l : ι → List ι)
    (hw : ∀ i x, x ∈ V i → WordValid n (r / 2) (w i) (u + x))
    (hsub : let F := fun i ↦ offset n u (w i) (k i) (c i)
      ∀ i x, x ∈ V i → IsComposite F V (l i) (scale e x) (scale e (F i x)))
    {A : ι} (hzero : 0 ∈ V A) (hne : offset n u (w A) (k A) (c A) 0 ≠ 0) :
    criticalRadius n ≤ r :=
  criticalRadius_le (infinite_GG_of_certificate hn he he₁ w k c V l hw hsub hzero hne)

end TDCSG.CriticalRadius.FoldedWalk

end
