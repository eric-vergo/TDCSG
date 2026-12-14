/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.LossCirculation
public import TDCSG.Physics.HiddenLocation
import Mathlib.Tactic

/-!
# Channel identities for the weighted loss certificate

Each route writes an erased word and a packed survivor word. Together these
must specify the physical input, even when a survivor word alone repeats.
-/

@[expose] public noncomputable section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.LossCirculation

variable {G X I E Y : Type*}

/-- The Kraus matrix for one lost word, with the route probability factored out. -/
def lossBranch (lost : X → E) (kept : X → Y) (e : E) : Matrix Y X ℂ := by
  classical
  exact Matrix.of fun r x ↦ if lost x = e ∧ kept x = r then 1 else 0

/-- The diagonal erased effect only needs injectivity of the split register.
The output register can have collisions between different lost words. -/
theorem lossBranch_gram [DecidableEq X] [DecidableEq E] [Fintype Y] (lost : X → E) (kept : X → Y)
    (h : Function.Injective fun x ↦ (lost x, kept x)) (e : E) :
    (lossBranch lost kept e)ᴴ * lossBranch lost kept e =
      Matrix.diagonal fun x ↦ if lost x = e then 1 else 0 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [lossBranch, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (kept x)]
  · by_cases hxy : x = y
    · subst y
      by_cases hx : lost x = e <;> simp [hx]
    · by_cases hx : lost x = e
      · by_cases hy : lost y = e
        · have hk : kept y ≠ kept x := fun he ↦ hxy (h (Prod.ext (hx.trans hy.symm) he.symm))
          simp [hx, hy, hxy, hk]
        · simp [hy, hxy]
      · simp [hx, hxy]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- On either route the probability-weighted noise branch has the tagged
erased effect as its Gram matrix, up to its route weight. -/
theorem scaled_lossBranch_gram [DecidableEq X] [DecidableEq E] [Fintype Y]
    (lost : X → E) (kept : X → Y) (h : Function.Injective fun x ↦ (lost x, kept x))
    (e : E) (a : ℂ) :
    (a • lossBranch lost kept e)ᴴ * (a • lossBranch lost kept e) =
      (conj a * a) • Matrix.diagonal (fun x ↦ if lost x = e then 1 else 0) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    lossBranch_gram lost kept h]
  rfl

/-- If the retained label specifies the row, different erased sectors
also have zero mixed Gram matrix. -/
theorem lossBranch_cross [Fintype Y] (lost : X → E) (kept : X → Y)
    (h : Function.Injective kept) {e f : E} (hef : e ≠ f) :
    (lossBranch lost kept e)ᴴ * lossBranch lost kept f = 0 := by
  classical
  ext x y
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro r _
  simp only [lossBranch, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hx : lost x = e ∧ kept x = r
  · by_cases hy : lost y = f ∧ kept y = r
    · obtain rfl := h (hx.2.trans hy.2.symm)
      exact (hef (hx.1.symm.trans hy.1)).elim
    · simp [hy]
  · simp [hx]

/-- The classically flagged output keeps only the diagonal route blocks
of the coherently routed output. -/
def flagged [Fintype X] (a : G → ℂ) (lost : G → X → E) (kept : G → X → Y)
    (ρ : Matrix X X ℂ) : Matrix (G × Y) (G × Y) ℂ := by
  classical
  exact Matrix.of fun p q ↦
    if p.1 = q.1 then HiddenLocation.coherent a lost kept ρ p q else 0

private theorem route_entry_zero [Fintype X] (a : G → ℂ) (lost : G → X → E)
    (kept : G → X → Y) (ρ : Matrix X X ℂ) (routeOf : Y → G)
    (h : ∀ s x, routeOf (kept s x) = s) (s : G) (r u : Y)
    (hne : routeOf r ≠ s ∨ routeOf u ≠ s) :
    HiddenLocation.coherent a lost kept ρ (s, r) (s, u) = 0 := by
  classical
  simp only [HiddenLocation.coherent, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  rcases hne with hr | hu
  · have hk : kept s x ≠ r := fun he ↦ hr ((congrArg routeOf he).symm.trans (h s x))
    simp [hk]
  · have hk : kept s y ≠ u := fun he ↦ hu ((congrArg routeOf he).symm.trans (h s y))
    simp [hk]

/-- Disjoint packed images of two routes define a flag lookup on the
occupied outputs. -/
theorem exists_routeOf_of_disjoint (kept : Bool → X → Y)
    (h : Disjoint (Set.range (kept false)) (Set.range (kept true))) :
    ∃ routeOf : Y → Bool, ∀ r x, routeOf (kept r x) = r := by
  classical
  refine ⟨fun y ↦ if y ∈ Set.range (kept false) then false else true, ?_⟩
  intro r x
  cases r with
  | false => simp
  | true =>
    have hn : kept true x ∉ Set.range (kept false) :=
      fun hm ↦ Set.disjoint_left.mp h hm ⟨x, rfl⟩
    simp [hn]

/-- Disjoint route images suffice to reattach a classical flag. No row
identification is needed in either image. -/
theorem flagged_recover_flag [Fintype X] [Fintype G] (a : G → ℂ)
    (lost : G → X → E) (kept : G → X → Y) (ρ : Matrix X X ℂ) (routeOf : Y → G)
    (h : ∀ s x, routeOf (kept s x) = s) (r u : Y) :
    flagged a lost kept ρ (routeOf r, r) (routeOf u, u) =
      HiddenLocation.packed a lost kept ρ r u := by
  classical
  by_cases hs : routeOf r = routeOf u
  · simp only [flagged, Matrix.of_apply, hs, ↓reduceIte, HiddenLocation.packed]
    symm
    apply Finset.sum_eq_single_of_mem (routeOf u) (Finset.mem_univ _)
    intro s _ hne
    exact route_entry_zero a lost kept ρ routeOf h s r u (Or.inr (Ne.symm hne))
  · simp only [flagged, Matrix.of_apply, hs, ↓reduceIte, HiddenLocation.packed]
    symm
    apply Finset.sum_eq_zero
    intro s _
    apply route_entry_zero a lost kept ρ routeOf h s r u
    exact or_iff_not_imp_left.mpr fun hr ↦ fun hu ↦ hs ((not_not.mp hr).trans hu.symm)

/-- Flagged entries outside the canonical copy of the packed basis vanish. -/
theorem flagged_off_image [Fintype X] (a : G → ℂ) (lost : G → X → E)
    (kept : G → X → Y) (ρ : Matrix X X ℂ) (routeOf : Y → G)
    (h : ∀ s x, routeOf (kept s x) = s) (s t : G) (r u : Y)
    (hne : routeOf r ≠ s ∨ routeOf u ≠ t) :
    flagged a lost kept ρ (s, r) (t, u) = 0 := by
  classical
  by_cases hs : s = t
  · subst t
    simpa [flagged] using route_entry_zero a lost kept ρ routeOf h s r u hne
  · simp [flagged, hs]

variable [DecidableEq I]

/-- If a finite matrix family implements the identity channel on every
matrix unit, every member of the family is a scalar matrix. -/
theorem branch_scalar_of_identity {J : Type*} [Fintype J] (T : J → Matrix I I ℂ)
    (identity : ∀ i j u v : I, ∑ a, T a i j * conj (T a u v) =
      if i = j ∧ u = v then 1 else 0) (a : J) :
    ∃ c : ℂ, T a = Matrix.diagonal fun _ ↦ c := by
  classical
  have hnorm (i j : I) : ∑ b, Complex.normSq (T b i j) = if i = j then 1 else 0 := by
    have h := congrArg Complex.re (identity i j i j)
    rw [Complex.re_sum] at h
    by_cases hij : i = j <;> simpa [Complex.mul_conj, hij] using h
  have hzero (z : J → ℂ) (hz : ∑ b, Complex.normSq (z b) = 0) : z a = 0 := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun b ↦ Complex.normSq (z b))
      (fun b _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ a)
    rw [hz] at h
    exact Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))
  by_cases hi : Nonempty I
  · let i₀ := Classical.choice hi
    refine ⟨T a i₀ i₀, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      have hcross := congrArg Complex.re (identity i i i₀ i₀)
      simp only [eq_self, and_self, ↓reduceIte, Complex.one_re, Complex.re_sum] at hcross
      have hh : ∑ b, Complex.normSq (T b i i - T b i₀ i₀) = 0 := by
        simp only [Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, hnorm, eq_self, ↓reduceIte, hcross]
        norm_num
      rw [Matrix.diagonal_apply_eq]
      exact sub_eq_zero.mp (hzero _ hh)
    · rw [Matrix.diagonal_apply_ne _ hij]
      apply hzero (fun b ↦ T b i j)
      simpa [hij] using hnorm i j
  · refine ⟨0, ?_⟩
    ext i
    exact (hi ⟨i⟩).elim

variable {D : Type*} [Fintype D] [Fintype I] [Fintype X] [Fintype Y] [DecidableEq Y]

/-- A trace-preserving decoder and scalar composite branches imply a scalar
Gram for each channel error on each encoder branch. -/
theorem compress_scalar_of_decoders (A : Matrix X I ℂ) (N : Matrix Y X ℂ)
    (decode : D → Matrix I Y ℂ) (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (scalar : ∀ d, ∃ c : ℂ, decode d * N * A = Matrix.diagonal fun _ ↦ c) :
    ∃ c : ℂ, Aᴴ * (Nᴴ * N) * A = Matrix.diagonal fun _ ↦ c := by
  classical
  choose c hc using scalar
  let B := N * A
  refine ⟨∑ d, conj (c d) * c d, ?_⟩
  calc
    _ = Bᴴ * B := by simp [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Bᴴ * (∑ d, (decode d)ᴴ * decode d) * B := by rw [complete, Matrix.mul_one]
    _ = ∑ d, (decode d * B)ᴴ * (decode d * B) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      have hB (d : D) : decode d * B = Matrix.diagonal fun _ ↦ c d := by
        simpa only [B, Matrix.mul_assoc] using hc d
      ext i j
      by_cases hij : i = j
      · subst j
        simp [hB, Matrix.diagonal_conjTranspose]
      · simp [hB, Matrix.diagonal_conjTranspose, hij]

/-- Exact recovery on every matrix unit meets the same bound for mixed
encoders. The branch Gram hypotheses permit any nonzero route weights. -/
theorem card_le_of_exact_circuit {P L R : Type*} [Fintype P] [Fintype L] [Fintype R]
    [DecidableEq X] (lost : X → L × R) (time : L ⊕ R → ℕ) (bound : ℕ)
    (certificate : ∀ v, (forwardRows lost time v).card ≤ bound)
    (encode : P → Matrix X I ℂ) (nonzero : ∃ p, encode p ≠ 0)
    (noise : L ⊕ R → Matrix Y X ℂ) (weight : L ⊕ R → ℂ)
    (hweight : ∀ v, weight v ≠ 0)
    (gram : ∀ v, (noise v)ᴴ * noise v = weight v • erasedEffect lost v)
    (decode : D → Matrix I Y ℂ) (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (identity : ∀ i j u v : I,
      ∑ a : D × (L ⊕ R) × P,
        (decode a.1 * noise a.2.1 * encode a.2.2) i j *
          conj ((decode a.1 * noise a.2.1 * encode a.2.2) u v) =
        if i = j ∧ u = v then 1 else 0) :
    Fintype.card I ≤ bound := by
  classical
  obtain ⟨p, hp⟩ := nonzero
  apply card_le_of_deletion_order lost time bound certificate (encode p) hp
  intro v
  obtain ⟨c, hc⟩ := compress_scalar_of_decoders (encode p) (noise v) decode complete
    (fun d ↦ branch_scalar_of_identity _ identity (d, v, p))
  rw [gram, Matrix.mul_smul, Matrix.smul_mul] at hc
  refine ⟨(weight v)⁻¹ * c, ?_⟩
  rw [← inv_smul_smul₀ (hweight v) ((encode p)ᴴ * erasedEffect lost v * encode p), hc]
  ext i j
  by_cases hij : i = j <;> simp [hij, smul_eq_mul]

end TDCSG.Physics.LossCirculation
