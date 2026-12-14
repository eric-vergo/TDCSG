/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalTensorSynthesis

/-!
# Sharp degree for positive blocks and separated real probes
-/

@[expose] public section

namespace TDCSG.Continuation.ThermalTensor

open Polynomial ThermalCover

noncomputable section

variable {s : Set ℂ} {r t : ℂ} {m d : ℕ} {p : ℂ[X]}

variable {a b : ℝ} {u v n : ℕ}

/-- Positive real odds coordinates for the exterior chart. -/
def exterior : Set ℂ := Complex.ofReal '' Set.Ioo 0 1

theorem infinite_exterior : exterior.Infinite :=
  Set.Infinite.image Complex.ofReal_injective.injOn (Set.Ioo_infinite zero_lt_one)

theorem regular_exterior (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    Regular exterior a b m := by
  rintro x ⟨y, ⟨hy, _⟩, rfl⟩
  simp only [frame, eval_mul, eval_add, eval_one, eval_C, eval_pow, eval_X]
  norm_cast
  constructor <;> positivity

theorem coprime (hb : 0 ≤ b) (hm : Even m) :
    IsCoprime (frame a 1) (frame b m) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  simp only [frame, map_mul, map_add, map_one, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_self_apply, pow_one]
  apply or_iff_not_imp_left.mpr
  intro he
  have hi : z.im = 0 := by
    rcases mul_eq_zero.mp (not_ne_iff.mp he) with h | h
    · simpa using congrArg Complex.im h
    · have ha : a ≠ 0 := by
        rintro rfl
        simp at h
      exact (mul_eq_zero.mp (show a * z.im = 0 by
        simpa using congrArg Complex.im h)).resolve_left ha
  have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  rw [← hz]
  norm_cast
  have := hm.pow_nonneg z.re
  positivity

/-- Positive real coefficients on the indicated interval, and nonnegative
everywhere below a cutoff. Higher coefficients can have either sign. -/
structure Band (p : ℂ[X]) (n u v : ℕ) : Prop where
  nonneg : ∀ j, j < n → 0 ≤ (p.coeff j).re
  pos : ∀ j, j < n → u ≤ j → j ≤ v → 0 < (p.coeff j).re

theorem Band.step (h : Band p n u v) (ha : 0 < a) (hu : u ≤ v) :
    Band (p * (1 + C (a : ℂ) * X)) n u (v + 1) := by
  have hc (j : ℕ) : ((p * (1 + C (a : ℂ) * X)).coeff (j + 1)).re =
      (p.coeff (j + 1)).re + (p.coeff j).re * a := by
    simp [mul_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]
  constructor
  · rintro (_ | j) hj
    · simpa [mul_add, ← mul_assoc] using h.nonneg 0 hj
    · rw [hc]
      exact add_nonneg (h.nonneg _ hj) (mul_nonneg (h.nonneg j (by omega)) ha.le)
  · rintro (_ | j) hj hl hh
    · simpa [mul_add, ← mul_assoc] using h.pos 0 hj hl (by omega)
    · rw [hc]
      by_cases hv : j + 1 ≤ v
      · exact add_pos_of_pos_of_nonneg (h.pos _ hj hl hv)
          (mul_nonneg (h.nonneg j (by omega)) ha.le)
      exact add_pos_of_nonneg_of_pos (h.nonneg _ hj)
        (mul_pos (h.pos j (by omega) (by omega) (by omega)) ha)

theorem Band.spread (h : Band p n u u) (ha : 0 ≤ a) (d : ℕ) :
    Band (p * frame a 1 ^ d) n u (u + d * (frame a 1).natDegree) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [pow_succ, ← mul_assoc, add_mul, one_mul, ← add_assoc]
    have h₁ := ih.step (a := 1) zero_lt_one (Nat.le_add_right ..)
    rcases ha.eq_or_lt with h | h
    · subst a
      simpa using h₁
    · have h₂ := h₁.step h (by omega)
      rw [degree_two (by exact_mod_cast h.ne' : (a : ℂ) ≠ 0)] at h₂ ⊢
      simpa [frame, mul_assoc, add_assoc] using h₂

theorem Reads.mono {e : ℕ} {f : ℂ → ℂ} (hf : Reads s r t m d f) (h : d ≤ e) :
    Reads s r t m e f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (hf.mul (.const 1 k)).congr (fun x _ ↦ mul_one _)

/-- A positive initial block obstructs low degree, even if an
unobserved tail of the numerator contains cancellations. -/
theorem Band.lower (hp : Band p n u u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : Even m)
    (hs : s.Infinite) (hg : Regular s a b m) (hf : Reads s a b m (d + 1) (target p m))
    (hu : 0 < u) (hn : n ≤ m) (hun : u < n) :
    n ≤ d * (frame a 1).natDegree + 1 := by
  by_contra! h
  let k := d * (frame a 1).natDegree
  let j := max u (k + 1)
  have hj : j < n := max_lt hun h
  have hj' : k < j := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  have he := hf.gap hs hg (coprime hb hm) j hj' (hj.trans_le hn)
  have hpos := (hp.spread ha d).pos j hj (le_max_left ..) (by unfold j k; omega)
  simp [he] at hpos

/-- Positive blocks need one fast copy plus enough slow copies to cover
the remaining degrees. The result still applies when imaginary parts
are arbitrary. -/
theorem sharp (hp : p.natDegree < m) (h : Band p m 1 1) (hm : Even m) (hm' : 1 < m)
    (ha : 0 ≤ a) (ha' : a ≠ 1) (hb : 0 ≤ b)
    (hs : s.Infinite) (hg : Regular s a b m) :
    Reads s a b m d (target p m) ↔ m ≤ (d - 1) * (frame a 1).natDegree + 1 := by
  constructor
  · intro hf
    exact h.lower ha hb hm hs hg (hf.mono (by omega)) one_pos le_rfl hm'
  · intro hd
    have hd' : d = d - 1 + 1 := by
      by_cases h₀ : d = 0
      · simp [h₀] at hd
        omega
      omega
    rw [hd']
    apply Gap.reads hg (Complex.ofReal_ne_one.mpr ha') hp
    intro j hj hj'
    omega

theorem plain (hp : p.natDegree < m) (h : Band p m 1 1) (hm : Even m) (hm' : 1 < m)
    (hs : s.Infinite) (hg : Regular s 0 0 m) :
    Reads s 0 0 m d (target p m) ↔ m ≤ d := by
  have hg' : Regular s (0 : ℝ) (0 : ℝ) m := by simpa
  have hh := sharp (d := d) hp h hm hm' le_rfl zero_ne_one le_rfl hs hg'
  simp only [Complex.ofReal_zero, degree_plain, mul_one] at hh
  rw [hh]
  omega

/-- Both opposite directions may be used. Setting the fast gain to zero
shows that a single extra direction already attains the optimum. -/
theorem quarter {l : ℕ} (hl : 0 < l) (hp : p.natDegree < 2 * l)
    (h : Band p (2 * l) 1 1) (ha : 0 < a) (ha' : a ≠ 1) (hb : 0 ≤ b)
    (hs : s.Infinite) (hg : Regular s a b (2 * l)) :
    Reads s a b (2 * l) d (target p (2 * l)) ↔ l + 1 ≤ d := by
  rw [sharp hp h (even_two_mul l) (by omega) ha.le ha' hb hs hg,
    degree_two (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0)]
  omega

end

end TDCSG.Continuation.ThermalTensor
