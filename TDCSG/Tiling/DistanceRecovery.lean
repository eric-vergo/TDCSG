/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.Distance
public import TDCSG.Physics.SiteDecoderGram

/-! # Erasure detection and a decoder on the survivors -/

@[expose] public noncomputable section

open scoped ComplexConjugate InnerProductSpace
open TDCSG.Physics.Code

namespace TDCSG.Tiling.Distance

variable {L E R B : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype R] [Fintype B]

/-- A decoding isometry on all surviving states. Its first summand is a failure output,
and its second is the logical output with a discarded environment. -/
abbrev Decoder (L R B : Type) [Fintype L] [Fintype R] [Fintype B] :=
  EuclideanSpace ℂ R →ₗᵢ[ℂ] WithLp 2 (EuclideanSpace ℂ R × EuclideanSpace ℂ (L × B))

/-- Joint state of the erased register and the decoder environment at one logical output. -/
def env (D : Decoder L R B) (u : L → E → R → ℂ) (i k : L) : EuclideanSpace ℂ (E × B) :=
  WithLp.toLp 2 fun t ↦ (D (WithLp.toLp 2 (u i t.1))).snd (k, t.2)

/-- Vanishing failure branch and perfect recovery of every logical matrix unit after
tracing out the erased sites and the decoder environment. -/
def Recovers (D : Decoder L R B) (u : L → E → R → ℂ) : Prop :=
  (∀ i e, (D (WithLp.toLp 2 (u i e))).fst = 0) ∧
    ∀ i j k l, ⟪env D u j l, env D u i k⟫_ℂ = if i = k ∧ j = l then 1 else 0

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
  {V : L → (S → A) → ℂ} {s : Finset S}

/-- The decoder may depend on the known erased set. -/
def Recoverable (V : L → (S → A) → ℂ) (s : Finset S) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (D : Decoder L ({k : S // k ∉ s} → A) B),
    Recovers D (branch V s)

private theorem Recovers.env_eq {D : Decoder L R B} {u : L → E → R → ℂ}
    (h : Recovers D u) (a i k : L) :
    env D u i k = if i = k then env D u a a else 0 := by
  split_ifs with hi
  · subst k
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    rw [h.2, h.2, h.2, h.2]
    simp
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [h.2]; simp [hi])

private theorem inner_eq_overlap (x y : R → ℂ) :
    ⟪(WithLp.toLp 2 x : EuclideanSpace ℂ R), WithLp.toLp 2 y⟫_ℂ = overlap x y := by
  simp [PiLp.inner_apply, RCLike.inner_apply, overlap, mul_comm]

/-- Successful decoding on matrix units forces scalar compressed erased operators. -/
theorem Recoverable.detects [Nonempty L] (h : Recoverable V s) : Detects V s := by
  obtain ⟨B, _, D, hD⟩ := h
  obtain ⟨a⟩ := ‹Nonempty L›
  apply detects_iff.mpr
  let u := branch V s
  have he (e : s → A) (i k : L) (b : B) :
      (D (WithLp.toLp 2 (u i e))).snd (k, b) =
        if i = k then env D u a a (e, b) else 0 := by
    have h := hD.env_eq a i k
    split_ifs at h ⊢ with hi <;> exact congrArg (fun z ↦ z.ofLp (e, b)) h
  intro e f
  refine ⟨∑ b, env D u a a (f, b) * conj (env D u a a (e, b)), fun i j ↦ ?_⟩
  change overlap (u i e) (u j f) = _
  rw [← inner_eq_overlap, ← D.inner_map_map]
  change ⟪(D (WithLp.toLp 2 (u i e))).fst, (D (WithLp.toLp 2 (u j f))).fst⟫_ℂ +
    ⟪(D (WithLp.toLp 2 (u i e))).snd, (D (WithLp.toLp 2 (u j f))).snd⟫_ℂ = _
  rw [hD.1, inner_zero_left, zero_add, PiLp.inner_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simp [RCLike.inner_apply, he]
    simp [RCLike.inner_apply, he, hij, Ne.symm hij]
  · intro k _ hk
    simp [RCLike.inner_apply, he, Ne.symm hk]
  · simp


/-- Equal Gram matrices build one decoding isometry on the entire surviving register.
It sends each branch to a logical basis vector times a fixed environment vector. -/
theorem IsCode.recoverable_iff [Nonempty L] (h : IsCode V) :
    Recoverable V s ↔ Detects V s := by
  refine ⟨Recoverable.detects, ?_⟩
  intro hd
  obtain ⟨a⟩ := ‹Nonempty L›
  let R := {k : S // k ∉ s} → A
  let E := s → A
  let u := branch V s
  let f : L × E → EuclideanSpace ℂ R := fun p ↦ WithLp.toLp 2 (u p.1 p.2)
  let g : L × E → EuclideanSpace ℂ (L × R) := fun p ↦
    WithLp.toLp 2 fun t ↦ if p.1 = t.1 then u a p.2 t.2 else 0
  have hg (p q : L × E) : ⟪f p, f q⟫_ℂ = ⟪g p, g q⟫_ℂ := by
    obtain ⟨c, hc⟩ := detects_iff.mp hd p.2 q.2
    change ⟪(WithLp.toLp 2 (u p.1 p.2) : EuclideanSpace ℂ R), WithLp.toLp 2 (u q.1 q.2)⟫_ℂ = _
    rw [inner_eq_overlap]
    change unitGram V s p.2 q.2 p.1 q.1 = _
    rw [hc, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · by_cases he : p.1 = q.1
      · simpa [he, unitGram, overlap, g, u, RCLike.inner_apply, mul_comm] using (hc a a).symm
      simp [he, Ne.symm he, g, RCLike.inner_apply]
    · exact fun k _ hk ↦ by simp [g, Ne.symm hk]
    · simp
  obtain ⟨D, hD⟩ := (TDCSG.Physics.SiteDecoder.gram_iff_isometry f g).mp hg
  refine ⟨R, inferInstance, D, fun i e ↦ ?_, ?_⟩
  · exact congrArg (fun z ↦ z.fst) (hD (i, e))
  intro i j k l
  have he (i k : L) (e : E) (r : R) :
      env D u i k (e, r) = if i = k then u a e r else 0 :=
    congrArg (fun z ↦ z.snd.ofLp (k, r)) (hD (i, e))
  change ⟪env D u j l, env D u i k⟫_ℂ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  by_cases hik : i = k <;> by_cases hjl : j = l
  · simpa only [RCLike.inner_apply, he, hik, hjl, ite_true, and_self, u, unitGram,
      overlap, mul_comm] using
      (sum_unitGram V s a a).trans (h a a)
  all_goals simp [RCLike.inner_apply, he, hik, hjl]

end TDCSG.Tiling.Distance
