/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PhysicalSupportLattice
public import TDCSG.Tiling.TripleCodeBasic

/-! # Reading three bits with a common physical displacement -/

@[expose] public noncomputable section

open TDCSG.Tiling.TripleCode

namespace TDCSG.Tiling.PhysicalSupport

private def site (k : Fin 3) : ℂ :=
  if k = 0 then ⟨-8, 0⟩ else if k = 1 then ⟨0, 8⟩ else ⟨0, -8⟩

private def shift (p : Fin 3 → Bool) : ℂ :=
  match p 0, p 1, p 2 with
  | false, false, false => ⟨8, 0⟩
  | true, false, false => ⟨-8, 0⟩
  | false, true, false => ⟨0, 8⟩
  | false, false, true => ⟨0, -8⟩
  | true, true, false => ⟨-5, 5⟩
  | true, false, true => ⟨-5, -5⟩
  | false, true, true => ⟨4, 0⟩
  | true, true, true => 0

private theorem table (p : Fin 3 → Bool) :
    ‖shift p‖ ≤ 9 ∧ ∀ k, ‖site k‖ ≤ 9 ∧
      if p k then ‖site k - shift p‖ ≤ 9 else 11 ≤ ‖site k - shift p‖ := by
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true, site, shift]
  cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;>
    norm_num [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9),
      ← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 11) (norm_nonneg _),
      Complex.sq_norm, Complex.normSq_apply]

variable {m n c a : ℕ} {r : ℝ}

private theorem perturb {s t : ℂ} {b e : ℝ} (hb : 1 < b)
    (he : 0 ≤ e) (hr : 10 * (16 + e + b) ≤ r)
    (ht : ‖(r / 10) • s - t‖ ≤ 16 + e) :
    (‖s‖ ≤ 9 → ‖t‖ + b ≤ r) ∧ (11 ≤ ‖s‖ → 1 + r < ‖t‖) := by
  have hr' : 0 ≤ r / 10 := by linarith
  have hn := norm_sub_norm_le t ((r / 10) • s)
  rw [norm_sub_rev] at hn
  have hp := norm_sub_norm_le ((r / 10) • s) t
  rw [norm_smul, Real.norm_of_nonneg hr'] at hn hp
  constructor <;> intro h <;> nlinarith

/-- A family of bounded offsets gives one address per bit per offset.
The same eight shifts work for every index. -/
theorem positions_of_offsets {ι : Type} {b e : ℝ} (hb : 1 < b) (he₀ : 0 ≤ e)
    (hr : 10 * (16 + e + b) ≤ r) {L : Submodule ℤ ℂ}
    (net : ∀ z : ℂ, ∃ y ∈ L, ‖z - y‖ ≤ 8) {d : ι → ℂ} (hd : Function.Injective d)
    (hd' : ∀ i, d i ∈ L ∧ ‖d i‖ ≤ e)
    (inner : ∀ z ∈ L, ‖z‖ + b ≤ r → z ∈ orbit m n r r 0) :
    ∃ (u : Fin 3 × ι → ℂ) (x : (Fin 3 → Bool) → ℂ),
      Function.Injective u ∧
      (∀ j, u j ∈ orbit m n r r 0) ∧ (∀ p, x p ∈ orbit m n r r 0) ∧
      (∀ p j, u j - x p ∈ orbit m n r r 0 ↔ p j.1 = true) := by
  choose f hf hf' using net
  let u (j : Fin 3 × ι) := f ((r / 10) • site j.1) + d j.2
  let x (p : Fin 3 → Bool) := f ((r / 10) • shift p)
  have hu (j : Fin 3 × ι) : u j ∈ L := L.add_mem (hf _) (hd' _).1
  have he (j : Fin 3 × ι) : ‖(r / 10) • site j.1 - u j‖ ≤ 8 + e := by
    unfold u
    rw [← sub_sub]
    exact norm_sub_le_of_le (hf' _) (hd' _).2
  have ht (p : Fin 3 → Bool) (j : Fin 3 × ι) :
      u j - x p ∈ orbit m n r r 0 ↔ p j.1 = true := by
    have h := ((table p).2 j.1).2
    have hdist : ‖(r / 10) • (site j.1 - shift p) - (u j - x p)‖ ≤ 16 + e := by
      rw [smul_sub, sub_sub_sub_comm]
      exact (norm_sub_le_of_le (he j) (hf' _)).trans (by linarith)
    obtain ⟨hin, hout⟩ := perturb hb he₀ hr hdist
    split at h
    next hbit => exact iff_of_true (inner _ (L.sub_mem (hu j) (hf _)) (hin h)) hbit
    next hbit =>
      exact iff_of_false (fun hz ↦ (hout h).not_ge (norm_le (by linarith) hz)) hbit
  refine ⟨u, x, ?_, ?_, ?_, ht⟩
  · intro i j hij
    have hk : i.1 = j.1 := by
      let p := fun k : Fin 3 ↦ decide (i.1 = k)
      have h := (ht p i).mpr (by simp [p])
      rw [hij, ht] at h
      exact of_decide_eq_true h
    refine Prod.ext hk (hd ?_)
    unfold u at hij
    rw [hk] at hij
    exact add_left_cancel hij
  · intro j
    exact inner _ (hu j) ((perturb hb he₀ hr ((he j).trans (by linarith))).1
      (((table (fun _ ↦ false)).2 j.1).1))
  · intro p
    exact inner _ (hf _) ((perturb hb he₀ hr ((hf' _).trans (by linarith))).1 (table p).1)

/-- All addresses and all eight shifts lie in the orbit. The indicated
differences give exactly the required occupation bits. -/
theorem positions (hm : 3 ≤ m) (hn : 3 ≤ n) (ha : c ≤ (a + 1) ^ 2)
    (hr : 520 + 160 * (a : ℝ) ≤ r) :
    ∃ (u : Addr c → ℂ) (x : (Fin 3 → Bool) → ℂ),
      Function.Injective u ∧
      (∀ j, u j ∈ orbit m n r r 0) ∧ (∀ p, x p ∈ orbit m n r r 0) ∧
      (∀ p j, u j - x p ∈ orbit m n r r 0 ↔ p j.1 = true) := by
  obtain ⟨L, net, ⟨d, hd, hd'⟩, inner⟩ := grid (r := r) hm hn ha
  exact positions_of_offsets (by norm_num : (1 : ℝ) < 36) (by positivity : 0 ≤ 16 * (a : ℝ))
    (by linarith) net hd hd' inner

end TDCSG.Tiling.PhysicalSupport
