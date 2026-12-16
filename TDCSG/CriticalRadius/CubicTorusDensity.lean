/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicTorusPlacement
import TDCSG.Smoothing.TupleTorus

/-!
# Forward density inside the physical parallelogram

The finite-torus character theorem applies to the two prescribed coordinates.
Lift interior hits through the open quotient map, then close up the boundary.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicTorus

open Set Submodule CubicRank QuarticTracks

variable {a b : ℝ} {p v w : ℂ}

private theorem dense_torus (hi : LinearIndependent ℚ ![(1 : ℝ), a, b]) :
    DenseRange (fun n : ℕ ↦ n • (fun i : Fin 2 ↦ (![a, b] i : AddCircle (1 : ℝ)))) := by
  apply UnitAddTorus.denseRange_nsmul_of_no_relation
  intro k hk
  obtain ⟨m, hm⟩ := (Smoothing.mFourier_coe_real_eq_one_iff k ![a, b]).mp hk
  rw [Fin.sum_univ_two] at hm
  change (k 0 : ℝ) * a + k 1 * b = m at hm
  let q : Fin 3 → ℚ := ![-(m : ℚ), k 0, k 1]
  have hz : ∑ i, q i • ![(1 : ℝ), a, b] i = 0 := by
    rw [Fin.sum_univ_three]
    change -(m : ℚ) • (1 : ℝ) + (k 0 : ℚ) • a + (k 1 : ℚ) • b = 0
    simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
    push_cast
    linarith
  have h₀ : (k 0 : ℚ) = 0 := Fintype.linearIndependent_iff.mp hi q hz 1
  have h₁ : (k 1 : ℚ) = 0 := Fintype.linearIndependent_iff.mp hi q hz 2
  funext i
  fin_cases i
  · exact_mod_cast (show (k 0 : ℚ) = 0 from h₀)
  · exact_mod_cast (show (k 1 : ℚ) = 0 from h₁)


private theorem lift_eq {n : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 1)
    (he : (x : AddCircle (1 : ℝ)) = n • (a : AddCircle (1 : ℝ))) :
    x = Int.fract (n * a) := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by rw [zero_add]; exact ⟨hx.1.le, hx.2⟩)
    (by rw [zero_add]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)).mp
  rw [AddCircle.coe_fract, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  exact he

/-- All of the closed parallelogram lies in the closure of the forward marks. -/
theorem dense_marks (hi : LinearIndependent ℚ ![(1 : ℝ), a, b])
    (p v w : ℂ) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    p + x • v + y • w ∈ closure (range (mark a b p v w)) := by
  let F : ℝ × ℝ → ℂ := fun t ↦ p + t.1 • v + t.2 • w
  have hc : Continuous F := by unfold F; fun_prop
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let A := closure (range (mark a b p v w))
  suffices h : U ⊆ F ⁻¹' A by
    have he : (x, y) ∈ closure U := by
      unfold U
      rw [closure_prod_eq, closure_Ioo zero_ne_one]
      exact ⟨hx, hy⟩
    exact closure_minimal h (isClosed_closure.preimage hc) he
  rintro ⟨u, t⟩ h
  by_contra hn
  let D := U ∩ (F ⁻¹' A)ᶜ
  have hd : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).inter
    (isClosed_closure.preimage hc).isOpen_compl
  let q : ℝ → AddCircle (1 : ℝ) := (↑)
  have hq : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  let π : UnitAddTorus (Fin 2) → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun z ↦ (z 0, z 1)
  have hπ : Continuous π := (continuous_apply _).prodMk (continuous_apply _)
  have hopen := ((hq.prodMap hq) D hd).preimage hπ
  obtain ⟨n, ⟨x, y⟩, ⟨⟨hx', hy'⟩, hn'⟩, he⟩ := (dense_torus hi).exists_mem_open hopen
    ⟨![q u, q t], (u, t), ⟨h, hn⟩, rfl⟩
  have he₁ : x = Int.fract (n * a) := lift_eq hx' (congrArg Prod.fst he)
  have he₂ : y = Int.fract (n * b) := lift_eq hy' (congrArg Prod.snd he)
  apply hn'
  change p + x • v + y • w ∈ A
  rw [he₁, he₂]
  exact subset_closure ⟨n, rfl⟩

/-- One disk orbit contains the entire forward sequence, dense up to all four edges. -/
theorem Placed.dense_orbit {n : ℕ} {s : ℝ} {W}
    (h : Placed n s p v w a W) (hn : n ≠ 0)
    (hi : LinearIndependent ℚ ![(1 : ℝ), a, a ^ 2])
    {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    p + x • v + y • w ∈ closure (TDCSG.orbit n n s s p) :=
  closure_mono (h.orbit hn) (dense_marks hi p v w hx hy)

end TDCSG.CriticalRadius.Sturmian.CubicTorus
