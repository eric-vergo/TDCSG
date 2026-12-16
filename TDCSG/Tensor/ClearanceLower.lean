/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.Clearance

/-! # Sharp clearance for placements in a dense ball -/

@[expose] public noncomputable section

open Real Set Filter Topology TDCSG.Tiling TDCSG.Tiling.Distance

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

variable {S : Set ℂ} {c : ℂ} {R ε : ℝ} {m k : ℕ}

private def rank (k i : ℕ) (a : Bool) : ℕ := if a then k + i else i

private theorem rank_lt {i : ℕ} (hi : i < k) (a : Bool) : rank k i a < 2 * k := by
  cases a <;> simp [rank] <;> omega

private theorem mem_cut (t : Fin ((2 * k) / 2)) (b : Bool)
    (i : Fin (2 * k)) (a d : Bool) :
    (i, (a, d)) ∈ oriented (PatternCapacity.word (2 * k) t b)
      (fun j ↦ decide (j.val / 2 < rank k t.val b)) ↔
      (d = true ↔ rank k (i.val / 2) a < rank k t.val b) := by
  have hi : i.val / 2 < k := by have := i.isLt; omega
  have ht : t.val < k := by have := t.isLt; omega
  rw [mem_oriented, PatternCapacity.word_apply]
  have hb : PatternCapacity.block i = i.val / 2 := by
    unfold PatternCapacity.block
    omega
  rw [hb]
  cases a <;> cases b <;> cases d <;>
    by_cases h : i.val / 2 < t.val <;>
    simp [rank, h, show i.val / 2 < k + t.val by omega,
      show ¬ k + i.val / 2 < t.val by omega]

private def radial (θ ρ : ℝ) : ℂ := ⟨ρ * cos θ, ρ * sin θ⟩

private theorem norm_radial (θ ρ : ℝ) : ‖radial θ ρ‖ = |ρ| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    sq_abs]
  dsimp [radial]
  linear_combination ρ ^ 2 * sin_sq_add_cos_sq θ

private theorem proj_radial (δ ρ : ℝ) (j r : ℕ) :
    proj (2 * r * δ - π / 2) (radial ((2 * j + 1) * δ) ρ) =
      ρ * sin ((2 * r - 2 * j - 1) * δ) := by
  simp only [proj, radial]
  have h : (2 * (r : ℝ) - 2 * j - 1) * δ =
      π / 2 - ((2 * j + 1) * δ - (2 * r * δ - π / 2)) := by ring
  rw [h, sin_pi_div_two_sub, cos_sub ((2 * (j : ℝ) + 1) * δ) (2 * r * δ - π / 2)]
  ring

private theorem sin_gap {δ u : ℝ} (hδ : 0 < δ) (hk : 4 * (k : ℝ) * δ = π)
    (hl : 1 ≤ u) (hu : u + 1 ≤ 4 * k) : sin δ ≤ sin (u * δ) := by
  have hl' : δ ≤ u * δ := by simpa using mul_le_mul_of_nonneg_right hl hδ.le
  have hu' : u * δ ≤ π - δ := by
    rw [le_sub_iff_add_le, ← add_one_mul, ← hk]
    exact mul_le_mul_of_nonneg_right hu hδ.le
  by_cases hx : u * δ ≤ π / 2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx hl'
  · rw [← sin_pi_sub (u * δ)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

private theorem radial_margin {δ ρ : ℝ} {j r : ℕ} (hδ : 0 < δ)
    (hk : 4 * (k : ℝ) * δ = π) (he : 0 < ε) (hρ : ε < ρ * sin δ) (hpos : 0 < ρ)
    (hj : j < 2 * k) (hr : r < 2 * k) (d : Bool) :
    ε < proj (2 * r * δ - π / 2) (radial ((2 * j + 1) * δ) (if d then ρ else -ρ)) ↔
      (d = true ↔ j < r) := by
  have hr' : (r : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hr
  have hj' : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hj
  rw [proj_radial]
  by_cases h : j < r
  · have h' : (j : ℝ) + 1 ≤ r := by exact_mod_cast h
    have hg : sin δ ≤ sin ((2 * r - 2 * j - 1) * δ) :=
      sin_gap hδ hk (by linarith) (by linarith [show 0 ≤ (j : ℝ) by positivity])
    have hs := hρ.trans_le (mul_le_mul_of_nonneg_left hg hpos.le)
    cases d <;> simp [h, hs]
    linarith
  · have h' : (r : ℝ) ≤ j := by exact_mod_cast (le_of_not_gt h)
    have hg : sin δ ≤ sin ((2 * j - 2 * r + 1) * δ) :=
      sin_gap hδ hk (by linarith) (by linarith [show 0 ≤ (r : ℝ) by positivity])
    rw [show (2 * (r : ℝ) - 2 * j - 1) * δ = -((2 * j - 2 * r + 1) * δ) by ring, sin_neg]
    have hs := hρ.trans_le (mul_le_mul_of_nonneg_left hg hpos.le)
    cases d <;> simp [h, hs]
    linarith

private theorem eventually_injective {z : Fin m × Site → ℂ} (hz : Function.Injective z) :
    ∀ᶠ y in 𝓝 z, Function.Injective y := by
  change ∀ᶠ y in 𝓝 z, ∀ i j, y i = y j → i = j
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, imp_false]
    exact (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds
      (x := z) (mt (@hz i j) h)

/-- Strictly below the packing limit, a dense supply of points suffices at width `2 * k`. -/
theorem of_dense (hs : Metric.closedBall c R ⊆ closure S) (hR : 0 < R) (he : 0 < ε)
    (hk : 2 ≤ k) (hlt : ε < R * sin (π / (4 * k))) : FitsWith S (2 * k) k ε := by
  classical
  let δ := π / (4 * (k : ℝ))
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδπ : 4 * (k : ℝ) * δ = π := by dsimp [δ]; field_simp
  have hsin : 0 < sin δ := pos_of_mul_pos_right (he.trans hlt) hR.le
  let I := Ioo (ε / sin δ) R
  have : Infinite I := (Ioo_infinite ((div_lt_iff₀ hsin).mpr hlt)).to_subtype
  let A := Fin (2 * k) × Site
  let radii : A ↪ I :=
    ((Fintype.equivFin A).toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding I)
  let ρ (p : A) : ℝ := radii p
  have hρ (p : A) : ε < ρ p * sin δ := (div_lt_iff₀ hsin).mp (radii p).property.1
  have hρpos (p : A) : 0 < ρ p := (div_pos he hsin).trans (radii p).property.1
  let v (p : A) := radial ((2 * (rank k (p.1.val / 2) p.2.1 : ℕ) + 1) * δ)
    (if p.2.2 then ρ p else -ρ p)
  let z (p : A) := c + v p
  have hnorm (p : A) : ‖z p - c‖ = ρ p := by
    simp only [z, add_sub_cancel_left, v, norm_radial]
    split <;> simp [abs_of_pos (hρpos p)]
  have hinj : Function.Injective z := by
    intro p q hpq
    apply radii.injective
    apply Subtype.ext
    exact (hnorm p).symm.trans (hpq ▸ hnorm q)
  have hz : z ∈ closure (univ.pi (fun _ ↦ S)) := mem_closure_pi.mpr fun p _ ↦
    hs (by simpa [Metric.mem_closedBall, dist_eq_norm, hnorm] using (radii p).property.2.le)
  let T := Fin ((2 * k) / 2)
  let θ (t : T) (b : Bool) := 2 * (rank k t.val b : ℕ) * δ - π / 2
  let β (t : T) (b : Bool) : Word (2 * k) := fun i ↦ decide (i.val / 2 < rank k t.val b)
  have hcut : ∀ᶠ y in 𝓝 z, ∀ t b,
      Witness y (θ t b) (proj (θ t b) c) (PatternCapacity.word (2 * k) t b) (β t b) ε := by
    refine eventually_all.mpr fun t ↦ eventually_all.mpr fun b ↦ eventually_all.mpr ?_
    rintro ⟨i, a, d⟩
    let p : A := (i, (a, d))
    have hj := rank_lt (k := k) (i := i.val / 2) (by have := i.isLt; omega) a
    have hr := rank_lt (k := k) (i := t.val) (by have := t.isLt; omega) b
    have hproj : proj (θ t b) (z p) - proj (θ t b) c = proj (θ t b) (v p) := by
      rw [← proj_sub]
      simp [z]
    have hcont : ContinuousAt (fun y : A → ℂ ↦ proj (θ t b) (y p)) z := by
      unfold proj
      fun_prop
    by_cases hp : p ∈ oriented (PatternCapacity.word (2 * k) t b) (β t b)
    · have hside := (mem_cut t b i a d).mp hp
      have hproj' : ε < proj (θ t b) (v p) :=
        (radial_margin hδ hδπ he (hρ p) (hρpos p) hj hr d).mpr hside
      have hstrict : proj (θ t b) c + ε < proj (θ t b) (z p) := by linarith
      filter_upwards [continuousAt_const.eventually_lt hcont hstrict] with y hy
      exact ⟨fun _ ↦ hy.le, fun hn ↦ (hn hp).elim⟩
    · have hn := mt (mem_cut t b i a d).mpr hp
      have hside : (!d = true ↔ rank k (i.val / 2) a < rank k t.val b) := by
        cases d <;> simpa using hn
      have hproj' :
          ε < proj (θ t b) (radial ((2 * (rank k (i.val / 2) a : ℕ) + 1) * δ)
            (if !d then ρ p else -ρ p)) :=
        (radial_margin hδ hδπ he (hρ p) (hρpos p) hj hr (!d)).mpr hside
      have hneg : proj (θ t b) (radial ((2 * (rank k (i.val / 2) a : ℕ) + 1) * δ)
          (if !d then ρ p else -ρ p)) = -proj (θ t b) (v p) := by
        dsimp only [θ, v, p]
        rw [proj_radial, proj_radial]
        cases d <;> simp
      rw [hneg] at hproj'
      have hstrict : proj (θ t b) (z p) < proj (θ t b) c - ε := by linarith
      filter_upwards [hcont.eventually_lt continuousAt_const hstrict] with y hy
      exact ⟨fun h ↦ (hp h).elim, fun _ ↦ hy.le⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hnear : ∀ᶠ y in 𝓝[univ.pi (fun _ ↦ S)] z, y ∈ univ.pi (fun _ ↦ S) :=
    _root_.self_mem_nhdsWithin
  obtain ⟨y, hy, hyi, hyc⟩ :=
    (hnear.and (((eventually_injective hinj).and hcut).filter_mono nhdsWithin_le_nhds)).exists
  have henc : EncodesWith y ((2 * k) / 2) ε := by
    refine ⟨PatternCapacity.column _, PatternCapacity.isCode _, ?_,
      PatternCapacity.recoverable (by omega)⟩
    intro t w hw
    unfold PatternCapacity.column at hw
    split at hw
    next h =>
      obtain rfl | rfl := h
      · exact ⟨_, _, _, hyc t false⟩
      · exact ⟨_, _, _, hyc t true⟩
    next => contradiction
  exact ⟨y, hyi, fun p ↦ hy p (mem_univ p), by simpa using henc⟩

/-- In a confined dense ball, every width is subject to the same strict limit.
Every clearance below that limit fits at the minimum width. -/
theorem exists_fitsWith_iff (hd : Metric.closedBall c R ⊆ closure S)
    (hs : S ⊆ Metric.closedBall c R) (hR : 0 < R) (he : 0 < ε) (hk : 2 ≤ k) :
    (∃ m, FitsWith S m k ε) ↔ ε < R * sin (π / (4 * k)) :=
  ⟨fun ⟨_, hf⟩ ↦ hf.lt hs hR he hk, fun h ↦ ⟨_, of_dense hd hR he hk h⟩⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance
