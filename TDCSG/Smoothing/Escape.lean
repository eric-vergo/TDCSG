/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SeparationProfiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The first escape from a finite hard orbit

The barrier is the minimum logarithmic decay rate of the turn errors
over noncentral tests. All words use just the two forward letters.
-/

@[expose] public section

open Filter Set Topology
open scoped Real

namespace TDCSG.Smoothing.Escape

noncomputable section

/-- The normalized centre of a letter. -/
def center (i : Bool) : ℂ := if i then 1 else 0

/-- The forward orbit to be shadowed. -/
def sites (f : Bool → ℝ → ℝ) (p : ℂ) : Set ℂ := forwardOrbit (f false) (f true) p

/-- The possible lengths of words outside all open balls of radius `ε`. -/
def lengths (F : Set ℂ) (p : ℂ) (g : Bool → ℝ → ℝ) (ε : ℝ) : Set ℕ :=
  {k | ∃ w : List Bool, w.length = k ∧
    ∀ x ∈ F, ε ≤ dist (forwardWord (g false) (g true) w p) x}

/-- A signed turn error of exponential order `D`, locally uniformly in radius. -/
def Tail (g : ℝ → ℝ → ℝ) (r t D : ℝ) : Prop :=
  ∃ s : ℝ, |s| = 1 ∧
    (∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, 0 < s * (g x.1 x.2 - t)) ∧
    Tendsto (fun x : ℝ × ℝ ↦ x.1 * Real.log (s * (g x.1 x.2 - t)))
      (𝓝[>] 0 ×ˢ 𝓝 r) (𝓝 (-D))

variable {f : Bool → ℝ → ℝ} {g : ℝ → Bool → ℝ → ℝ} {p : ℂ} {D : ℝ}

/-- Noncentral logarithmic errors are bounded below in rate by `D`.
At a witness attaining `D` the hard rotation has finite order. -/
def Barrier (f : Bool → ℝ → ℝ) (g : ℝ → Bool → ℝ → ℝ) (p : ℂ) (D : ℝ) : Prop :=
  (∀ x ∈ sites f p, ∀ i, x ≠ center i →
    ∃ d ≥ D, Tail (fun h ↦ g h i) ‖x - center i‖ (f i ‖x - center i‖) d) ∧
  ∃ x ∈ sites f p, ∃ i, x ≠ center i ∧
    Tail (fun h ↦ g h i) ‖x - center i‖ (f i ‖x - center i‖) D ∧
    ∃ n : ℕ, 0 < n ∧ phase (n * f i ‖x - center i‖) = 1

/-- Eventually there is an exit and the shortest exit has logarithmic rate `D`. -/
def Law (F : Set ℂ) (p : ℂ) (g : ℝ → Bool → ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (∀ᶠ h in 𝓝[>] (0 : ℝ), (lengths F p (g h) ε).Nonempty) ∧
    Tendsto (fun h ↦ h * Real.log ((sInf (lengths F p (g h) ε) : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 D)

private theorem twist_bound (x z c : ℂ) (u v : ℝ → ℝ) :
    dist (twist c u z) (twist c v x) ≤
      dist z x + (2 * π * ‖x - c‖) * |u ‖z - c‖ - v ‖x - c‖| := by
  let a := u ‖z - c‖
  let b := v ‖x - c‖
  have he : ‖phase (a - b) - 1‖ ≤ 2 * π * |a - b| := by
    rw [phase, Circle.coe_exp, mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [dist_eq_norm, dist_eq_norm]
  have hi : phase (a - b) * phase b = phase a := by rw [← phase_add, sub_add_cancel]
  rw [show twist c u z - twist c v x = phase a * (z - x) +
      (phase (a - b) - 1) * phase b * (x - c) by
    change c + phase a * (z - c) - (c + phase b * (x - c)) = _
    rw [sub_mul, hi]
    ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_phase, mul_one, one_mul]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (by dsimp [a, b]; ring)

private theorem Tail.small {u : ℝ → ℝ → ℝ} {r t d a C : ℝ}
    (ht : Tail u r t d) (ha : a < d) (hC : 0 < C) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r, C * |u y.1 y.2 - t| ≤ Real.exp (-a / y.1) := by
  obtain ⟨s, hs, hp, hl⟩ := ht
  have hh : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 r) (𝓝 (0 : ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hm := (hh.mul_const (Real.log C)).add hl
  rw [zero_mul, zero_add] at hm
  filter_upwards [hp, (tendsto_fst.eventually eventually_mem_nhdsWithin),
    hm.eventually_lt_const (neg_lt_neg ha)] with y hy hy₀ h
  have h₀ : 0 < y.1 := hy₀
  have he : |u y.1 y.2 - t| = s * (u y.1 y.2 - t) := by
    conv => rhs; rw [← abs_of_pos hy, abs_mul, hs, one_mul]
  rw [he, ← Real.log_le_iff_le_exp (mul_pos hC hy), Real.log_mul hC.ne' hy.ne',
    le_div_iff₀ h₀]
  linarith

private theorem local_bound (hb : Barrier f g p D) {a : ℝ} (ha : a < D)
    (x : ℂ) (hx : x ∈ sites f p) (i : Bool) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x,
      dist (twist (center i) (g y.1 i) y.2) (twist (center i) (f i) x) ≤
        dist y.2 x + Real.exp (-a / y.1) := by
  by_cases h : x = center i
  · subst x
    filter_upwards with y
    exact (twist_bound _ _ _ _ _).trans (by simp [Real.exp_pos _ |>.le])
  obtain ⟨d, hd, ht⟩ := hb.1 x hx i h
  have hm : Tendsto (fun y : ℝ × ℂ ↦ (y.1, ‖y.2 - center i‖))
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝[>] 0 ×ˢ 𝓝 ‖x - center i‖) :=
    tendsto_fst.prodMk (tendsto_snd.sub_const _).norm
  have hr := norm_sub_pos_iff.mpr h
  filter_upwards [hm.eventually (ht.small (ha.trans_le hd)
    (by positivity : 0 < 2 * π * ‖x - center i‖))] with y hy
  exact (twist_bound _ _ _ _ _).trans (add_le_add le_rfl hy)

private theorem uniform_bound (hF : (sites f p).Finite) (hb : Barrier f g p D)
    {a : ℝ} (ha : a < D) :
    ∃ ρ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ sites f p, ∀ i, ∀ z, dist z x < ρ →
      dist (twist (center i) (g h i) z) (twist (center i) (f i) x) ≤
        dist z x + Real.exp (-a / h) := by
  suffices ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ x ∈ sites f p, ∀ i,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, dist z x < ρ →
        dist (twist (center i) (g h i) z) (twist (center i) (f i) x) ≤
          dist z x + Real.exp (-a / h) by
    obtain ⟨ρ, hρ, hu⟩ := (eventually_mem_nhdsWithin.and this).exists
    exact ⟨ρ, hρ, (eventually_all_finite hF).mpr fun x hx ↦ eventually_all.mpr (hu x hx)⟩
  apply (eventually_all_finite hF).mpr
  intro x hx
  apply eventually_all.mpr
  intro i
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp (local_bound hb ha x hx i)
  obtain ⟨r, hr, hq⟩ := Metric.eventually_nhds_iff.mp hQ
  filter_upwards [(gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with ρ hρ
  filter_upwards [hP] with h hh z hz
  exact hPQ hh (hq (hz.trans hρ))

private theorem single (u : Bool → ℝ → ℝ) (i : Bool) (z : ℂ) :
    forwardWord (u false) (u true) [i] z = twist (center i) (u i) z := by
  cases i <;> rfl

/-- Linear accumulation of the one-step drift, up to the first loss of tracking. -/
theorem replay (hF : (sites f p).Finite) (hb : Barrier f g p D) {a : ℝ} (ha : a < D) :
    ∃ ρ > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ w : List Bool,
      w.length * Real.exp (-a / h) < ρ →
      dist (forwardWord (g h false) (g h true) w p) (forwardWord (f false) (f true) w p) ≤
        w.length * Real.exp (-a / h) := by
  obtain ⟨ρ, hρ, hu⟩ := uniform_bound hF hb ha
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hu] with h hh w
  induction w using List.reverseRecOn with
  | nil => simp [forwardWord]
  | append_singleton w i ih =>
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, forwardWord_append, single]
    intro hw
    have ht := (lt_add_of_pos_right _ (Real.exp_pos _)).trans hw
    have hx : forwardWord (f false) (f true) w p ∈ sites f p := by
      rw [sites, forwardOrbit_eq_range]
      exact ⟨w, rfl⟩
    exact (hh _ hx i _ ((ih ht).trans_lt ht)).trans (add_le_add (ih ht) le_rfl)

private theorem decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun h : ℝ ↦ Real.exp (-d / h)) (𝓝[>] 0) (𝓝 0) := by
  simp only [div_eq_mul_inv]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_lt_zero.mpr hd))

private theorem fixed_word (hF : (sites f p).Finite) (hD : 0 < D) (hb : Barrier f g p D)
    (w : List Bool) :
    Tendsto (fun h ↦ forwardWord (g h false) (g h true) w p) (𝓝[>] 0)
      (𝓝 (forwardWord (f false) (f true) w p)) := by
  obtain ⟨ρ, hρ, hr⟩ := replay hF hb (half_lt_self hD)
  have ht := (decay (half_pos hD)).const_mul (w.length : ℝ)
  rw [mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _ ht
  filter_upwards [hr, ht.eventually_lt_const hρ] with h hh hlt
  exact hh w hlt

/-- Every exit, including words mixing the two letters, costs more than `exp (a / h)`
for any fixed `a < D` and all sufficiently small widths. -/
theorem lower (hF : (sites f p).Finite) (hb : Barrier f g p D)
    {ε a : ℝ} (hε : 0 < ε) (ha : a < D) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ k ∈ lengths (sites f p) p (g h) ε, Real.exp (a / h) < k := by
  obtain ⟨b, hab, hb'⟩ := exists_between ha
  obtain ⟨ρ, hρ, hr⟩ := replay hF hb hb'
  filter_upwards [hr, (decay (sub_pos.mpr hab)).eventually_lt_const (lt_min hρ hε)]
    with h hh ht k hk
  obtain ⟨w, rfl, hw⟩ := hk
  by_contra! hw'
  have hlt : w.length * Real.exp (-b / h) < min ρ ε := by
    apply (mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le).trans_lt
    rw [← Real.exp_add, ← add_div, show a + -b = -(b - a) by ring]
    exact ht
  have hx : forwardWord (f false) (f true) w p ∈ sites f p := by
    rw [sites, forwardOrbit_eq_range]
    exact ⟨w, rfl⟩
  exact (hw _ hx).not_gt ((hh w (lt_min_iff.mp hlt).1).trans_lt (lt_min_iff.mp hlt).2)

private theorem target {F : Set ℂ} (hF : F.Finite) {x c : ℂ} (hne : x ≠ c)
    {s : ℝ} (hs : |s| = 1) :
    ∃ t ∈ Ioo (0 : ℝ) 1, c + phase (s * t) * (x - c) ∉ F := by
  let q (t : ℝ) := c + phase (s * t) * (x - c)
  have hi : InjOn q (Ioo 0 1) := by
    intro a ha b hb he
    have hp : phase (s * a) = phase (s * b) :=
      mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel he)
    have hone : phase (s * (a - b)) = 1 := by
      apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by simp : ‖phase (s * b)‖ ≠ 0))
      rw [← phase_add, mul_sub, sub_add_cancel, hp, one_mul]
    have hlt : |s * (a - b)| < 1 := by
      rw [abs_mul, hs, one_mul, abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    by_contra h
    exact hlt.not_ge (one_le_abs_of_phase_eq_one
      (mul_ne_zero (abs_pos.mp (by rw [hs]; norm_num)) (sub_ne_zero.mpr h)) hone)
  obtain ⟨_, ⟨t, ht, rfl⟩, hu⟩ :=
    ((Ioo_infinite (zero_lt_one' ℝ)).image hi).exists_notMem_finite hF
  exact ⟨t, ht, hu⟩

private theorem repeat_letter (u : Bool → ℝ → ℝ) (i : Bool) (k : ℕ) (z : ℂ) :
    forwardWord (u false) (u true) (List.replicate k i) z =
      center i + phase (k * u i ‖z - center i‖) * (z - center i) := by
  rw [← iterate_twist]
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply, ← ih]
    cases i <;> rfl

private theorem Tail.vanish {u : ℝ → ℝ → ℝ} {r t : ℝ}
    (ht : Tail u r t D) (hD : 0 < D) {z : ℝ → ℝ} (hz : Tendsto z (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun h ↦ u h (z h) - t) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ (decay (half_pos hD))
  filter_upwards [(tendsto_id.prodMk hz).eventually
    (ht.small (half_lt_self hD) zero_lt_one)] with h hh
  simpa using hh

private theorem rounded {u : ℝ → ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < u h) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun h ↦ ((⌊t / (n * u h)⌋₊ * n : ℕ) : ℝ) * u h) (𝓝[>] 0) (𝓝 t) := by
  have hl := (hu.const_mul (n : ℝ)).const_sub t
  rw [mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with h hh
    have hlt := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) * u h)).mp
      (Nat.lt_floor_add_one (t / (n * u h)))
    push_cast
    linarith
  · filter_upwards [hp] with h hh
    rw [Nat.cast_mul, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < (n : ℝ) * u h)).mp
      (Nat.floor_le (by positivity))

private theorem block_phase {n k : ℕ} {a b s : ℝ} (hn : phase (n * a) = 1) (hs : |s| = 1) :
    phase ((↑(k * n) : ℝ) * b) = phase (s * ((↑(k * n) : ℝ) * (s * (b - a)))) := by
  have he : s * s = 1 := by simpa [sq] using (sq_abs s).symm.trans (congrArg (· ^ 2) hs)
  have hi : s * ((↑(k * n) : ℝ) * (s * (b - a))) + k * (n * a) = ↑(k * n) * b := by
    rw [Nat.cast_mul]
    linear_combination (k : ℝ) * n * (b - a) * he
  rw [← hi, phase_add, phase_nat_mul k, hn, one_pow, mul_one]

/-- A fixed legal prefix followed by whole periods of one letter approaches a point
outside the hard orbit with the predicted logarithmic cost. -/
theorem witness (hF : (sites f p).Finite) (hD : 0 < D) (hb : Barrier f g p D) :
    ∃ (w : List Bool) (i : Bool) (k : ℝ → ℕ) (q : ℂ), q ∉ sites f p ∧
      Tendsto (fun h ↦ forwardWord (g h false) (g h true) (w ++ List.replicate (k h) i) p)
        (𝓝[>] 0) (𝓝 q) ∧
      Tendsto (fun h ↦ h * Real.log ((w.length : ℝ) + k h)) (𝓝[>] 0) (𝓝 D) := by
  obtain ⟨x, hx, i, hi, ht, n, hn, hn'⟩ := hb.2
  rw [sites, forwardOrbit_eq_range] at hx
  obtain ⟨w, hw⟩ := hx
  let z (h : ℝ) := forwardWord (g h false) (g h true) w p
  let c := center i
  let b (h : ℝ) := g h i ‖z h - c‖
  let a := f i ‖x - c‖
  have hz : Tendsto z (𝓝[>] 0) (𝓝 x) := hw ▸ fixed_word hF hD hb w
  have hr := (hz.sub_const c).norm
  have he : Tendsto (fun h ↦ b h - a) (𝓝[>] 0) (𝓝 0) := ht.vanish hD hr
  obtain ⟨s, hs, hp, hl⟩ := ht
  obtain ⟨t, ht', hq⟩ := target hF hi hs
  let u (h : ℝ) := s * (b h - a)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using he.const_mul s
  have hu' : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < u h := (tendsto_id.prodMk hr).eventually hp
  let k (h : ℝ) := ⌊t / (n * u h)⌋₊ * n
  have hk : Tendsto (fun h ↦ (k h : ℝ) * u h) (𝓝[>] 0) (𝓝 t) :=
    rounded hu hu' hn ht'.1
  refine ⟨w, i, k, _, hq, ?_, ?_⟩
  · have hm := (continuous_phase.tendsto _).comp (hk.const_mul s)
    refine ((hm.mul (hz.sub_const c)).const_add c).congr fun h ↦ ?_
    rw [forwardWord_append, repeat_letter, block_phase hn' hs]
    rfl
  · have hv : Tendsto (fun h ↦ ((w.length : ℝ) + k h) * u h) (𝓝[>] 0) (𝓝 t) := by
      simpa only [mul_zero, zero_add, add_mul] using ((hu.const_mul (w.length : ℝ)).add hk)
    have hh : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hl' : Tendsto (fun h ↦ h * Real.log (u h)) (𝓝[>] 0) (𝓝 (-D)) :=
      hl.comp (tendsto_id.prodMk hr)
    have hm := (hh.mul (hv.log ht'.1.ne')).sub hl'
    rw [zero_mul, zero_sub, neg_neg] at hm
    refine hm.congr' ?_
    filter_upwards [hu', hv.eventually_const_lt ht'.1] with h hh' hv'
    have hc : 0 < (w.length : ℝ) + k h := pos_of_mul_pos_left hv' hh'.le
    rw [Real.log_mul hc.ne' hh'.ne']
    ring

/-- The minimum noncentral logarithmic rate controls the shortest forward exit. -/
theorem law (hF : (sites f p).Finite) (hD : 0 < D) (hb : Barrier f g p D) :
    Law (sites f p) p g D := by
  obtain ⟨w, i, k, q, hq, ht, hl⟩ := witness hF hD hb
  have hsep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ sites f p, ε < dist q x := by
    apply (eventually_all_finite hF).mpr
    intro x hx
    exact (gt_mem_nhds (dist_pos.mpr (show q ≠ x from fun he ↦ hq (he ▸ hx)))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hsep, eventually_mem_nhdsWithin] with ε hε hε'
  have hw : ∀ᶠ h in 𝓝[>] (0 : ℝ), w.length + k h ∈ lengths (sites f p) p (g h) ε := by
    have he : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ sites f p,
        ε < dist (forwardWord (g h false) (g h true) (w ++ List.replicate (k h) i) p) x :=
      (eventually_all_finite hF).mpr fun x hx ↦
        (ht.dist tendsto_const_nhds).eventually_const_lt (hε x hx)
    filter_upwards [he] with h hh
    exact ⟨w ++ List.replicate (k h) i, by simp, fun x hx ↦ (hh x hx).le⟩
  have hne := hw.mono fun _ hh ↦ Set.nonempty_of_mem hh
  refine ⟨hne, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [hne, lower hF hb hε' ha, eventually_mem_nhdsWithin] with h hh ht' hp
    have hp' : 0 < h := hp
    have hm := ht' _ (Nat.sInf_mem hh)
    rw [mul_comm, ← div_lt_iff₀ hp']
    exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hm)).mpr hm
  · intro a ha
    filter_upwards [hw, lower hF hb hε' hD, hl.eventually_lt_const ha,
      eventually_mem_nhdsWithin] with h hh ht' hc hp
    have hm := ht' _ (Nat.sInf_mem (Set.nonempty_of_mem hh))
    have hk : ((sInf (lengths (sites f p) p (g h) ε) : ℕ) : ℝ) ≤ w.length + (k h : ℝ) := by
      exact_mod_cast Nat.sInf_le hh
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log ((Real.exp_pos _).trans hm) hk)
      (le_of_lt (show 0 < h from hp))).trans_lt hc

end

end TDCSG.Smoothing.Escape
