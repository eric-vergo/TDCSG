/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimitiveReadoutLift

/-!
# Sharp primitive memory for three consecutive monodromy labels

The detector either receives the whole coefficient output or sees only
its orthogonal projection to the primitive space. At conductor 5^(e+2)
the respective message dimensions are 6·5^e - 1 and 4·5^e.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.ActionReadout

namespace TDCSG.Physics.PrimitiveReadout

variable {n : ℕ} [NeZero n] {I : Type*}

open ZMod AddChar

/-- Unnormalized Fourier transform after extending the input by zero off the units. -/
def fourier (x : Period n) (k : ZMod (5 * n)) : ℂ :=
  ∑ a : (ZMod n)ˣ, ∑ j : Fin 5,
    stdAddChar (-(((a.val.val + n * j.val : ℕ) : ZMod (5 * n)) * k)) * x (j, a)

private lemma fourier_five (x : Period n) (r : ℕ) :
    fourier x (↑(5 * r : ℕ)) =
      ∑ a : (ZMod n)ˣ, ∑ j, stdAddChar (-(a.val * (r : ZMod n))) * x (j, a) := by
  unfold fourier
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h := scale_char (n := n) 5 ((a.val.val + n * j.val) * r)
  rw [mul_left_comm 5 (a.val.val + n * j.val) r] at h
  rw [map_neg_eq_conj, ← Nat.cast_mul, h, map_neg_eq_conj]
  simp

/-- At every five-power conductor the reduced trace condition is equivalent
to literal Fourier support on the units. -/
theorem primitive_iff_fourier (e : ℕ) (x : Period (5 ^ (e + 1))) :
    Primitive x ↔ ∀ k, ¬IsUnit k → fourier x k = 0 := by
  have hu (r : ℕ) : IsUnit (r : ZMod (5 * 5 ^ (e + 1))) ↔ ¬ 5 ∣ r := by
    rw [ZMod.isUnit_iff_coprime, ← pow_succ',
      Nat.coprime_pow_right_iff (Nat.succ_pos _), Nat.coprime_comm,
      Nat.prime_five.coprime_iff_not_dvd]
  constructor
  · intro h k hk
    have hd : 5 ∣ k.val := by
      by_contra hh
      exact hk (by simpa using (hu k.val).mpr hh)
    obtain ⟨r, hr⟩ := hd
    rw [← ZMod.natCast_zmod_val k, hr, fourier_five]
    exact h _
  · intro h k
    have hn : ¬ IsUnit ((5 * k.val : ℕ) : ZMod (5 * 5 ^ (e + 1))) :=
      fun hw ↦ (hu _).mp hw (dvd_mul_right _ _)
    have hk := h _ hn
    rw [fourier_five, ZMod.natCast_zmod_val] at hk
    exact hk

theorem project_eq_self {x : Period n} (hx : Primitive x) : project x = x := by
  have he : keep (modes x) = modes x := by
    ext ⟨t, a⟩
    by_cases h : t = 0 <;> simp [keep, h, (primitive_iff_modes x).mp hx]
  rw [project, he, coefficients_modes]

/-- The discarded component is perpendicular to every primitive vector. -/
theorem project_perp (x y : Period n) (hy : Primitive y) : ⟪y, x - project x⟫_ℂ = 0 := by
  rw [inner_sub_right, ← modes_inner, ← modes_inner y (project x), project, modes_coefficients,
    sub_eq_zero]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl ?_
  rintro ⟨t, a⟩ _
  by_cases h : t = 0 <;> simp [keep, h, (primitive_iff_modes y).mp hy]

private lemma norm_modes (x : Period n) : ‖modes x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), modes_inner, ← norm_sq_eq_re_inner]

theorem project_loss (x : Period n) :
    ‖x‖ ^ 2 = ‖project x‖ ^ 2 + ∑ a, ‖modes x (0, a)‖ ^ 2 := by
  rw [← norm_modes x, ← norm_modes (project x), project, modes_coefficients]
  exact loss _

private lemma norm_turn (x : Period n) : ‖turn x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, turn, phase, ZMod.stdAddChar_apply]

/-- Passing the projected joint test forces zero leakage for every label.
The zero-turn letter already fixes the normalization of each input. -/
theorem projected_joint_iff {c : I → Period n} (hp : ∀ i, Primitive (c i)) :
    Joint (project ∘ received c) ↔ Joint (received c) ∧ ∀ z, Primitive (received c z) := by
  constructor
  · intro h
    have h0 (i : I) : ‖c i‖ = 1 := by
      rw [← project_eq_self (hp i)]
      exact h.1 (0, i)
    have hn (z : Fin 3 × I) : ‖received c z‖ ^ 2 = 1 := by
      rcases z with ⟨t, i⟩
      fin_cases t <;> simp [received, Function.iterate_succ_apply', norm_turn, h0]
    have hz (z : Fin 3 × I) : Primitive (received c z) := by
      rw [primitive_iff_modes]
      have hl := project_loss (received c z)
      rw [hn, show ‖project (received c z)‖ = 1 from h.1 z] at hl
      have hs : ∑ a, ‖modes (received c z) (0, a)‖ ^ 2 = 0 := by linarith
      intro a
      simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hs a
        (Finset.mem_univ _)
    have he : project ∘ received c = received c := funext fun z ↦ project_eq_self (hz z)
    exact ⟨he ▸ h, hz⟩
  · rintro ⟨h, hz⟩
    have he : project ∘ received c = received c := funext fun z ↦ project_eq_self (hz z)
    rwa [he]

/-- The full detector recovers both registers coherently, even for
a superposition of different loop counts. -/
theorem Readable.decode [Fintype I] {c : I → Period n} (hc : Readable c)
    (v : Fin 3 × I → ℂ) : read (received c) (∑ z, v z • received c z) = v :=
  hc.2.decode v

/-- Achievable message dimensions with unrestricted output. -/
def full (n : ℕ) [NeZero n] : Set ℕ :=
  {d | ∃ c : Fin d → Period n, Readable c}

/-- Achievable dimensions with only the projected output and no renormalization. -/
def restricted (n : ℕ) [NeZero n] : Set ℕ :=
  {d | ∃ c : Fin d → Period n, (∀ i, Primitive (c i)) ∧ Joint (project ∘ received c)}

/-- Every improvement over the fibre count leaks on at least one input at one turn. -/
theorem Readable.one_bound [Fintype I] {c : I → Period n} (hc : Readable c)
    (h : ∀ i, Primitive (turn (c i))) : Fintype.card I ≤ Fintype.card (ZMod n)ˣ := by
  apply ((readable_iff c).mp hc).one_bound wrap_unit
  intro i a
  simpa only [modes_turn, Function.comp_apply] using (primitive_iff_modes _).mp (h i) a

/-- The optimum allows *every* two-turn output to remain primitive. -/
theorem attain_two_safe (e : ℕ) :
    ∃ c : Fin (6 * 5 ^ e - 1) → Period (5 ^ (e + 1)), Readable c ∧
      ∀ i, Primitive (turn (turn (c i))) := by
  obtain ⟨A, hA, ha⟩ := isotropic_power e
  obtain ⟨c, hc, hz⟩ := attain wrap_unit A hA
  have he : 6 * 5 ^ e - 1 = Fintype.card (ZMod (5 ^ (e + 1)))ˣ + Module.finrank ℂ A := by
    rw [fibre_count]
    omega
  rw [he]
  refine ⟨coefficients ∘ c, (readable_iff _).mpr ?_, ?_⟩
  · simpa [Function.comp_def] using hc
  · intro i
    rw [primitive_iff_modes]
    simp [modes_turn, step, hz]

/-- Exact capacity with the full output at conductor 5^(e+2). -/
theorem capacity (e : ℕ) : IsGreatest (full (5 ^ (e + 1))) (6 * 5 ^ e - 1) := by
  constructor
  · obtain ⟨c, hc, _⟩ := attain_two_safe e
    exact ⟨c, hc⟩
  · rintro d ⟨c, hc⟩
    have hu := ((readable_iff _).mp hc).bound wrap_unit
      (wrap_no_opposites ((show Odd 5 from by decide).pow))
    rw [Fintype.card_fin, fibre_count] at hu
    omega

/-- Projecting away the constant mode costs the entire coherent gain. -/
theorem projected_capacity (n : ℕ) [NeZero n] :
    IsGreatest (restricted n) (Fintype.card (ZMod n)ˣ) := by
  constructor
  · obtain ⟨c, hc, hk⟩ := projected_attain (wrap_unit (n := n))
    have h : modes ∘ (coefficients ∘ c) = c := funext fun i ↦ modes_coefficients (c i)
    refine ⟨coefficients ∘ c, ((readable_iff _).mpr (by rwa [h])).1, (projected_iff _).mpr ?_⟩
    rwa [h]
  · rintro d ⟨c, hp, hk⟩
    have hr : Readable c := ⟨hp, ((projected_joint_iff hp).mp hk).1⟩
    simpa using ((readable_iff _).mp hr).projected_bound wrap_unit ((projected_iff _).mp hk)

/-- The first nontrivial conductor supports five dimensions versus four. -/
theorem twenty_five : IsGreatest (full 5) 5 ∧ IsGreatest (restricted 5) 4 := by
  exact ⟨capacity 0, by simpa [ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_five]
    using projected_capacity 5⟩

end TDCSG.Physics.PrimitiveReadout
