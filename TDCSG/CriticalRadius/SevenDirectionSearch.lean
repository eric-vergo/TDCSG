/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.SevenDirectionCertificate
import TDCSG.CriticalRadius.SwitchWalk

/-!
# A finite certificate for order-seven walks omitting direction zero

The six available directions are recorded as integer coordinates. An exact lower bound on
squared distance excludes incompatible pairs of offsets. The finite search rules out a simple
alternating path of length 45 with all its offsets within the required diameter.
-/

@[expose] public section

open Complex Metric Relation Set
open scoped BigOperators Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

private theorem switch_centers {x y : ℂ} (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hy : y ∈ ({leftCenter, rightCenter} : Set ℂ)) (hne : y ≠ x) :
    (x = leftCenter ∧ y = rightCenter) ∨ (x = rightCenter ∧ y = leftCenter) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

private theorem no_prefix_omitting_zero_from_left {r : ℝ} (hr : r ≤ 1.6236)
    {p : ℂ} {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    (hinj : InjOn (fun i ↦ (a i, c i)) (Iic 45)) (hstart : c 0 = leftCenter)
    (hcenter : ∀ i ≤ 45, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i < 45, c (i + 1) ≠ c i) (hactive : ∀ i ≤ 45, dist p (a i) ≤ r)
    (hdir : ∀ i < 45, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (homit : ∀ i < 45, k i ≠ 0) : False := by
  classical
  let d (i : ℕ) : Fin 6 := if h : i < 45 then (k i).pred (homit i h) else 0
  let positive (i : ℕ) : Bool := decide (c i = leftCenter)
  let side (i : ℕ) : ℤ := if positive i then 0 else 1
  let delta (i : ℕ) : ℤ := if positive i then 1 else -1
  let z : ℕ → Fin 6 → ℤ := Nat.rec 0 fun i state j ↦ state j + if j = d i then delta i else 0
  let E (i : ℕ) : ℂ := ∑ j : Fin 6, z i j • ζ ^ ((j : ℕ) + 1)
  have hcne : (rightCenter : ℂ) ≠ leftCenter := by norm_num [leftCenter, rightCenter]
  have hcenters (i : ℕ) (hi : i < 45) :=
    switch_centers (hcenter i hi.le) (hcenter (i + 1) (by omega)) (hswitch i hi)
  have hflip (i : ℕ) (hi : i < 45) : positive (i + 1) = !positive i := by
    rcases hcenters i hi with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> simp [positive, h₀, h₁, hcne]
  have hside (i : ℕ) (hi : i < 45) : side (i + 1) - side i = delta i := by
    simp only [side, delta, hflip i hi]
    cases positive i <;> decide
  have hdelta (i : ℕ) (hi : i < 45) : c (i + 1) - c i = 2 * (delta i : ℂ) := by
    rcases hcenters i hi with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
      norm_num [delta, positive, h₀, h₁, hcne, leftCenter, rightCenter]
  have hIndex (i : ℕ) (hi : i < 45) : (d i : ℕ) + 1 = (k i : ℕ) := by
    simpa only [d, dite_eq_left hi, Fin.val_succ] using
      congrArg Fin.val (Fin.succ_pred (k i) (homit i hi))
  have hsum (i : ℕ) (hi : i ≤ 45) : ∑ j : Fin 6, z i j = side i - side 0 := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      change (∑ j : Fin 6, (z i j + if j = d i then delta i else 0)) = _
      rw [Finset.sum_add_distrib, ih (by omega)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hside i (by omega)]
      ring
  have hEval (i : ℕ) (hi : i ≤ 45) : 2 * E i = a i - a 0 := by
    induction i with
    | zero => simp [E, z]
    | succ i ih =>
      have he : E (i + 1) = E i + delta i • ζ ^ ((d i : ℕ) + 1) := by
        change (∑ j : Fin 6, (z i j + if j = d i then delta i else 0) •
          ζ ^ ((j : ℕ) + 1)) = _
        simp only [add_zsmul, Finset.sum_add_distrib, E, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [he, hIndex i (by omega), zsmul_eq_mul]
      have hd := hdir i (by omega)
      rw [hdelta i (by omega)] at hd
      linear_combination ih (by omega) - hd
  have hzinj : InjOn z (Iic 45) := by
    intro i hi j hj h
    have hae := hEval i hi
    have hbe := hEval j hj
    have he : E i = E j := by simp only [E, h]
    have he' : a i = a j := by linear_combination hbe - hae + 2 * he
    have hsi := hsum i hi
    have hsj := hsum j hj
    rw [h] at hsi
    have hs : side i = side j := by omega
    have hce : c i = c j := by
      rcases mem_insert_iff.1 (hcenter i hi) with hx | hx <;>
        rcases mem_insert_iff.1 (hcenter j hj) with hy | hy
      · rw [hx, hy]
      · simp [side, positive, hx, mem_singleton_iff.1 hy, hcne] at hs
      · simp [side, positive, mem_singleton_iff.1 hx, hy, hcne] at hs
      · rw [mem_singleton_iff.1 hx, mem_singleton_iff.1 hy]
    exact hinj hi hj (Prod.ext he' hce)
  have hdist (i j : ℕ) (hi : i ≤ 45) (hj : j ≤ 45) :
      ‖∑ t : Fin 6, (z i t - z j t) • ζ ^ ((t : ℕ) + 1)‖ ≤ 1.6236 := by
    have he : (∑ t : Fin 6, (z i t - z j t) • ζ ^ ((t : ℕ) + 1)) = E i - E j := by
      calc
        _ = ∑ t : Fin 6, (z i t • ζ ^ ((t : ℕ) + 1) - z j t • ζ ^ ((t : ℕ) + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ sub_zsmul _ _ _
        _ = _ := Finset.sum_sub_distrib _ _
    rw [he]
    have hab : dist (a i) (a j) ≤ 2 * r := by
      linarith [dist_triangle (a i) p (a j), hactive i hi, hactive j hj, dist_comm (a i) p]
    have hd : 2 * (E i - E j) = a i - a j := by linear_combination hEval i hi - hEval j hj
    rw [dist_eq_norm, ← hd, norm_mul, Complex.norm_two] at hab
    linarith
  exact no_alternating_offset_prefix z d positive rfl (by simp [positive, hstart])
    (fun _ _ _ ↦ rfl) hflip hzinj hdist

private theorem no_prefix_omitting_zero {r : ℝ} (hr : r ≤ 1.6236)
    {p : ℂ} {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    (hinj : InjOn (fun i ↦ (a i, c i)) (Iic 45))
    (hcenter : ∀ i ≤ 45, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i < 45, c (i + 1) ≠ c i) (hactive : ∀ i ≤ 45, dist p (a i) ≤ r)
    (hdir : ∀ i < 45, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (homit : ∀ i < 45, k i ≠ 0) : False := by
  rcases mem_insert_iff.1 (hcenter 0 (by norm_num)) with h₀ | h₀
  · exact no_prefix_omitting_zero_from_left hr hinj h₀ hcenter hswitch hactive hdir homit
  let a' (i : ℕ) := -a i
  let c' (i : ℕ) := -c i
  have hinj' : InjOn (fun i ↦ (a' i, c' i)) (Iic 45) := by
    intro i hi j hj he
    exact hinj hi hj (Prod.ext (neg_inj.1 (congrArg Prod.fst he))
      (neg_inj.1 (congrArg Prod.snd he)))
  have hstart : c' 0 = leftCenter := by simp [c', mem_singleton_iff.1 h₀, leftCenter, rightCenter]
  have hcenter' (i : ℕ) (hi : i ≤ 45) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    rcases mem_insert_iff.1 (hcenter i hi) with hi' | hi'
    · exact mem_insert_of_mem _ (mem_singleton_iff.2
        (by simp [c', hi', leftCenter, rightCenter]))
    · rw [show c' i = leftCenter by simp [c', mem_singleton_iff.1 hi', leftCenter, rightCenter]]
      exact mem_insert _ _
  exact no_prefix_omitting_zero_from_left (p := -p) hr hinj' hstart hcenter'
    (fun i hi he ↦ hswitch i hi (neg_inj.1 he))
    (fun i hi ↦ by simpa only [a', dist_neg_neg] using hactive i hi)
    (fun i hi ↦ by dsimp [a', c']; linear_combination -(hdir i hi)) homit

/-- The first 45 steps of an injective alternating order-seven switch walk at radius at most
`1.6236` use every direction. -/
theorem exists_direction_in_first_fortyFive_switches {r : ℝ} (hr : r ≤ 1.6236)
    {p : ℂ} {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    (hinj : InjOn (fun i ↦ (a i, c i)) (Iic 45))
    (hcenter : ∀ i ≤ 45, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i < 45, c (i + 1) ≠ c i) (hactive : ∀ i ≤ 45, dist p (a i) ≤ r)
    (hdir : ∀ i < 45, a (i + 1) - a i = (c (i + 1) - c i) * FoldedWalk.zeta 7 ^ (k i : ℕ))
    (m : Fin 7) : ∃ i < 45, k i = m := by
  by_contra! homit
  let u := ζ ^ ((-m : Fin 7) : ℕ)
  let a' (i : ℕ) := u * a i
  let k' (i : ℕ) := k i - m
  have hunorm : ‖u‖ = 1 := by simp [u, norm_pow, show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv]
  have hune : u ≠ 0 := norm_ne_zero_iff.1 (hunorm.symm ▸ one_ne_zero)
  have hinj' : InjOn (fun i ↦ (a' i, c i)) (Iic 45) := by
    intro i hi j hj he
    have hc : c i = c j := congrArg (fun v : ℂ × ℂ ↦ v.2) he
    exact hinj hi hj (Prod.ext (mul_left_cancel₀ hune (congrArg Prod.fst he)) hc)
  have hactive' (i : ℕ) (hi : i ≤ 45) : dist (u * p) (a' i) ≤ r := by
    simpa only [a', dist_eq_norm, ← mul_sub, norm_mul, hunorm, one_mul] using hactive i hi
  have hdir' (i : ℕ) (hi : i < 45) : a' (i + 1) - a' i = (c (i + 1) - c i) * ζ ^ (k' i : ℕ) := by
    have he : ζ ^ (k' i : ℕ) = ζ ^ (k i : ℕ) * u := by
      simp only [u, k', sub_eq_add_neg, Fin.val_add,
        ← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), pow_add]
    change u * a (i + 1) - u * a i = _
    rw [← mul_sub, hdir i hi, he]
    ring
  exact no_prefix_omitting_zero hr hinj' hcenter hswitch hactive' hdir'
    (fun i hi he ↦ homit i hi (sub_eq_zero.1 he))

/-- At radius at most `1.6236`, an infinite-range alternating order-seven switch walk uses
every direction. -/
theorem range_eq_univ_of_infinite_alternating_switch_walk {r : ℝ} (hr : r ≤ 1.6236)
    {p : ℂ} {a c : ℕ → ℂ} {k : ℕ → Fin 7} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i, c (i + 1) ≠ c i) (hactive : ∀ i, dist p (a i) ≤ r)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * FoldedWalk.zeta 7 ^ (k i : ℕ)) :
    range k = univ := by
  classical
  apply eq_univ_of_forall
  intro m
  let R (u v : ℂ × ℂ) := ∃ i, (a i, c i) = u ∧ (a (i + 1), c (i + 1)) = v
  have hfinite (u : ℂ × ℂ) : {v | R u v}.Finite := by
    let : Finite CosetWalk.DiskCenter := (finite_singleton rightCenter).insert leftCenter
    let f (t : Fin 7 × CosetWalk.DiskCenter) :=
      (u.1 + ((t.2 : ℂ) - u.2) * ζ ^ (t.1 : ℕ), (t.2 : ℂ))
    refine (finite_range f).subset ?_
    rintro _ ⟨i, rfl, rfl⟩
    exact ⟨(k i, ⟨c (i + 1), hcenter (i + 1)⟩),
      Prod.ext (by dsimp [f]; linear_combination -(hdir i)) rfl⟩
  have hreach (i : ℕ) : ReflTransGen R (a 0, c 0) (a i, c i) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨i, rfl, rfl⟩
  have hreachInf : {v | ReflTransGen R (a 0, c 0) v}.Infinite := by
    intro hfin
    apply hinf ((hfin.image Prod.fst).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨(a i, c i), hreach i, rfl⟩
  obtain ⟨v, hv₀, hvinj, hv⟩ := SwitchWalk.exists_injective_walk hfinite hreachInf
  choose j hjs hjt using hv
  let a' (i : ℕ) := (v i).1
  let c' (i : ℕ) := (v i).2
  let k' (i : ℕ) := k (j i)
  have hsource (i : ℕ) : a (j i) = a' i ∧ c (j i) = c' i := Prod.mk.inj (hjs i)
  have htarget (i : ℕ) : a (j i + 1) = a' (i + 1) ∧ c (j i + 1) = c' (i + 1) :=
    Prod.mk.inj (hjt i)
  have hcenter' (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) :=
    (hsource i).2 ▸ hcenter (j i)
  have hactive' (i : ℕ) : dist p (a' i) ≤ r :=
    (hsource i).1 ▸ hactive (j i)
  have hswitch' (i : ℕ) : c' (i + 1) ≠ c' i := by
    simpa only [(hsource i).2, (htarget i).2] using hswitch (j i)
  have hdir' (i : ℕ) : a' (i + 1) - a' i = (c' (i + 1) - c' i) * ζ ^ (k' i : ℕ) := by
    simpa only [k', (hsource i).1, (htarget i).1, (hsource i).2, (htarget i).2] using hdir (j i)
  obtain ⟨i, -, hi⟩ := exists_direction_in_first_fortyFive_switches hr hvinj.injOn
    (fun i _ ↦ hcenter' i) (fun i _ ↦ hswitch' i) (fun i _ ↦ hactive' i) (fun i _ ↦ hdir' i) m
  exact ⟨j i, hi⟩

end TDCSG.Seven

end
