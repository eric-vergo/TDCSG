/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchWalk
public import TDCSG.Family.CollisionIsolation
import TDCSG.CriticalRadius.AlgebraicContacts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Split contacts of a given switch ray

At the critical radius, each tail of an injective switch ray accumulates on boundary contacts
whose full orbits split into distinct infinite strict orbits, unless the radius admits a
finitely isolated seed with infinite orbit. A single compact set of these contacts contains
an outward contact for every displacement direction.
-/

@[expose] public section

open Complex Filter Metric Set
open scoped BigOperators Real Topology

namespace TDCSG.CriticalRadius

/-- An injective walk of active normalized switch states. -/
structure IsSwitchRay (n : ℕ) (r : ℝ) (p : ℂ) (a c : ℕ → ℂ) : Prop where
  /-- No pair of pulled-back and physical centres occurs twice. -/
  injective : Function.Injective fun i ↦ (a i, c i)
  /-- The physical centre is one of the two disk centres. -/
  center (i : ℕ) : c i ∈ ({leftCenter, rightCenter} : Set ℂ)
  /-- The pulled-back disk contains the phase. -/
  active (i : ℕ) : dist p (a i) ≤ r
  /-- The two consecutive evaluations reach a common point after turning. -/
  step (i : ℕ) : ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i

/-- The boundary offsets in the closure of every tail of the ray whose physical evaluations
have a strict split. -/
def raySplitContacts (n : ℕ) (r : ℝ) (p : ℂ) (a c : ℕ → ℂ) : Set ℂ :=
  {z | ‖z‖ = r ∧ ∃ d : ℂ,
    (∀ j : ℕ, (z, d) ∈ closure ((fun i ↦ (p - a i, c i)) '' Ici j)) ∧
    HasStrictSplit n r (d + z)}

/-! ## Subcritical cuts -/

private theorem injective_center_eval {ι : Type*} {a c : ι → ℂ}
    (hinj : Function.Injective fun i ↦ (a i, c i)) (q : ℂ) :
    Function.Injective fun i ↦ (c i, c i + (q - a i)) := by
  intro i j h
  have hc := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  change c i = c j at hc
  change c i + (q - a i) = c j + (q - a j) at he
  exact hinj (Prod.ext (by linear_combination hc - he) hc)

/-- Each evaluation of a switch ray belongs to the orbit of its initial evaluation. -/
theorem IsSwitchRay.eval_mem_orbit {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (i : ℕ) :
    c i + (p - a i) ∈ orbit n n r r (c 0 + (p - a 0)) := by
  induction i with
  | zero => exact mem_orbit_self _ _ _ _ _
  | succ i ih =>
    obtain ⟨k, hk⟩ := h.step i
    rw [← orbit_eq_of_mem ih]
    exact CosetWalk.switch_eval_mem_orbit (h.center i) (h.center (i + 1))
      (h.active i) (h.active (i + 1)) hk

/-- The orbit of the initial evaluation of an injective switch ray is infinite. -/
theorem IsSwitchRay.infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) : (orbit n n r r (c 0 + (p - a 0))).Infinite := by
  intro hfin
  have hc : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  have hf := (hc.prod hfin).preimage (injective_center_eval h.injective p).injOn
  have hu : (univ : Set ℕ) ⊆ (fun i ↦ (c i, c i + (p - a i))) ⁻¹'
      (({leftCenter, rightCenter} : Set ℂ) ×ˢ orbit n n r r (c 0 + (p - a 0))) :=
    fun i _ ↦ ⟨h.center i, h.eval_mem_orbit i⟩
  exact infinite_univ (hf.subset hu)

/-- An injective switch ray makes only finitely many boundary contacts. -/
theorem IsSwitchRay.exists_strict_tail {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) : ∃ j : ℕ, ∀ i ≥ j, dist p (a i) < r := by
  let O := orbit n n r r (c 0 + (p - a 0))
  let C : Set ℂ := {leftCenter, rightCenter}
  let T := O ∩ sphere leftCenter r ∪ O ∩ sphere rightCenter r
  have hT : T.Finite := (finite_orbit_inter_sphere n r _ leftCenter r).union
    (finite_orbit_inter_sphere n r _ rightCenter r)
  have hC : C.Finite := (finite_singleton _).insert _
  have hbad : {i | dist p (a i) = r}.Finite := by
    refine ((hC.prod hT).preimage (injective_center_eval h.injective p).injOn).subset ?_
    intro i hi
    refine ⟨h.center i, ?_⟩
    have hs : c i + (p - a i) ∈ sphere (c i) r := by
      simpa only [mem_ofPred_eq, mem_sphere, dist_eq_norm, add_sub_cancel_left] using hi
    rcases h.center i with hleft | hright
    · exact Or.inl ⟨h.eval_mem_orbit i, hleft ▸ hs⟩
    · exact Or.inr ⟨h.eval_mem_orbit i, (mem_singleton_iff.1 hright) ▸ hs⟩
  obtain ⟨j, hj⟩ := hbad.bddAbove
  exact ⟨j + 1, fun i hi ↦ (h.active i).lt_of_ne fun he ↦ by
    have := hj he
    omega⟩

private noncomputable def signAt (P : ℕ → Prop) (i : ℕ) : ℤ :=
  open Classical in if P i then 1 else -1

private noncomputable def cutScore (P : ℕ → Prop) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, signAt P i

private theorem exists_max_cut {P : ℕ → Prop} (hP : {i | P i}.Finite) {j : ℕ}
    (hj : 0 < j) (hprefix : ∀ i < j, P i) :
    ∃ k ≥ j, (∀ l, cutScore P l ≤ cutScore P k) ∧ P (k - 1) ∧ ¬ P k := by
  classical
  have hbound (l : ℕ) : cutScore P l ≤ ((hP.toFinset.card : ℕ) : ℤ) := by
    calc
      cutScore P l ≤ ∑ i ∈ Finset.range l, (if P i then 1 else 0) :=
        Finset.sum_le_sum fun i _ ↦ by by_cases hi : P i <;> simp [signAt, hi]
      _ = (((Finset.range l).filter P).card : ℤ) := by simp
      _ ≤ (hP.toFinset.card : ℤ) := Int.ofNat_le.2 (Finset.card_le_card <| by
        intro i hi
        exact hP.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Int.exists_greatest_of_bdd
    (show BddAbove (range (cutScore P)) from ⟨_, by rintro _ ⟨l, rfl⟩; exact hbound l⟩)
    (range_nonempty _)
  have hmax (l : ℕ) := hk _ (mem_range_self l)
  have hjscore : cutScore P j = j := by
    unfold cutScore
    simp only [signAt]
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (by
      intro i hi
      simp [hprefix i (Finset.mem_range.1 hi)])]
    simp
  have hkscore : cutScore P k ≤ k := by
    unfold cutScore
    calc
      _ ≤ ∑ _i ∈ Finset.range k, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : P i <;> simp [signAt, hi]
      _ = k := by simp
  have hjk : j ≤ k := by
    have := hmax j
    omega
  have hpred := hmax (k - 1)
  have hsucc := hmax (k + 1)
  have heq : cutScore P k = cutScore P (k - 1) + signAt P (k - 1) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, cutScore, Finset.sum_range_succ]
    rfl
  rw [cutScore, Finset.sum_range_succ] at hsucc
  change cutScore P k + signAt P k ≤ cutScore P k at hsucc
  refine ⟨k, hjk, hmax, ?_, ?_⟩
  · by_contra h
    simp [signAt, h] at heq
    omega
  · intro h
    simp [signAt, h] at hsucc

/-- A state remains active and its evaluation lies in the initial orbit at phase `q`
and radius `s`. -/
def cutMember (n : ℕ) (s : ℝ) (q : ℂ) (a c : ℕ → ℂ) (i : ℕ) : Prop :=
  dist q (a i) ≤ s ∧ c i + (q - a i) ∈ orbit n n s s (c 0 + (q - a 0))

private theorem IsSwitchRay.exists_cut {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (hs : ∀ i, dist p (a i) < criticalRadius n)
    (v : ℂ) (j : ℕ) : ∃ t : ℝ, 0 < t ∧ t < 1 / (j + 1 : ℝ) ∧
      ∃ k ≥ j + 1, (∀ l, cutScore (cutMember n (criticalRadius n - t ^ 2) (p + t • v) a c) l ≤
        cutScore (cutMember n (criticalRadius n - t ^ 2) (p + t • v) a c) k) ∧
        criticalRadius n - t ^ 2 < ‖p - a k + t • v‖ := by
  let r := criticalRadius n
  have hlocal (i : Fin (j + 1)) : ∀ᶠ t : ℝ in 𝓝 0,
      dist (p + t • v) (a i) < r - t ^ 2 := by
    have hf : Continuous fun t : ℝ ↦ dist (p + t • v) (a i) := by fun_prop
    have hg : Continuous fun t : ℝ ↦ r - t ^ 2 := by fun_prop
    exact hf.continuousAt.eventually_lt hg.continuousAt (by simpa using hs i)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (eventually_all.2 hlocal)
  let t := min ε (1 / (j + 1 : ℝ)) / 2
  have ht : 0 < t := half_pos (lt_min hε (by positivity))
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε (1 / (j + 1 : ℝ))]
  have htj : t < 1 / (j + 1 : ℝ) := by
    dsimp [t]
    have hpos : 0 < (1 / (j + 1 : ℝ)) := by positivity
    linarith [min_le_right ε (1 / (j + 1 : ℝ))]
  let s := r - t ^ 2
  let q := p + t • v
  let P := cutMember n s q a c
  have hsubcrit : s < r := sub_lt_self _ (pow_pos ht _)
  have hO : (orbit n n s s (c 0 + (q - a 0))).Finite := not_infinite.1 fun hinf ↦
    not_finite_iff_infinite.2 (infinite_GG_of_infinite_orbit hinf)
      (finite_GG_of_lt_criticalRadius hsubcrit)
  have hc : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  have hP : {i | P i}.Finite :=
    ((hc.prod hO).preimage (injective_center_eval h.injective q).injOn).subset
      fun i hi ↦ ⟨h.center i, hi.2⟩
  have hactive (i : ℕ) (hi : i < j + 1) : dist q (a i) ≤ s :=
    (hsub (show t ∈ ball (0 : ℝ) ε by simpa [abs_of_pos ht] using htε) ⟨i, hi⟩).le
  have hstep (i : ℕ) (hi : P i) (hi' : dist q (a (i + 1)) ≤ s) : P (i + 1) := by
    obtain ⟨k, hk⟩ := h.step i
    exact ⟨hi', (orbit_eq_of_mem hi.2).subset <|
      CosetWalk.switch_eval_mem_orbit (h.center i) (h.center (i + 1)) hi.1 hi' hk⟩
  have hprefix (i : ℕ) (hi : i < j + 1) : P i := by
    induction i with
    | zero => exact ⟨hactive 0 hi, mem_orbit_self _ _ _ _ _⟩
    | succ i ih => exact hstep i (ih (by omega)) (hactive _ hi)
  obtain ⟨k, hk, hmax, hpred, hneg⟩ := exists_max_cut hP (Nat.succ_pos _) hprefix
  -- The predecessor enters the subcritical orbit, so its successor must leave the disk.
  refine ⟨t, ht, htj, k, hk, hmax, ?_⟩
  have heq : k - 1 + 1 = k := by omega
  have hout : s < dist q (a k) := lt_of_not_ge fun hmem ↦ by
    exact hneg (heq ▸ hstep (k - 1) hpred (heq.symm ▸ hmem))
  simpa only [dist_eq_norm, q, add_sub_right_comm] using hout

/-! ## Transport along finite windows -/

private theorem OrbitTransport.switch_sub_eq {n : ℕ} {r : ℝ} {p z a b c d : ℂ}
    (F : OrbitTransport n r p) (q : ℂ)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (ha : dist z a ≤ r) (hb : dist z b ≤ r)
    (hx : c + (z - a) ∈ orbit n n r r p) {k : ℕ}
    (hstep : exp (-(2 * π * I / n)) ^ k * (b - a) = d - c) :
    F.toFun q (c + (z - a)) - (c + (z - a)) =
      F.toFun q (d + (z - b)) - (d + (z - b)) := by
  let x := c + (z - a)
  let y := d + (z - b)
  have hy : y ∈ orbit n n r r p :=
    (orbit_eq_of_mem hx).subset (CosetWalk.switch_eval_mem_orbit hc hd ha hb hstep)
  have hxa : x ∈ closedBall c r := by
    simpa only [x, mem_closedBall, dist_eq_norm, add_sub_cancel_left] using ha
  have hyb : y ∈ closedBall d r := by
    simpa only [y, mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hb
  have hrot {w e : ℂ} (he : e ∈ ({leftCenter, rightCenter} : Set ℂ))
      (hw : w ∈ orbit n n r r p) (hwe : w ∈ closedBall e r) (l : ℕ) :
      F.toFun q ((rotation n e)^[l] w) = (rotation n e)^[l] (F.toFun q w) := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have hclosed : (rotation n e)^[l] w ∈ closedBall e r := by
        rw [mem_closedBall, iterate_rotation, dist_eq_norm, add_sub_cancel_left, norm_mul,
          norm_pow, norm_exp_rotationAngle, one_pow, one_mul, ← dist_eq_norm]
        exact mem_closedBall.1 hwe
      have hnew : (rotation n e)^[l] w ∈ orbit n n r r p := by
        rw [← iterate_diskRotation_of_mem hwe,
          show diskRotation n e r = ⇑(diskPerm n e r) from rfl, ← Equiv.Perm.coe_pow]
        exact apply_mem_orbit (pow_mem (diskPerm_mem_GG_of_mem_centers he) _) hw
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        F.apply_rotation hnew he hclosed, ih]
  have heq : (rotation n c)^[k] x = (rotation n d)^[k] y := by
    rw [← iterate_diskRotation_of_mem hxa, ← iterate_diskRotation_of_mem hyb]
    rw [show diskRotation n c r = ⇑(diskPerm n c r) from rfl,
      show diskRotation n d r = ⇑(diskPerm n d r) from rfl, ← Equiv.Perm.coe_pow,
      ← Equiv.Perm.coe_pow]
    exact CosetWalk.diskPerm_pow_switch_eq ha hb hstep
  have heq' := congrArg (F.toFun q) heq
  rw [hrot hc hx hxa, hrot hd hy hyb, iterate_rotation, iterate_rotation] at heq'
  rw [iterate_rotation, iterate_rotation] at heq
  apply mul_left_cancel₀ (pow_ne_zero k (Complex.exp_ne_zero _))
  linear_combination heq' - heq

private theorem finite_range_block_displacement {a : ℕ → ℂ}
    (h : (range fun i ↦ a (i + 1) - a i).Finite) (l : ℕ) :
    (range fun i ↦ a (i + l) - a i).Finite := by
  induction l with
  | zero => simp
  | succ l ih =>
    refine ((h.prod ih).image fun z : ℂ × ℂ ↦ z.1 + z.2).subset ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨(a (i + l + 1) - a (i + l), a (i + l) - a i), ⟨?_, ?_⟩, ?_⟩
    · exact mem_range_self (i + l)
    · exact mem_range_self i
    · change a (i + l + 1) - a (i + l) + (a (i + l) - a i) = a (i + (l + 1)) - a i
      rw [← Nat.add_assoc]
      abel

private theorem IsSwitchRay.frequently_window {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) (m : ℕ) : ∃ b : ℕ, ∃ᶠ j in atTop,
      m ≤ k j ∧ ∀ i ≤ 2 * m,
        a (k j - m + i) - a (k j) = a (b + i) - a (b + m) ∧ c (k j - m + i) = c (b + i) := by
  let D (i : Fin (2 * m + 1)) := range fun b ↦ a (b + i) - a (b + m)
  let C : Set ℂ := {leftCenter, rightCenter}
  have hd := finite_range_switch_displacement hn h.center h.step
  have hD (i : Fin (2 * m + 1)) : (D i).Finite := by
    refine (((finite_range_block_displacement hd i).prod
      (finite_range_block_displacement hd m)).image fun z : ℂ × ℂ ↦ z.1 - z.2).subset ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨(a (b + i) - a b, a (b + m) - a b), ⟨mem_range_self b, mem_range_self b⟩, by ring⟩
  let : ∀ i, Finite (D i) := fun i ↦ hD i
  let : Finite C := (finite_singleton rightCenter).insert leftCenter
  let pattern (b : ℕ) (i : Fin (2 * m + 1)) : D i × C :=
    (⟨_, mem_range_self b⟩, ⟨_, h.center (b + i)⟩)
  -- The relative positions and layers have finitely many possible patterns on this block.
  obtain ⟨w, hw⟩ := frequently_exists.1 (show ∃ᶠ j in atTop,
      ∃ w, pattern (k j - m) = w from (Eventually.of_forall fun j ↦ ⟨_, rfl⟩).frequently)
  obtain ⟨j₀, hj₀⟩ := hw.exists
  refine ⟨k j₀ - m, (hw.and_eventually (hk.eventually_ge_atTop m)).mono fun j ⟨hj, hjm⟩ ↦
    ⟨hjm, fun i hi ↦ ?_⟩⟩
  have he := congrFun (hj.trans hj₀.symm) ⟨i, by omega⟩
  have ha := congrArg (fun z ↦ z.1.val) he
  have hc := congrArg (fun z ↦ z.2.val) he
  change a (k j - m + i) - a (k j - m + m) = _ at ha
  exact ⟨by simpa only [Nat.sub_add_cancel hjm] using ha, hc⟩

private theorem card_le_of_finite_evals {p : ℂ} {a c : ℕ → ℂ} {S : Finset ℕ} {T : Set ℂ}
    (hT : T.Finite) (hinj : Function.Injective fun i ↦ (a i, c i))
    (hc : ∀ i ∈ S, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (heval : ∀ i ∈ S, c i + (p - a i) ∈ T) : S.card ≤ 2 * T.ncard := by
  classical
  let C : Finset ℂ := {leftCenter, rightCenter}
  have hcard : C.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  calc
    S.card ≤ (C ×ˢ hT.toFinset).card := Finset.card_le_card_of_injOn
      (fun i ↦ (c i, c i + (p - a i)))
      (fun i hi ↦ Finset.mem_product.2 ⟨by simpa [C] using hc i hi,
        hT.mem_toFinset.2 (heval i hi)⟩) (injective_center_eval hinj p).injOn
    _ ≤ 2 * T.ncard := by
      rw [Finset.card_product, Set.ncard_eq_toFinset_card T hT]
      exact Nat.mul_le_mul_right _ hcard

private theorem sum_signAt {P : ℕ → Prop} (S : Finset ℕ) [DecidablePred P] :
    ∑ i ∈ S, signAt P i = 2 * ((S.filter P).card : ℤ) - S.card := by
  have heq (i : ℕ) : signAt P i = 2 * (if P i then (1 : ℤ) else 0) - 1 := by
    by_cases hi : P i <;> simp [signAt, hi]
  simp only [heq, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  simp

private theorem IsSwitchRay.window_orbit {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (b m : ℕ) (q : ℂ)
    (hq : ∀ i ≤ 2 * m, dist q (a (b + i)) ≤ r) : ∀ i ≤ 2 * m,
      c (b + i) + (q - a (b + i)) ∈ orbit n n r r (c (b + m) + (q - a (b + m))) := by
  let E (i : ℕ) := c (b + i) + (q - a (b + i))
  have hzero (i : ℕ) (hi : i ≤ 2 * m) : E i ∈ orbit n n r r (E 0) := by
    induction i with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ i ih =>
      have hi' : i ≤ 2 * m := by omega
      obtain ⟨k, hk⟩ := h.step (b + i)
      rw [← orbit_eq_of_mem (ih hi')]
      exact CosetWalk.switch_eval_mem_orbit (h.center (b + i)) (h.center (b + i + 1))
        (hq i hi') (hq (i + 1) hi) hk
  exact fun i hi ↦ (orbit_eq_of_mem (hzero m (by omega))).symm.subset (hzero i hi)

private theorem IsSwitchRay.window_transport {n : ℕ} {r : ℝ} {p x : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (b m : ℕ) (z : ℂ)
    (hz : ∀ i ≤ 2 * m, dist z (a (b + i)) ≤ r)
    (hx : x = c (b + m) + (z - a (b + m)))
    (F : OrbitTransport n r x) (q : ℂ) : ∀ i ≤ 2 * m,
      F.toFun q (c (b + i) + (z - a (b + i))) =
        c (b + i) + (z - a (b + i)) + (q - x) := by
  subst x
  let E (i : ℕ) := c (b + i) + (z - a (b + i))
  let v (i : ℕ) := F.toFun q (E i) - E i
  have hzero (i : ℕ) (hi : i ≤ 2 * m) : v i = v 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i ≤ 2 * m := by omega
      obtain ⟨k, hk⟩ := h.step (b + i)
      exact (F.switch_sub_eq q (h.center (b + i)) (h.center (b + i + 1))
        (hz i hi') (hz (i + 1) hi) (h.window_orbit b m z hz i hi') hk).symm.trans (ih hi')
  intro i hi
  have heq := (hzero i hi).trans (hzero m (by omega)).symm
  change F.toFun q (E i) - E i = F.toFun q (E m) - E m at heq
  rw [F.apply_seed] at heq
  change F.toFun q (E i) = E i + (q - E m)
  linear_combination heq

private theorem IsSwitchRay.limit_window {n : ℕ} {r : ℝ} {p z d : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hlim : Tendsto (fun j ↦ (p - a (k j), c (k j))) atTop (𝓝 (z, d))) (m : ℕ) :
    ∃ b : ℕ, c (b + m) = d ∧ (∀ i ≤ 2 * m, dist (z + a (b + m)) (a (b + i)) ≤ r) ∧
      ∃ᶠ j in atTop, m ≤ k j ∧ ∀ i ≤ 2 * m,
        p - a (k j - m + i) = (p - a (k j) + a (b + m)) - a (b + i) ∧
          c (k j - m + i) = c (b + i) := by
  obtain ⟨b, hb⟩ := h.frequently_window hn hk m
  have hb' : ∃ᶠ j in atTop, m ≤ k j ∧ ∀ i ≤ 2 * m,
      p - a (k j - m + i) = (p - a (k j) + a (b + m)) - a (b + i) ∧
        c (k j - m + i) = c (b + i) := hb.mono fun j ⟨hj, hrel⟩ ↦
    ⟨hj, fun i hi ↦ ⟨by linear_combination -(hrel i hi).1, (hrel i hi).2⟩⟩
  refine ⟨b, ?_, fun i hi ↦ ?_, hb'⟩
  · have hroot : ∃ᶠ j in atTop, c (k j) ∈ ({c (b + m)} : Set ℂ) :=
      hb'.mono fun j ⟨hj, hrel⟩ ↦ by
        simpa only [Nat.sub_add_cancel hj, mem_singleton_iff] using (hrel m (by omega)).2
    have hslim : Tendsto (fun j ↦ c (k j)) atTop (𝓝 d) :=
      (continuous_snd.tendsto (z, d)).comp hlim
    exact (mem_singleton_iff.1 (isClosed_singleton.mem_of_frequently_of_tendsto hroot hslim)).symm
  · have hnorm : Tendsto (fun j ↦ ‖p - a (k j) + a (b + m) - a (b + i)‖)
        atTop (𝓝 ‖z + a (b + m) - a (b + i)‖) := by
      have hflim : Tendsto (fun j ↦ p - a (k j)) atTop (𝓝 z) :=
        (continuous_fst.tendsto (z, d)).comp hlim
      exact ((hflim.add_const _).sub_const _).norm
    have hclosed : ∃ᶠ j in atTop, ‖p - a (k j) + a (b + m) - a (b + i)‖ ≤ r :=
      hb'.mono fun j ⟨_, hrel⟩ ↦ by
        rw [← (hrel i hi).1, ← dist_eq_norm]
        exact h.active _
    rw [dist_eq_norm]
    exact isClosed_Iic.mem_of_frequently_of_tendsto hclosed hnorm

private theorem card_filter_of_max_cut {P : ℕ → Prop} [DecidablePred P] {m k : ℕ}
    (hk : m ≤ k) (hmax : ∀ l, cutScore P l ≤ cutScore P k) :
    m ≤ 2 * ((Finset.Ico (k - m) k).filter P).card ∧
    m ≤ 2 * ((Finset.Ico k (k + m)).filter fun i ↦ ¬ P i).card := by
  have hleft : 0 ≤ ∑ i ∈ Finset.Ico (k - m) k, signAt P i := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le _ _)]
    exact sub_nonneg.2 (hmax _)
  have hright : ∑ i ∈ Finset.Ico k (k + m), signAt P i ≤ 0 := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _)]
    exact sub_nonpos.2 (hmax _)
  have hneg (i : ℕ) : signAt (fun i ↦ ¬ P i) i = -signAt P i := by
    by_cases hi : P i <;> simp [signAt, hi]
  have hr := sum_signAt (P := fun i ↦ ¬ P i) (Finset.Ico k (k + m))
  rw [Finset.sum_congr rfl (fun i _ ↦ hneg i), Finset.sum_neg_distrib, Nat.card_Ico] at hr
  rw [sum_signAt, Nat.card_Ico] at hleft
  omega

open Classical in
/-- A subcritical perturbation in a prescribed direction has an exit after any given
prefix. In every symmetric window about this cut, at least half of the indices before it
belong to the cut and at least half of those starting at it lie outside the cut. -/
theorem IsSwitchRay.exists_balanced_cut {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c)
    (hstrict : ∀ i, dist p (a i) < criticalRadius n) (v : ℂ) (j : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / (j + 1 : ℝ) ∧ ∃ k ≥ j + 1,
      criticalRadius n - t ^ 2 < ‖p - a k + t • v‖ ∧
      let P := cutMember n (criticalRadius n - t ^ 2) (p + t • v) a c
      ∀ m ≤ k, m ≤ 2 * ((Finset.Ico (k - m) k).filter P).card ∧
        m ≤ 2 * ((Finset.Ico k (k + m)).filter fun i ↦ ¬ P i).card := by
  obtain ⟨t, ht, ht', k, hk, hmax, hout⟩ := h.exists_cut hstrict v j
  exact ⟨t, ht, ht', k, hk, hout, fun _ hm ↦ card_filter_of_max_cut hm hmax⟩

private theorem exists_good_cut_signs {P G : ℕ → Prop} {m k B : ℕ}
    (hm : 2 * B < m) (hk : m ≤ k) (hmax : ∀ l, cutScore P l ≤ cutScore P k)
    (hcard : ∀ S : Finset ℕ, S ⊆ Finset.Ico (k - m) (k + m) →
      (∀ i ∈ S, ¬ G i) → S.card ≤ B) :
    (∃ i, G i ∧ P i) ∧ ∃ i, G i ∧ ¬ P i := by
  classical
  obtain ⟨hleft, hright⟩ := card_filter_of_max_cut hk hmax
  constructor
  · by_contra! hn
    let S := (Finset.Ico (k - m) k).filter P
    have hc : S.card ≤ B := hcard S (by
      intro i hi
      obtain ⟨hi', _⟩ := Finset.mem_filter.1 hi
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hi'
      exact Finset.mem_Ico.2 ⟨h₁, by omega⟩) (fun i hi hGi ↦ hn i hGi (Finset.mem_filter.1 hi).2)
    exact hm.not_ge (hleft.trans (Nat.mul_le_mul_left 2 hc))
  · by_contra! hn
    let S := (Finset.Ico k (k + m)).filter fun i ↦ ¬ P i
    have hc : S.card ≤ B := hcard S (by
      intro i hi
      obtain ⟨hi', _⟩ := Finset.mem_filter.1 hi
      obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.1 hi'
      exact Finset.mem_Ico.2 ⟨by omega, h₂⟩) (fun i hi hGi ↦ (Finset.mem_filter.1 hi).2 (hn i hGi))
    exact hm.not_ge (hright.trans (Nat.mul_le_mul_left 2 hc))

private theorem IsSwitchRay.hasStrictSplit_of_cut_limit {n : ℕ} {p z d : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n)
    {s : ℕ → ℝ} {δ : ℕ → ℂ} {k : ℕ → ℕ}
    (hs : Tendsto s atTop (𝓝 (criticalRadius n)))
    (hδ : Tendsto δ atTop (𝓝 0)) (hk : Tendsto k atTop atTop)
    (hlim : Tendsto (fun j ↦ (p - a (k j), c (k j))) atTop (𝓝 (z, d)))
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ)) (hz : ‖z‖ = criticalRadius n)
    {P : ℕ → ℕ → Prop} (hmax : ∀ j l, cutScore (P j) l ≤ cutScore (P j) (k j))
    (hclosed : ∀ j i l, P j i → dist (p + δ j) (a i) ≤ s j → dist (p + δ j) (a l) ≤ s j →
      ReachableFrame n (s j) (c i + (p + δ j - a i))
        (1, (c l + (p + δ j - a l)) - (c i + (p + δ j - a i))) → P j l) :
    HasStrictSplit n (criticalRadius n) (d + z) := by
  classical
  let r := criticalRadius n
  let x := d + z
  let O := orbit n n r r x
  have hn := order_ne_zero_of_nonempty ⟨r, infinite_GG_of_infinite_orbit h.infinite_orbit⟩
  have hxB : x ∈ diskBoundary r := mem_diskBoundary_iff.2
    ⟨d, hd, by simpa only [x, mem_sphere, dist_eq_norm, add_sub_cancel_left] using hz⟩
  have hO : O.Infinite := by
    intro hfin
    let m := O.ncard + 1
    obtain ⟨b, hdb, hb, _⟩ := h.limit_window hn hk hlim m
    have heq : c (b + m) + ((z + a (b + m)) - a (b + m)) = x := by
      rw [add_sub_cancel_right, hdb]
    have hcard := card_le_of_finite_evals (p := z + a (b + m))
      (a := fun i ↦ a (b + i)) (c := fun i ↦ c (b + i)) (S := Finset.range (2 * m + 1))
      hfin (fun _ _ he ↦ Nat.add_left_cancel (h.injective he)) (fun i _ ↦ h.center (b + i))
      (fun i hi ↦ by
        have hi' := Finset.mem_range.1 hi
        change c (b + i) + (z + a (b + m) - a (b + i)) ∈ orbit n n r r x
        rw [← heq]
        exact h.window_orbit b m _ hb i (by omega))
    simp only [Finset.card_range, m] at hcard
    omega
  have hno : ¬ HasFrameCollision n r x := fun hc ↦ hr ⟨x,
    TDCSG.Family.finitelyIsolated_of_hasFrameCollision_of_mem_diskBoundary hn hc hxB, hO⟩
  by_contra hsplit
  obtain ⟨y, hy, _, hT⟩ := exists_finite_sdiff_strictOrbit_of_no_disjoint hn hxB hO hsplit
  let T := (O \ strictOrbit n r y) ∪ (O ∩ diskBoundary r)
  have hT' : T.Finite := hT.union (finite_orbit_inter_diskBoundary_unconditional n r x)
  let m := 2 * (2 * T.ncard) + 1
  -- Each half has more than twice as many states as the exceptional set, so its majority
  -- contains a state in the strict orbit and off the boundary.
  obtain ⟨b, hdb, hb, hfreq⟩ := h.limit_window hn hk hlim m
  let w := z + a (b + m)
  let E (i : ℕ) := c (b + i) + (w - a (b + i))
  have hEm : E m = x := by dsimp [E, w, x]; rw [add_sub_cancel_right, hdb]
  have hOE (i : ℕ) (hi : i ≤ 2 * m) : E i ∈ O := by
    change E i ∈ orbit n n r r x
    rw [← hEm]
    exact h.window_orbit b m w hb i hi
  obtain ⟨F⟩ := nonempty_orbitTransport_of_not_hasFrameCollision hn hno
  let Q (j : ℕ) := d + (p - a (k j) + δ j)
  let A (j i : ℕ) := p - a (k j) + a (b + m) + δ j - a (b + i)
  have hflim : Tendsto (fun j ↦ p - a (k j)) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, d)).comp hlim
  have hQ : Tendsto Q atTop (𝓝 x) := by
    simpa [Q, x] using (hflim.add hδ).const_add d
  have hA (i : ℕ) : Tendsto (A · i) atTop (𝓝 (w - a (b + i))) := by
    simpa [A, w] using (((hflim.add_const (a (b + m))).add hδ).sub_const (a (b + i)))
  have hF (j i : ℕ) (hi : i ≤ 2 * m) : F.toFun (Q j) (E i) = c (b + i) + A j i := by
    have htr := h.window_transport b m w hb hEm.symm F (Q j) i hi
    change F.toFun (Q j) (E i) = E i + (Q j - x) at htr
    rw [htr]
    dsimp [E, A, Q, w, x]
    ring
  let W := Fin (2 * m + 1)
  have hW (i : W) : (i : ℕ) ≤ 2 * m := Nat.le_of_lt_succ i.isLt
  have hY (i : W) (hi : E i ∉ T) : E i ∈ strictOrbit n r y := by
    by_contra hy'
    exact hi (Or.inl ⟨hOE i (hW i), hy'⟩)
  have hlocal (i : W) : ∀ᶠ j in atTop, E i ∉ T → ‖A j i‖ ≤ s j := by
    by_cases hiT : E i ∈ T
    · exact Eventually.of_forall fun _ hi ↦ (hi hiT).elim
    have hiB : E i ∉ diskBoundary r := fun hi ↦ hiT (Or.inr ⟨hOE i (hW i), hi⟩)
    have hstrict : ‖w - a (b + i)‖ < r := by
      rw [← dist_eq_norm]
      exact (hb i (hW i)).lt_of_ne fun he ↦ hiB (mem_diskBoundary_iff.2
        ⟨c (b + i), h.center (b + i), by
          simpa only [E, mem_sphere, dist_eq_norm, add_sub_cancel_left] using he⟩)
    exact ((hA i).norm.eventually_lt hs hstrict).mono fun _ hi _ ↦ hi.le
  have hconnect (i l : W) : ∀ᶠ j in atTop, E i ∉ T → E l ∉ T →
      ReachableFrame n (s j) (c (b + i) + A j i)
        (1, (c (b + l) + A j l) - (c (b + i) + A j i)) := by
    by_cases hgood : E i ∉ T ∧ E l ∉ T
    · have hstrict : E l ∈ strictOrbit n r (E i) :=
        (strictOrbit_eq_of_mem (hY i hgood.1)).symm ▸ hY l hgood.2
      obtain ⟨⟨u, e⟩, hf, ε, hε, hreach⟩ :=
        F.eventually_reachableFrame (hOE i (hW i)) hstrict
      have hshift (q : ℂ) (v : W) : F.toFun q (E v) = E v + (q - x) :=
        h.window_transport b m w hb hEm.symm F q v (hW v)
      have heval (q : ℂ) : E l + (q - x) = u * (E i + (q - x)) + e := by
        simpa only [hshift] using hf q
      have he₀ := heval x
      have he₁ := heval (x + 1)
      have hu : u = 1 := by linear_combination he₀ - he₁
      have hball := hQ.eventually (ball_mem_nhds x hε)
      have hradius : ∀ᶠ j in atTop, r - ε < s j :=
        tendsto_const_nhds.eventually_lt hs (by linarith)
      filter_upwards [hball, hradius] with j hj hrj
      intro _ _
      have heval' := heval (Q j)
      rw [hu, one_mul] at heval'
      have he : e = (c (b + l) + A j l) - (c (b + i) + A j i) := by
        rw [← hF j i (hW i), ← hF j l (hW l), hshift, hshift]
        linear_combination -heval'
      simpa only [hF j i (hW i), hu, he] using hreach (Q j) hj (s j) hrj.le
    · exact Eventually.of_forall fun _ hi hl ↦ (hgood ⟨hi, hl⟩).elim
  have hlocal' := eventually_all.2 hlocal
  have hconnect' := eventually_all.2 fun i ↦ eventually_all.2 (hconnect i)
  obtain ⟨j, ⟨hj, heq⟩, hlocal', hconnect'⟩ := (hfreq.and_eventually
    (hlocal'.and hconnect')).exists
  let G (i : ℕ) := i ∈ Finset.Ico (k j - m) (k j + m) ∧ E (i - (k j - m)) ∉ T
  have hG (i : ℕ) (hi : G i) : ∃ v : W, E v ∉ T ∧ dist (p + δ j) (a i) ≤ s j ∧
      c i + (p + δ j - a i) = c (b + v) + A j v := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.1 hi.1
    let v : W := ⟨i - (k j - m), by omega⟩
    have hv : k j - m + v = i := by dsimp [v]; omega
    obtain ⟨hdist, hcol⟩ := heq v (hW v)
    rw [hv] at hdist hcol
    have hArg : p + δ j - a i = A j v := by dsimp [A]; linear_combination hdist
    exact ⟨v, hi.2, by rw [dist_eq_norm, hArg]; exact hlocal' v hi.2, by rw [hArg, hcol]⟩
  have hcard (S : Finset ℕ) (hS : S ⊆ Finset.Ico (k j - m) (k j + m))
      (hbad : ∀ i ∈ S, ¬ G i) : S.card ≤ 2 * T.ncard := by
    let f (i : ℕ) := i - (k j - m)
    have hsub (i : ℕ) (hi : i ∈ S) : k j - m ≤ i := (Finset.mem_Ico.1 (hS hi)).1
    have hf : (S : Set ℕ).InjOn f := fun i hi l hl he ↦ by
      have := hsub i hi
      have := hsub l hl
      dsimp [f] at he
      omega
    rw [← Finset.card_image_of_injOn hf]
    exact card_le_of_finite_evals (p := w) (a := fun i ↦ a (b + i)) (c := fun i ↦ c (b + i))
      hT' (fun _ _ he ↦ Nat.add_left_cancel (h.injective he)) (fun i _ ↦ h.center (b + i)) <| by
        intro i hi
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hi
        exact not_not.1 (fun hnT ↦ hbad l hl ⟨hS hl, hnT⟩)
  obtain ⟨⟨i, hiG, hiP⟩, l, hlG, hlP⟩ :=
    exists_good_cut_signs (P := P j) (G := G) (show 2 * (2 * T.ncard) < m by dsimp [m]; omega)
      hj (hmax j) hcard
  obtain ⟨i', hi', hiAct, hiEval⟩ := hG i hiG
  obtain ⟨l', hl', hlAct, hlEval⟩ := hG l hlG
  exact hlP (hclosed j i l hiP hiAct hlAct (by
    rw [hiEval, hlEval]
    exact hconnect' i' l' hi' hl'))

/-- Finite cuts closed under reachable translations have a strict split contact outside
an increasing family of open sets if their exits are asymptotically on the boundary
and avoid those sets. -/
theorem IsSwitchRay.exists_raySplitContact_of_finite_cuts_of_monotone
    {n : ℕ} {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 (criticalRadius n)))
    {P : ℕ → ℕ → Prop} (hfin : ∀ j, {i | P j i}.Finite)
    (hprefix : ∀ j i, i < j + 1 → P j i)
    (hclosed : ∀ j i l, P j i → dist p (a i) ≤ s j → dist p (a l) ≤ s j →
      ReachableFrame n (s j) (c i + (p - a i))
        (1, (c l + (p - a l)) - (c i + (p - a i))) → P j l)
    {U : ℕ → Set ℂ} (hU : ∀ j, IsOpen (U j)) (hmono : Monotone U)
    (hcross : ∀ j k, j + 1 ≤ k → P j (k - 1) → ¬ P j k →
      s j < dist p (a k) ∧ p - a k ∉ U j) :
    ∃ z ∈ raySplitContacts n (criticalRadius n) p a c, z ∉ ⋃ j, U j := by
  let r := criticalRadius n
  choose k hk hmax hprev hout using fun j ↦ exists_max_cut (hfin j) (Nat.succ_pos j) (hprefix j)
  have hcross' (j : ℕ) : s j < dist p (a (k j)) ∧ p - a (k j) ∉ U j :=
    hcross j _ (hk j) (hprev j) (hout j)
  let C : Set ℂ := {leftCenter, rightCenter}
  let K := closedBall (0 : ℂ) r ×ˢ C
  have hC : C.Finite := (finite_singleton rightCenter).insert leftCenter
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hC.isCompact
  let u (j : ℕ) := (p - a (k j), c (k j))
  have hu (j : ℕ) : u j ∈ K :=
    ⟨by simpa only [u, mem_closedBall, dist_zero_right, ← dist_eq_norm] using h.active (k j),
      h.center _⟩
  obtain ⟨⟨z, d⟩, ⟨hz, hd⟩, φ, hφ, hlim⟩ := hK.isSeqCompact hu
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hk j))
    tendsto_id
  have hφ' := hφ.tendsto_atTop
  have hzl : Tendsto (fun j ↦ p - a (k (φ j))) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, d)).comp hlim
  have hznorm : ‖z‖ = r := le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hz)
    (le_of_tendsto_of_tendsto (hs.comp hφ') hzl.norm (Eventually.of_forall fun j ↦ by
      simpa only [Function.comp_apply, ← dist_eq_norm] using (hcross' (φ j)).1.le))
  have hsplit := h.hasStrictSplit_of_cut_limit hr (hs.comp hφ') (tendsto_const_nhds (x := (0 : ℂ)))
    (hk'.comp hφ') hlim hd hznorm (fun j ↦ hmax (φ j)) (fun j i l hi ha hb hf ↦
      hclosed (φ j) i l hi
        (by simpa only [add_zero, Function.comp_apply] using ha)
        (by simpa only [add_zero, Function.comp_apply] using hb)
        (by simpa only [add_zero, Function.comp_apply] using hf))
  refine ⟨z, ⟨hznorm, d, fun j ↦ ?_, hsplit⟩, ?_⟩
  · exact isClosed_closure.mem_of_tendsto hlim (((hk'.comp hφ').eventually_ge_atTop j).mono
      fun i hi ↦ subset_closure ⟨k (φ i), hi, rfl⟩)
  · intro hzU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzU
    have hnot : z ∈ (U j)ᶜ := (hU j).isClosed_compl.mem_of_tendsto hzl
      ((hφ'.eventually_ge_atTop j).mono fun i hi ↦ fun hmem ↦
        (hcross' (φ i)).2 (hmono hi hmem))
    exact hnot hj

/-- If the exits of finite cuts closed under reachable translations approach the
boundary outside an open set, there is a split contact outside that set. -/
theorem IsSwitchRay.exists_raySplitContact_of_finite_cuts
    {n : ℕ} {p : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 (criticalRadius n)))
    {P : ℕ → ℕ → Prop} (hfin : ∀ j, {i | P j i}.Finite)
    (hprefix : ∀ j i, i < j + 1 → P j i)
    (hclosed : ∀ j i l, P j i → dist p (a i) ≤ s j → dist p (a l) ≤ s j →
      ReachableFrame n (s j) (c i + (p - a i))
        (1, (c l + (p - a l)) - (c i + (p - a i))) → P j l)
    {U : Set ℂ} (hU : IsOpen U)
    (hcross : ∀ j k, j + 1 ≤ k → P j (k - 1) → ¬ P j k →
      s j < dist p (a k) ∧ p - a k ∉ U) :
    ∃ z ∈ raySplitContacts n (criticalRadius n) p a c, z ∉ U := by
  simpa only [iUnion_const] using h.exists_raySplitContact_of_finite_cuts_of_monotone
    hr hs hfin hprefix hclosed (U := fun _ ↦ U) (fun _ ↦ hU) (fun _ _ _ ↦ le_rfl) hcross

/-! ## A compact family of cuts -/

-- Both the displacement and the change of radius vanish as the required cut index grows.
private def cutStates (n : ℕ) (r : ℝ) (p : ℂ) (a c : ℕ → ℂ) (j : ℕ) : Set (ℂ × ℂ) :=
  (fun k ↦ (p - a k, c k)) '' {k | j ≤ k ∧
    ∃ (t : ℝ) (δ : ℂ), |t| ≤ 1 / (j + 1 : ℝ) ∧ ‖δ‖ ≤ 1 / (j + 1 : ℝ) ∧
      ∀ l, cutScore (cutMember n (r - t ^ 2) (p + δ) a c) l ≤
        cutScore (cutMember n (r - t ^ 2) (p + δ) a c) k}

private noncomputable def cutLimits (n : ℕ) (r : ℝ) (p : ℂ) (a c : ℕ → ℂ) : Set (ℂ × ℂ) :=
  (sphere 0 r ×ˢ ({leftCenter, rightCenter} : Set ℂ)) ∩
    ⋂ j, closure (cutStates n r p a c j)

private theorem isCompact_cutLimits (n : ℕ) (r : ℝ) (p : ℂ) (a c : ℕ → ℂ) :
    IsCompact (cutLimits n r p a c) := by
  have hC : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  exact ((isCompact_sphere _ _).prod hC.isCompact).inter_right
    (isClosed_iInter fun _ ↦ isClosed_closure)

private theorem IsSwitchRay.image_cutLimits_subset {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c)
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n) :
    Prod.fst '' cutLimits n (criticalRadius n) p a c ⊆
      raySplitContacts n (criticalRadius n) p a c := by
  rintro _ ⟨⟨z, d⟩, ⟨⟨hz, hd⟩, hcuts⟩, rfl⟩
  have hz' : ‖z‖ = criticalRadius n := by simpa only [mem_sphere, dist_zero_right] using hz
  have happrox (j : ℕ) : ∃ (k : ℕ) (t : ℝ) (δ : ℂ), j ≤ k ∧
      |t| ≤ 1 / (j + 1 : ℝ) ∧ ‖δ‖ ≤ 1 / (j + 1 : ℝ) ∧
      dist (p - a k, c k) (z, d) ≤ 1 / (j + 1 : ℝ) ∧
      ∀ l, cutScore (cutMember n (criticalRadius n - t ^ 2) (p + δ) a c) l ≤
        cutScore (cutMember n (criticalRadius n - t ^ 2) (p + δ) a c) k := by
    obtain ⟨_, ⟨k, ⟨hk, t, δ, ht, hδ, hm⟩, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.1 (mem_iInter.1 hcuts j) (1 / (j + 1 : ℝ)) (by positivity)
    exact ⟨k, t, δ, hk, ht, hδ, (dist_comm _ _).trans_le hdist.le, hm⟩
  choose k t δ hk ht hδ hdist hm using happrox
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have ht' : Tendsto t atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero t).2 <|
      squeeze_zero (fun _ ↦ abs_nonneg _) ht tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ' : Tendsto δ atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hδ tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun j ↦ (p - a (k j), c (k j))) atTop (𝓝 (z, d)) :=
    tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) hdist tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun j ↦ criticalRadius n - t j ^ 2) atTop (𝓝 (criticalRadius n)) := by
    simpa using (tendsto_const_nhds (x := criticalRadius n)).sub (ht'.pow 2)
  refine ⟨hz', d, fun j ↦ ?_, h.hasStrictSplit_of_cut_limit hr hs hδ' hk' hlim hd hz' hm ?_⟩
  · exact isClosed_closure.mem_of_tendsto hlim ((hk'.eventually_ge_atTop j).mono
      fun i hi ↦ subset_closure ⟨k i, hi, rfl⟩)
  · intro j i l hi _ hl hframe
    have hmem := hframe.eval_mem_orbit
    simp only [one_mul, add_sub_cancel] at hmem
    exact ⟨hl, (orbit_eq_of_mem hi.2).subset hmem⟩

private theorem exists_cutLimit_of_strict {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (ha : ∀ i, dist p (a i) < criticalRadius n)
    (v : ℂ) : ∃ z ∈ Prod.fst '' cutLimits n (criticalRadius n) p a c,
      ∀ l : ℝ, 0 ≤ l → criticalRadius n ≤ ‖z + l • v‖ := by
  let r := criticalRadius n
  choose t ht htlt k hk hmax hout using h.exists_cut ha v
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun j ↦ (ht j).le) (fun j ↦ (htlt j).le)
  let C : Set ℂ := {leftCenter, rightCenter}
  have hC : C.Finite := (finite_singleton _).insert _
  let K := closedBall (0 : ℂ) r ×ˢ C
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hC.isCompact
  let u (j : ℕ) := (p - a (k j), c (k j))
  have hu (j : ℕ) : u j ∈ K := ⟨by
    change p - a (k j) ∈ closedBall 0 r
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact h.active (k j), h.center _⟩
  obtain ⟨⟨z, d⟩, ⟨hzK, hdK⟩, φ, hφ, hlim⟩ := hK.isSeqCompact hu
  let T := t ∘ φ
  let L := k ∘ φ
  have hT : Tendsto T atTop (𝓝 0) := htlim.comp hφ.tendsto_atTop
  have hL : Tendsto L atTop atTop := tendsto_atTop.2 fun j ↦
    (hφ.tendsto_atTop.eventually_ge_atTop j).mono fun i hi ↦ by
      have := hk (φ i)
      dsimp [L]
      omega
  have hw : Tendsto (fun j ↦ p - a (L j)) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, d)).comp hlim
  have hv : Tendsto (fun j ↦ T j • v) atTop (𝓝 (0 : ℂ)) := by
    simpa using hT.smul (tendsto_const_nhds (x := v))
  have hradius : Tendsto (fun j ↦ r - T j ^ 2) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).sub (hT.pow 2)
  have hnorm : Tendsto (fun j ↦ ‖p - a (L j) + T j • v‖) atTop (𝓝 ‖z‖) := by
    simpa only [add_zero] using (hw.add hv).norm
  have hz : ‖z‖ = r := le_antisymm (by simpa only [mem_closedBall, dist_zero_right] using hzK)
    (le_of_tendsto_of_tendsto hradius hnorm
      (Eventually.of_forall fun j ↦ (hout (φ j)).le))
  have houtward (l : ℝ) (hl : 0 ≤ l) : r ≤ ‖z + l • v‖ := by
    rcases hl.eq_or_lt with rfl | hl
    · simpa only [zero_smul, add_zero] using hz.ge
    by_contra! hv'
    have hclose : ∀ᶠ j in atTop, ‖p - a (L j) + l • v‖ < r - l * T j :=
      (hw.add_const (l • v)).norm.eventually_lt
        (show Tendsto (fun j ↦ r - l * T j) atTop (𝓝 r) by
          simpa using (tendsto_const_nhds (x := r)).sub (hT.const_mul l)) hv'
    have hunit : ∀ᶠ j in atTop, T j < l := hT.eventually (gt_mem_nhds hl)
    obtain ⟨j, hj, hj₁⟩ := (hclose.and hunit).exists
    have htpos : 0 < T j := ht (φ j)
    let u := T j / l
    have hu₀ : 0 ≤ u := div_nonneg htpos.le hl.le
    have hu₁ : u ≤ 1 := (div_le_one hl).2 hj₁.le
    have heu : u * l = T j := div_mul_cancel₀ _ hl.ne'
    let q := p - a (L j)
    have hq : ‖q‖ ≤ r := by simpa only [q, ← dist_eq_norm] using h.active (L j)
    have hov : r - T j ^ 2 < ‖q + T j • v‖ := hout (φ j)
    refine hov.not_ge (calc
      ‖q + T j • v‖ = ‖(1 - u) • q + u • (q + l • v)‖ := by
        congr 1
        rw [sub_smul, one_smul, smul_add, smul_smul, heu]
        abel
      _ ≤ (1 - u) * ‖q‖ + u * ‖q + l • v‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu₁),
          Real.norm_of_nonneg hu₀] using norm_add_le ((1 - u) • q) (u • (q + l • v))
      _ ≤ (1 - u) * r + u * (r - l * T j) := add_le_add
        (mul_le_mul_of_nonneg_left hq (sub_nonneg.2 hu₁))
        (mul_le_mul_of_nonneg_left hj.le hu₀)
      _ = r - u * l * T j := by ring
      _ = r - T j ^ 2 := by rw [heu, pow_two])
  refine ⟨z, ⟨(z, d), ⟨⟨?_, hdK⟩, mem_iInter.2 fun j ↦ ?_⟩, rfl⟩, houtward⟩
  · simpa only [mem_sphere, dist_zero_right] using hz
  · have hpos : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
    apply isClosed_closure.mem_of_tendsto hlim
    filter_upwards [hL.eventually_ge_atTop j,
      ((tendsto_zero_iff_abs_tendsto_zero T).1 hT).eventually (gt_mem_nhds hpos),
      (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually (gt_mem_nhds hpos)] with i hi hiT hiδ
    exact subset_closure ⟨L i, ⟨hi, T i, T i • v, hiT.le, hiδ.le, hmax (φ i)⟩, rfl⟩

/-! ## Directional contacts and their chord distances -/

/-- Outside the isolation radii, a single compact subset of the limiting split contacts
of a critical switch ray supplies a contact pointing weakly outwards in every direction. -/
theorem IsSwitchRay.exists_isCompact_subset_raySplitContacts {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c)
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n) :
    ∃ E : Set ℂ, IsCompact E ∧ E ⊆ raySplitContacts n (criticalRadius n) p a c ∧
      ∀ v : ℂ, ∃ z ∈ E, ∀ l : ℝ, 0 ≤ l → criticalRadius n ≤ ‖z + l • v‖ := by
  obtain ⟨j, hj⟩ := h.exists_strict_tail
  let a' (i : ℕ) := a (j + i)
  let c' (i : ℕ) := c (j + i)
  have h' : IsSwitchRay n (criticalRadius n) p a' c' :=
    ⟨fun _ _ he ↦ Nat.add_left_cancel (h.injective he), fun i ↦ h.center (j + i),
      fun i ↦ h.active (j + i), fun i ↦ h.step (j + i)⟩
  refine ⟨Prod.fst '' cutLimits n (criticalRadius n) p a' c',
    (isCompact_cutLimits _ _ _ _ _).image continuous_fst, ?_,
    exists_cutLimit_of_strict h' (fun i ↦ hj (j + i) (Nat.le_add_right _ _))⟩
  refine (h'.image_cutLimits_subset hr).trans ?_
  rintro z ⟨hz, d, htail, hsplit⟩
  refine ⟨hz, d, fun l ↦ closure_mono ?_ (htail l), hsplit⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨j + i, (show l ≤ i from hi).trans (Nat.le_add_left i j), rfl⟩

/-- At the critical radius outside the isolation radii, for every direction some split contact
in the closure of every tail of the ray stays on or outside the circle under every nonnegative
displacement in that direction. -/
theorem exists_raySplitContact_forall_smul_of_notMem_infiniteIsolationRadii
    {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n)
    (h : IsSwitchRay n (criticalRadius n) p a c) (v : ℂ) :
    let r := criticalRadius n
    ∃ z ∈ raySplitContacts n r p a c, ∀ l : ℝ, 0 ≤ l → r ≤ ‖z + l • v‖ := by
  obtain ⟨_, _, hsub, hdir⟩ := h.exists_isCompact_subset_raySplitContacts hr
  obtain ⟨z, hz, hout⟩ := hdir v
  exact ⟨z, hsub hz, hout⟩

/-- At the critical radius outside the isolation radii, every displacement direction moves
some split contact in the closure of every tail of a given switch ray to or beyond the circle. -/
theorem exists_raySplitContact_of_notMem_infiniteIsolationRadii {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (hr : criticalRadius n ∉ TDCSG.Family.infiniteIsolationRadii n)
    (h : IsSwitchRay n (criticalRadius n) p a c) (v : ℂ) :
    let r := criticalRadius n
    ∃ z ∈ raySplitContacts n r p a c, r ≤ ‖z + v‖ := by
  obtain ⟨z, hz, hdir⟩ := exists_raySplitContact_forall_smul_of_notMem_infiniteIsolationRadii hr h v
  exact ⟨z, hz, by simpa only [one_smul] using hdir 1 zero_le_one⟩

/-- At a transcendental critical radius, each injective switch ray supplies two limiting
split-contact offsets whose distance is transcendental. -/
theorem exists_not_isAlgebraic_dist_raySplitContacts {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) (h : IsSwitchRay n (criticalRadius n) p a c) :
    let S := raySplitContacts n (criticalRadius n) p a c
    ∃ z ∈ S, ∃ w ∈ S, ¬ IsAlgebraic ℚ (dist z w) := by
  let r := criticalRadius n
  let S := raySplitContacts n r p a c
  have hS : S ⊆ sphere 0 r := fun z hz ↦ by simpa only [mem_sphere, dist_zero_right] using hz.1
  have hout (v : ℂ) : ∃ z ∈ S, r ≤ dist v z := by
    obtain ⟨z, hz, hnorm⟩ := exists_raySplitContact_of_notMem_infiniteIsolationRadii
      (fun h' ↦ hr (TDCSG.Family.isAlgebraic_of_mem_infiniteIsolationRadii h')) h (-v)
    exact ⟨z, hz, by simpa only [← sub_eq_add_neg, ← dist_eq_norm, dist_comm z v] using hnorm⟩
  change ∃ z ∈ S, ∃ w ∈ S, ¬ IsAlgebraic ℚ (dist z w)
  by_contra! hdist
  exact hr (isAlgebraic_radius_of_pairwise_dist hS hout hdist)

end TDCSG.CriticalRadius

end
