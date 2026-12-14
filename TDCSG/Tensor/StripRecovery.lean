/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripRecoveryCloud

/-!
# Ambiguity for every finite list of preset strip directions

Use order-ten half-turns about the right centre. Each pair occupies a different regular
strict orbit. The projections of entire pairs match, with a different matching in each
direction. Even access to every Taylor depth does not distinguish the samples.
-/

@[expose] public section

open TDCSG.Continuation TDCSG.Supercritical TDCSG.Supercritical.GoldenIsotropy
open TDCSG.CriticalRadius

namespace TDCSG.Tensor.StripRecovery

noncomputable section

open Taylor PolygonCut GoldenBridge Set

local notation "G" => AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)

variable {I : Type} {r : ℝ}

open Classical in
private theorem pair_scan [Fintype I] {z : I × Bool → ℂ} (hz : ∀ i, z i ∈ earlierCore r)
    (hc : ∀ i j, Nonempty (Motion 10 r (z i) (z j)) ↔ i.1 = j.1)
    (ho : ∀ i, order r (z (i, false)) = 1) (D : ℕ) (x : I × Bool → ℝ)
    (A : {s : Set ℝ // s.OrdConnected}) :
    scan r z D x A =
      11 ^ ∑ i, if (x (i, false) ∈ A.val ↔ x (i, true) ∈ A.val) then 0 else D := by
  have he (i j) : classOf r z i = classOf r z j ↔ i.1 = j.1 :=
    (class_eq_iff r z i j).trans (hc i j)
  let f := fun i : I ↦ classOf r z (i, false)
  have hf : Function.Bijective f := by
    refine ⟨fun i j h ↦ (he _ _).mp h, fun c ↦ ⟨c.out.1, ?_⟩⟩
    exact ((he (c.out.1, false) c.out).mpr rfl).trans (Quotient.out_eq c)
  rw [scan, rank_tensor _ _ _ hz, ← profile_eq (classOf r z) (fun c ↦ D / period r z c)]
  congr 1
  symm
  unfold profile total
  apply Fintype.sum_equiv (Equiv.ofBijective f hf)
  intro i
  change _ = cost {k | classOf r z k = classOf r z (i, false)}
    (D / period r z (classOf r z (i, false))) _
  rw [period_class _ _ hz, ho, Nat.div_one]
  simp only [cost, subset_def, disjoint_left, mem_ofPred_eq, he, mem_preimage, Prod.forall,
    Bool.forall_bool]
  grind

/-- Opposite points about the right disk centre. -/
def pairPoint (p : ℂ) (c : Bool) := 1 + if c then -p else p

private theorem core_data {p : ℂ} (hp : p ∈ earlierCore r) :
    overlapSuperRadius 10 10 ≤ r ∧ p ∈ activeCore 10 10 r := by
  obtain ⟨s, h, h', hp⟩ := hp
  exact ⟨h.trans h'.le, core_mono h'.le hp⟩

variable {u : I → ℂ} (hu : ∀ i j (k : ℕ), u i - η ^ k * u j ∈ G → i = j ∧ η ^ k = 1)
  (hz : ∀ i (c : Bool), pairPoint (u i) c ∈ earlierCore r)

include hz in
private theorem half_turn (i : I) (c : Bool) :
    Nonempty (Motion 10 r (pairPoint (u i) false) (pairPoint (u i) c)) := by
  cases c
  · exact ⟨Motion.refl ..⟩
  obtain ⟨hr, hp⟩ := core_data (hz i false)
  refine (motion_nonempty_iff (hz i false)).mpr ⟨hz i true, (mem_orbit_ten_iff hr hp).mpr
    ⟨(core_data (hz i true)).2, 5, ?_⟩⟩
  simp [pairPoint, η_pow_five]

include hu hz in
private theorem pair_motion (i j : I) (c d : Bool) :
    Nonempty (Motion 10 r (pairPoint (u i) c) (pairPoint (u j) d)) ↔ i = j := by
  obtain ⟨a⟩ := half_turn hz i c
  obtain ⟨b⟩ := half_turn hz j d
  constructor
  · rintro ⟨m⟩
    obtain ⟨hr, hp⟩ := core_data (hz i false)
    have h := ((motion_nonempty_iff (hz i false)).mp
      ⟨(a.trans m).trans (b.symm (by decide))⟩).2
    obtain ⟨-, k, hk⟩ := (mem_orbit_ten_iff hr hp).mp h
    exact (hu j i k (by simpa [pairPoint] using hk)).1.symm
  · rintro rfl
    exact ⟨(a.symm (by decide)).trans b⟩

include hu hz in
private theorem regular_order (i : I) : order r (pairPoint (u i) false) = 1 := by
  let p := pairPoint (u i) false
  have hp : p ∈ earlierCore r := hz i false
  have hn : order r p ≠ 0 := by rcases order_cases r p with h | h | h | h <;> omega
  have hζ := Complex.isPrimitiveRoot_exp (order r p) hn
  obtain ⟨m, hm⟩ := (loop_order_iff hp _).mpr hζ.pow_eq_one
  obtain ⟨hr, hc⟩ := core_data hp
  obtain ⟨-, ⟨k, hk⟩, hg⟩ := (reachableFrame_ten_iff hr hc).mp
    ((motion_iff hp _).mp ⟨m, rfl⟩).2
  have h := (hu i i k (by
    rw [hk] at hg
    convert hg using 1
    simp [p, pairPoint]
    ring)).2
  apply Nat.eq_one_of_dvd_one
  apply (hζ.pow_eq_one_iff_dvd 1).mp
  exact (pow_one _).trans (hm.symm.trans (hk.trans h))

include hu in
private theorem pairPoint_inj (i : I) : Function.Injective (pairPoint (u i)) := by
  have hn : u i ≠ 0 := by
    intro h
    have h' := (hu i i 5 (by simp [h])).2
    norm_num [η_pow_five] at h'
  intro c d h
  cases c <;> cases d
  · rfl
  · have he : u i = -u i := add_left_cancel h
    exact (hn (by linear_combination he / 2)).elim
  · have he : u i = -u i := add_left_cancel h.symm
    exact (hn (by linear_combination he / 2)).elim
  · rfl

/-- Every preset finite list of directions misses a pair of finite, fully visible samples
in any neighbourhood of the right centre. Even the strict orbits they use are disjoint.
All the strip ranks agree in these directions, simultaneously at every Taylor depth. -/
theorem preset_ambiguity (L : List ℝ) (hr : 2 < r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (z : Bool → F → ℂ),
      Fintype.card F = 2 ^ (L.length + 1) ∧ (∀ b, Function.Injective (z b)) ∧
      (∀ b i, z b i ∈ earlierCore r ∧ ‖z b i - 1‖ < ρ ∧ Visible r (z b) i ∧
        order r (z b i) = 1) ∧
      (∀ i j, ¬ Nonempty (Motion 10 r (z false i) (z true j))) ∧
      ∀ D t, t ∈ L → scan r (z false) D (proj t ∘ z false) =
        scan r (z true) D (proj t ∘ z true) := by
  obtain ⟨J, hJ, hn, v, hcard, hv, hs, hm⟩ := regular_cloud L (lt_min hρ (by linarith : 0 < r))
  let z := fun b : Bool ↦ fun i : J × Bool ↦ pairPoint (v (b, i.1)) i.2
  have bound (i : Bool × J) (c : Bool) : ‖pairPoint (v i) c - 1‖ < min ρ r := by
    cases c <;> simpa [pairPoint] using hv i
  have core (i : Bool × J) (c : Bool) : pairPoint (v i) c ∈ earlierCore r := by
    rw [earlierCore_eq_openUnion hr]
    right
    rw [Metric.mem_ball, dist_eq_norm]
    exact (lt_min_iff.mp (bound i c)).2
  have hc (b : Bool) (i j : J × Bool) :
      Nonempty (Motion 10 r (z b i) (z b j)) ↔ i.1 = j.1 := by
    simpa using pair_motion hs core (b, i.1) (b, j.1) i.2 j.2
  have hi (b) : Function.Injective (z b) := by
    rintro ⟨i, c⟩ ⟨j, d⟩ h
    have he : i = j := (hc b (i, c) (j, d)).mp (by rw [h]; exact ⟨Motion.refl ..⟩)
    subst j
    exact Prod.ext rfl (pairPoint_inj hs (b, i) h)
  refine ⟨J × Bool, inferInstance, inferInstance, z, ?_, hi, ?_, ?_, ?_⟩
  · simp [hcard, pow_succ]
  · rintro b ⟨i, c⟩
    obtain ⟨m⟩ := half_turn core (b, i) c
    refine ⟨core _ _, (lt_min_iff.mp (bound (b, i) c)).1,
      ⟨(i, !c), by simp, (hc _ _ _).mpr rfl⟩, ?_⟩
    exact (order_motion (core (b, i) false) m).trans (regular_order hs core (b, i))
  · intro i j h
    have he := (pair_motion hs core (false, i.1) (true, j.1) i.2 j.2).mp h
    simp at he
  · classical
    intro D t ht
    obtain ⟨e, he⟩ := hm t ht
    have hp (i : J) (c : Bool) : proj t (z false (i, c)) = proj t (z true (e i, c)) := by
      have hi := he i
      cases c <;> simp [z, pairPoint, proj] at hi ⊢ <;> linarith
    have ho (b : Bool) (i : J) : order r (z b (i, false)) = 1 := regular_order hs core (b, i)
    have hz (b : Bool) (i : J × Bool) : z b i ∈ earlierCore r := core _ _
    funext A
    rw [pair_scan (hz false) (hc false) (ho false), pair_scan (hz true) (hc true) (ho true)]
    congr 1
    apply Fintype.sum_equiv e
    intro i
    simp only [Function.comp_apply, hp]


/-- Exact loss of every signal in a direction. Each class either projects to one
coordinate or has no free coefficient at this depth. -/
theorem scan_eq_one_iff {F : Type*} [Fintype F] (z : F → ℂ) (D : ℕ) (x : F → ℝ)
    (hz : ∀ i, z i ∈ earlierCore r) :
    scan r z D x = (fun _ ↦ 1) ↔
      ∀ i j, Nonempty (Motion 10 r (z i) (z j)) → x i = x j ∨ D < order r (z i) := by
  classical
  constructor
  · intro h i j hm
    by_cases he : x i = x j
    · exact .inl he
    right
    have ha := congrFun h ⟨{x i}, ordConnected_singleton⟩
    let U := x ⁻¹' {x i}
    let c : {c // Split (classOf r z) U c} := ⟨classOf r z i,
      ⟨i, rfl, rfl⟩, ⟨j, Ne.symm he, ((class_eq_iff r z i j).mpr hm).symm⟩⟩
    rw [scan, rank_tensor _ _ _ hz] at ha
    by_contra! hd
    have ho : 0 < order r (z i) := by
      rcases order_cases r (z i) with h | h | h | h <;> omega
    have hc : 0 < D / period r z c := by
      change 0 < D / period r z (classOf r z i)
      rw [period_class _ _ hz]
      exact Nat.div_pos hd ho
    have hs := Finset.single_le_sum (f := fun k : {c // Split (classOf r z) U c} ↦
      D / period r z k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    exact (one_lt_pow₀ (by decide : 1 < (11 : ℕ)) (hc.trans_le hs).ne').ne' ha
  · intro h
    funext A
    rw [scan, rank_tensor _ _ _ hz, Finset.sum_eq_zero, pow_zero]
    rintro ⟨c, ⟨i, hi, rfl⟩, ⟨j, hj, hji⟩⟩ _
    change D / period r z (classOf r z i) = 0
    rw [period_class _ _ hz]
    rcases h i j ((class_eq_iff r z i j).mp hji.symm) with he | hd
    · change x j ∉ A.val at hj
      rw [← he] at hj
      exact (hj hi).elim
    · exact Nat.div_eq_of_lt hd

/-- The centres as a two-register sample. -/
def centres (i : Bool) : ℂ := if i then -1 else 1

/-- Above radius two the two centres form one order-ten component. -/
theorem centres_data (hr : 2 < r) :
    Function.Injective centres ∧
    ∀ i, centres i ∈ earlierCore r ∧ Visible r centres i ∧ order r (centres i) = 10 := by
  have hp : (1 : ℂ) ∈ earlierCore r := by
    rw [earlierCore_eq_openUnion hr]
    exact .inr (Metric.mem_ball_self (by linarith))
  have hq : (-1 : ℂ) ∈ earlierCore r := by
    rw [earlierCore_eq_openUnion hr]
    exact .inl (Metric.mem_ball_self (by linarith))
  obtain ⟨ht, hc⟩ := core_data hp
  have hm : Nonempty (Motion 10 r 1 (-1)) := by
    refine (motion_nonempty_iff hp).mpr ⟨hq, (mem_orbit_ten_iff ht hc).mpr
      ⟨(core_data hq).2, 0, ?_⟩⟩
    apply AddSubgroup.subset_closure
    exact ⟨5, by dsimp; rw [η_pow_five]; ring⟩
  have ho : order r 1 = 10 := by
    have hl : ∃ m : Motion 10 r 1 1, m.slope = η := by
      refine (motion_iff hp _).mpr ⟨hp, (reachableFrame_ten_iff ht hc).mpr
        ⟨by simpa, ⟨1, by simp⟩, by simp⟩⟩
    have hη : IsPrimitiveRoot η 10 := by
      simpa [η] using Complex.isPrimitiveRoot_exp 10 (by decide)
    have hd := (hη.pow_eq_one_iff_dvd _).mp ((loop_order_iff hp _).mp hl)
    rcases order_cases r 1 with h | h | h | h <;> omega
  obtain ⟨m⟩ := hm
  constructor
  · intro i j h
    cases i <;> cases j <;> first | rfl | norm_num [centres] at h
  · rintro (_ | _)
    · exact ⟨hp, ⟨true, by decide, ⟨m⟩⟩, ho⟩
    · exact ⟨hq, ⟨false, by decide, ⟨m.symm (by decide)⟩⟩, (order_motion hp m).trans ho⟩

/-- The centre pair loses its signal exactly under a projection collision or a depth
below ten. A separating direction at depth ten does detect it. -/
theorem centres_scan (hr : 2 < r) (D : ℕ) (x : Bool → ℝ) :
    scan r centres D x = (fun _ ↦ 1) ↔ x false = x true ∨ D < 10 := by
  have hz := (centres_data hr).2
  rw [scan_eq_one_iff centres D x (fun i ↦ (hz i).1)]
  simp_rw [show ∀ i, order r (centres i) = 10 from fun i ↦ (hz i).2.2]
  constructor
  · intro h
    obtain ⟨j, hj, hm⟩ := (hz false).2.1
    cases j
    · exact (hj rfl).elim
    · exact h false true hm
  · intro h i j _
    cases i <;> cases j <;> grind

end

end TDCSG.Tensor.StripRecovery
