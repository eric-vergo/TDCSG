/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimOrbits

/-!
# Topological conjugacy on the shrinking rim layer
-/

@[expose] public section

open Set
open scoped Real

namespace TDCSG.Smoothing.Horseshoe.Rim

noncomputable section

variable {h : ℝ} {p : Path} {z w : ℤ → ℂ}

theorem Orbit.eq_of_zero (hz : Orbit h z) (hw : Orbit h w) (he : z 0 = w 0) : z = w := by
  funext j
  induction j using Int.induction_on with
  | zero => exact he
  | succ i ih => rw [← hz.2, ← hw.2, ih]
  | pred i ih =>
    have hinj : Function.Injective (step 1 (turns h)) := fun a b e ↦
      twist_injective 0 (fun r ↦ 1 * turns h r) (sub_right_injective e)
    apply hinj
    rw [hz.2, hw.2, sub_add_cancel, ih]

theorem Orbit.translate (hz : Orbit h z) (k : ℤ) : Orbit h (fun j ↦ z (k + j)) :=
  ⟨fun j ↦ hz.1 _, fun j ↦ by rw [hz.2, add_assoc]⟩

theorem Legal.translate (hp : Legal p) (k : ℤ) : Legal (fun j ↦ p (k + j)) :=
  fun j ↦ by simpa only [add_assoc] using hp (k + j)

theorem Reads.translate (hr : Reads h p z) (k : ℤ) :
    Reads h (fun j ↦ p (k + j)) (fun j ↦ z (k + j)) := by
  intro j
  simpa only [target, Function.comp_apply, add_assoc, add_sub_assoc] using hr (k + j)

/-- The left shift on legal paths. -/
def shift (p : {p // Legal p}) : {p // Legal p} := ⟨_, p.property.translate 1⟩

theorem compact_orbits (hh : 0 < h) (hs : h ≤ 1 / 100) : IsCompact {z | Orbit h z} := by
  refine (isCompact_univ_pi (ι := ℤ) (fun _ ↦ isCompact_patch)).of_isClosed_subset ?_
    (fun z hz j _ ↦ Orbit.patch hh hs hz j)
  unfold Orbit Box
  rw [ofPred_and, ofPred_forall, ofPred_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
    unfold coord
    fun_prop
  · refine isClosed_iInter fun j ↦ isClosed_eq ?_ (continuous_apply _)
    exact (continuous_step 1 (spans_turns hh hs).continuous).comp (continuous_apply _)

theorem compact_layer (hh : 0 < h) (hs : h ≤ 1 / 100) : IsCompact (layer h) :=
  (compact_orbits hh hs).image (continuous_apply 0)

private abbrev Trajectory (h : ℝ) := {z // Orbit h z}

private theorem continuous_at_index (h : ℝ) (j : ℤ) :
    Continuous (fun z : Trajectory h ↦ z.val j) :=
  (continuous_apply j).comp continuous_subtype_val

private def encode (hh : 0 < h) (hs : h ≤ 1 / 100) (z : Trajectory h) : {p // Legal p} :=
  ⟨_, (unique_path hh hs z.property).exists.choose_spec.1⟩

private theorem encode_reads (hh : 0 < h) (hs : h ≤ 1 / 100) (z : Trajectory h) :
    Reads h (encode hh hs z) z :=
  (unique_path hh hs z.property).exists.choose_spec.2

private theorem continuous_sign (hh : 0 < h) (hs : h ≤ 1 / 100) (j : ℤ) :
    Continuous (fun z : Trajectory h ↦ ((encode hh hs z).val j).1) := by
  have hc : Continuous (fun z : Trajectory h ↦ (z.val j).im) :=
    Complex.continuous_im.comp (continuous_at_index h j)
  have hn (z : Trajectory h) : 0 < |(z.val j).im| :=
    lt_trans (by norm_num) (im_gap (z.property.patch hh hs j))
  refine (hc.div hc.abs (fun z ↦ (hn z).ne')).congr fun z ↦ ?_
  rw [Pi.div_apply, div_eq_iff (hn z).ne']
  have hi := (encode_reads hh hs z j).1
  rcases (abs_eq (by norm_num)).mp ((encode hh hs z).property j).abs_sign with e | e <;>
    rw [e] at hi ⊢
  · rw [abs_of_pos (by linarith : 0 < (z.val j).im), one_mul]
  · rw [abs_of_neg (by linarith : (z.val j).im < 0)]
    ring

private theorem continuous_angle (hh : 0 < h) (hs : h ≤ 1 / 100) (j k : ℤ) :
    Continuous (fun z : Trajectory h ↦ angle h (coord h (z.val j)) (coord h (z.val k))) := by
  have hn (z : Trajectory h) : 2 * radius h (coord h (z.val j)) ≠ 0 := by
    have he : |coord h (z.val j)| ≤ 3 := z.property.1 j
    linarith [(radius_bounds hh hs he).1]
  have hc (i : ℤ) : Continuous (fun z : Trajectory h ↦ coord h (z.val i)) :=
    (show Continuous (coord h) by unfold coord; fun_prop).comp (continuous_at_index h i)
  have hr : Continuous (fun z : Trajectory h ↦ radius h (coord h (z.val j))) :=
    (show Continuous (radius h) by unfold radius; fun_prop).comp (hc j)
  exact (Real.continuous_arccos.comp (Continuous.div
    (continuous_const.add (continuous_const.mul ((hc j).sub (hc k))))
    (continuous_const.mul hr) hn)).div_const _

private theorem continuous_encode (hh : 0 < h) (hs : h ≤ 1 / 100) :
    Continuous (encode hh hs) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun j ↦ (continuous_sign hh hs j).prodMk ?_
  apply Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
  have hc : Continuous (fun z : Trajectory h ↦ turn (coord h (z.val j))) :=
    (spans_turns hh hs).continuous.comp (continuous_at_index h j).norm
  refine (hc.add (((continuous_sign hh hs j).mul (continuous_angle hh hs j (j - 1))).add
    ((continuous_sign hh hs (j + 1)).mul (continuous_angle hh hs j (j + 1))))).congr fun z ↦ ?_
  exact (eq_sub_iff_add_eq.mp (encode_reads hh hs z j).2)

private theorem bijective_encode (hh : 0 < h) (hs : h ≤ 1 / 100) :
    Function.Bijective (encode hh hs) := by
  constructor
  · intro z w e
    have hr := encode_reads hh hs z
    rw [e] at hr
    exact Subtype.ext ((unique_orbit hh hs (encode hh hs w).property).unique
      ⟨z.property, hr⟩ ⟨w.property, encode_reads hh hs w⟩)
  · rintro ⟨p, hp⟩
    obtain ⟨z, ⟨hz, hr⟩, _⟩ := unique_orbit hh hs hp
    exact ⟨⟨z, hz⟩, Subtype.ext ((encode_reads hh hs ⟨z, hz⟩).eq
      (encode hh hs ⟨z, hz⟩).property hp hr)⟩

private def startPoint (z : Trajectory h) : layer h := ⟨z.val 0, z.val, z.property, rfl⟩

private theorem bijective_startPoint (h : ℝ) : Function.Bijective (startPoint (h := h)) := by
  constructor
  · exact fun z w e ↦ Subtype.ext (z.property.eq_of_zero w.property (congrArg Subtype.val e))
  · rintro ⟨a, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

/-- The entire two-sided layer is homeomorphic to the edge shift. The pointed
itinerary is recovered at every integer index, and one half step shifts by one. -/
theorem conjugacy (hh : 0 < h) (hs : h ≤ 1 / 100) :
    ∃ e : {p // Legal p} ≃ₜ layer h, ∀ p : {p // Legal p},
      (∃ z, Orbit h z ∧ Reads h p z ∧ z 0 = (e p).val) ∧
      (e (shift p)).val = step 1 (turns h) (e p) := by
  have : CompactSpace (Trajectory h) := isCompact_iff_compactSpace.mp (compact_orbits hh hs)
  let f : Trajectory h ≃ₜ {p // Legal p} := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_encode hh hs)) (continuous_encode hh hs)
  let g : Trajectory h ≃ₜ layer h := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_startPoint h))
    (Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _)
  let e := f.symm.trans g
  refine ⟨e, fun p ↦ ?_⟩
  have repr (q : {p // Legal p}) : Reads h q (f.symm q) := by
    have hr : Reads h (f (f.symm q)) (f.symm q) := encode_reads hh hs _
    rwa [f.apply_symm_apply] at hr
  let z := f.symm p
  refine ⟨⟨z, z.property, repr p, rfl⟩, ?_⟩
  have he := (unique_orbit hh hs (shift p).property).unique
    ⟨(f.symm (shift p)).property, repr (shift p)⟩ ⟨z.property.translate 1, (repr p).translate 1⟩
  exact (congrFun he 0).trans (by
    change z.val (1 + 0) = step 1 (turns h) (z.val 0)
    simpa using (z.property.2 0).symm)

end

end TDCSG.Smoothing.Horseshoe.Rim
