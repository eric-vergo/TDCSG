# Referee report on fivefold walls and the decagonal limit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The physical discontinuities realize the predicted centres at
every positive radius. For arbitrary words the classification is exact at
**even switch budgets**. For each positive rational scale the limiting
pattern is aperiodic, Delone and Meyer. Its patches recur with bounded gaps
exactly at nonintegral scales.

Write $\zeta=e^{2\pi i/5}$ and $\varphi=(1+\sqrt5)/2$. A weight-zero label
is an integer vector $a$ with five entries summing to zero. Its physical and
internal projections are $P(a)=\sum_j a_j\zeta^j$ and
$P^*(a)=\sum_j a_j\zeta^{2j}$, respectively.

## What the statements guarantee

1. **Minimum displacement.** On labels of weight zero the golden step scales
   physical lengths by $\varphi-1$ and internal lengths by $\varphi$.
   The [two-scale bound](walls-golden.md) uses a closed physical cutoff and
   a strict internal cutoff in the sharp classification. A signed level-$k$
   root costs $2F_{k+2}$ switches. If $F_{k+2}\le m<F_{k+3}$, only these
   roots attain the [minimum](walls-switch.md) among nonzero labels of cost
   at most $2m$. In physical centre coordinates the distance from $-1$ is
   $2|1-\zeta|(\varphi-1)^k$.
2. **Physical witness.** For each label, [one forward program](walls-visible.md)
   of nonempty [paired runs](walls-path.md) of lengths at most five works
   for every $r>0$. The [normal](walls-normal.md) separates all earlier
   tests strictly. The contact point may vary with $r$. The prefix is active
   there and appending the left test makes the physical map discontinuous.
   The proof handles zero by the empty prefix. The cost is minimal even
   allowing longer runs in this paired class. The witness need not be unique.
3. **Arbitrary words.** [Observability](walls-intrinsic.md) requires one
   word to be discontinuous at infinitely many points of the specified
   circle. Inverses are allowed, the first disk is free, and every change
   of disk counts, including idle tests. Infinitely many points force a
   matching test circle because there are finitely many tests over all
   histories, and other circles give only finitely many intersections.
   The cost bound covers every activation history. Conversely the exposed
   arc gives infinitely many jumps and reflection realizes the opposite
   sign. At budget $2m$ the two disjoint families are precisely
   $\pm(-1+2P(a))$ for weight-zero labels with $\sum |a_j|\le 2m$.
   Changing the reference disk can add one unit before rounding down by
   parity. A right turn followed by a left test saves one switch
   at the level-zero centre with label $e_0-e_1$. The last example below
   checks that the discontinuity extends along a relatively open arc.
4. **Exact local limit.** In the left layer, subtract $-1$ and divide by
   $2(\varphi-1)^k$. For fixed integers $p\ge0$, $q>0$, use
   $m=\lfloor pF_{k+2}/q\rfloor$. For each fixed observation radius $R$,
   one threshold in $k$ gives [set equality on the closed disk](walls-window.md)
   simultaneously for every physical radius $r>0$. This includes boundary
   labels. A finite window bounds the labels that can occur on either side
   of the equality. The [decagon](walls-decagon.md) has apothem
   $(p/q)\varphi\sqrt5/2$ for positive scale. A boundary label exists
   exactly when $q$ divides $p$.
5. **Repetition.** The [model-set theorem](walls-model.md) requires $p,q>0$.
   The points have bounded gaps and a positive minimum separation.
   Separation holds even for the difference set. Repetition tests both
   membership and absence throughout every closed disk with arbitrary
   centre. At integer scale a patch containing the five scaled adjacent
   differences forces return offset zero. At other rational scales
   sufficiently small internal shifts preserve both decisions, and their
   physical offsets have bounded gaps. Neither case has a nonzero period.

## Verification

The [umbrella](../../TDCSG/Walls.lean) publicly imports all reviewed modules.
I matched source names to compiled theorem records in each defining module.
The records include generated equations and structure lemmas. The definitions
in `WindowGauge` contribute no theorem roots of their own.

| Scope | Modules | Named public theorems | Public theorem records |
| --- | ---: | ---: | ---: |
| [Earlier batches](referee-report-walls-orbit.md) | 21 | 113 | 139 |
| Golden, switch, window and decagon | 10 | 86 | 97 |
| Path, normal and visible | 9 | 30 | 32 |
| Intrinsic and model | 4 | 18 | 25 |
| Total | 44 | 247 | 293 |

I ran `GIT_ALLOW_PROTOCOL=file caffeinate -i lake build TDCSG`. All 9,146
jobs passed. The wall modules emitted no warnings. The build reported
eight existing unused-tactic warnings in `CriticalRadius/Eight.lean` and
twelve in `CriticalRadius/Twelve.lean`. I found no placeholders, unsafe
declarations, native decision calls or added axioms in the reviewed modules.

The local `GIT_ALLOW_PROTOCOL=file caffeinate -i lake test` run passed all
4,654 orbit checks. PILean found no engine errors in 16 animations and no
label gaps below three pixels. The eleven separate Lean examples below
exercise the wall statements through `import TDCSG`.

I used the [wall replay commands](referee-report-walls-orbit.md#reproducing-the-replay)
with all 44 modules in the table. Lean 4.36.0 printed one axiom result
per root. The union was `propext`, `Classical.choice` and `Quot.sound`.
The independent [export decoder](referee-report-physics-kernel.md)
found those same three axioms and **33,712 distinct theorem names**,
including all 293 roots. The default Lean kernel accepted the export
from an empty environment.

<details>
<summary>External examples checked with only the public import</summary>

```lean
import TDCSG
open Filter TDCSG.Five TDCSG.Five.Label TDCSG.Exterior
open scoped goldenRatio

-- Level three needs five pairs. A single prefix works at every positive radius.
example : ∃ w, RunPairs (· ≤ 5) [] 5 w ∧ pull 5 w .a = -1 + 2 * proj (goldenRoot 3 2) ∧
    ∀ r : ℝ, 0 < r → ∃ x, Active 5 r w x ∧ dist x (pull 5 w .a) = r ∧
      ¬ ContinuousAt (run 5 r (w ++ [.a])) x := by
  obtain ⟨n, w, hw, hn, he, ht⟩ :=
    exists_visible_runPairs _ (weight_goldenRoot 3 2)
  rw [switchLength_goldenRoot, show Nat.fib (3 + 2) = 5 by decide] at hn
  have : n = 5 := by omega
  subst n
  exact ⟨w, hw, he, ht⟩

example {r : ℝ} :
    ¬ VisibleCenter r 4 (-1 + 2 * proj (goldenRoot 3 2)) := by
  rintro ⟨n, hn, w, hw, he, _⟩
  have h := hw.switchLength_le (weight_goldenRoot 3 2) he
  rw [switchLength_goldenRoot, show Nat.fib (3 + 2) = 5 by decide] at h
  omega

example (R : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
    visiblePattern r k (3 * Nat.fib (k + 2) / 2) ∩ Metric.closedBall 0 R =
      thirdSwitchLimit ∩ Metric.closedBall 0 R := by
  rw [thirdSwitchLimit_eq_rational]
  exact eventually_visiblePattern_eq 3 2 (by decide) R

example : ¬ IsRepetitive (rationalSwitchLimit 6 3) :=
  fun h ↦ (rationalSwitchLimit_repetitive_iff 6 3 (by decide)).mp h (by decide)

example (c : ℂ) : ∃ B : ℝ, 0 < B ∧ ∀ y : ℂ, ∃ t : ℂ,
    (∀ z : ℂ, ‖z - c‖ ≤ 7 →
      (z ∈ rationalSwitchLimit 6 4 ↔ z + t ∈ rationalSwitchLimit 6 4)) ∧ ‖y - t‖ ≤ B :=
  (rationalSwitchLimit_repetitive_iff 6 4 (by decide)).mpr (by decide) c 7 (by norm_num)

-- Direction changes on one disk are free.
example : switches [.aInv, .a, .bInv, .b, .a] = 2 := by decide

-- The same cutoff for infinite traces on the reflected layer, with no run restrictions.
example (r : ℝ) (hr : 0 < r) (m : ℕ) :
    (∃ w, switches w ≤ 2 * m ∧
      {x | dist x (-(-1 + 2 * proj (goldenRoot 3 2))) = r ∧
        ¬ ContinuousAt (run 5 r w) x}.Infinite) ↔ 5 ≤ m := by
  change Observable r m _ ↔ _
  rw [observable_right_iff hr m _ (weight_goldenRoot 3 2), switchLength_goldenRoot,
    show Nat.fib (3 + 2) = 5 by decide]
  omega

-- An arbitrary observable centre is independent of the positive physical radius.
example (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (m : ℕ) (c : ℂ) :
    Observable r m c ↔ Observable s m c := by
  rw [observable_iff hr, observable_iff hs]

-- At integral scale a boundary hit really occurs, even without reducing the fraction.
example : ∃ a : Label, weight a = 0 ∧ (3 : ℝ) * labelGauge a = 2 * 6 * (2 + (φ - 1)) := by
  simpa using (labelGauge_eq_budget_iff 6 3).mpr (by decide)

-- At zero budget the only observable circles are the two initial ones.
example (r : ℝ) (hr : 0 < r) (c : ℂ) : Observable r 0 c ↔ c = -1 ∨ c = 1 := by
  rw [observable_iff hr]
  constructor
  · rintro ⟨a, _, ha, hc⟩
    have he : a = 0 := by
      funext i
      have hi : (a i).natAbs ≤ switchLength a := Finset.single_le_sum
        (f := fun j ↦ (a j).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      change a i = 0
      omega
    simpa [he] using hc
  · intro h
    exact ⟨0, by simp, by simp, by simpa using h⟩
```

</details>

<details>
<summary>Why the even-budget restriction matters</summary>

```lean
import TDCSG
open TDCSG TDCSG.Five TDCSG.Five.Label TDCSG.Exterior TDCSG.Family

-- A one-switch word produces an open arc at a centre whose paired cost is two.
example {r : ℝ} (hr : 0 < r) :
    switches [.b, .a] = 1 ∧ switchLength (goldenRoot 0 0) = 2 ∧
    ∃ U : Set ℂ, IsOpen U ∧ (U ∩ Metric.sphere (-1 + 2 * proj (goldenRoot 0 0)) r).Nonempty ∧
      ∀ x ∈ U ∩ Metric.sphere (-1 + 2 * proj (goldenRoot 0 0)) r,
        ¬ ContinuousAt (run 5 r [.b, .a]) x := by
  refine ⟨rfl, by rw [switchLength_goldenRoot]; decide, ?_⟩
  have hc : pull 5 [.b] .a = 1 - 2 * TDCSG.Five.zeta := by
    simp [pull, inverseLetter, globalWord, Letter.glob, Letter.center, leftCenter, rightCenter,
      Letter.factor, TDCSG.Five.zeta]
    ring
  have he : -1 + 2 * proj (goldenRoot 0 0) = pull 5 [.b] .a := by
    rw [hc, show goldenRoot 0 0 = basis 0 - basis 1 by rfl, map_sub, proj_basis, proj_basis,
      dir_zero, show dir 1 = TDCSG.Five.zeta by simp [dir]]
    ring
  rw [he]
  let x : ℂ := 1 - ((r + 2 : ℝ) : ℂ) * TDCSG.Five.zeta
  have ha : Active 5 r [.b] x := by
    refine ⟨?_, trivial⟩
    change r < dist x 1
    rw [dist_comm, dist_eq_norm, show 1 - x = ((r + 2 : ℝ) : ℂ) * TDCSG.Five.zeta by
      unfold x; ring, norm_mul, norm_zeta, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hd : dist x (pull 5 [.b] .a) = r := by
    rw [dist_comm, dist_eq_norm, hc, show 1 - 2 * TDCSG.Five.zeta - x =
      r * TDCSG.Five.zeta by unfold x; push_cast; ring, norm_mul, norm_zeta, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨U, ho, hu, hj⟩ := exposed_arc (by decide) hr ha hd
  exact ⟨U, ho, ⟨x, hu⟩, fun y hy ↦ (hj y hy).2.2⟩
```

</details>
