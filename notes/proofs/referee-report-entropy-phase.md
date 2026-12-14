# Independent review of fixed-word entropy and collective phase correction

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The smoothed word with a four-shift factor and the sharp erasure
dimension for arbitrary collective site phases are available through
`import TDCSG`. The reviewed Lean statements match the respective
models in the two proof guides.
[Smoothed word](smoothing-horseshoe.md) ·
[Collective phases](walls-collective-phase.md)

## The word, its entropy and its sharp limit

The centres are $0,1$, so the common radius one corresponds to
radius two in the $-1,1$ normalization. The canonical sharp turn
is clockwise on the closed disk. Each power of order $n$ fixes the
whole plane, including the rim, and the inverse turn has the same
order bound. The smooth word applies $2n$ squared-radius logistic
turns at zero before $2n$ at one, with common sign $s=\pm1$ and
order $n>0$. Each block preserves its own radius, giving the
signed turn $s F_h(r)$ for $F_h(r)=2/(1+e^{(r^2-1)/h})$.
Writing $A$ for the first block and $J(z)=1-z$ for the exchange
of centres, the second block is $JAJ$. The full word is $(JA)^2$.
[Word identification and closed-disk control](../../TDCSG/Smoothing/Horseshoe.lean)

On the patch both radii lie in $[19/20,21/20]$. The squared-radius
difference places the real part in $[2/5,3/5]$, and
$|\operatorname{Im} z|>7/10$ fixes a choice of side on every continuous
crossing path. At the ends of either trimmed turn strip the phases
are $si$ and $-si$. The resulting squared radii lie on opposite sides
of the patch bounds. A second trim retains the crossing, with the
other radius controlled by $|JA(z)-1|=|z|$. Two such steps give four
choices per full word, and nested closed sets of initial parameters
give a single seed on the bisector for every infinite itinerary.
[Crossing](../../TDCSG/Smoothing/HorseshoeCrossing.lean) ·
[Compact survivor and coding](../../TDCSG/Smoothing/HorseshoeCoding.lean)

The two turn intervals have a gap of $1/2$. For each fixed width a
single spatial scale on the compact survivor distinguishes the
four symbols. The proof gives $4^m$ points with disjoint dynamical
balls for every length $m$, including $m=0$. This yields a lower
bound of $\log 4$ per full word of $4n$ letters. Surjectivity is onto
all one-sided sequences and gives a continuous factor. Each twist
is injective. The factor must identify distinct points, since two
sequences that differ only in their first symbol have the same
shifted sequence. A conjugacy to this shift is therefore impossible.
Period-preserving lifts, hyperbolicity and exact entropy remain open
for this subsystem. The time in the entropy bound is iteration of
the complete word.
[Separated sets and entropy](../../TDCSG/Smoothing/Horseshoe.lean) ·
[Twist injectivity](../../TDCSG/Smoothing/Basic.lean)

At a fixed seed the first block displacement is $o(h)$. At its rim
the block is exactly the identity, with limiting whole turns also
at every fixed interior or exterior radius. Preservation of the
first radius makes the change in the second squared radius exactly
$-2\operatorname{Re}(A(z)-z)$. The second scaled logistic exponent
therefore changes by $o(1)$, which checks convergence even on the
second rim. The allowed strip bounds give
$1/7\le e^{(r^2-1)/h}\le 7$ for both initial radii in the survivor,
hence $|r^2-1|\le h\log 7$. For each $0<h\le1/100$ there is
a real seed $t\in[1,21/20]$ with $F_h(t)=1/2$. The first block
takes it to $-t$, and the second preserves its distance $1+t$
from one. The original distance is $t-1$, so its displacement
is at least two. These seeds show failure of uniform convergence
on that fixed segment.
[Localization and displacement](../../TDCSG/Smoothing/HorseshoeLimit.lean)

The fixed integer letter clock still fails the existing $\log 2$ and
$\log 3$ test. Even a finite menu of real step lengths gives only
a finite-dimensional rational span for closed sums. By unique
factorization the logarithms of distinct primes are rationally
independent. This last argument concerns specified finite clocks
and is a written observation. No arithmetic roof, trace or
self-adjoint operator follows from the proved entropy or localization.
A geometric time for an actual periodic lift would give a concrete
test of a variable clock. The shrinking layer also gives boundary
and regional readout problems a family in which to test whether
separation scales can be chosen uniformly as the width decreases.
[Clock obstruction](../../TDCSG/Physics/SpectralClock.lean) ·
[Spectral tests](physics-spectral.md)

## A known erasure and recovery with collective phases

The model starts with $N=2t\ge4$ ordered binary registers and
distinct sites $A,B$. The loss position is known. Each survivor
sees the same plane permutation and the same unit phase for
each input label. A conditional error may depend on the lost
bit. The upper bound uses only identity permutations and a varying
unit phase on the second site. The overlap between two lost-bit
branches is a polynomial of degree at most $N-1$. Since the
Knill–Laflamme scalar equations hold at infinitely many points of
the circle, they hold on each coefficient separately. At any
populated same-bit layer the diagonal Gram coefficient is nonzero,
so the restricted columns are independent. Its dimension is at most
$\binom{N-1}{t}$, the size of a largest survivor weight layer.
This covers arbitrary complex orthonormal encoding columns.
[Channel](../../TDCSG/Walls/CollectivePhaseBasic.lean) ·
[Polynomial and rank bound](../../TDCSG/Walls/CollectivePhaseBound.lean)

Balanced complement pairs attain the bound. In branch $b$ the
common phase on each logical column depends only on $t-b$, and
the two image labels have counts $t-1,t$. Each count is positive.
Reading the less frequent label as zero and inserting zero at the
loss position identifies the word up to complement. Normalizing
the first bit to zero gives the logical index. The ordered pair of
labels is the syndrome. The injective factorization sends a physical
basis tuple to a logical label and a syndrome coherently. Tracing
the syndrome leaves each logical matrix entry with factor $1/2$
in each lost-bit branch, including when different errors occur in
the two branches. The two contributions restore the original matrix
unit. The theorem is a matrix-entry equality on the reachable span.
The finite-reference identity follows entrywise by linearity.
[Words and collisions](../../TDCSG/Walls/CollectivePhaseWords.lean) ·
[Sharp dimension and decoder](../../TDCSG/Walls/CollectivePhase.lean)

On the first moving-frame line, an actual spin lift has a planar
permutation and phases of order dividing $2m$ at order $m$.
Packaging those phases at $A,B$ as unit complex numbers applies
the same decoder, with no change in its dependence on the flagged
position. The bound for arbitrary phases uses many more errors.
For the actual lifted subgroup the next test is to compute the
relative phases among words fixing both sites in order, and then
the phases jointly available with an exchange of the sites. A
finite relative phase group indexes residues of the survivor
weight. It can leave different weights in one unresolved sector.
This is a concrete test of which part of the two-site motion a
regional observer needs to distinguish in order to bound capacity.
[Spin phases](../../TDCSG/Family/SpinKernel.lean) ·
[Action on the first line](../../TDCSG/Walls/SpinKLBasic.lean) ·
[Open tests](walls-next.md#17-which-spin-phases-survive-one-known-erasure)

## Verification through the public imports

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,788 jobs. The build replayed 20 existing unused-tactic
warnings in the order-eight and order-twelve radius modules.

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 orbit-engine checks. PILean checked 16 animations with
zero engine errors and no label gaps below three pixels.

Twenty-two fresh examples using `import TDCSG` checked the actual
sharp and logistic words, the factor and entropy at width $1/100$,
a prescribed itinerary at order seven, noninjectivity of the factor,
the separated sets,
localization, the two signs, the centre on the first rim, the
order-one limit, the large displacement, and the fixed letter
clock obstruction. The phase examples checked dimensions three
and ten for four and six registers, exclusion of dimensions four
and eleven, the two conditional weights at six, the cross-layer
Gram equations for different lost bits, and an off-diagonal
conditional overlap for distinct permutations and independently
chosen unit phases. They also applied the decoder to off-diagonal
matrix units at both lengths, including a specialization to actual
spin lifts.

A separate finite enumeration recovered each complementary pattern
by counting the labels, reinserting zero and normalizing the first
bit. It used every loss position, all ordered pairs of distinct
outputs from four sites, both lost bits and all ordered pairs of
phases from $\{1,-1,i,-i\}$. It checked 4,608 survivor tuples and
13,824 conditional matrix entries at four registers, and 23,040
tuples and 230,400 entries at six. The Lean statements quantify over
all distinct sites and the entire unit circle.

All 132 public roots appeared in `#print axioms` and in the export
under their declared kinds, including generated public equations,
matchers and structure declarations. The sources contain no proof
placeholders, `native_decide` or axiom declarations. The only
axioms were `propext`, `Classical.choice` and `Quot.sound`.
Leanexport 3.1.0 emitted 127,213,963 bytes with 18,241 theorems,
6,284 definitions, 701 inductive types, 786 constructors and
703 recursors. Lean 4.36.0 accepted this stream with
`leanchecker --from-export` from its empty default kernel.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Smoothing.Horseshoe` | 10 | 3 | 0 | 0 | 0 |
| `TDCSG.Smoothing.HorseshoeCoding` | 16 | 7 | 0 | 0 | 0 |
| `TDCSG.Smoothing.HorseshoeCrossing` | 17 | 11 | 2 | 2 | 2 |
| `TDCSG.Smoothing.HorseshoeLimit` | 4 | 0 | 0 | 0 | 0 |
| `TDCSG.Walls.CollectivePhase` | 7 | 0 | 0 | 0 | 0 |
| `TDCSG.Walls.CollectivePhaseBasic` | 3 | 16 | 1 | 1 | 1 |
| `TDCSG.Walls.CollectivePhaseBound` | 9 | 2 | 0 | 0 | 0 |
| `TDCSG.Walls.CollectivePhaseWords` | 14 | 4 | 0 | 0 | 0 |

## Reproducing the checks

Use the [annulus replay procedure](referee-report-supercritical-annulus.md#reproducing-the-replay)
with the selector below, checking each declaration kind and
recognizing axiom reports over wrapped lines. Use the same environment
for `lake env lean`, `lake env leanexport` and `lake env leanchecker`.

```lean
  let selected (m : Name) := [
    `TDCSG.Smoothing.Horseshoe, `TDCSG.Smoothing.HorseshoeCoding,
    `TDCSG.Smoothing.HorseshoeCrossing, `TDCSG.Smoothing.HorseshoeLimit,
    `TDCSG.Walls.CollectivePhase, `TDCSG.Walls.CollectivePhaseBasic,
    `TDCSG.Walls.CollectivePhaseBound, `TDCSG.Walls.CollectivePhaseWords].contains m
```

Save the following in a fresh scratch file and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
with that path.

```lean
import TDCSG

open Set Dynamics Filter Topology
open TDCSG.Smoothing.Horseshoe

example {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 100) :
    ∃ t ∈ Icc (1 : ℝ) (21 / 20),
      2 ≤ ‖word (-1) 5 h t - twoBlocks 5 (TDCSG.diskRotation 5 0 1)
        (TDCSG.diskRotation 5 1 1) t‖ := by
  rw [sharp_id (by decide)]
  exact large_displacement (by decide) (by norm_num) hh hsmall

example {n : ℕ} {s h : ℝ} {K : Set ℂ} {π : ℂ → ℕ → Letter}
    (hm : MapsTo (word s n h) K K) (hs : SurjOn π K univ)
    (hp : Function.Semiconj π (word s n h) (fun w k ↦ w (k + 1))) :
    ¬ InjOn π K := by
  let w₀ : ℕ → Letter := fun _ ↦ (false, false)
  let w₁ : ℕ → Letter := fun
    | 0 => (true, false)
    | _ + 1 => (false, false)
  obtain ⟨x, hx, h₀⟩ := hs (mem_univ w₀)
  obtain ⟨y, hy, h₁⟩ := hs (mem_univ w₁)
  have hi : Function.Injective (word s n h) := by
    unfold word twoBlocks
    exact ((TDCSG.Smoothing.twist_injective 1 _).iterate _).comp
      ((TDCSG.Smoothing.twist_injective 0 _).iterate _)
  intro hj
  have he : π (word s n h x) = π (word s n h y) := by
    rw [hp x, hp y, h₀, h₁]
  have hxy := hi (hj (hm hx) (hm hy) he)
  have hb := congrArg (fun w : ℕ → Letter ↦ (w 0).1) (h₀.symm.trans (hxy ▸ h₁))
  exact Bool.false_ne_true hb

open TDCSG.Five TDCSG.Five.CollectivePhase

private noncomputable def phaseErrors (A B : ℂ) (α β : Circle) : Bool → Error
  | false => ⟨Equiv.refl ℂ, α, 1⟩
  | true => ⟨Equiv.swap A B, 1, β⟩

private def k₆ : Fin (Nat.choose 5 3) := ⟨9, by decide⟩
private def l₆ : Fin (Nat.choose 5 3) := ⟨0, by decide⟩

example (i : Fin 6) : ∃ recover : ErasureRecovery 5 10, ∀ α β : Circle,
    (∑ b : Bool, pairing (TDCSG.Five.CollectivePhase.code 5 3) i b b Complex.I 0
      (phaseErrors Complex.I 0 α β b) (phaseErrors Complex.I 0 α β b) k₆ l₆
      (fun x y ↦ recover x y k₆ l₆)) = 1 := by
  obtain ⟨recover, h⟩ := code_recovers (n := 5) (t := 3) rfl (by decide) i
  refine ⟨recover, fun α β ↦ ?_⟩
  rw [h Complex.I 0 (by simp) (phaseErrors Complex.I 0 α β) k₆ l₆ k₆ l₆, ite_eq_left ⟨rfl, rfl⟩]
```
