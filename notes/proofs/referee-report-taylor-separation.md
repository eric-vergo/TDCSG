# Independent review of Taylor record ranks and smooth pair separation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The order-ten Taylor record tensor, common forward-word separation and
signed cubic logistic profiles are available through `import TDCSG`.
I checked the proofs against the disk motions, the Taylor coefficient
transport and the original radial twists.
[Taylor guide](tensor-taylor.md) · [Separation guide](smoothing-separation.md)

## What the Taylor ranks recover

The hard generators rotate clockwise on their closed disks at centres
$-1,1$. A strict affine `Motion` requires a realizing sequence at a
smaller closed radius. Its transport pulls a germ back along the inverse
affine map, so a motion of slope $u$ multiplies its degree-$j$ coefficient
by $u^{-j}$. The tensor uses exactly that rule in the positive degrees
$1,\dots,D$. Its records use orthogonal labels for distinct lists, including
lists related by a scalar phase. Paths may pass through unmarked sites.
[Generators](../../TDCSG/Basic.lean) ·
[Strict motions](../../TDCSG/Continuation/GermMotion.lean) ·
[Germ coefficient transport](../../TDCSG/Continuation/GermTaylor.lean)

The earlier cores consist of points active at some $U_{10}\le s<r$.
The strict return slopes at those points are exactly the $h$th roots of
unity, where $h=1$ on the regular locus and the six exceptional classes
have orders $10,2,2,2,5,5$. A primitive return forces the zero label in
each degree outside the multiples of $h$. Every other slot is free. The
inverse path recovers the padded record, and two paths from the same base
differ by a return. These two facts establish the local injections and
their full support in the original record bases. The earlier-core condition
requires strict radius slack and is empty at $r=U_{10}$.
[Strict return classification](../../TDCSG/Walls/GoldenIsotropyGerm.lean) ·
[Record compatibility](../../TDCSG/Tensor/Taylor.lean)

Each assignment across the split components indexes a disjoint block
of ones, with the internal assignments indexing its rows and columns.
The rank is $11^{\sum_C\lfloor D/h_C\rfloor}$ over split components.
At $D=10$, the two-register ranks are $11^{10},11^5,11^2,11$ for
connected marks of orders $1,2,5,10$. Disconnected marks have rank one.
The decoder returns zero at rank one by natural division by zero. For
$D<10$, an order-ten component contributes one across every cut, even
with a mark on each side. Additional cuts cannot restore the missing
connectivity information in that case. A singleton component never
splits. The integrated rank weights the component half-perimeters by
$\lfloor D/h_C\rfloor\log_2 11$, so coincident marks can contribute
positive log rank to a register cut and zero to the integral.
[Block rank and decoder](../../TDCSG/Tensor/Taylor.lean) ·
[Cut measure](../../TDCSG/Tensor/Cut.lean)

The written Schmidt spectrum calculation follows from the equal-sized
blocks of ones and their disjoint row and column supports. Their sole
nonzero singular values coincide, so normalizing the tensor gives equal
squared Schmidt coefficients. The Lean results cover support, rank and
the cut integral. Normalized Schmidt spectra and regional recovery for
this tensor remain separate formalization questions.
[Entropy calculation](tensor-taylor.md#consequence-for-entropy)

## What the smooth words separate

The smooth twists have centres $0,1$ and signed turns in revolutions.
The forward words use the given twists in list order, with `false` for
centre zero and `true` for centre one. The empty word is included.
Assume both radial profiles are continuous on $\mathbb R$, injective
at positive radii and of magnitude in $(0,1/2)$ there. One word can
separate any two distinct seeds past any finite bound, including a
pair consisting of the two centres.
[Radial twists](../../TDCSG/Smoothing/Basic.lean) ·
[Common-word separation](../../TDCSG/Smoothing/Separation.lean)

Under an assumed distance bound $B$, the empty word gives $B\ge0$.
One-point density moves the second seed to $w$ with $|w|>B+1$. Following
that prefix by common powers of either twist, a finite geometric sum
would force the ratio of the two phases to be one, since $|w-c|>B$
at each centre $c$. The turn fractions lie in $(-1/2,1/2)$, so equal
phases imply equal turns for either sign. Neither seed is at the centre
in this argument, and radial injectivity gives equal radii. The two
radii make the images equal or conjugate. Twisting the distinct conjugate
pair once about zero preserves $|w|$ and keeps both points distinct.
The bound would force the new pair to be conjugate again, which would
make the common multiplying phase real. This is excluded by the strict
nonzero and half-turn bounds.
[One-point density](../../TDCSG/Smoothing/Minimality.lean) ·
[Separation proof](../../TDCSG/Smoothing/Separation.lean)

Continuity gives an open set of separated pairs for each word. The
pairs in a compact seed set at distance at least $\delta>0$ form a
compact set, so a finite menu suffices. The menu is fixed before seeing
the seeds or measurements. With separation threshold $2E$, two seeds
that both fit the same endpoints within error $E\ge0$ are less than
$\delta$ apart. Each experiment starts from the original seed. The
statement bounds the diameter of the consistent set and quantifies
exact twists followed by endpoint errors. The logistic and cubic proofs
allow independent signs, orders, coordinates, radii and widths at the
two centres. The cubic $3x^2-2x^3$ is strictly increasing on $[0,1]$
and has endpoint values $0,1$, so finite logistic inputs give strict
turn bounds even at order two.
[Compact readout](../../TDCSG/Smoothing/Separation.lean) ·
[Logistic and cubic profiles](../../TDCSG/Smoothing/SeparationProfiles.lean)

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,748 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve critical-radius modules.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 orbit-engine checks. PILean checked 16 animations with zero
engine errors and zero label gaps below three pixels.

Fifteen fresh examples through `import TDCSG` checked the six exceptional
representatives, a disconnected pair, a distinct connected pair of
order ten and the existence of a regular point with rank $11^{10}$.
They also checked the low-degree collapse on every cut of two marked
copies of an order-ten seed and compared the record rule with the germ
transport formula. Smooth examples used opposing signs and different
coordinates, orders, radii and widths, with both centres as initial seeds.
They checked the chronological word, logistic and cubic separation,
cubic density and the activation endpoints and midpoint. A compact unit
ball example applied the finite menu to the two centres and checked that
they cannot both agree with the same endpoint readings at error bound
$50$ and resolution $1$.

```lean
import TDCSG

open TDCSG TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.Supercritical.GoldenIsotropy TDCSG.Tensor TDCSG.Tensor.Taylor

open Classical in
example (i : Fin 6) :
    10 / Nat.log 11 (flatten (tensor 3 (fun _ : Bool ↦ seed i) 10) {false}).rank =
      GoldenIsotropy.multiplicity i := by
  have hu : overlapSuperRadius 10 10 ≤ 2 := by
    rw [overlapSuperRadius_ten]
    exact TenCover.radius_bounds.2.le.trans (by norm_num)
  have hp : seed i ∈ earlierCore 3 :=
    ⟨2, hu, by norm_num, seed_mem_activeCore hu i⟩
  rw [decode_pair 3 _ (fun _ ↦ hp), ite_eq_left ⟨Motion.refl ..⟩]
  exact order_of_mem hp (mem_orbit_self ..)
```

All 75 public roots appeared in `#print axioms` and in the export under
their declared kinds, counting generated public equations and matchers.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The reviewed sources contain no proof placeholders, `native_decide` or
axiom declarations. The leanexport 3.1.0 stream is 283,870,919 bytes
and contains 32,912 theorems, 9,179 definitions, 915 inductive types,
1,016 constructors and 917 recursors. Lean 4.36.0 accepted the stream
with `leanchecker --from-export` from the empty default kernel.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `TDCSG.Tensor.Taylor` | 30 | 21 |
| `TDCSG.Smoothing.Separation` | 11 | 2 |
| `TDCSG.Smoothing.SeparationProfiles` | 9 | 2 |

## Reproducing the replay

Use the [annulus replay procedure](referee-report-supercritical-annulus.md#reproducing-the-replay)
with its declaration-kind inventory and the selector below. Verify the
axioms across wrapped lines. Save the example above or the example in the
[separation guide](smoothing-separation.md#replay) in a fresh scratch file.
Run `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean .lake/TaylorSeparationExamples.lean`
using that file's path.

```lean
  let selected (m : Name) := [
    `TDCSG.Tensor.Taylor, `TDCSG.Smoothing.Separation,
    `TDCSG.Smoothing.SeparationProfiles].contains m
```

The compact smooth readout gives a source of finite observation menus
for the boundary and regional-observable problems. Its compactness proof
leaves the length of those words open. The next quantitative test is to
bound the maximum word length for a compact seed set with two fixed
squared-radius logistic profiles. For Taylor records, formalizing the
equal Schmidt weights would connect the rank formula to the diagonal
algebra accessible on a split component.
