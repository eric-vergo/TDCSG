# Fivefold loop histories and their powers

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

In the fivefold model with centres $-1,1$, five inverse turns about
one centre give a full counterclockwise turn from zero. Every
pre-letter test has distance one. Thus these words are valid at
closed radius one and strictly valid at every radius $r>1$. A
positive concatenation of either full turn returns to zero, so the
same bound works for an arbitrarily long history.

## Words, windings and readings

Let $A$ and $B$ denote the left and right histories, respectively.
With counterclockwise arc interpolation their paths are
$A(t)=-1+e^{2\pi i t}$ and $B(t)=1-e^{2\pi i t}$ on $[0,1]$.
The signed winding pairs about $(-1,1)$ are $(1,0)$ and $(0,1)$.
The other centre is outside the unit disk of the chosen loop. Replacing
arcs by chords preserves both windings, since each circular segment
misses both centres. A concatenation adds the winding pairs.

For real $\alpha,\beta$ the germ $(1+z)^\alpha(1-z)^\beta$ normalized
at zero consequently acquires one of the multipliers
$e^{2\pi i\alpha},e^{2\pi i\beta}$ on the two loops. For example, on
$A$ the quantity $1-z$ stays in the open right half-plane, while $1+z$
turns once positively. This winding calculation is a written
interpretation of the formal phase character. The Lean definition
assigns the two multipliers directly and proves that every pair in
$\mathbb S^1\times\mathbb S^1$ arises. Disk endpoints and affine maps
lose the history. The underlying list of inverse letters determines it,
and a commutative evaluation sees just the two loop counts.

[Legality, identity motion and counts](../../TDCSG/Continuation/LoopGrowthBasic.lean) ·
[Monoid and circle evaluations](../../TDCSG/Continuation/LoopGrowthPhase.lean)

## An integer from one marked block

Start with the two registers $(A,B)$. Write $t\in\{2,3\}$ for a
marker and $j\in\{0,\ldots,b-1\}$ for a subsequent digit. Each step
uses concatenation of complete loops, interpreted in chronological
order.

| Base | Registers | Distinguished history | Marker | Digit |
| --- | --- | --- | --- | --- |
| $2$ | $(U,V)$ | $V$ | $(V,V^t)$ | $(U,V^2U^j)$ |
| $3$ | $(U,Z)$ | $V=UZ$ | $(V,V^{t-1})$ | $(U,Z^3U^j)$ |

After a marker the first history is the old $V$ and the distinguished
one is $V^t$. A digit turns the current power $V^n$ into $V^{bn+j-c}$
with $c=2(b-2)$. This identity uses only powers of the same element
after the reset and holds in every monoid. The roots are 2 and 3.
Their descendants give disjoint consecutive child intervals covering
all integers from four onwards, with a strictly smaller parent. The
block exponent is therefore a bijection onto the integers $n\ge2$.
Equivalently the digits append to $n$ in binary and to $n-1$ in
ternary. Consecutive complete blocks multiply the exponents.

Starting from positive register lengths, the ratio of new to old
distinguished letter counts is exactly $n$. The change in log length
is $\log n$. The phase evaluation raises the old value to the same
power $n$. A root exponent $k$ modulo $q$ becomes $nk\bmod q$. This
power action fixes the unit phase, while following a loop of winding
one in the cover $w^q=z$ translates each fibre exponent by one.

[Block enumeration and literal word powers](../../TDCSG/Continuation/LoopGrowthBlocks.lean) ·
[Letter ratios and logarithmic clock](../../TDCSG/Continuation/LoopGrowthClock.lean) ·
[Signed orbit construction and arithmetic controls](physics-orbit-determinants.md)

## Reproduction

From a trusted checkout using the project toolchain, build the public
library with `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`.
Save these examples in a fresh Lean file and check it with the same
prefix and `lake env lean`. They use the public import. The [independent
review](referee-report-loop-determinants.md) includes additional
examples and the kernel replay.

```lean
import TDCSG

open TDCSG.Continuation.LoopGrowth

private def binarySeven : Base.binary.Block := (1, [⟨1, by decide⟩])
private def ternarySeven : Base.ternary.Block := (1, [⟨0, by decide⟩])

example : Base.binary.exponent binarySeven = 7 := by decide
example : Base.ternary.exponent ternarySeven = 7 := by decide

example : letterCount (Base.binary.read (Base.binary.runBlock Base.initial binarySeven)) = 35 :=
  by decide

example : letterCount (Base.ternary.read (Base.ternary.runBlock Base.initial ternarySeven)) = 70 :=
  by decide
```
