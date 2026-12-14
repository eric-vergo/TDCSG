# Referee report on the fivefold word-length bounds

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The shortest signed word taking zero into the open
$\varepsilon$-ball about $1/4$ exists and has length $m$ satisfying
$1/36\le\varepsilon m\le44\sqrt5$ for $0<\varepsilon\le1/4$ and
$r\ge\sqrt{24-11\varphi}$. Both endpoints are included. The lower
bound holds for any signed word reaching that ball at any radius.
The upper bound works for every source and target in the specified
real interval, with a single word for all certified radii.
[Public statements](../../TDCSG/Walls/GoldenCost.lean) ·
[Proof guide](walls-golden-cost.md)

## Geometry and constants

I replayed every prefix of the two seed words and their reflections at
both ends of each starting interval, using independent arithmetic in
$\mathbb Z[X]/(1+X+X^2+X^3+X^4)$. The four signed words have 20 or
22 letters as stated. I used $X$ for an inverse and $X^4$ for a
clockwise turn, conjugating each multiplication by the specified
disk centre. All eight endpoint images give the expected signed
translations. Intermediate points on each segment satisfy the disk
tests by convexity. The maxima of the squared pre-letter distances
are as follows, with $a=3\varphi-4$.

| Positive step | Starting endpoint | Maximum squared distance | Letter at the certified rim |
|---|---|---|---|
| $14-8\varphi$ | $-a$ | $314-191\varphi$ | None |
| $14-8\varphi$ | $11\varphi-18$ | $314-191\varphi$ | None |
| $14\varphi-22$ | $-a$ | $24-11\varphi$ | 8 |
| $14\varphi-22$ | $18-11\varphi$ | $24-11\varphi$ | 15 |

For the negative steps the reflected starting points give the same
maxima and indices. In the short positive word, the offsets from the
tested centres at letters 8 and 15 are
$-5-2X-X^2-3X^3$ and $1+4X-X^2+2X^3$, respectively. The radius is
approximately $2.49031$, below $5/2$ and the necklace radius. The
contacts certify equality for these paths. The least radius admitting
a reciprocal bound for the actual orbit remains open.
[Seed translations](walls-golden-seed.md)

I also checked the least lengths in four target balls at the certified
radius by exact breadth-first search starting at zero.

| Open tolerance | Least length |
|---|---:|
| $1/4$ | 3 |
| $1/8$ | 27 |
| $1/20$ | 48 |
| $1/100$ | 54 |

To reproduce the arithmetic, store a five-tuple for the coefficients of
$1,X,\ldots,X^4$, and subtract the final coefficient from all five
entries after each operation. Multiplication by $X$ is cyclic shift
followed by this normalization. For a coefficient vector $u$, put
$c_i=\sum_{j=0}^4 u_j u_{j-i}$ with indices modulo five. Its squared norm
is $c_0-c_1+(c_1-c_2)\varphi$. Nearly integral values therefore require
no rounding. For $A+B\varphi$, compare the signs of $2A+B$ and $B$,
and if they oppose, compare $(2A+B)^2$ with $5B^2$. In the search,
expand the four signed turns, ignore rejected rotations that fix the
site and deduplicate normalized vectors at discovery. The open target
test is $|4z-1|^2<16\varepsilon^2$. The three-letter clockwise witness
at tolerance $1/4$ is `aba`. Its squared error multiplied by 16 is
$305-188\varphi<1$.

I checked the inductive bound against the word metric. For the two
candidate orders implementing $s-u$, the intermediate points are
$x+s$ and $x-u$. If the first exceeds $a$, the second is at least
$-a$ since $s+u\le2a$. Reflection of the path gives the opposite direction.
Thus the Fibonacci recurrence bounds each exact level-$j$ step by
$22\varphi^j$. After the first scale $N$ with $t_N<\varepsilon$, summing
over the scales costs at most $22\varphi^{N+2}$. The preceding scale
has $\varepsilon\le t_{N-1}$, giving the constant
$22t_0\varphi^3=22(5-\sqrt5)\varphi=44\sqrt5$. Every constituent seed
word uses the same radius bound.
[Greedy construction](../../TDCSG/Walls/GoldenCostUpper.lean)

The wave proof uses $n=3k+1$, for which the Fibonacci number is odd.
The real-axis term has real part at most zero throughout the selected
ball, so the whole sum differs from its value at zero by at least one.
Inverses inherit the forward defect by evaluating it at the preimage.
The next scale multiplies by $\varphi^3$, giving the constant
$1/(80\pi^2\varphi^3)$ under $4\pi\varphi\varepsilon\le1$ even for the
closed target ball. Independently, the substitution $X\mapsto X^2$
conjugates $\varphi$ to $1-\varphi$. Each active turn changes the affine
translation in the conjugate coordinates by a vector of norm at most
two after a rotation. Thus its norm after $L$ letters is at most $2L$.
The norm of $4\operatorname{Re}z-1$ is odd since both real-coordinate
expressions have the form $2A-1+2B\varphi$ and its conjugate, with $A,B$
integers. It gives $1\le4|z-1/4|(8L+1)$ and precludes an exact hit.
For the open ball at $\varepsilon\le1/4$, $L\ge1$ and $8L+1\le9L$
give the sharper constant $1/36$.
[Wave bound](../../TDCSG/Walls/GoldenCostLower.lean) ·
[Algebraic bound](../../TDCSG/Walls/GoldenCostNorm.lean)

## Public checks

I added all five modules to the [wall umbrella](../../TDCSG/Walls.lean).
With Lean 4.36.0, `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed all 9,638 jobs. It reported the 20 existing unused-tactic warnings
from the order-eight and order-twelve critical radius files.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 orbit-engine checks with zero failures. PILean checked 16
animations with zero engine errors and zero label gaps below three pixels.

Eleven examples importing only `TDCSG` passed. They cover the least
length at the certified radius and at the necklace radius, both signs
of exact boundary seed displacements, the interval's opposite
endpoints using one word for all certified radii, and the wave estimate
with a closed tolerance test. They also exclude the empty word from
the open quarter-ball at equality, verify its equality in the norm
bound, exclude an exact hit at any radius, evaluate the odd wave at
$1/4$, and check `aba` at the certified radius through the public
cyclotomic checker.

```lean
import TDCSG

open TDCSG TDCSG.Five TDCSG.Supercritical
open scoped goldenRatio Real

example : ∃ m : ℕ, IsLeast (quarterLengths (√(24 - 11 * φ)) (1 / 100)) m ∧
    (1 / 36 : ℝ) ≤ (1 / 100 : ℝ) * m ∧ 1 / 100 * m ≤ 44 * √5 :=
  goldenCost_bounds le_rfl (by norm_num) (by norm_num)

example : ∃ m : ℕ, IsLeast (quarterLengths (necklaceRadius 5) (1 / 4)) m ∧
    (1 / 36 : ℝ) ≤ (1 / 4 : ℝ) * m ∧ 1 / 4 * m ≤ 44 * √5 :=
  goldenCost_necklace le_rfl (by norm_num) le_rfl

example (r : ℝ) : 0 ∉ quarterLengths r (1 / 4) := by
  rintro ⟨w, hw, he⟩
  rw [List.length_eq_zero_iff.mp hw] at he
  norm_num [applyWord, dist_eq_norm] at he
```

| Defining module | Theorem records | Definitions |
|---|---:|---:|
| `GoldenCost` | 4 | 1 |
| `GoldenCostLower` | 5 | 0 |
| `GoldenCostNorm` | 2 | 0 |
| `GoldenCostSeed` | 5 | 1 |
| `GoldenCostUpper` | 1 | 0 |

All 19 public declarations were matched by name and kind to a
leanexport 3.1.0 stream of 90,109,487 bytes. The stream contains
13,059 theorem names, 4,905 definitions, 621 inductive types, 696
constructors and 623 recursors. The inventory includes the generated
equations for `goldenCostStep`, `goldenMode` and `waveSum`. Each root
appears in `#print axioms`. The export and the printed dependencies
contain only `propext`, `Classical.choice` and `Quot.sound` as axioms.
`leanchecker --from-export` accepted the stream in the empty default
kernel. I found no proof placeholders, `native_decide` or new axioms.

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with its [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and below selector. Compare both theorems and definitions against the
printed names and the export's declaration kinds. Use `LEAN_NUM_THREADS=2`
for the full build and test commands.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.GoldenCost, `TDCSG.Walls.GoldenCostLower,
    `TDCSG.Walls.GoldenCostNorm, `TDCSG.Walls.GoldenCostSeed,
    `TDCSG.Walls.GoldenCostUpper].contains m
```

The exact seed words also give a circle return of angle $1/\varphi$.
Its two branches use 20 and 22 letters, so a suspension using physical
letter time must distinguish the two branch times. For planar cost,
a next test is to realize two independent golden step directions with
one radius margin on a common neighbourhood. The proved upper bound
covers the real interval.
[Seed circle return](walls-golden-seed.md#circle-return)
