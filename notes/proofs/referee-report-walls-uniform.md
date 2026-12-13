# Referee report on joint recovery and finite tests

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [joint recovery theorem](../walls.md#14-erasing-an-address-and-applying-an-unknown-disk-word)
has sharp range $0<r<S$ for the three-register code, where
$S=2\sqrt{4-\sqrt5}$. Finite error families admit point codes at every
positive radius. At fivefold order, uniformly small diameter at sufficiently
large word budgets holds exactly at $r\ge S$.
[Finite families](../walls.md#15-codes-for-finite-families-of-errors) ·
[Fixed-point tests](../walls.md#16-a-uniform-finite-set-of-fixed-point-tests)

## Proof checks

1. **Joint errors.** The change from erased address and logical symbol
   $(i,j)$ to surviving pair $(i+j,i+2j)$ is invertible modulo five.
   Hence a collision between errored points requires both indices to
   agree and the two word syndromes to match. The factor $1/5$ in the
   overlap is the squared conditional amplitude. For the output with
   address-dependent words, tracing each term over the disk syndrome
   restores its original conditional matrix. The finite set of used
   syndromes justifies interchanging the two traces. Unfolding uses a
   valid chart on each tiling side, with disjoint physical copies.
   Restriction to a single address gives the upper bound. The argument
   for weighted one-site conditional states first compares with the
   identity, which forces all squared amplitudes to equal the same
   nonzero constant. Conditional basis superpositions with several
   support sites are outside this obstruction. [Joint proof](walls-joint.md)
2. **Finite errors.** At each stage take a subball where the generator
   or inverse is the identity or a rotation. Pullbacks by isometries
   stay open balls. To make two error images disjoint, choose a centre
   where their images differ and a radius at most half that separation.
   The balls are open, so equality in the last bound is allowed.
   Agreement throughout the ball and disjointness of images each
   persist under refinement. Induction over finitely many pairs yields
   one ball. The proof accommodates unequal orders and radii for
   finite families of permutations. Its word-ball formulation uses
   equal orders and radii and counts both generators and their inverses.
   [Finite-error proof](walls-finite-errors.md)
3. **Uniform access.** On an ultrafilter, eventual branches are
   identified by a limiting point and a rotation factor. If the open
   union outside a prescribed finite set cannot be reached, a change
   of disk has a limiting position in that set or on the intersection
   of the two circles. The finite list of rotation cycles from these
   positions and the original limit traps the realized branches. All
   finitely many branch conditions then hold simultaneously at some
   actual input. Since the turns permute a finite forward-invariant
   set, that input has finite orbit. The converse finite-access test
   takes the whole finite orbit as its forbidden set.
   [Access proof](walls-uniform-access.md#reaching-an-open-limit)
4. **Separation and diameter.** After moving a varying coordinate to
   a strict interior limit, use a pure translation to separate distinct
   limits and realize its affine action by a strict word. Convergence
   and the condition of avoiding the first limit eliminate centre
   coincidences at each step. Conjugated tests enforce the same move
   status at both inputs. When both coordinates are eventually
   constant on an ultrafilter, injectivity of stabilizers applies.
   Indexing counterexamples by finite sets of tests makes agreement
   eventual for each individual test. To bound code diameter, use
   tolerance $\varepsilon/2$ before taking the supremum and compare
   each test with the identity in the code equations. The two-site
   common-syndrome construction supplies the converse with a fixed
   positive diameter. The proof gives existence of a sufficient
   budget and applies to every alphabet size.
   [Strict separation](walls-uniform-separation.md) ·
   [Diameter proof](walls-uniform-access.md#from-limits-to-a-finite-test-family)

## Independent arithmetic

I represented $\mathbb Q(\zeta)$ using cyclic coefficients and the
relation $1+\zeta+\cdots+\zeta^4=0$. Distances squared lie in
$\mathbb Q(\sqrt5)$ and were compared by integer arithmetic.

- At $r=2$, I used $P_i=p+(i+1)/5000$ for $0\le i<25$, where
  $p=\zeta-\zeta^2+\zeta^3-\zeta^4$. Directly unfolding at the five
  address centres gave 125 distinct sites and restored every input
  label on folding. Closing the ordered tuple of sites under the four
  letters gave 40 tuples. The errored outputs had exactly 1,000
  distinct coordinates indexed by label and reference syndrome, using
  $P_0$ as the reference. For three choices of address-dependent
  permutations, including repeated syndromes, I built the output and
  traced it directly for all 25 matrix units. The decoded entries were
  exact after scaling by five. A further check used two distinct
  amplitude vectors with complex coefficients.
- At $r=S$, I used the centre
  $z=1/5+(\zeta-\zeta^4)/10$ and enumerated all 341 words of length
  at most four. At every test the distance from the branch boundary
  exceeded $1/10000$. The 55 different affine images of the centre
  were pairwise more than $2/10000$ apart. Images sharing a centre
  had identical affine formulas. This certifies the open subball of
  radius $1/10000$ for this budget.
- With the same $z$ and $y=z+1/2$, the unrestricted word
  $babb a^{-1}$ in temporal order used only strict tests at $z$ and
  sent $y$ outside $D_S$. I checked ten paired approaches obtained
  by adding $j/10000$ to both points for $1\le j\le10$. The conjugated
  fixed-point test for the last letter distinguished each pair.
  At the necklace contact $-3-2\zeta^2$, the right turn moves the
  contact and fixes points approaching it radially from outside the
  right disk. This directly exhibits the boundary jump handled by
  the branch argument.

## Formal verification

The compiled [umbrella](../../TDCSG/Walls.lean) exposes all seven new
modules. I also rechecked the changed `FoldStabilizer` module, which
now exports the density of unrestricted translations. The pinned
Lean 4.36.0 build passed 9,276 jobs with the 20 existing unused-tactic
warnings in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
The reviewed modules emitted no warnings.

| Defining modules | Public theorem records |
| --- | ---: |
| `JointNoise`, `JointGeometry` | 25 |
| `FiniteErrors`, `FiniteErrorsGeometry` | 17 |
| `UniformSeparation`, `UniformAccess`, `UniformAccessSeparation` | 13 |
| `FoldStabilizer` | 2 |
| Total | 57 |

I selected by defining module, including generated public records.
All 57 theorem names matched the `#print axioms` output and occurred
among 24,116 distinct theorem names in the export. Both checks found
exactly `propext`, `Classical.choice` and `Quot.sound`. With `leanexport`
format 3.1.0, `leanchecker --from-export` accepted these roots and
their dependencies from an empty default kernel environment.

Fourteen fresh examples using only `import TDCSG` checked physical
existence at radius $1/10$, failure of the joint equations at equality,
off-diagonal recovery under address-dependent errors, label injectivity,
the continuum code for unequal orders and radii, a 64-site code at
equality for length six, coverage of finite permutation families by
word balls, the temporal order of words, finite tests and open access
at equality, filter distance convergence, diameter bounds for a
countable alphabet and a two-site obstruction to uniform collapse
below the threshold.

`lake test` passed 4,654 checks. PILean checked 16 animations with
no engine errors and no label pair closer than three pixels. This run
used the project test driver and did not render the browser site.

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
with the following module selector in `WallsRoots.lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.JointNoise, `TDCSG.Walls.JointGeometry,
    `TDCSG.Walls.FiniteErrors, `TDCSG.Walls.FiniteErrorsGeometry,
    `TDCSG.Walls.UniformSeparation, `TDCSG.Walls.UniformAccess,
    `TDCSG.Walls.UniformAccessSeparation, `TDCSG.Walls.FoldStabilizer].contains m
```

The [physics kernel report](referee-report-physics-kernel.md#reproducing-the-replay)
gives the decoder for the same export format. Use counts of 57 roots
and 24,116 distinct theorem names for this export.
