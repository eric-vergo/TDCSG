# Referee report on invariant measures and fivefold modes

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The interior fivefold disk action on its closed disk union $D_r$ has
unique invariant probability and is ergodic for normalized area exactly
at $r\ge S=2\sqrt{4-\sqrt5}$, among positive radii. At every positive
radius, continuous mean-zero Fibonacci modes violate any proposed
Poincaré inequality for the two turn generators. This gives an ergodic
action without a spectral gap at and above $S$.
[Invariant measures](../walls.md#17-unique-invariant-probability-and-ergodicity) ·
[Almost invariant waves](../walls.md#18-almost-invariant-waves-and-the-spectral-gap)

## Proof checks

1. **Transport.** A disk turn uses the rotation on the closed disk and
   the identity on the Borel complement. The rotation preserves the
   disk, which justifies the preimage calculation at the test circle
   as well as in the interior. The arguments for area preservation and
   restriction to the invariant union allow unequal rotation orders and
   radii. For local translation transport at fivefold order, the endpoint
   theorem works on the closed union at equality and gives a word for
   each point. Choosing the first such word in a countable enumeration
   gives a Borel partition by measurable equality of the two maps. The
   image pieces are Borel by inverse measurability and disjoint by
   injectivity of translation. This argument allows infinite invariant
   measures. [Transport proof](walls-measure-transport.md#from-moving-a-point-to-moving-a-borel-set)
2. **Local area and the boundary.** Compact inner approximations of a
   Borel source stay inside the open target approximation when the
   translation is perturbed sufficiently little. This is the step using
   density, and it applies to an arbitrary open subset. Applying the
   resulting inequality in both directions gives equality. The shear
   $(x,t)\mapsto(x,x+t)$ preserves $\mu\times\lambda$, so integrating
   masses of translated intersections gives $\mu(A)\lambda(B)=\mu(B)\lambda(A)$.
   On the compact disk union, a dense-family translation moves a
   relative neighbourhood of each boundary point into the open union.
   Its planar area is zero, hence so is its $\mu$-mass by the comparison
   formula and positivity of the open union's area. The finite cover
   then rules out boundary mass. Both positivity and finiteness justify
   dividing by the area of the disk union. [Local uniqueness proof](walls-local-haar.md)
3. **Sharpness.** Restricting and normalizing preserves invariance under
   a set equality up to measure zero separately for each group element.
   Above and at $S$, conditioning on a positive-measure invariant set
   gives the same probability, so the set is conull. Below $S$ the
   continuous stable readout takes each value of a nontrivial interval
   along a segment in the open left disk. Preimages of strict intervals
   between successive sublevel cutoffs have positive area. They prove
   nonergodicity and give an injective family of absolutely continuous
   invariant probabilities. The thresholds apply to probabilities
   carried by the union and ergodicity of the group action.
   [Probability and ergodicity proof](walls-measure-transport.md#why-the-threshold-is-sharp)
4. **Modes and energy.** The real parts of the fifth-root directions are
   $1$, $(\varphi-1)/2$ and $-\varphi/2$, with the latter two occurring
   twice apiece. Multiplying by $2F_n$ gives signed errors $-\psi^n$
   and $\psi^n$ from the integer approximations for the latter two,
   where $\psi=1-\varphi$. The origin rotation permutes the five waves.
   Each centre translation contributes at most $10\pi|\psi|^n$, and
   the bound for the turn holds on both branches at every radius. In
   the Riemann–Lebesgue step the Fourier frequency is $-k_n\overline a$
   for the phase $\operatorname{Re}(k_naz)$. The 20 off-diagonal
   frequencies in the square diverge in norm. Subtracting the area mean
   leaves every pointwise defect unchanged and changes the squared
   integral by $-\lvert\int_{D_r}W_n\,d\lambda\rvert^2/\lambda(D_r)$,
   which tends to zero. The integrals of squared defects are finite
   and vanish in the limit. The centred squared norm tends to
   $5\lambda(D_r)>0$, proving the strict violation for every real $C$.
   [Wave integrals](walls-wave-integrals.md) · [Mode proof](walls-golden-modes.md)

## Independent numerical check

I integrated the complex phases by first doing the vertical integral
exactly. The right half of the union has cross-sections $|y|\le Y(x)$
with $Y(x)=\sqrt{r^2-(x-1)^2}$ for $\max(0,1-r)\le x\le1+r$.
Reflection in both axes gives the integral of a wave with parameter $a$
as the integral of
$4Y(x)\cos(2\pi\operatorname{Re}(a)x)\operatorname{sinc}(2\pi\operatorname{Im}(a)Y(x))$
over this interval, with $\operatorname{sinc}(u)=\sin(u)/u$ and value
one at zero. I integrated the modes and all 25 pair terms using
$x=1+r\sin(t)$ and composite Simpson quadrature.

For the right turn, the difference is supported on its disk. With
$q_j=\exp(2\pi i k_n\operatorname{Re}(\zeta^j))$, translating that disk
to zero gives wave coefficients $q_{j+1}-q_j$ for the defect, with
indices modulo five. I integrated its squared modulus by the same
one-dimensional method on a round disk, rotating each pair frequency
to the real axis. Reflection $z\mapsto-z$ swaps the left and right
turns and conjugates the waves, so the squared integrals agree. In the
table, the squared mode norm and the root mean square defect use
normalized area. The pointwise bound is $20\pi|\psi|^n$.

| Radius | $n$ | Centred squared norm | RMS defect per turn | Pointwise bound |
| --- | ---: | ---: | ---: | ---: |
| $1/2$ | 5 | 4.964947 | 1.214582 | 5.665545 |
| $1/2$ | 9 | 4.996135 | 0.184683 | 0.826592 |
| $1/2$ | 13 | 4.999826 | 0.026966 | 0.120598 |
| $S$ | 5 | 5.002915 | 1.412542 | 5.665545 |
| $S$ | 9 | 5.000293 | 0.215544 | 0.826592 |
| $S$ | 13 | 5.000008 | 0.031478 | 0.120598 |
| $3$ | 5 | 5.003026 | 1.437892 | 5.665545 |
| $3$ | 9 | 4.999728 | 0.219422 | 0.826592 |
| $3$ | 13 | 5.000013 | 0.032043 | 0.120598 |

Doubling the number of panels from 16,384 to 32,768 changed each reported
quantity by less than $7\cdot10^{-10}$ before rounding. The table is a
floating-point illustration of the norm limit and shrinking defects.

## Formal verification

The public [umbrella](../../TDCSG/Walls.lean) exposes the ten modules
below. The pinned Lean 4.36.0 build of `TDCSG` completed 9,312 jobs and
reported 20 existing unused-tactic warnings from
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`. The reviewed
modules built without warnings.

| Defining modules | Public theorems | Public definitions |
| --- | ---: | ---: |
| `MeasureTransport`, `MeasureTransportProbability` | 20 | 3 |
| `LocalHaar`, `LocalHaarBoundary`, `LocalHaarFive` | 9 | 0 |
| `PlaneWave`, `WaveIntegrals` | 8 | 2 |
| `GoldenModes`, `GoldenModesEnergy`, `GoldenModesGap` | 19 | 3 |
| Total | 56 | 8 |

All 64 names matched `#print axioms` and the declarations in the
`leanexport` 3.1.0 stream. The stream contained 35,545 distinct
theorems and 9,562 distinct definitions. Both axiom checks found
exactly `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker --from-export` accepted all roots and dependencies in
an empty default kernel environment.

Fourteen fresh examples using only `import TDCSG` checked area invariance
for unequal orders and radii, translation transport at the explicit
radical radius, finite invariant measure classification, zero boundary
mass, uniqueness and ergodicity at equality, nonergodicity and the
probability family at radius two, the frequency $k_{13}=466$, pointwise
and uniform generator bounds, centred norm and defect limits at equality,
and a strict Poincaré counterexample at radius three. Verification for
this batch covered the public build, examples, axiom audit and kernel
replay. [Previous project test run](referee-report-walls-uniform.md#formal-verification)

## Reproducing the replay

Use the [wall replay recipe](referee-report-walls-orbit.md#reproducing-the-replay)
with this selector in `WallsRoots.lean`.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.MeasureTransport, `TDCSG.Walls.MeasureTransportProbability,
    `TDCSG.Walls.LocalHaar, `TDCSG.Walls.LocalHaarBoundary, `TDCSG.Walls.LocalHaarFive,
    `TDCSG.Walls.PlaneWave, `TDCSG.Walls.WaveIntegrals,
    `TDCSG.Walls.GoldenModes, `TDCSG.Walls.GoldenModesEnergy,
    `TDCSG.Walls.GoldenModesGap].contains m
```

To include definitions, remove the initial `.thmInfo` filter and emit the
root with its kind after checking the defining module and visibility.
The shell commands in the recipe still extract the third field.

```lean
      if selected m then
        match ci with
        | .thmInfo _ => IO.println s!"ROOT {m} {n} THM"
        | .defnInfo _ => IO.println s!"ROOT {m} {n} DEF"
        | _ => IO.println s!"OTHER {m} {n}"
```

In the [export decoder](referee-report-physics-kernel.md#reproducing-the-replay),
read the `def` records alongside the theorem and axiom records. Use each
root's recorded kind to check it against the corresponding exported names.
The expected counts are 56 theorem roots and eight definition roots,
among 35,545 theorem and 9,562 definition names in the export.
