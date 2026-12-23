# Independent review of the single disk flag

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The experiment uses one chosen seed, successive clockwise left turns
and the strict right-membership bit. At every common radius $R>1$
and order $N\ge3$ there is such a seed whose bit has exact period
$N$ and one rise per period. The observer can construct all stride
matrices from that period, including strides whose maps collide.
At odd prime order their determinants give the coefficients of the
ordinary-limit functional equation. The same coefficients separate
the two pentagon laws once the additive offset is varied against
registered site labels. [Construction](physics-pulse.md)

## Placement and delay indexing

In the normalized coordinates the orbit is $-1+v e^{ia}e^{-2\pi i j/N}$
with signed real $v$. Its squared right distance is
$v^2+4-4v\cos(a-2\pi j/N)$. For $R\ne2$ start with $v=2-R$
and $a=0$. At the distinguished site the test is at equality. Every
other site has the strict opposite test to the one desired there,
because its cosine is less than one. Increase $|v|$ slightly at
fixed sign. The distinguished site enters the right disk below two
and leaves it above two. This also preserves $|v|<R$ by $R>1$.
At two, take $k=\lfloor N/2\rfloor$ and $a=(k-1)\pi/N$.
Then a positive $v$ can be chosen with
$$
 \max(0,\cos((k+1)\pi/N)) < v/4 < \min(1/2,\cos((k-1)\pi/N)).
$$
The strict accepted block is then $0,\ldots,k-1$. In all three
regimes each test has positive clearance and persists under a
sufficiently small seed perturbation. The argument uses no right
turn. At $R=1$ the left interior and right interior are disjoint.
[Placement theorem](../../TDCSG/Walls/MarkedMeanGeometry.lean)

For a rise at tick $a$ the column $j$ of $H_n$ is the coordinate
vector at row $a-nj$. In $H_1^{\mathsf T}H_n$ the column therefore
becomes the coordinate vector at $nj$. At stride zero every column
is the vector at zero. Reversing a record with exactly one rise and
one fall moves the pulse to its former falling edge, and the
stride-one reference again cancels the position. Any clock with
one pulse per period yields the same normalized matrices. The
geometry supplies the bit, and the choice of stride supplies the
multiplication rule. [Delay proof](../../TDCSG/Physics/PulseMatrix.lean)

With the raw block of width $k$, its frequency-$l$ coefficient is
a phase times $1+\zeta^l+\cdots+\zeta^{(k-1)l}$. Row reversal and
translation preserve invertibility. A nonzero $l$ gives a zero
exactly when the order of $\zeta^l$ divides $k$, so invertibility
is equivalent to $\gcd(N,k)=1$. For example $N=8$, $R=2$ gives
a width-four block and raw rank five, while its edge reference
has rank eight.

## Full signs and local signs

The characteristic map for a unit permutes all residues, including
zero. The Vandermonde product of all residue differences at an
odd prime $p$ transforms by that permutation sign. Multiplication
by $n$ also scales the product by $n^{p(p-1)/2}$, which equals
$n^{(p-1)/2}$ in $\mathbb F_p$. A nonunit makes two columns equal.
The odd prime case follows from Euler's criterion, including zero
by the collision. [Prime proof](../../TDCSG/Physics/PulsePrime.lean)

For the written extension at an odd prime power, partition residues
by reduction to the preceding power. On each fibre multiplication
induces an affine map on a prime number of labels. Its translation
has even sign. The block permutation contributes its lower-level sign
to an odd power, and the fibre signs contribute one additional
Legendre factor. For a $2^b$ clock with $b\ge2$, the lower-level
block permutation contributes a square. For an odd representative
$n$, the fibre transpositions have total parity
$\sum_{x=0}^{M-1}\lfloor nx/M\rfloor=(n-1)(M-1)/2$ with
$M=2^{b-1}$. This uses the fact that multiplication by $n$ permutes
the residues modulo $M$. Thus the sign is $(-1)^{(n-1)/2}$.
In the Chinese remainder product, each factor sign is raised to
the cardinality of the other factor. This gives the odd Jacobi
formula, the principal sign at $N\equiv2\pmod4$ and the modulo-four
sign at $4\mid N$, with zero at all nonunits. These match the
published formulation of Lerch's theorem. [Wang and Wu, Theorem 1.1](https://doi.org/10.1017/S000497271900073X)

Columns in the additive subgroup of order $d$ stay in that
subgroup even under a singular stride. Indexing them by $jN/d$
therefore gives multiplication by the same stride modulo $d$.
At eight the quotient by $x\sim-x$ has representatives
$0,1,2,3,4$. Reading one column per class and summing rows in
each output class gives each column total one, including the
singleton classes. The even stride identifies zero with four,
and an odd stride either swaps $1,3$ or fixes all classes. The
result gives $\chi_8$, and multiplying by the four-point sign gives
$\chi_{-8}$. At stride five in order eight the full and folded
determinants are $+1$ and $-1$ respectively. The conductor of a
product uses exactly the selected prime factors and the selected
power of two. In particular a stride can vanish on the full clock
and still act as a unit on the selected conductor. At order twelve,
stride three gives full determinant zero and order-four determinant
$-1$. [Subgroup and folding proofs](../../TDCSG/Physics/PulseSubgroup.lean)

## Registered measurements and analytic continuation

For the translated detector matrix $A_{aj}=D(a+j)$ at a prime,
the zero-offset correlation of a row with itself is $p-1$.
For a nonzero displacement $c$, the change of variables
$x\mapsto1+c/x$ gives a bijection from the nonzero residues to
the residues other than one. Squaring the unit character under
this change of variables gives off-diagonal correlation $-1$.
Hence $A^{\mathsf T} A=pI-\mathbf1\mathbf1^{\mathsf T}$, and the
known mass determines the sole missing constant mode. At five,
the even character has zero response to both unshifted laws
because each law sums to $2/5$ across a reflected pair. The two
laws are distinct, so the translated family distinguishes them.
These weights need a registered coordinate on the prepared
law. They can be read as differences of the probabilities of the
positive and negative labels, with zero-weight labels contributing
to neither. [Recovery and blind control](../../TDCSG/Physics/PulseRecovery.lean)

The source for the first pentagon law fixes the first Fourier mode
at $-i/10$. Rational masses would place it in $\mathbb Q(\zeta_5)$.
That would put $i$ in a field of degree four, whereas adjoining $i$
gives $\mathbb Q(\zeta_{20})$ of degree eight. Any uniform list
on the five specified sites has rational masses, and the inverse
would force its masses to be those of the tested law. The written
obstruction therefore covers lists with repetition as well as lists
of distinct sites. [Pentagon modes](../../TDCSG/Physics/BlindSpectrum.lean)

The nonzero gain and calibrated signed interpolation are inputs
to the spin observation. At real time a gain with
$(p-1)|\epsilon|\le1$ gives nonnegative site probabilities.
At lower imaginary time $-iu$, $u>0$, the finite negative-exponent
Fourier sum gives the Gauss factor $G_-/p$ and the inverse
character in the exponential kernel. The determinant character is
self-dual. Thus the power series has exactly the measured weights.
The translated series in `Single.path` uses the dual Fourier
coefficients before twisting by $-n$. A zero of the measured
stride weight cancels its residue at one, so a path starting in
$\Re s>1$ may meet one precisely when the sampled stride is
divisible by $p$. Otherwise every parameter value of the path must
avoid one. [Prime analytic readouts](../../TDCSG/Physics/Pulse.lean)

The analytic proof of the ordinary equation compares Mellin
integrals of the same finite cotangent reading. Finite ordinary
cutoffs converge on $\Re s>0$. In the common strip $0<\Re s<1$,
the paired rational expression gives the multiplier
$1/(2\cos(\pi s/2))$ at even parity or $-i/(2\sin(\pi s/2))$ at
odd parity. The Gauss sum phase convention is important for the
second formula. The [classical expression](https://dlmf.nist.gov/25.15.E5)
uses $G_+=\chi(-1)G_-$, which gives the same sign on conversion.
The direct inputs are the finite Gauss transform, the paired
cotangent expansion, and the beta integral with gamma reflection.
The separate entire statement uses the comparison with Mathlib's
analytic L-function. [Ordinary specialization](../../TDCSG/Physics/PulseOrdinary.lean) ·
[Cotangent partial fractions](https://dlmf.nist.gov/4.22.E3) ·
[Beta integral](https://dlmf.nist.gov/5.12.E1)

## Independent examples

I iterated the normalized complex rotation independently for every
order 3 through 100 at 11 radii, including $2\pm2^{-12}$ and $2$.
The 1,078 placements had strict margins and the expected bit
widths, and every shifted and reversed period still had one rise.
I formed the delay matrices from the bits, transposed and multiplied
them, and used exact integer elimination for 750 strides at orders
3 through 22. This checked the three radius regimes, zero stride,
composition, subgroup determinants, order-eight folding and
raw reference singularity. A separate permutation cycle count
matched the full sign formulas at all 12,877 strides of orders
3 through 160. Exact rational laws verified the translated inverse
at nine primes from 3 to 61.

For four prime signs, both primitive eight-point signs, and the
product of the three- and eight-point signs I compared independent
finite Fourier, cotangent and exponential readings at
$u=0.07,0.35,1,3.6,17$. The maximum discrepancy was below
$5\cdot10^{-15}$. For $s=0.41+0.24i,0.57+0.38i,0.672-0.41i$
I integrated the exponential reading on the logarithmic variable
$\log u$ with spacing $1/32$ from $-95$ to $7$. For comparison I
evaluated each Dirichlet sum with 24 complete periods followed by
the Euler–Maclaurin residue tails through the $B_{10}$ term, and
computed gamma by logarithmic quadrature. Both Mellin evaluations
agreed to $3\cdot10^{-15}$ in these floating-point controls.

For the plotted sevenfold seed at $R=2$, I recomputed right distances
of approximately $2.754,1.584,0.500,1.584,2.754,3.414,3.414$.
The rendered 1,400-by-776 SVG has legible ticks and distinguishes
the one rise from the three accepted sites. Its three highlighted
grid cells match row two of column six in $H_1$, row two of column
two in $H_3$, and row six of column two in $P_3$. The last grid
and sign row agree with the six-cycle on the nonzero residues. At
equal orders seven, radii $1.5$ and $2$ lie on opposite sides of
the first infinite-orbit threshold by the certified bounds and give
the same stride table. The rounded turn-rate checks concern a finite
record with angular drift. Exact periodicity in the proof uses the
nominal hard rotation. [Plate and replay](../figures/physics/README.md#18-one-edge-and-the-multiplication-table) ·
[Sevenfold radius bounds](seven-frontier.md)

## Replay and dependencies

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s/\//./g')
caffeinate -i lake test
caffeinate -i lake env lean --run scripts/physics/Pulse.lean --check
```

The library and all 23 examples built in 11,282 jobs. The 20 unused
tactic warnings came from `CriticalRadius/Eight` and
`CriticalRadius/Twelve`. The test suite passed 4,654 self-tests and
checked all 16 animations, with no labels closer than three pixels.
The script reproduced the saved plate byte for byte. There are no
proof placeholders, native decision shortcuts or extra axioms in
the seven new modules or the experiment.

Fresh clients imported `TDCSG`, `TDCSG.Physics` and
`TDCSG.Physics.Pulse` separately. Each compiled checks for the
three order-eight sign readouts at radius two, the zero stride and
reversed observation at five, and the odd ordinary equation at
three. Each import also passed `#check` and `#print axioms` for
every public root, including generated equations and congruence
lemmas. The only printed axioms were `propext`, `Classical.choice`
and `Quot.sound`.

Use the [empty-environment recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with [all declaration kinds](referee-report-walls-star.md#reproducing-the-replay)
and this selector.

```lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Physics.Pulse"
```

| Module suffix | Theorems | Definitions |
| --- | ---: | ---: |
| `Pulse` | 4 | 0 |
| `PulseMatrix` | 12 | 3 |
| `PulseOrdinary` | 4 | 0 |
| `PulsePrime` | 4 | 0 |
| `PulseRecord` | 6 | 3 |
| `PulseRecovery` | 6 | 1 |
| `PulseSubgroup` | 9 | 4 |
| Total | 45 | 11 |

The default Lean 4.36.0 kernel accepted the 431,715,280-byte
export from an empty environment. All 56 public roots matched
their exported declaration kind. The export contains 47,457
theorems, 11,500 definitions, 1,049 inductive types, 1,151
constructors, 1,051 recursors and two opaque declarations.

For the direct dependency check use only the ordinary roots.

```sh
p=TDCSG.Physics.Pulse.Single
d=$(mktemp -d .lake/ordinary-pulse.XXXXXXXX)
caffeinate -i lake env leanexport TDCSG.Physics.PulseOrdinary -- \
  "$p.ordinary_limit" "$p.equation_ordinary" > "$d/ordinary.ndjson"
caffeinate -i lake env leanchecker --from-export "$d/ordinary.ndjson"
```

The 365,328,928-byte export passed with 41,967 distinct theorems.
Its decoded functional equation dependencies are the direct even
and odd ordinary results. The proof graph contains no Jacobi theta,
Hurwitz or Riemann zeta, abstract functional equation, or Mathlib
Dirichlet L-function declarations. Both exports used only the
three printed axioms. I checked the changed internal links and
anchors, all eleven role files, and the unchanged portable goal.
