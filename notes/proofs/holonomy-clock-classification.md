# The five arithmetic clocks at every grid size

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Independent review](referee-report-triangle-clock.md)

Take a real sequence $c$ on the nonnegative integers with $c(1)=1$,
$c(n+q)=-c(n)$ and
$c(n)\ge0$ for $0\le n<q$, where $q\ge2$. Its period is $N=2q$,
possibly nonminimal. **Complete multiplication allows exactly five
tables. Coprime multiplication on the even grids with vanishing even
entries and the reciprocal sine equation also allows exactly five.
The two lists differ only at six bins.**
There is no size bound in either Lean theorem.

Write $R_q$ for the table equal to one on lower-half units modulo
$2q$, minus one on upper-half units and zero on nonunits. A unit
means a residue coprime to the modulus. Write $L_q(s)$ for the
Dirichlet series of $R_q$ continued from $\Re s>1$. For the
reciprocal rows, the weights below are relative masses of reflected
cut pairs, with a midpoint listed once.

| Bins $q$ | Period | Complete clock | Reciprocal cuts and weights | Reciprocal Dirichlet series |
|---:|---:|---|---|---|
| 2 | 4 | $R_2$ | $1$ with weight $1$ | $L_2(s)$ |
| 4 | 8 | $R_4$ | $1$ with weight $1$ | $L_4(s)$ |
| 6 | 12 | $R_6$ | $1,3$ with weights $1,(\sqrt3-1)/2$ | $(1+\sqrt3\,3^{-s})L_2(s)$ |
| 10 | 20 | $R_{10}$ | $1,3$ with weights $1,1$ | $L_{10}(s)$ |
| 12 | 24 | $R_{12}$ | $1,5$ with weights $1,1$ | $L_{12}(s)$ |

The four common rows are primitive Dirichlet characters of conductors
$4,8,20,24$. Their identification with the usual quadratic characters
of discriminants $-4,-8,-20,-24$ and the prior classification of the
unit subgroups via Fermat curves are discussed in the
[return clock guide](physics-return-clock.md#fermat-cm-comparison).
The proof here uses elementary integer witnesses.

## The obstruction on units

Assume first that $q=2m$. If $c$ multiplies on coprime integer pairs,
then $c(ij)=c(i)c(j)$ for every unit $i$ and every $j$. Replace $j$
by an integer congruent to $j$ modulo $N$ and to $1$ modulo $i$.
The Chinese remainder theorem gives this lift. In particular the
integer representatives of a witness need not be coprime to each other.

Even multiplication just on pairs of units suffices for the size test.
Extend the restriction by zero. This is a completely multiplicative
table because a product is a unit precisely when both factors are.
Translation by $q$ preserves coprimality with $2q$ since $q$ is even.
On units the values are real roots of unity, so the sign assumptions
force $R_q$. Thus the lower-half units must be closed under products.

For $m>6$ the following choices violate closure. In the general
construction $x=m-k$, $y\equiv3\pmod4$ and $0<ky<m$. Then
$xy\equiv3m-ky\pmod{4m}$, strictly in the upper half.

* If $m=2h$, take $k=1$. According as $h\equiv0,1,2,3\pmod4$,
  take $y=h-1,h+2,h+1,h-4$ respectively. Here $h\ge4$ and
  $h\ge7$ in the last case. Both $x,y$ are odd. The distance
  of $y$ from $h$ divides four, so $y$ is coprime to $h$.
* If $m$ is odd, take $k=2$. For $3\nmid m$, use $y=3$.
  If $m=3h$ and $h\equiv1\pmod4$ with $h\ge5$, use one of
  $h\pm2$ avoiding multiples of three. For $h\equiv3\pmod4$
  with $h\ge11$, use $h\pm4$ in the same way. The pair differs
  by four or eight, so the choices cannot both fail. For $m=9$
  use $5\cdot5=25$, and for $m=21$ use $5\cdot11=55$.

The only additional exclusion is $m=4$ by $3\cdot3=9$.
The five remaining values $m=1,2,3,5,6$ work by the exact integer
multiplication tables. Under complete multiplication evenness of $q$
and vanishing on all nonunits follow from the
[positive table theorem](../../TDCSG/Physics/ReturnClockMixtures.lean).
The five corresponding cut numerators have precisely the $R_q$ rows.

**Odd half-periods.** Coprime multiplication alone does not imply
evenness. For odd $q\ge5$, $x=q-2$ is a unit with
$x^2=q+4+((q-5)/2)\,2q$. Its nonzero real value would satisfy
$c(x)^2=-c(4)\le0$. At $q=3$ the single-cut period
$(0,1,1,0,-1,-1)$ indexed from zero really does multiply on coprime
pairs. At least one argument is odd, and the resulting finite table
checks directly. The pair $2,2$ defeats complete multiplication.
This example lies outside the even-grid sine criterion.

## What the sine equation supplies

Set $q=2r$, require $c(2n)=0$ and let $b_j=c(2j+1)$.
The finite condition is
$$
 \sum_{j=0}^{r-1} b_j\sin\frac{(2i+1)(2j+1)\pi}{2r}
      =\sqrt r\, b_i\qquad(0\le i<r).
$$
On this class the following conditions are equivalent in Lean.

1. The sequence multiplies on pairs of units.
2. It multiplies on all coprime integer pairs.
3. It is one of the five reciprocal rows above.
4. The matrix with rows indexed by units and columns by all residues,
   with entries $c(un)$, has rank one.
5. Its Dirichlet series on $\Re s>1$ equals a finite ordinary
   Dirichlet polynomial times one Dirichlet character series.
   The modulus and polynomial support are unrestricted.

At ten bins the equation at frequency five forces $c(5)=0$.
At twelve bins frequency three and reflection force $c(3)=c(9)=0$.
At two and four bins there are no odd nonunits in the lower half.
For sufficiency at ten and twelve bins, reflection reduces the
sine test to three rows. The nonzero sums use
$$
 2(\sin(\pi/10)+\sin(3\pi/10))=\sqrt5,\qquad
 2(\sin(\pi/12)+\sin(5\pi/12))=\sqrt6.
$$
At six bins the equation instead forces $b=(1,\sqrt3-1,1)$.
This row multiplies on coprime pairs but $c(9)<0<c(3)^2$.
Allowing all residues as matrix rows therefore leaves exactly the
four common primitive cases. The equivalence with the product
criterion uses the [phase sector theorem](physics-phase-sector.md),
including uniqueness of Dirichlet coefficients on the initial half-plane.

For an arbitrary probability measure on the closed interval,
`finite_arithmetic_test` first tests grid support and then compares
the recovered lower odd entries divided by the first against the
five templates. Only $r$ equally spaced positive raw readings and
known mass one enter. The support polynomial has $r$ factors.
The recurrence at index zero therefore uses data at indices
$0,\ldots,r$ by `decode_congr` and `length_nodes`. Recovering a mass
removes the corresponding roots before the same recurrence. This works at every $L,h>0$ for the finite
criterion. A nonzero nonnegative sine solution has positive first
entry, so the division is legitimate on every accepted law. The
[grid guide](holonomy-reciprocal-grid.md) gives the written Fourier
argument identifying the criterion with weighted reciprocity at
$L=\pi\sqrt r$. The analytic identification and the passage from
disk returns to a chosen clock are separate from the formal test.

## The exceptional factor

In the ordinary variable $|v|<1$ the six-bin sum is
$$
 \frac{v+(\sqrt3-1)v^3+v^5}{1+v^6}.
$$
The midpoint contributes twice its folded mass. The complete clock
at the same size omits that monomial entirely. Write $a=R_2$. The
reciprocal coefficient formula is
$$
 c(n)=a(n)+\mathbf1_{3\mid n}\sqrt3\,a(n/3).
$$
The shifted series gives the factor $1+\sqrt3\,3^{-s}$. Both
periodic tables have mean zero, so the identity extends to the whole
plane, including one. The factor vanishes exactly at
$1/2+(2k+1)\pi i/\log3$, $k\in\mathbb Z$. This identifies a
contribution to the zero set, without asserting disjointness from
the character zeros.

A separate comparison with Mathlib proves that the five reciprocal
series are nonzero on **$\Re s\ge1$**, including the boundary.
The converse implication from zero-freeness on $\Re s>1$ to
the product criterion still uses the external Saias–Weingartner
theorem as explained in [the grid guide](holonomy-reciprocal-grid.md#5-when-does-the-periodic-series-have-an-euler-product).
No zero-density theorem or critical-strip conclusion for a primitive
character enters the finite classification.

## Lean entry points

The public import `TDCSG.Continuation` includes all rows through Main.
Import `TDCSG.Continuation.ClockClassificationComparison` separately
for the Mathlib comparison and nonvanishing theorem.
All declarations below are in `TDCSG.Continuation.ReciprocalGrid`.

| Module | Main declarations |
|---|---|
| [Size](../../TDCSG/Continuation/ClockClassificationSize.lean) | `lowerUnit_witness`, `lowerUnit_size`, `UnitMul.size`, `CoprimeMul.size`, `three_coprime` |
| [Rows](../../TDCSG/Continuation/ClockClassificationRows.lean) | `row_eq_cuts`, `complete_iff`, `PrimitiveSize.witness` |
| [Sine](../../TDCSG/Continuation/ClockClassificationSine.lean) | `PrimitiveSize.fixed` |
| [Tables](../../TDCSG/Continuation/ClockClassificationTables.lean) | `reciprocal_units_iff`, `reciprocal_coprime_iff`, `reciprocal_complete_iff` |
| [Data](../../TDCSG/Continuation/ClockClassificationData.lean) | `normalized_iff`, `coeff_occupied`, `matches_iff`, `finite_arithmetic_test` |
| [Phase](../../TDCSG/Continuation/ClockClassificationPhase.lean) | `ReciprocalTable.phase_iff`, `ReciprocalTable.table_iff`, `ReciprocalTable.product_iff`, `PrimitiveSize.isPrimitive` |
| [Series](../../TDCSG/Continuation/ClockClassificationSeries.lean) | `PrimitiveSize.hasSum`, `hasSum_twelve`, `ReciprocalTable.analytic`, `twelve_extension` |
| [Main](../../TDCSG/Continuation/ClockClassification.lean) | `correction_zero_iff`, `twelve_zero` |
| [Comparison](../../TDCSG/Continuation/ClockClassificationComparison.lean) | `PrimitiveSize.extension_eq`, `ReciprocalTable.extension_ne_zero` |

Run the [controls and axiom checks](../../scripts/continuation/ClockClassification.lean)
from the repository root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build \
  TDCSG.Continuation.ClockClassification TDCSG.Continuation.ClockClassificationComparison
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/continuation/ClockClassification.lean
```

A next test is to quantify separation from these five tables when the
raw measurements have bounded error. Exact rank and equality of
recovered coefficients alone give no uniform tolerance estimate.
