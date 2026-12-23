# A nine-qubit memory on one fivefold orbit chart

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The support of [Shor's nine-qubit code](https://doi.org/10.1103/PhysRevA.52.R2493)
occurs in one chart of one two-disk orbit. Fix the order at five and
$r\ge N_5=2\sqrt{4-\sqrt5}$. There are nine distinct internal addresses
such that translating the entire list through the chart of the origin
produces each of the eight required binary rows. Each row occurs with
bounded gaps in the translation plane. Choosing the rows, assigning
amplitudes and implementing the decoder are additional operations.

The construction works at the endpoint $N_5$. Its relation to
[Li and Boyle's tiling codes](https://arxiv.org/abs/2311.13040)
is a question about which information survives local observation.
Here the quantum system is a **finite register**. No uniform state on
the space of all translates or assumption of Penrose matching enters
the proof.

![Eight ideal physical offsets and three examples of known erasures for the nine-qubit register.](../figures/tiling/one-chart.svg)

At radius three, the eight ideal offsets give all eight bit triples. The
register panel shows why losing a whole class and losing one site in
every class both fail, and counts correctable erasures by size.
[Lean figure generator and checks](../../scripts/plates/OneChartPlate.lean)

## Eight rows in one chart

For $n\ge1$ label $3n$ addresses by $(k,j)$ with $0\le k<3$ and
$0\le j<n$. For a triple $p$ put $y_p(k,j)=p_k$. Write $S_r$ for
chart zero of the physical orbit of zero, a set in the internal plane.
Use the [two projections](walls-star-model.md) $P,I$ of a weight-zero
label, with physical displacement $2P$ and internal displacement $I$.

**Theorem.** There is a fixed list of distinct addresses $u_{kj}$ such
that for each $p$ the shifts $v=I(b)$ satisfying the following conditions
are relatively dense. That means every sufficiently large ball contains
such a shift.

1. The label $b$ has weight zero. The physical point $-2P(b)$ belongs
   to the original orbit. For every internal point $u$, membership of
   $u-v$ in $S_r$ equals membership of $u$ in chart zero based at
   $-2P(b)$.
2. For every address, $u_{kj}-v\in S_r$ exactly when $p_k=1$.

[`Registered`, `registered` and `repeated`](../../TDCSG/Tiling/OneChart.lean)

*Proof.* The [window at this radius](walls-star-model.md) is the
closed union $K_r$ of the two disks. For an address $I(a)$ and a shift
$I(b)$, test $2P(a)-2P(b)\in K_r$. First design three ideal physical
projections
$$
 q_0=-(r+1),\qquad q_1=i(r-1),\qquad q_2=-i(r-1).
$$
Set $u=1+r/2$. The following offsets $x$ give the required bits for
$q_k-x\in K_r$. Signs in paired rows follow the displayed order.

| Bits | Physical offset $x$ |
|---|---|
| 000 | $r+3/4$ |
| 100 | $-r-3/4$ |
| 010, 001 | $1\pm i(r-1)$ |
| 110, 101 | $-u\pm ir/2$ |
| 011, 111 | $1,-1$ |

All tests have strict margins and $-x$ belongs to the open union.
For example, in row 000 the squared distance of the upper point to
its nearer center exceeds $r^2$ by
$(r-1/4)^2+(r-1)^2-r^2=(r-2)^2+3(r-2)/2+1/16$.
The [table proof](../../TDCSG/Tiling/OneChart.lean) uses $r>2$.

Choose $n$ different labels near each ideal projection in physical
coordinates. Simultaneous strict margins persist because the list of
tests is finite. The corresponding internal addresses are distinct.
For every triple an open set of offsets still works. The projection
theorem gives a relatively dense set of internal shifts with physical
projection in that open set. The [chart identity](../../TDCSG/Walls/OrbitRow.lean)
supplies the change of base on the same physical orbit.

**Two losses to distinguish.** First fix the addresses. Even if an
unavailable region $E$ in the internal plane is then specified, each
row can be located with every translated address outside $E$, provided
$E$ has arbitrarily large holes. Otherwise the finite list of addresses
and the bounded gaps between shifts would bound the holes of $E$.
[`support_outside`](../../TDCSG/Tiling/OneChart.lean) chooses the shifts
*after* $E$ is known. Once an encoded register has been prepared,
missing qubits require the separate recovery test below.

## The quantum register

For logical bit $i$ use the normalized column
$$
 V_n|i\rangle=\tfrac12\sum_{a,b\in\{0,1\}}
       |y_{(i\oplus a\oplus b,a,b)}\rangle .
$$
All eight rows occur across the two columns. Two copies give the
[six-site code](support-menu.md#six-sites-one-encoder) after reindexing.
With three copies the logical sum and difference, normalized by
$\sqrt2$, give the two Shor codewords
$(|000\rangle\pm|111\rangle)^{\otimes3}/(2\sqrt2)$.
See [`support_encode_iff` and `word_two`](../../TDCSG/Tiling/TripleCodeBasic.lean)
and [`shor_coeff`](../../TDCSG/Tiling/TripleCode.lean).
The chart readings specify the basis strings. The displayed
superposition is a choice of encoder.

**Known erasure theorem.** For any positive copy count, exact recovery
from the survivors is possible if and only if

- at least one of the three classes loses no copies, and
- every class retains at least one copy.

Indeed, a loss touching all three classes reveals the parity by reading
one copy from each. A loss of a whole class supports a simultaneous bit
flip acting as logical $X$. In the first case the lost states of the
logical basis inputs differ. In the second a logical cross term survives.
Conversely, an untouched class allows a bijection between the masks of
the two logical inputs preserving every lost bit. A survivor in each
class distinguishes every complete triple. These are precisely the
two tests for the [explicit decoder](../../TDCSG/Tiling/TripleCodeBasic.lean),
which restores all logical matrix units.

Thus $d(V_n)=\min(n,3)$. For $n=3$ the VC dimension of the selected
eight rows is three. No nontrivial isometric binary encoder confined
to these rows can improve the distance by changing its amplitudes.
This attains the [support bound](support-menu.md#how-many-patterns-does-a-quantum-memory-require)
on the selected family. The [upper bound of seven](two-disk-patterns.md)
for the entire window family leaves a separate optimization question.
[`logicalZ`, `logicalX`, `recoverable_encode_iff`, `distance_encode`
and `distance_le_three`](../../TDCSG/Tiling/TripleCode.lean)

At nine sites exactly $7^3-6^3=127$ of the $512$ known erasures are
correctable. Each class permits seven proper loss sets. Subtract those
in which all three loss sets are nonempty. Four lost sites can work,
for instance two from each of two classes. A complete class of three
already fails. The [kernel-checked count](../../scripts/tiling/TripleCode.lean)
also rules out every loss of five or more sites.

## What the geometry leaves undetermined

With at least two copies per bit, allowing all weight-zero module
translations of any distinct weight-zero list gives some reading outside
the support. The [proof](../../TDCSG/Tiling/OneChart.lean) distinguishes
two copies of the same bit. On the list realizing the eight rows,
even **registered shifts** give extra words. If two copies always
agreed, the registered shifts hitting the first copy would be closed
under reflections about both copy labels. Composing these reflections
would preserve a nonempty bounded set of physical projections by a
nonzero translation. The [independent proof](referee-report-chart-code.md)
uses the all-ones word to ensure a hit. It gives no frequency or
erasure guarantee for the extra word.

Forgetting address order can also identify distinct readings, as the
[six-site swap](../../scripts/tiling/OneChart.lean) shows.

The gap between the selected family and the full language matters.
The construction gives no intrinsic way to pick these shifts, no
disk implementation of the coherent gates and no separation between
orders from these eight rows. The [physical orbit comparison](physical-support.md)
distinguishes orders by asking for all copy counts at a fixed radius.
It uses physical differences in place of internal coordinates.
A periodic binary array with matched address count, registration and
access to translations remains a separate control.

## Reproduction

```sh
lake build TDCSG
lake env lean scripts/tiling/OneChart.lean
lake env lean scripts/tiling/TripleCode.lean
lake env lean --run scripts/plates/OneChartPlate.lean --check
```
