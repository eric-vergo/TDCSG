# When a signed detector needs a seventeenth entry

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**One extra copy of one fixed edge suffices when the weights cancel.**
Use the same matrix $Q_w=aP_R+bP_C+cP_D$ at every edge on both tables,
with rational weights $w=(a,b,c)$. The
[shared-index moment](physics-torsion-graph.md) sums over all assignments,
allowing equal cells, independent replicas and repeated edges. Count the
matrix factors in this product. Use any common positive replica count.

| Weights | Minimum to distinguish $C_{49}$ and $C_7^2$ | Lean |
| --- | --- | --- |
| $abc=0$ | Every graph ties | `missing_gap` |
| $abc\ne0$, $a+b+c\ne0$ | 16 | `TorsionGraph.blend_sixteen`, `wiring_iff` |
| $abc\ne0$, $a+b+c=0$ | 17 | `seventeen`, `sharp_seventeen` |

The [classification](../../TDCSG/Physics/TorsionSigned.lean) uses
`TDCSG.Physics.TorsionSigned`. Write $\Delta_G(w)$ for the normalized
reading on the product table minus that on the cyclic table.
Theorem `gap_unit` removes any positive replication.

## Why all sixteen-entry moments vanish at zero total

In the expansion over independent colour choices, any colouring with a
nonzero gap needs at least five factors of each colour. To see this, put
the chosen partition last in `DoublingMinor.rank_witness`. A minor of order
$r$ satisfies $7\le\binom r{\lfloor r/2\rfloor}$, hence $r\ge5$. Its
order is at most the support size minus the number of surviving blocks
of the chosen colour. The forest bound charges this difference to edges
of that colour. Thus [shape](../../TDCSG/Physics/TorsionSignedColour.lean)
gives counts $6,5,5$ up to order.

Cycling the colours preserves the coloured reading by changing each cell
$(r,c)$ to $(-r+c,-r)$ and keeping its replica. The three rotated weights
of a contributing colouring therefore sum to $(abc)^5(a+b+c)$. Averaging
gives [factor](../../TDCSG/Physics/TorsionSignedMoment.lean),
$$
\Delta_G(w)=\tfrac13\Delta_G(1,1,1)(abc)^5(a+b+c).
$$
The all-ones gap is nonzero on the closed doubling graph $G$.

## Repeating one entry

Let $G_j$ repeat edge $j$ with the same endpoints. Put $S=a^2+b^2+c^2$
and $m=49h$ for $h$ replicas. Since two distinct matching labels force
equal cells, [entry_square](../../TDCSG/Physics/TorsionSignedDouble.lean)
gives the pointwise identity
$$
Q_w(x,y)^2=\frac{Q_{(a^2,b^2,c^2)}(x,y)}m+
\frac{(a+b+c)^2-S}{m^2}\,\mathbf1_{\text{same cell}}(x,y).
$$
The second term leaves fifteen other factors.
[Theorem diagonal_eq](../../TDCSG/Physics/TorsionSignedMerge.lean)
redirects the second endpoint to the first while keeping every vertex.
For distinct endpoints the new isolate contributes an extra $49^2$
choices of cell. Its replica was free throughout. Exchanging its cell
with a separately summed cell proves the counting identity. A loop needs
no exchange. Both tables give the same fifteen-factor sum. For the first
term, the change of normalization contributes $49^2h/m=49$.

At zero total weight, mark the repeated edge in a colouring. After removing
$(abc)^5$, the sum over three rotations is $S$ if the marked colour occurs
six times, and $ab+bc+ca=-S/2$ otherwise. Let $D_j$ sum the coloured gaps
weighted by $2$ in the first case and $-1$ in the second. Theorems
`fixed_factor` and `sum_double` give
$$
\Delta_{G_j}(w)=\tfrac{49}6D_j(abc)^5S,\qquad
\sum_j\Delta_{G_j}(w)=\tfrac{49}3\Delta_G(1,1,1)(abc)^5S.
$$
Indeed $6\cdot2-10=2$. Some $D_j$ is nonzero on the doubling graph.
This gives one edge for all such weights and all positive replications.
[The exact calculation for all sixteen choices](physics-fixed-edge.md)
shows that each one works at zero total weight. The six column edges
also work at every other nonzero-product mixture.

## Replay

The [script](../../scripts/physics/TorsionSigned.lean) tests sign reversal,
cancellation at $(1,1,-2)$, a common repeated edge at two weight settings,
a missing coefficient and a loop. The
[referee's argument](referee-report-graph-reflection-norm.md) motivates
the signed tests.

```sh
export LEAN_NUM_THREADS=2
lake build TDCSG.Physics.TorsionSigned
lake env lean scripts/physics/TorsionSigned.lean
```
