# What a middle-layer address retains

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Use the doubled middle-layer vertices of either one-sided Penrose tiling.
For a label $a$ of weight 2 or 3, write $d_a=2\operatorname{wt}(a)-5$.
The [chart](../../TDCSG/Walls/Folding.lean) is

$$f_a(x)=x-2P(a)+d_a,\qquad ‖x-2P(a)‖\le r.$$

The chart lands in the disk about $d_a\in\{-1,1\}$. The exact deep covering
radius gives a chart for every point precisely when $r\ge2$. Conversely
each point of the disk union has some valid preimage at every radius,
since both layers occur. The chart index is chosen externally.

## The loss of point information

Knowing the address gives the inverse $y-d_a+2P(a)$. The address set is
countable. Even two distinct addresses can have the same affine formula
because $f_{a+e_0}=f_a$.

[FoldingLoss](../../TDCSG/Walls/FoldingLoss.lean) proves a stronger obstruction.
Choose a valid address at every point by any rule. On the doubled deep
vertices $x=2p$, the displacement $p-P(a(x))$ is a difference of two
Penrose vertices of norm at most $r/2$. The [Meyer property](walls-penrose-periods.md)
gives positive separation of the difference set. Only finitely many such
displacements fit in that ball. Adding either disk centre still gives
only finitely many outputs. The deep vertices are unbounded by their
covering property, so even adding an arbitrary finite tag leaves some
output with infinitely many preimages. No continuity assumption is used.

## The exact affine orbit threshold

Relative to the common shift $x\mapsto x-5$, the remaining translation is

$$2\sum_j a_j(1-ζ^j)\in 2ζ(1-ζ)\mathbb Z[ζ].$$

It therefore has an unrestricted word. [FoldingOrbit](../../TDCSG/Walls/FoldingOrbit.lean)
composes the inverse source translation, any prescribed unrestricted word,
and the target translation. Above and including the necklace radius, the
[global orbit theorem](../../TDCSG/Physics/CloudGlobal.lean) gives a representative
valid at the folded input with this same affine action on the whole plane.
For valid source and target addresses this gives

$$f_b(y)\in\operatorname{orbit}_r(f_a(x))
\iff \exists w,\quad w_{\mathrm{global}}(x-5)=y-5.$$

For any fixed valid source and positive radius, testing this equivalence
against all valid targets already forces the necklace threshold. Indeed
the target charts exhaust the disk union, so this would classify the whole
orbit of that source. This argument does not provide a disk-valid word
starting from an arbitrary point outside the disks.
