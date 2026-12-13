# The sharp radius for square returns

Eric Vergo and OpenAI GPT-6.3 Astra

Fix an order $n$ in the table, a real radius $r$, and **any** two gluing
permutations on $d>0$ squares. The following conditions are equivalent.

1. For some irrational $0<s<1$, the [labelled bottom-edge return](suspension-origami.md)
   admits an injective placement in the plane. At every state some word from
   one finite set passes all closed disk tests and moves the point to the
   placement of the next state.
2. The group $GG(n,n,r,r)$ is infinite.
3. $r\ge r_c(n)$.

Here $\varphi=(1+\sqrt5)/2$. The last column gives the rotation number
**before** packing the square sections.

| Order $n$ | $r_c(n)$ | Rotation number $\tau$ |
|---|---|---|
| 5 | $\sqrt{3+\varphi}$ | $1/\varphi$ |
| 8 | $\sqrt{10-5\sqrt2}$ | $2-\sqrt2$ |
| 10 | $\sqrt{4-\varphi}$ | $1/(\varphi+2)$ |
| 12 | $\sqrt{40-22\sqrt3}$ | $\sqrt3/3$ |

## Necessity at every order

From $(i,u)$ the second coordinate after $k$ steps is $\{u+ks\}$.
Equality at distinct times would make a nonzero integer multiple of $s$
integral. Injectivity therefore gives infinitely many distinct points
in the disk orbit of **every** placed state. A single such orbit forces
the group to be infinite, hence $r_c(n)\le r$. For $d=0$ the empty
placement and empty word set work at every radius. These arguments
appear in [ThresholdBasic.lean](../../TDCSG/Suspension/ThresholdBasic.lean)
as `infinite_orbit_of_step`, `Realized.infinite_GG`,
`Realized.criticalRadius_le` and `realized_zero`.

## Sufficiency including equality

At orders five and ten use the [three chord words](suspension-itinerary.md)
at coordinate $(2t-1)H$, $0\le t<1$. The branch cut sends the normalized
phase to $\{t+\tau\}$. The direction is nonzero and $H>0$, so the chart
is injective. At eight and twelve the [partial maps](suspension-partial.md)
supply the same conclusion by a finite choice of valid words at each phase.
All four charts are affine and valid at the exact critical radius.

Apply the [packing construction](suspension-origami.md) to that chart.
For each fixed $n,d$ it gives one irrational speed $s$, one placement
$P(i,u)=a+(i+u)v$ with $a,v\in\mathbb C$, and one finite set of words
for every gluing. Choose a word at each state for each gluing at $r_c(n)$.
Increasing the radius preserves every closed disk test and hence the
action of that same word. This proves the uniform claim even with the
choice of word preceding the choice of radius. The return is selected
by the state and gluing. There is no first-return condition.

[Threshold.lean](../../TDCSG/Suspension/Threshold.lean) proves
`realize_affine_uniform`, `realized_iff` and `realized_iff_infinite_GG`
in `TDCSG.Suspension.Origami`. Its `dihedral_realized_iff` specializes
the result to connected one-vertex gluings on $2g+1$ squares with Euler
characteristic $-2g$. The usual genus formula gives genus $g+1$.
