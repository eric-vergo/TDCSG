# A point is determined by the turns fixing it

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $D$ be the closed two-disk union and let $G=GG(5,5,r,r)$.
The **stabilizer** of $p$ is $\{g\in G:g(p)=p\}$.
[FoldStabilizer](../../TDCSG/Walls/FoldStabilizer.lean) proves that at
and above the necklace radius, two points of $D$ with equal stabilizers
must coincide. The condition concerns the actual subgroups of $G$.
Points in the same orbit always have conjugate stabilizers.

## Synchronizing turns

Suppose $p,q$ have equal stabilizers. After applying the same generator
or inverse to both, the stabilizers are still equal by conjugation.
A turn that genuinely moves $p$ must move $q$ as well. Both points then
undergo the same plane rotation. A turn fixing $p$ fixes both, so the
distance $d=|p-q|$ is preserved in either case.

The one ambiguity for a word valid at $p$ is a turn about its current
location. Could the companion lie outside that disk? First we prove
$d\le r$. If $d>r$, put $ε=\min(1,(d-r)/3)$. Density of the orbit of $p$
gives an orbit point within $ε$ of $-1+ε$. Its distance to the left centre
is strictly between zero and $2ε$. Reach it by a valid word and follow
the companion through the same disk turns. The left turn genuinely moves
the first point, so the companion is in the left disk. Their distance
is less than $2ε+r<d$, a contradiction.

Consequently a valid turn about the current first point also has its
companion within the closed disk. By induction every word valid at $p$
is valid at $q$ with the same unrestricted affine action.

## Dense translations force equality

Unrestricted words send $-1$ to a [dense set](../../TDCSG/Walls/OrbitDensity.lean).
In the [cyclotomic normal form](../../TDCSG/Physics/CloudGlobal.lean),
the phase multiplies $z+1$ and disappears at this input. Setting that
phase to one therefore gives pure translations with dense displacements.

Whenever such a translation takes $p$ into $D$, it has a representative
valid at $p$ with the prescribed action on the entire plane. It is valid
at $q$ too. Its two endpoints differ by $v=q-p$. By density in the open
union and closure, $D+v\subseteq D$. Maximize
$\operatorname{Re}(z\overline v)$ on the compact union. Adding $v$ to a
maximizer increases the functional by $|v|^2$, so $v=0$.

This separates individual point states. An obstruction for arbitrary
superpositions would need an additional argument.
