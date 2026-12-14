# Prescribed rotation and separation of point stabilizers

Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol

Let $D_r$ be the closed union at radius $r>0$, with equal order $n>1$.
Write $L=-1$ for the left centre. The
[separation theorem](../../TDCSG/Walls/PhaseSeparation.lean)
`eq_of_stabilizer_inclusion_of_dense` assumes that the full orbit of $p$
and the strict orbit of $L$ are both dense in $D_r$. Then, for $q\in D_r$,

$$
\operatorname{Stab}(q)\subseteq\operatorname{Stab}(p)
\quad\Longrightarrow\quad p=q.
$$

Here the stabilizer consists of the group elements fixing a site. The
contrapositive lets us prescribe which of two distinct sites stays fixed
when both have dense orbit.

## Prescribing the rotation

A frame is an affine motion $x\mapsto ux+b$ realized by a word whose turns
are all active at the seed. Its rotation factor $u$ satisfies $u^n=1$.
Let $\alpha$ be any such root. In
`dense_frameEndpoints_of_dense_center` it suffices that the orbit of $p$
approach $L$ and the strict orbit of $L$ be dense.

Take a strict target $y$ from $L$, reached at some radius $s<r$.
Put $t=\max(0,s)$. Choose a frame from $p$ to $z$ as close to $L$ as
desired, with $|z-L|<r-t$. If this frame has rotation $u$ and the path
from $L$ to $y$ has rotation $v$, begin the latter path with the power
of the left turn having rotation $\alpha/(uv)$. This fixes $L$ and
requires only radius zero. The modified path is feasible at $t$, so
starting it at $z$ instead is feasible at $r$. The resulting endpoint
misses $y$ by exactly $|z-L|$ and the total rotation is $\alpha$.
In particular the endpoints of active translations, with $\alpha=1$,
are dense.

## Transporting active turns

Suppose the stabilizers are included as above. Applying the same group
element to both sites preserves inclusion by conjugation. When a turn
moves the first site it must move the second. A turn active at the first
site therefore preserves the distance between the sites, including when
the first site is the centre and the second lies outside the disk.

Follow an active path from $p$ into a punctured neighbourhood of $L$.
There the left turn must also move the second site. Taking the
neighbourhood arbitrarily small gives $|q-p|\le r$. Consequently a turn
active at the first site is also active at the second even if the first
is exactly its centre. Induction on a reachable frame now shows that it
is reachable at $q$ as well.

In particular, the dense family of translations from $p$ proves
$D_r+(q-p)\subseteq D_r$. Maximizing the scalar product with $q-p$ over
the compact union forces $|q-p|^2=0$.

## Thresholds and point codes

The [threshold corollaries](../../TDCSG/Walls/PhaseSeparationThreshold.lean)
apply at every admissible equal order strictly above the universal
infinitude threshold. Any open seed and open target both lie in some
smaller union still above the threshold, where every orbit is dense.
Thus every open seed has dense strict orbit.

At orders [five](../../TDCSG/Continuation/Five.lean) and
[seven](continuation-seven.md) the corollaries also hold at the exact
threshold. The left centre lies in the open union. Its distances to
the two centres are zero and two, while the circumradius of each
polygon lies strictly between those values.

For any fixed point alphabet in the union with at least two logical
symbols, the identity and one permutation already violate the
Knill–Laflamme equations. Those equations would make both symbols agree
on whether the permutation fixes their sites. Separation contradicts
this for distinct sites, and repeated sites fail the identity test.
The permutation belongs to a finite word ball. Its budget may depend
on the alphabet. In fact [finite error families](../../TDCSG/Walls/FiniteErrors.lean)
allow arbitrarily large alphabets when the budget is fixed first.

## Research directions

At $r=2$ the left centre has singleton strict orbit. Order ten nevertheless
has directed separation throughout the closed union at equality. The
exact affine-frame criterion gives translations dense in the overlap,
which suffice to construct a conjugated turn fixing one site and cycling
the other through ten sites. This holds from $U_{10}$ onward for an
active moving site and any distinct fixed site in the plane.
[Tenfold separation](walls-phase-ten.md)

For other orders with $T=2$, a possible substitute for the centre
is a point fixed by a strictly active word with rotation generating the
whole group of factors. At odd orders the two-turn word at the polygon
corner supplies the rotation exponent two. At even orders one could
combine it with the fixed point of a three-turn word of exponent three.
If both fixed points have dense strict orbits, compose paths through small
neighbourhoods of both, correcting the total rotation by powers of the
two words. The neighbourhoods must accommodate every correction that
might be needed. The radius-two question remains open here for these
other orders.

For codes allowing arbitrary square-summable superpositions, an additional
route would be to prove that the stabilizer of each site has infinite
orbits on all other sites in the union. Its invariant vectors would then
be supported at the chosen site alone. A projection onto those vectors
could be approximated by convex combinations of stabilizer actions, giving
a rank-one compression test on a candidate code. The conjugated turns
give a lower bound of $n$ on the suborbit sizes in their stated range.
[Suborbit question](walls-next.md#8-can-a-stabilizer-move-every-other-point-infinitely-often)
