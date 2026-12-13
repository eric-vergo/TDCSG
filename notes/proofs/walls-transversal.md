# A Borel transversal for the fivefold affine words

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For every $\rho>0$ and $c\in\mathbb C$, there is a Borel embedding
$\eta\colon\mathbb C\to\mathbb C$ with $|\eta(u)-c|\le\rho$ for all $u$.
If an unrestricted fivefold word $w$ sends $\eta(u)$ to $\eta(v)$, then
$u=v$ and $w$ acts as the identity on all of $\mathbb C$.

## The exceptional parameters on a line

Each unrestricted word is $z\mapsto dz+a$ for a fifth root of unity $d$
and an $a$ in the projection of the integer label group. This gives only
countably many possible affine maps. Choose a real slope $m$ outside the
countable set $\{\operatorname{Im}(a)/\operatorname{Re}(a)\}$ of projected
label slopes. Then a line of direction $v=1+im$ cannot carry a point to
another of its points by a nonzero translation from that group. For a
rotation with $d\ne 1$, an intersection with the line $c+tv$ requires

$$
\operatorname{Im}(d)t+\operatorname{Im}\left(\frac{dc+a-c}{v}\right)=0.
$$

The only real fifth root of unity is $1$, so this equation excludes at
most one $t$ for each such map. The segment $|t|<\rho/|v|$ with those
parameters removed is an uncountable Borel subset of the real line.
The Borel isomorphism theorem gives a Borel bijection from $\mathbb C$
to that parameter set, and the line embedding gives $\eta$. The same
exclusions cover a word that fixes one point, by allowing $u=v$ in the
statement. [Lean proof](../../TDCSG/Walls/Transversal.lean)

## Area of an encoding by disjoint translates

If a measurable plane set admits infinitely many pairwise disjoint translates
inside one bounded set, then it has zero area. In particular, an injective
bounded encoding $(p,u)\mapsto b(p)+\eta(u)$ with a Borel residual embedding
and infinitely many addresses forces $\eta$ to have a zero-area image. When
the addresses are countable, the whole encoding has a zero-area image.

Choose a countable sequence of the translates. Their union lies in a set
of finite area. Translation invariance and countable additivity would give
the union infinite area if the common area were positive. For the addressed
encoding take the original set to be $\eta(\mathbb C)$. Injectivity makes
the address translates disjoint, and a countable union of null sets is null.
[Lean proofs](../../TDCSG/Walls/TransversalArea.lean)
