# Explicit nonsingular pentagon shifts

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $C_i(z)=\operatorname{Re}(z\zeta^{-i})$.
The [generic shift condition](../../TDCSG/Walls/PenroseGeneric.lean) requires
$$
2C_i(P^*(a)+u)\notin\mathbb Z[\varphi]
\qquad(a\in\mathbb Z^5,\ i\in\mathbb Z/5).
$$
This suffices for nonsingularity of the [four windows](walls-penrose-window.md).
For a pentagon scaled by $c\in\{1,-\varphi,\varphi,-1\}$, the supporting
lines have doubled components $-c\varphi$. For the decagon the values
are $\pm(2+\varphi)$. All belong to $\mathbb Z[\varphi]$, so closed
membership is equivalent to strict membership. The condition persists
under negation and division by $\varphi$ because the golden step acts
internally by $-\varphi$ and $\varphi^2=1+\varphi$.

## Reciprocal shifts

The doubled components of the unit vertices take just three values,
$2$, $\varphi-1$ and $-\varphi$. The unshifted doubled components of
integral labels therefore belong to $\mathbb Z[\varphi]$.
For $u=1/N$ the additional term is one of the three values divided by $N$.
Since $\varphi$ is irrational, integer coefficients in the basis
$1,\varphi$ are unique. For $N\ge3$ at least one nonzero coefficient
has magnitude smaller than $N$, so the quotient cannot be integral
in this basis. Thus $\pm1/N$ give generic shifts arbitrarily close to
zero from either side.

The same arithmetic condition is designed to exclude intersections of
three grid lines. The geometric step connecting such a coincidence to a
supporting line is separate from the window calculation proved here.
