# Rhombs dual to the pentagrid

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For a point $x$ of the [pentagrid](walls-pentagrid.md), take the convex
hull of the projected labels of all closed strips containing $x$. Write
this dual cell as $D(x)$. The [rhomb theorem](../../TDCSG/Walls/PentagridRhomb.lean)
identifies its vertices at generic crossings and separates distinct
cells by a linear functional.

## The four corners

At a crossing of lines $i,j$ the corresponding heights are integral.
Genericity excludes every other integral height. Start with
$a_k=\lceil H_k(x)\rceil$. At a nonintegral height the closed-strip
condition allows only $a_k$. At an integral height it permits $a_k$
and $a_k+1$. The choices are independent, so the four projections are

$$
P(a),\qquad P(a)+d_i,\qquad P(a)+d_j,\qquad P(a)+d_i+d_j.
$$

Every closed-strip label occurs on an open cell, so all four points
belong to the generic Penrose window. Their convex hull is the unit
rhomb spanned by the two distinct fifth-root directions $d_i,d_j$.

## Separation

Take labels $a,b$ at $x,x'$ respectively. For each coordinate $k$,

$$
(b_k-a_k)(H_k(x')-H_k(x))\ge0.
$$

Indeed, if $b_k>a_k$, integrality gives $b_k-1\ge a_k$, so the
strip for $b_k$ lies above the strip for $a_k$. Reversing the roles
proves the other case. Summing over the coordinates cancels the
height offsets and gives
$\operatorname{Re}((P(b)-P(a))\overline{x'-x})\ge0$.
Each variable separately enters linearly, so the inequality holds
for all $y\in D(x)$ and $y'\in D(x')$ in place of $P(a),P(b)$.

If $x\ne x'$ and $y$ lies in the interior of $D(x)$, then
$y+\delta(x'-x)$ is still in that cell for small positive $\delta$.
Taking this perturbed point on the left and $y$ on the right would
give $-\delta|x'-x|^2\ge0$. Thus $y$ cannot lie anywhere in $D(x')$.
This separation argument needs no genericity assumption.
