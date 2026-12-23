# When do three fixed translations admit a uniform quadratic estimate?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix two complex displacements $p,q$. Let $f$ have absolute mass at most
$M$ for counting measure on the plane, and suppose
$$
|u f(z)+v f(z+p)+w f(z+q)|\le\varepsilon\qquad(z\in\mathbb C).
$$
Write $S=|u|+|v|+|w|$. The following are equivalent.

1. Some $K>0$ works in $S|f(x)|^2\le K M\varepsilon$ for all complex
   weights, summable inputs and points $x$.
2. Some $K>0$ works for all weights whose three magnitudes form a strict
   triangle.
3. Distinct integer pairs $(i,j)$ give distinct points $ip+jq$.

The Lean statements are [quadratic_iff and strict_quadratic_iff](../../TDCSG/Walls/TriangleUniformDependent.lean).
In both estimates the constant precedes the weights. In fact,
[independent](../../TDCSG/Walls/TriangleUniformIndependent.lean) gives a
single constant for all pairs satisfying condition 3. On the real line
the displacements $1,\sqrt2$ satisfy all three conditions, while $1,3$
satisfy none. This distinction disappears if the three strict magnitudes
are fixed before choosing the constant and the sites are distinct, by
[the fixed triangle estimate](triangle-filter.md).

## One fixed obstruction

Suppose two integer pairs share an address. If two sites coincide, put
opposite unit weights there and zero at the remaining site. The residual
vanishes on every signal by `coincident`. Otherwise the collision gives
integers $a,b$ with $a q=b p$ and $a\ne0$. Set $s=p/a$, so
$p=a s$ and $q=b s$. The weights
$$
(u,v,w)=(a-b,b,-a)
$$
cancel the constant and linear terms along this step.

For each integer $N\ge1$ take the finite signal $F$ from
[MaskPower.box_signal](../../TDCSG/Walls/MaskPowerLower.lean) at order
two. Its absolute mass is at most $5N^3$, its peak is $|F(0)|=N^2$,
and $|\Delta^2 F(z)|\le4$ for $\Delta F(z)=F(z+1)-F(z)$.
For any signed integer $t$ write
$$
R_t(z)=F(z+t)-F(z)-t\Delta F(z).
$$
The identity $R_{t+1}(z)=R_t(z+1)+t\Delta^2 F(z)$ gives a bound on
$|R_t|$ depending only on $t$. Start at $R_0=0$ and use the identity
in either direction, shifting the argument back one step for negative
indices.

Taking $f(z)=F(z/s)$ preserves mass and peak by bijectivity. At $z=s y$
the weighted sum is $b R_a(y)-a R_b(y)$, bounded by a constant $C$
independent of $N$. Thus `signals` gives fixed weights with $S>0$,
$u+v+w=0$ and this entire family of finite witnesses. In the coincident
case use $F$ directly with $C=0$.

## Moving into the strict triangle

Because the weights sum to zero, each magnitude is at most the sum
of the others. Increase all three magnitudes by $1/N^2$, keeping each
nonzero phase and choosing a unit direction at zero. Every triangle
inequality becomes strict. Each changed term costs at most one in
residual since $|f|\le N^2$. The new total magnitude is at least $S$.
A uniform quadratic estimate would now imply
$$
S N^4\le 5K(C+3)N^3,
$$
which fails for $N>5K(C+3)/S$. The theorem `strict_failure` provides
finite witnesses for every proposed $K$. The perturbed weights may
depend on $K$.

[Downstream checks](../../scripts/walls/TriangleUniformDependent.lean) include
the two collinear triples, opposite shifts $7s,-5s$ in arbitrary complex
directions, and coincident sites. The [uniform cubic theorem](triangle-uniform.md)
applies to three distinct sites. For coincident sites the quadratic question
here counts the three original magnitudes before combining any weights.
