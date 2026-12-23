# The sharp natural exponent for three equal tap magnitudes

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take any three distinct complex positions $a,b,d$ with weights of common
modulus $u$. Suppose $c$ is absolutely summable for counting measure on
the plane and
$$
 \sum_z |c(z)|\le M,\qquad
 \left|\sum_{t\in\{a,b,d\}}w(t)c(z-t)\right|\le\varepsilon
 \quad\text{for every }z.
$$
Then, for every $x$,
$$
 \boxed{u|c(x)|^2\le16\varepsilon M.}
$$
The natural exponent two is optimal uniformly in the phases and
positions. The optimal constant lies between one and sixteen.
[Lean statements and proofs](../../TDCSG/Walls/MaskVariance.lean)
are in `TDCSG.Walls.MaskVariance`.

* `equal_bound` gives the estimate for any selected tap in the finite
  mask. `equal` treats the three readings as a list and only requires
  $a\ne b$. Thus $d$ may coincide with either one. If all coincide,
  the phases $1,\omega,\omega^2$ for a primitive cube root $\omega$
  can hide a unit atom. At $u=0$ the estimate is trivial. With $a\ne b$ and
  $u>0$, zero residual forces $c=0$.
* `power_iff` proves at mass budget one that a uniform inequality
  $u|c(x)|^n\le K\varepsilon$ holds exactly for natural $n\ge2$.
  Indeed $|c(x)|\le1$, and [the fixed-mask obstruction](../../TDCSG/Walls/MaskEqual.lean)
  `MaskEqual.equal_lower` excludes $n=1$ and hence $n=0$ even for
  finite signals. It uses the three distinct positions $0,1,3$ and
  weights $1,\omega,\omega^2$. That obstruction concerns the uniform class. It need not hold for
  every configuration. For example, opposite phases at a repeated
  position leave a single reading with linear stability.
* The [control `constant_lower`](../../scripts/walls/MaskVariance.lean) uses
  one atom at zero and weights $1,i,-1$ at $0,1,3$. Its mass, peak and
  maximum residual all equal one.

## Three differences from the cubic identity

Write $X_i c(z)=w(t_i)c(z-t_i)$ for the three terms, $P=\sum_iX_i$,
and assume $u>0$. Define
$$
 S_i=X_i^3/(X_1X_2X_3),\qquad
 B=(3I+S_1+S_2+S_3)/6,\qquad D_i=I-S_i .
$$
Each $S_i$ is a translation times a phase of modulus one. The
displacements are $t_1+t_2+t_3-3t_i$, at least one nonzero since
$a\ne b$. A midpoint gives a stationary step whose phase can still be
nontrivial.

The commuting cubic identity
$(X+Y+Z)(X^2+Y^2+Z^2-XY-XZ-YZ)=X^3+Y^3+Z^3-3XYZ$
gives
$$
 c-Bc=\tfrac16\sum_i D_i f_i,\qquad
 f_i=X_i^{-1}Pc,\qquad |f_i|\le\delta=\varepsilon/u .
$$
Keeping the pairs together is essential. Taking absolute values on
the six separate readings would lose the decay of each difference.
The [general criterion](../../TDCSG/Walls/MaskVarianceCriterion.lean)
`criterion` needs only this difference representation, three commuting
phase translations and one nonzero displacement.

## Variance and a bounded primitive

Let $B_0$ drop all phases from $B$. For complex $x,y,z,w$ put
$m=(3x+y+z+w)/6$. The identity
$$
 3|x|^2+|y|^2+|z|^2+|w|^2-6|m|^2
 =\tfrac34|x-y|^2+\tfrac12|z-w|^2+
   \tfrac1{12}|3x+y-2z-2w|^2
$$
implies $|Bg|^2+|D_i g|^2/8\le B_0|g|^2$ for each $i$.
If $|f|\le L$, iterate to obtain
$$
 8|B^{n+1}f|^2+(n+1)|B^nD_i f|^2\le8L^2.
$$
For the induction apply $B_0$ to the previous inequality. Retain the
gain in the first term, use $|Bg|^2\le B_0|g|^2$ in the second, and
commute $B$ and $D_i$.
[The proof of `smoothing`](../../TDCSG/Walls/MaskVarianceWalk.lean)
works with arbitrary phases.

For a step $S_i f(x)=\alpha f(x+h)$ with $h\ne0$, set
$$
 F(x)=\tfrac12\sum_{k\in\mathbb Z}\sigma(k)\alpha^k c(x+kh),
 \qquad \sigma(k)=
 \begin{cases}1& k\ge0,\\-1& k<0.\end{cases}
$$
Injectivity on the arithmetic line gives $|F|\le M/2$. Shifting the
index leaves only the jump of $\sigma$ at zero, so $D_i F=c$.
Thus `primitive` and `decay` give
$(n+1)|B^n c|^2\le 2M^2$.

## Balancing the two errors

Apply smoothing to the $f_i$ and use the squared norm inequality for
three summands. This gives
$(n+1)|B^n c-B^{n+1}c|^2\le2\delta^2$.
Then `telescope` yields
$|c-B^n c|^2\le8n\delta^2$. For the induction one can bound the cross
term of $(p+q)^2$ with $(p-2(n+1)q)^2\ge0$, where $p$ is the accumulated
error and $q$ is the last increment.

For $\delta>0$ choose $n=\lfloor M/(2\delta)\rfloor$. Both
$|B^n c|^2$ and $|c-B^n c|^2$ are at most $4\delta M$, which gives the
claim. When $\delta=0$ all increments vanish and the decay estimate
holds for arbitrarily large $n$.

## Scope and tests

[Florentin Münch, Theorem 2.5.1](https://arxiv.org/pdf/1907.13514#page=12)
proves inverse square root gradient decay for continuous-time heat flow
on reversible graphs with nonnegative Ollivier curvature. Here the
walk is discrete, can be directed and carries complex phases. The
variance proof uses no graph curvature theorem.

A next test for the constant is to vary the holding probability and
recompute the retained variance. For unequal magnitudes the cubic
quotients can have modulus greater than one. A uniform quadratic bound
already fails across [varying strict triangles](../../TDCSG/Walls/MaskThreeSharp.lean).
The open test there is a uniform cubic estimate, including near
degeneracy.

Run the [named controls](../../scripts/walls/MaskVariance.lean) through the
public import with

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true scripts/walls/MaskVariance.lean
```
