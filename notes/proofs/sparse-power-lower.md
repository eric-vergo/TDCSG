# Lower bounds for fixed integer taps

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $S$ be a set of $m\ge 1$ nonnegative integers and let $a,d\in\mathbb C$
with $d\ne 0$. For each designated $b\in S$, a bound
$$
 |w_b|\,|f(x)|^p\le K\varepsilon M^{p-1},\qquad
 \sum_z|f(z)|\le M,\qquad
 \sup_z\left|\sum_{j\in S} w_j f(z-a-jd)\right|\le\varepsilon
$$
uniform in the weights and summable inputs requires $p\ge m$.
Here $p$ is natural, with truncated subtraction at zero.
One choice of nonzero weights defeats all $p<m$ and all $K>0$,
even with finite support, $M=1$ and $x=0$.
See [witnesses, lower_affine and lower](../../TDCSG/Walls/SparsePowerLowerWitness.lean).

## The difference factor

Use the Lagrange weights
$$
 w_j=\prod_{k\in S\setminus\{j\}}(j-k)^{-1}.
$$
For the interpolation formula see [Sadiq and Viswanath, equation (1.5)](https://arxiv.org/pdf/1102.3203#page=3).
By `Lagrange.coeff_eq_sum`, the functional $g\mapsto\sum_j w_j g(j)$
extracts the coefficient of degree $m-1$ for $\deg g<m$.
Apply it to the falling factorial of order $k<m-1$ and divide by $k!$.
Thus $\sum_j w_j\binom jk=0$ by `moment`. These sums are precisely
the Taylor coefficients of $P(X)=\sum_j w_jX^j$ at one. Consequently
$P=(1-X)^{m-1}Q$ by `difference_dvd`.

Let $T f(z)=f(z-1)$. For $n=m-1$, the
[normalized box signals](../../TDCSG/Walls/MaskPowerLower.lean)
have mass at most one and make $|f(0)|^p$ exceed any prescribed
positive multiple of $\|(1-T)^nf\|_\infty$ for $p\le n$.
The quotient $Q(T)$ costs at most the sum of the absolute coefficients
of $Q$ by `act_bound`. This proves `counterexample`. Scaling the argument
of $f$ by $1/d$ preserves the counting mass. Translation by $a$ only
changes the location of the residual.

## A prescribed polynomial

For any fixed $P$ divisible by $(X-u)^n$ with $|u|=1$, the same
obstruction holds for $P(T_d)$, where $T_d f(z)=f(z-d)$.
Indeed, $P(uX)$ is divisible by $(1-X)^n$. Set
$$
 c(z)=u^{-\lfloor\operatorname{Re}(z/d)\rfloor}f(z/d).
$$
Each shift by $-jd$ contributes the extra factor $u^j$.
Hence $|P(T_d)c(z)|=|P(uT)f(z/d)|$, while the peak and absolute mass
are unchanged. See [unit_counterexample](../../TDCSG/Walls/SparsePowerLower.lean).

The [downstream tests](../../scripts/walls/SparsePowerLower.lean) include
the mask $-10+42X^2-35X^3+3X^7$ at power three, a singleton,
and $u=d=i$. A root at zero alone gives no such obstruction.
For $P=X$ the residual is simply a translate of the input.

## Least powers

Combining these obstructions with the [upper estimates](../../TDCSG/Walls/SparsePower.lean)
gives two [sharp statements](../../TDCSG/Walls/SparsePowerLowerSharp.lean).

* `isLeast` gives $m$ for one designated tap on one affine copy.
  By `uniform_isLeast`, the same power works with a single constant
  for all designated taps and all $a,d$ with $d\ne0$. The constant
  may depend on $S$.
* At fixed $P$, `fixed_iff` permits a power $p$ exactly when
  $(X-u)^p\nmid P$ for every $|u|=1$. Thus for $P\ne 0$,
  `fixed_isLeast` gives $1+\sup_{|u|=1}\operatorname{ord}_u P$.
  The polynomials $(X-i)^4$ and $(X-2)^5$ have least powers five
  and one respectively. The zero polynomial permits no power.
