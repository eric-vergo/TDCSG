# Polynomial relations along a power orbit

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For an integer $b\ge2$, $r\in\mathbb Q[X]$, $0<x<1$ and any real $y$, set
$$
t_j=x^{b^j},\qquad u_j=y-\sum_{i<j}r(t_i).
$$
There exists a nonzero $P\in\mathbb Q[X,Y]$ vanishing at $(t_j,u_j)$ for every
sufficiently large $j$ **if and only if** some $q\in\mathbb Q[X]$ satisfies
$$
r(X)=q(X)-q(X^b),\qquad y-q(x)\text{ is algebraic over }\mathbb Q.
$$
Every such relation already holds at every index. See
[`exists_zeroTail_iff`, `exists_start_iff` and `zeroTail.all`](../../TDCSG/Continuation/MahlerTail.lean)
in `TDCSG.Continuation.Mahler` with [the definitions](../../TDCSG/Continuation/MahlerBasic.lean).

Choose a relation of least $Y$-degree $s$. The distinct $t_j$ force
$s>0$. With $A,B$ its top two coefficients and $E f=f(X^b)$,
minimality forces $A P(X^b,Y-r)=(E A)P(X,Y)$ by cancellation of the
leading terms. The coefficient of $Y^{s-1}$ gives the difference formula
for $q=-B/(sA)$. After reducing $q=U/V$, a Bézout identity survives
substitution, so $EV\mid (EU)V$ implies $EV\mid V$. Degree forces
$V$ constant. This is `polynomial_of_difference`.

Now $u_j=q(t_j)+z$ with $z=y-q(x)$. The polynomial $P(X,q(X)+z)$ has
infinitely many roots. Before specializing the offset to $z$, at least
one coefficient in $X$ is a nonzero polynomial in the offset, proving
algebraicity. Conversely, substitute $Y-q(X)$ into a polynomial for $z$.

[Lean checks](../../scripts/continuation/MahlerTail.lean) contrast $X-X^2$ with $X^2$
at base two, vary the offset and test both endpoints. For $r=X$,
`no_zeroTail_X` rules out every nonzero relation, including at the
[principal threshold](holonomy-principal-floor.md).
The [classical dyadic theorem](https://adamczewski.perso.math.cnrs.fr/Mahler_Selecta.pdf)
is the comparison in Adamczewski, Theorem 0.1. This algebraic step uses
no convergence or algebraicity of $x$.
[The value theorem](../../TDCSG/Continuation/MahlerValue.lean)
uses the [height argument](holonomy-mahler-height.md) to force a
relation from algebraicity of the value and starting point.

~~~sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Continuation.MahlerTail
lake env lean scripts/continuation/MahlerTail.lean
~~~
