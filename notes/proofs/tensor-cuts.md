# Cut ranks of finite continuation samples

Eric Vergo and OpenAI GPT-6.3 Astra

## Statements

For a finite set of occurrences $F$, a map $p:F\to I$ and nonempty
finite alphabets $D_i$, the coefficient of $a\in\prod_x D_{p(x)}$
is one if it factors through $p$, zero otherwise. At a cut $U$ of $F$,
the matrix rank is
$\prod_{i\in p(U)\cap p(F\setminus U)}|D_i|$.
Both empty sides and indices with empty fibre are allowed. If $p$ labels
orbits, equality of labels means reachability in the ambient system.

At positions $z_x$ in the plane, use the cut $\Re(e^{-it}z_x)>h$.
Half the integral over $0\le t\le\pi$ and real $h$ of the binary log
rank is $\sum_i \Delta(\{z_x:p(x)=i\})\log_2 |D_i|$, where
$\Delta$ integrates half the projected span. For a pair this gives the
Euclidean distance per common bit. Consequently a strict bit detects
precisely the radii above the endpoint threshold for distinct points.
At a finite threshold a closed bit detects attainment.

For an affine translate of a finite abelian group code $C$, the cut
rank times $|C|$ equals the product of the cardinalities of the two
projections of $C$. Consistent arrow phase equations are an instance.

## Uniform cut profile

Let $Y$ be a real shared tensor and $Y=Z+G+E$ obey the two-error
hypotheses. Allow $Z$ to be a sum of $m$ complex tensors, each bounded
on every site cut by the corresponding rank of one fixed shared
tensor $T$. This includes independent choices of pointwise linear maps
on $T$, with all occurrences at a site grouped. If the retained
fraction $\rho$ of the two-error theorem is positive, the target bound is

$$
w(Y) \le w(T) + \Delta(\operatorname{sites}(Y))\log_2(m/\rho).
$$

In particular, when $T$ is a wire product its cost is weighted length.
For a sequence of approximations to powers, fixed target sites, negligible
bits of denominator per congruence bit, vanishing relative norm error
and subexponentially many summands imply a lower bound of $w(Y)$ per
copy in the limit.
