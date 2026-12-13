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
