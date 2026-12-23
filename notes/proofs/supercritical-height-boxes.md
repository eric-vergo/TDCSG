# A finite sector cover for unequal orders from seven through nineteen

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For $7\le m<n\le19$, every seed in the closed overlap has infinite orbit
at radius $1.98$. The same holds when the orders are exchanged.
[BoxHeight](../../TDCSG/Supercritical/BoxHeight.lean) proves
`Height.Mixed.overlap_le_of_small` and its symmetric form
`overlap_le_of_small_ne` in the namespace `TDCSG.Supercritical`.

## The local certificate

Use the [two oriented charts](supercritical-height-mixed.md) with $a,b$
the orders in the chosen starting and opposite charts. A state $(v,z)$
has $v^{\operatorname{lcm}(a,b)}=1$ and $0.05\le|z|\le1.98$. Divide by a
direction in $v\mu_a$ nearest to $z$, and conjugate if necessary to put
the normalized point in the upper half of the sector. The normalized
point can be written $x+ixt$, where $0.045\le x\le1.98$ and $0\le t\le M$.

| Starting order $a$ | 7 | 8 | 9–10 | 11–12 | 13–19 |
| --- | --- | --- | --- | --- | --- |
| $M$ | 0.49 | 0.42 | 0.37 | 0.30 | 0.25 |

[HeightSector](../../TDCSG/Supercritical/HeightSector.lean) bounds the slope
using the angular error $\pi/a$. A cell in $(x,t)$ carries three paths of
four switches. For roots $\alpha^a=\beta^b=1$, a path $(i,j,l,r)$ uses

$$
e=\alpha^i,\quad f=\alpha^i\beta^j,\quad
g=\alpha^l\beta^j,\quad h=\alpha^l\beta^r.
$$

The four distances to test are the distances from $x+ixt$ to the successive
partial sums of $2e,-2f,2g,-2h$. When $l=i$ and $r=j$, the last two tests
repeat the first two. The complex gain for a unit $k$ modulo
$\operatorname{lcm}(a,b)$ is $f^k-e^k+h^k-g^k$.

For gains $u,v,w$, all three cyclic determinants are positive. Indeed the
integer tests below allow for rounding. The identity

$$
\det(v,w)u+\det(w,u)v+\det(u,v)w=0
$$

forces every nonzero real linear projection to be positive on at least
one gain. Otherwise the projection vanishes on two independent vectors.
Conjugating interchanges the cyclic order. Restoring the original chart
multiplies gains by a common unit, so a path increases the real height
even in that chart. This contradicts a maximum on a finite orbit.

## Exact arithmetic

[BoxHeightRoots](../../TDCSG/Supercritical/BoxHeightRoots.lean) checks a
Gaussian rational $p$ of denominator $10^{150}$ for each order $n$.
It tests $|p^n-1|<(10^{-7})^n$ by squaring and clearing denominators.
Factoring $X^n-1$ gives some $n$th root $w$ within $10^{-7}$ of $p$.
Only the existence of one such root for the whole path table matters.

Reduce each exponent modulo $n$, take that exact power of $p$, and round
each coordinate down to a multiple of $10^{-8}$. Induction up to exponent
19 bounds the resulting error in norm by $0.000004$. A product of two
such values misses its true direction by at most $0.00001$. All subsequent
arithmetic uses integer coordinates with denominator $10^{16}$.

[BoxHeightGeometry](../../TDCSG/Supercritical/BoxHeightGeometry.lean)
tests a maximum distance of $1.979$ to each approximate partial sum at
all four corners. Squared distance is convex in each coordinate separately.
For the minimum distance use the enclosing Cartesian rectangle
$[x_0,x_1]\times[x_0t_0,x_1t_1]$ and require at least $0.051$.
The error in any partial sum is at most $0.00008$.

[BoxHeightPaths](../../TDCSG/Supercritical/BoxHeightPaths.lean) bounds
the norm of a gain by four and its error by $0.00004$. The error in
each determinant is then at most $0.00004(8+0.00004)$, below the
required computed determinant of $0.005$.

## Reproduction

Run these commands at the project root.

```sh
lake build TDCSG.Supercritical.BoxHeight
lake env lean --run scripts/critical-radius/HeightBoxes.lean
```

The [search](../../scripts/critical-radius/HeightBoxes.lean) prints the two tables in
[BoxHeightData](../../TDCSG/Supercritical/BoxHeightData.lean).
It uses Machin's formula and a Taylor series to suggest roots and tries
two switches before extending the paths. When necessary it bisects both
cell coordinates. The 78 pairs use 120 leaves. Of these pairs, 65 need
no subdivision, 12 use one subdivision and $(7,8)$ subdivides one child
again. No cells are discarded. The [checker](../../TDCSG/Supercritical/BoxHeightCheck.lean)
verifies the triples at every leaf. Separate kernel computations check
each root, complete pair coverage and all the rows, including coprimality.
The proof of coverage uses both closed children at a subdivision boundary.
