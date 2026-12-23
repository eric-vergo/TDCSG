# Planar chord-grid rigidity at thirteen even orders

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $N\in\{4,6,8,10,12,14,16,18,24,30,36,42,60\}$. If $N$ distinct planar
sites have all squared distances in the grid $d_j=2-2\cos(2\pi j/N)$ and
mean ordered squared distance two, then they are the vertices of a regular
$N$-gon of circumradius one, up to Euclidean isometry. The mean includes the
diagonal and uses the denominator $N^2$.

The [general proof](walls-chord-grid.md) needs nine of these orders.
The cases $14,16,36,42$ give additional checks. The
[independent review](referee-report-chord-grid.md) covers both arguments.

The finite claim is that for each listed order a specified split prime
rules out every mean-compatible anchored label matrix except the regular
polygon. The arithmetic search is an exact executable Lean experiment.
The reduction from a real configuration to a finite graph, and the reverse
use of its labels, are written arguments.

## Reduction to a finite graph

Write $\zeta=\exp(2\pi i/N)$, so $d_j=2-\zeta^j-\zeta^{-j}$. For nonzero
$u,v$ in a field, $u+u^{-1}=v+v^{-1}$ implies $(u-v)(uv-1)=0$.
This gives distinct labels for $0\le j\le N/2$. If $p\equiv1\pmod N$ is prime
and $\bar\zeta\in\mathbb F_p$ has order $N$, it is a root of the reduction
of $\Phi_N$. Indeed $X^N-1=\prod_{d\mid N}\Phi_d(X)$, and each factor
with $d<N$ divides $X^d-1$. Evaluation at $\bar\zeta$ therefore defines a
ring map from $\mathbb Z[\zeta]$. The same identity for $u+u^{-1}$ gives
distinct folded labels after reduction, with only $d_0$ reducing to zero.
Thus the map extends to $\mathbb Z[\zeta,1/(2d_l)]$ for every positive label $l$.

Choose any two distinct sites at squared distance $d_l$ and move and scale
them to $(0,0),(1,0)$. Squared distances in the new coordinates must be
multiplied by $d_l$ to restore their original values. If $(x_i,y_i)$ has
anchor labels $a_i,b_i$ and the pair $(i,j)$ has label $e_{ij}$, then

$$
x_i=\frac{1+(d_{a_i}-d_{b_i})/d_l}{2},\qquad
h_i=y_i^2=d_{a_i}/d_l-x_i^2,
$$

$$
2H_{ij}=h_i+h_j+(x_i-x_j)^2-d_{e_{ij}}/d_l,\qquad H_{ij}=y_i y_j.
$$

All entries of $x$ and $H$ belong to the localized ring, regardless of the
individual ordinates. Every two-by-two minor of $H$ vanishes. These
identities reduce to the finite field, including
$\bar H_{ij}^2=\bar H_{ii}\bar H_{jj}$. If every diagonal entry reduces to
zero, $\bar H=0$ and all sites can use reduced ordinate zero. Otherwise
take $j$ with $\bar H_{jj}\ne0$. Fix a nonsquare $\nu\in\mathbb F_p^\times$
and choose $\delta$ from $\{1,\nu\}$ so that $\bar H_{jj}/\delta$ is a square.
For a square root $t_j$ of that quotient set $t_i=\bar H_{ij}/(\delta t_j)$.
The rank-one identities give $\bar H_{ik}=\delta t_i t_k$ for every pair.
This uses one square class for the entire configuration, including when
some reduced ordinates are zero.

The graph for $(l,\delta)$ uses every $1\le a,b\le N/2$, computes $\bar x$
and $\bar h$ as above, and includes every $(\bar x,t)$ with
$\delta t^2=\bar h$. A pair is adjacent precisely when
$\bar d_l((\bar x_i-\bar x_j)^2+\delta(t_i-t_j)^2)$ is a positive grid
residue, which also determines its edge label. The positive anchor
labels are determined by the coordinates and exclude the anchors
from the candidate set. Every pair of distinct real sites has nonzero
reduced squared distance, hence remains distinct and adjacent.

## Exhaustion and recovery

The target clique has size $N-2$, so each of its vertices has degree at
least $N-3$ while all the others remain. Repeatedly removing vertices
of smaller degree preserves every target clique. The search orders the
surviving vertices by enumeration index. Each selection restricts later
candidates to the selected vertex's neighbors. A branch can be skipped
when the candidate count is below the number of vertices still needed.
These are the pruning rules. Each clique is counted once per graph.

The real ordered mean condition is equivalent to $\sum_{i<j}D(i,j)=N^2$.
The exact check starts the unordered sum at $\bar d_l$. Each choice adds
two anchor distances and the distances to all previously chosen vertices.
The comparison to $N^2$ modulo $p$ is necessary. A small prime can leave
additional survivors. For example, order six with $p=7$ leaves thirty
nonregular mean cliques, which all disappear at $p=19$.

The regular pattern test assigns the base to positions $0,l$ modulo $N$.
A candidate with anchor labels $a,b$ may occupy positions $a$ or $N-a$.
The search checks the folded distance from each proposed position to $l$
against $b$, and to every previously assigned position against the
corresponding edge label. A successful assignment is injective because
every pair label is positive, and is bijective because there are $N$
positions and sites. The residue map preserves the labels, so the real
distances are those of the corresponding regular vertices. Their squared
distances fix their Gram matrix relative to one vertex. Two independent
edge vectors then identify the entire realization up to isometry.

## Replay

From the repository root run

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/critical-radius/ChordGrid.lean
```

The program checks the prime and root order, distinct folded labels, and
the counts below. It checks each mean clique's regular label assignment
and fails on the first counterexample. Counts are summed over all bases
and both square classes. A regular polygon has two reflected configurations
for each non-diameter base and one for the diameter, where reflection
preserves the set. The counts agree for each base separately.

| Order | Prime | Root | Candidates | After degree pruning | Full cliques | Mean and regular |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 5 | 2 | 16 | 16 | 13 | 3 |
| 6 | 19 | 8 | 54 | 27 | 45 | 5 |
| 8 | 17 | 2 | 128 | 42 | 7 | 7 |
| 10 | 11 | 2 | 250 | 233 | 9 | 9 |
| 12 | 37 | 8 | 432 | 145 | 143 | 11 |
| 14 | 29 | 4 | 686 | 320 | 13 | 13 |
| 16 | 17 | 3 | 1024 | 1022 | 15 | 15 |
| 18 | 73 | 18 | 1458 | 313 | 323 | 17 |
| 24 | 73 | 7 | 3456 | 1938 | 575 | 23 |
| 30 | 151 | 23 | 6750 | 895 | 899 | 29 |
| 36 | 181 | 17 | 11664 | 3466 | 1295 | 35 |
| 42 | 211 | 26 | 18522 | 9372 | 1763 | 41 |
| 60 | 601 | 154 | 54000 | 3589 | 3599 | 59 |

An independent in-memory Python computation tabulated distances directly,
with adjacency encoded as integer bit sets. It gave the same counts.
Both checks use integer modular arithmetic throughout. The Lean run is
executable evidence. The geometric theorem uses the written reduction.

## Character phases and the diameter

The [grid theorem](walls-chord-grid.md) gives a polynomial test even
when the original data are off the grid. Assume $N$ even, $N$ distinct
planar sites, $\mathbb E D=2$ over ordered pairs and a nonprincipal
even Dirichlet character $\chi$ modulo $N$. Put $x=1-D/2$ and
$T_k(\cos\theta)=\cos(k\theta)$. The canonical weight is
$$
 w_\chi(D)=2\sum_{1\le k<N/2}\chi(k)T_k(x).
$$
It vanishes at zero by the character sum, since the omitted midpoint
is a nonunit. On any grid-valued table with mean two,
$\mathbb E T_k(x)=0$ for every unit $k$ by applying
$\zeta\mapsto\zeta^k$ to $\mathbb E x=0$. Hence $\mathbb E w_\chi(D)=0$,
even for complex characters.

On a regular polygon the difference of two independent vertex indices
is uniform modulo $N$. Expand $T_k$ into the two exponentials on the
grid and use $\chi(-k)=\chi(k)$. Orthogonality gives
$\mathbb E[w_\chi(D)T_n(x)]=\chi(n)$ for every $n\ge1$, including
nonunits. These are the coefficients of $q^n$ in the thermal germ
$$
 \frac12\,\mathbb E\left[w_\chi(D)
 \left(\frac{1-q^2}{1-2xq+q^2}-1\right)\right]
$$
by the geometric series. Every weight matching $w_\chi$ on the grid
gives the same regular germ.

To control values off the grid, take
$$
 B_0(D)=2\sum_{1\le k<N/2}\chi(k)
 \left((1-k/N)T_k(x)+(k/N)T_{N-k}(x)\right),\qquad
 V(D)=1-T_N(x).
$$
The two cosines agree on the grid. Their weighted angular derivatives
cancel there, so $B_0'(D)=0$ at interior grid points where $\sin\theta$
is nonzero. At the diameter use
$$
 B(D)=B_0(D)-B_0'(4)V(D)/V'(4),\qquad W(D)=(4-D)V(D).
$$
Here $V'(4)=-N^2/2$. Thus $B$ preserves all grid values and has zero
derivative at every positive grid point. The polynomial $W$ is
nonnegative on $D\ge0$, with double zeros at the positive grid points
and a simple zero at zero. Indeed $T_N(x)>1$ for $x<-1$ by evenness
and the hyperbolic cosine formula.

For some real constant $C$ depending only on $N,\chi$ the weight
$w=B-CW$ has degree at most $N+1$ and
$$
 -\Re\mathbb E w(D)\ \ge\ \mathbb E W(D).
$$
To see this, center the sites. Their squared norms sum to $N$, so
$D\le 2N$. Round each entry to a nearest grid value $d$. The zero
orders above and compactness give a uniform $K>0$ with
$|B(D)-B(d)|+|D-d|^2\le K W(D)$. Since there are only finitely many
rounded means, $|\mathbb E d-2|\le\sqrt{K\mathbb E W(D)}$ forces
$\mathbb E d=2$ whenever $\mathbb E W(D)$ is sufficiently small.
Then $\mathbb E B(d)=0$ by the unit conjugations. Thus
$|\mathbb E B(D)|\le K\mathbb E W(D)$ in that range. Elsewhere this
holds upon increasing $K$, by boundedness of $B$ on $[0,2N]$.
Take $C=K+1$. Consequently the real part of the mean weight vanishes
exactly for the regular polygon. This uses the freedom to change the
polynomial away from the grid.

For a quantitative gap, $A=N^2(\mathbb E d-2)$ is a cyclotomic
integer. Each conjugate has modulus at most $2N^2$ because unit
powers permute the grid. If $A\ne0$, its absolute norm from
$\mathbb Q(\zeta)$ is at least one, giving
$|\mathbb E d-2|\ge N^{-2}(2N^2)^{1-\varphi(N)}$.
