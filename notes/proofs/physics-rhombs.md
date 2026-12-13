# Six matched Penrose fans in a fivefold disk orbit

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

**Result.** For every $r\ge\sqrt{79-46\varphi}$, the orbit of zero under
$GG_5(r)$ contains all the vertices of each of the six fans below. Each fan
consists of thin and thick Penrose rhombs surrounding one vertex, with
matching arrows on the shared edges. The four side lengths decrease by a
factor of $1/\varphi$ at each step. This already happens **strictly below**
$\sqrt{3+\varphi}$, so these finite configurations alone cannot detect the
transition to an infinite group.

[The Lean file](../../TDCSG/Physics/Rhomb.lean) proves the finite claims in
`TDCSG.Five.Rhomb.orbit_fans`, `patch_radius_lt`, `side_gap`, `norm_side`,
`side_ne_zero` and `Hit.mem_orbit`. The interpretation of the local check
uses [N. G. de Bruijn, *Algebraic theory of Penrose’s non-periodic tilings
of the plane*, I, §§2 and 5](https://new.math.uiuc.edu/oldnew/quasicrystals/papers/debruijnPenrose.pdf).
The pentagrid extension argument below is a written proof.

## Reproducing the geometry

Use $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$, $q=-\zeta^3=e^{\pi i/5}$ and
$v_j=2(\varphi-1)^k E q^j$. The vector $v_0$ points at $18^\circ$ from the
positive real axis. For each consecutive pair $i,j$ of listed rays, including
the wrap to the first, draw the polygon

$$c,\quad c+v_i,\quad c+v_i+v_j,\quad c+v_j.$$

All sides have length $2|E|/\varphi^k$. The angle at $c$ is
$36^\circ((j-i)\bmod 10)$ with the residue in $0,\ldots,9$. Gaps 1 and 4
give thin rhombs, gaps 2 and 3 thick. The gaps are positive, below 5 and
sum to 10. Each rhomb lies in the convex sector spanned by its two rays,
so the interiors are disjoint and the sectors complete one turn.
A tuple for $c$ lists coefficients of $1,\zeta,\zeta^2,\zeta^3$.

| Fan | $k$ | $c$ | Rays | Gaps | Central index $h$ | Word for $c$ |
|---|---:|---|---|---|---:|---|
| A | 1 | 0 | 0 2 4 6 | 2 2 2 4 | 1 | empty |
| B | 1 | 0 | 0 2 4 8 | 2 2 4 2 | 1 | empty |
| C | 1 | 0 | 0 3 6 | 3 3 4 | 2 | empty |
| D | 2 | (7,4,2,7) | 2 6 9 | 4 3 3 | 2 | `abaBABABA` |
| E | 3 | (2,−4,4,−2) | 2 4 8 | 2 4 4 | 1 | `abaBAB` |
| F | 4 | (9,7,0,14) | 3 5 9 | 2 4 4 | 4 | `abaBABAABABBABAAB` |

For a physical replay, start every word at zero. Read from left to right.
Lowercase `a`, `b` rotate clockwise by one fifth of a turn about $-1$, $+1$
respectively. Uppercase denotes the inverse. Rows follow the same cyclic
order as the table, so the second radial endpoint of each tile is given
by the next row in its fan.

| Fan | $i,j$ | Word for $c+v_i$ | Word for $c+v_i+v_j$ |
|---|---|---|---|
| A | 0,2 | `ababb` | `Ab` |
| A | 2,4 | `ABABA` | `bA` |
| A | 4,6 | `BABAA` | `abAA` |
| A | 6,0 | `ABAbabababa` | `abaBABABABB` |
| B | 0,2 | `ababb` | `Ab` |
| B | 2,4 | `ABABA` | `bA` |
| B | 4,8 | `BABAA` | `BABabababaa` |
| B | 8,0 | `babABABABAB` | `BAbb` |
| C | 0,3 | `ababb` | `abaBABAb` |
| C | 3,6 | `abaBABABABA` | `abaBABABABBABaa` |
| C | 6,0 | `ABAbabababa` | `abaBABABABB` |
| D | 2,6 | `BABAb` | `babABABABAb` |
| D | 6,9 | `ABA` | `babABAbb` |
| D | 9,2 | `bb` | `BABabababaabb` |
| E | 2,4 | `ABAbab` | `BABAA` |
| E | 4,8 | `BABababbabaababbabAA` | `BABababbabaBABBABa` |
| E | 8,2 | `BABabababaa` | `babABABBABA` |
| F | 3,5 | `abaBABAABABabaabaBABAABABa` | `abaa` |
| F | 5,9 | `BABababbabaBABBABababa` | `babABABBABAbabbabAB` |
| F | 9,3 | `ABAba` | `ABAbabaababABAABAbabaababba` |

### What the words prove

The integer cyclotomic model checks every prefix against the closed disk
of the next letter. At $x$ with next centre $s$, the exact test is
$79-46\varphi-|x-s|^2\ge0$. The model also checks the final coordinate tuple
against the specified point. The theorem `hit_of_check` turns these two
checks into an actual disk-valid word. No candidate is accepted on the
basis of floating-point proximity. Going between vertices can be done by
reversing the first word with inverses and following the second. In
particular the drawn edges need not be single puzzle moves or traces of
continuous rotations. The radius bound is sufficient, with no claim of
minimality.

### Local matching

In units of $v_0$, even rays are positive fifth roots of unity, and odd
rays are their negatives. In de Bruijn’s index convention a step on ray
$i$ changes the index by $s_i=(-1)^i$. The four labels of a tile in polygon
order are $h,h+s_i,h+s_i+s_j,h+s_j$. Lean checks that they lie in
$\{1,2,3,4\}$. These give exactly the index arrangements in §5 of de
Bruijn’s paper. Green double arrows point $2\to1$ or $3\to4$. Thus both
tiles agree on a shared green edge. A red edge links 2 and 3. For the
two arrowed prototiles in Fig. 1, the two red arrows on a common edge
agree when the two angles at the same endpoint are both acute or both
obtuse. The function `seam` checks this condition at every common ray.
In A, B, E and F every radial edge is green. In C and D the red edges
have obtuse angles on both sides.

### Extension to a Penrose tiling, ignoring the disk restriction

Here is an independent construction using de Bruijn’s §4 and Theorem 5.1.
Take a pentagrid mesh containing zero with open inequalities

$$-1 < u_m(z)-\lambda_m < 0,\qquad
u_m(z)=\operatorname{Re}(z\zeta^{-m}),\qquad m=0,\ldots,4.$$

Choose integer $K_m$ with $\sum K_m=\sum\lambda_m=h$, and take grid shifts
$\gamma_m=K_m-\lambda_m$. Then $\sum\gamma_m=0$, and the mesh has ceiling
coordinates $K_m$. Its boundary normals give the rays of the dual fan.
The following triples of data suffice up to rotation.

| Rays | $20\lambda$ | Bounds enclosing all inactive $u_m-\lambda_m$ at the corners |
|---|---|---|
| 0 2 4 6 | (2,3,3,2,10) | (−0.69,−0.15) |
| 0 3 6 | (2,9,9,2,18) | (−0.72,−0.26) |
| 0 2 6 | (2,2,7,2,7) | (−0.62,−0.02) |

For clarity, the bounds can be checked entirely in $\mathbb Q(\sqrt5)$.
For ray $i$ the outward normal is $q^i$, and the supporting distance
$b_i$ is $\lambda_{3i\bmod5}$ for even $i$, $1-\lambda_{3i\bmod5}$ for odd
$i$. Write $C_t=\cos(t\pi/5)$. At the intersection of the lines for
consecutive normals $i,j$, substitute

$$
u_m=\frac{(b_i-C_{i-j} b_j)C_{i-2m}+(b_j-C_{i-j} b_i)C_{j-2m}}
{1-C_{i-j}^2}.
$$

This is the inverse of the two-normal Gram matrix. For $t=0,1,2,3,4,5$
the values of $2C_t$ are $2,\varphi,\varphi-1,1-\varphi,-\varphi,-2$,
extended by evenness and period ten. Reducing by $\varphi^2=1+\varphi$
and using $1.61803<\varphi<1.61804$ gives the displayed bounds for the
three unused grid families at every corner. The listed consecutive
intersections thus satisfy every other constraint strictly. The normals
surround the origin, so these are exactly the mesh sides.

These strict inequalities persist under sufficiently small perturbations
of $\lambda$ of fixed sum. Each possible triple intersection imposes a
proper affine hyperplane in this parameter space. Indeed one can change
the shift of the third line and compensate with a fourth family while
keeping the first two lines fixed. Avoiding countably many such hyperplanes
gives a regular pentagrid with the same mesh type. By Theorem 5.1 its dual
has a Penrose arrowing. Translate, rotate and scale to the specified fan.
The first row gives A and B, the second C and D, the third E and F.
When a rotation interchanges the two direction signs, replace each index
$t$ by $5-t$, which preserves the arrows.

## What the picture cannot establish

The three fans at zero are alternatives. In A the gap from 4 to 6 is
filled by a thick rhomb. In B that same open sector lies partly inside a
thin rhomb from 4 to 8. The two choices overlap, so their union cannot
be a tiling. Membership in the orbit alone does not choose which edges to
draw. A plane tiling cannot have all its vertices in this bounded orbit.
No identification of the photographed overlay’s exact scale, centre,
matching rule or construction follows from these witnesses.

There is also a graph obstruction. In the pulled-back centre graph of
[`Five.Labels`](../../TDCSG/CriticalRadius/Five/Labels.lean), edges join
weight-zero labels to weight-one labels by adding a unit vector. Two
distinct lower labels with a common upper neighbour have a difference
$e_i-e_j$ with $i\ne j$. Its positive and negative entries determine the
two directions uniquely, so the common neighbour is unique. This is
`TDCSG.Five.centerGraph_no_four_cycle`, valid for every radius and window
centre. Any rhomb interpretation using four distinct labels must therefore
use more than these elementary graph edges.
