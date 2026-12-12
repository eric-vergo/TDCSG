# A candidate for the order-seven critical radius

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Let $\zeta=e^{2\pi i/7}$ and $\theta_j=\zeta^j+\zeta^{-j}$. The three large jumps
of the origin's orbit at steps 6, 24 and 102 in the
[threshold sweep](rank-conjecture.md#n--7-the-origins-orbit) fit an exact affine
scaling of the displacements at the first two jumps. The limit of the squared
displacements is
$$
A=\frac{115-57\theta_1+75\theta_2}{4},\qquad \sqrt A=1.62357803128285\ldots.
$$
This gives a candidate for the critical radius. Proving equality requires
finiteness at every smaller radius and an infinite orbit at $\sqrt A$.

## The three thresholds

Write `pow:c0,c1,...,c5` for $\sum_{j=0}^5c_j\zeta^j$ and `re:a,b,c` for
$a+b\theta_1+c\theta_2$. Let $t_k$ be the squared radius at step $k$ of the
origin sweep. At each of $t_6$ and $t_{24}$ there are exactly four entering
point–disk pairs. In each case they come from a single pair by conjugation
and by swapping disks and negating the point. The table gives the displacement
$v=z+1$ for one representative entering the left disk.

| Step | Squared radius | Prior orbit size | Displacement $v$ |
| --- | --- | ---: | --- |
| 6 | `re:299,-172,184` | 8,843 | `pow:10,4,6,10,-3,16` |
| 24 | `re:4389,-2514,2812` | 287,969 | `pow:50,26,10,54,2,55` |
| 102 | `re:56697,-31934,37914` | | `pow:122,82,50,166,-39,208` |

Put $e=1+2\theta_2$ and let $p$ and $d$ have the following power-basis
coordinates.
$$
2p=(3,-5,3,-6,3,-3),\qquad 2d=(17,13,9,26,-9,35).
$$
The identities $v_6=p+d$ and $v_{24}=p+ed$ follow by reducing products modulo
$\Phi_7(X)=1+X+\cdots+X^6$. Equivalently, recover $p$ by
$(v_{24}-ev_6)/(1-e)$ and take $d=v_6-p$. The factor $e$ is the reciprocal of
the Pisot unit $\theta_1^{-1}(1+\theta_1)^3$ identified in the
[earlier sweep analysis](rank-conjecture.md).
The same power-basis calculation gives
$$
|p+e^j d|^2=A+B e^j+C e^{2j},\quad
B=\frac{-249+144\theta_1-156\theta_2}{2},\quad
C=\frac{1579-919\theta_1+973\theta_2}{4}.
$$
The squared norm of $p+e^2 d$ is the entry at step 102 in the table. Its
physical value is $2.63595484699822401\ldots$ and its difference from $t_{24}$ has
field norm $131768$, both agreeing with the
[independently reproduced sweep](referee-report-engine-campaign.md#the-unit-for-n--7-claim-r).

The reproduced sweep determines the exact value of $t_{102}$ even from the
rounded physical value. The orbit at that step has conjugate modulus maxima
below $270$ and $1500$ in the embeddings $\zeta\mapsto\zeta^2,\zeta^3$.
Every entering displacement $z\pm1$ therefore has squared moduli below
$271^2$ and $1501^2$ there. The predicted value at step 102 has conjugates
between $0$ and those same bounds. Its difference from the actual threshold
is a real cyclotomic integer with physical value of magnitude below
$10^{-13}$, so its norm has magnitude below $10^{-13}\cdot271^2\cdot1501^2<1$.
The difference is zero. The walk below checks that the displacement listed
for step 102 belongs to an entering pair.

The first two entering points on the left circle approach
$x=-1+p\simeq 0.2927288-0.9822718i$ along the line $x+\mathbb R d$ under the
affine scaling $z\mapsto x+e(z-x)$. Rotating the line about $-1$ through
$-2\pi/7$ makes it vertical. Indeed,
$$
2\zeta^{-1}d=(-4,-8,9,-26,18,-17),\qquad
\operatorname{Re}(\zeta^{-1}d)=0,\qquad
\operatorname{Re}(\zeta^{-1}p)=\frac{-5+3\theta_1-3\theta_2}{2}.
$$
A construction that generates further jumps at all scales remains open.

## Four scaled returns of the boundary seed

Use the [normalized walk](coordinate-barriers.md#normalized-walk) at
$R=\sqrt A/2$. Write $B_1=\sin(2\pi/7)$, $B_2=\sin(4\pi/7)$,
$B_3=\sin(6\pi/7)$, and $u_*=\zeta^{-1}p/2$. The seed is on the left
layer at $u_*$ with orientation $\zeta$. Even switches add a root
of unity and odd switches subtract one, starting with switch 1. Put
$\delta=2(B_1-B_2+B_3)$. The following returns to the left layer
were checked in exact arithmetic outside Lean.

| $j$ | Coefficients of $e^j\delta$ in $(2B_1,2B_2,2B_3)$ | Switches from $u_*$ to $u_*+ie^j\delta$ |
| ---: | --- | ---: |
| 0 | $(1,-1,1)$ | 6 |
| 1 | $(1,-3,5)$ | 48 |
| 2 | $(9,-13,13)$ | 266 |
| 3 | $(17,-39,57)$ | 1452 |

To reproduce the walks, search breadth-first from the zero vector in
$\mathbb Z^7$ with $c$ representing $u_*+\sum_k c_k\zeta^k$.
From each vertex try $c\pm\mathbf e_k$ in order $k=0,\dots,6$,
using the minus sign when $\sum_k c_k=0$ and the plus sign when
$\sum_k c_k=-1$. Enqueue a vertex on its first visit if its squared
norm is at most $A/4$, recording its parent and switch index. The targets
are $(0,a,b,c,-c,-b,-a)$ for the triples in the table. Reversing the
parent list gives the walk. The triples also follow from multiplying by
$e$, which sends $(a,b,c)$ to $(-a+2c,b-2c,2a-2b+c)$.

For the exact checks, write each normalized point with denominator 4 in
the power basis, using $4u_*=(-5,3,-6,3,-3,0,3)$ in seven coordinates.
Multiply the numerator by its conjugate using cyclic convolution and
reduce the result to the basis $(1,\theta_1,\theta_2)$ using
$\theta_3=-1-\theta_1-\theta_2$. The sign of each squared norm gap can
be checked on the rational isolating interval
$[1.246979603717467061050009,1.246979603717467061050010]$
for the root $\theta_1$ of $X^3+X^2-2X-1$, with
$\theta_2=\theta_1^2-2$. On these four walks, the gap is zero at
the seed and strictly positive at all later vertices.

The last walk also identifies the step-102 entrant. Put
$\tau=\operatorname{Im}(\zeta^{-1}d)/2$. Exact multiplication gives
$(1-e^2)\tau=e^3\delta$, so translating the entire 1452-switch walk
by $ie^2\tau$ gives endpoints $\zeta^{-1}(p+e^2d)/2$ and
$\zeta^{-1}(p+d)/2$. For the squared norm checks, write
$ie^2\tau=e^2(h-\bar h)/8$ with $h=2\zeta^{-1}d$ as above. The
normalized squared norm has a strict maximum at the initial vertex, where it is
$t_{102}/4$. Reverse the walk and omit its last switch. Since the
forward walk begins with index 6, orienting the last right-layer point
by $\zeta$ gives the physical point $-1+p+e^2d$. Thus the
step-6 representative connects to this point at a radius strictly below
$\sqrt{t_{102}}$. The left disk admits it exactly at
$\sqrt{t_{102}}$, so the point and the left disk form an entering pair.

A numerical search for a family of partial translations closed under
rescaling by $e$, as in the [order-eight proof](proofs/critical-radius-n8.md#23-the-renormalization-lemma),
used words of at most 384 switches and allowed the physical chord in
either disk. Interval pruning with compositions of at most 65 maps
left no family. The 1452-switch witness itself includes a section of
1126 switches without a visit to either chart of that chord. Longer
words and additional chords remain possible routes to an infinite-orbit
certificate.

## Bounds and a test of the boundary seed

Lean proves that the origin orbit at $g(7)=|2-\zeta|$ is finite by enclosing it in
rotation cycles from a regular polygon and its central reflection in the intersection
of the disks. The branching-bound equality criterion then gives $g(7)<\mathrm{criticalRadius}(7)$.
[Finite orbit and strict bound](../TDCSG/CriticalRadius/LensCycles.lean) · [Equality criterion](../TDCSG/CriticalRadius/LensBranch.lean)

The exact orbit engine counts 155 points and 28 disk tests on the boundary.
It gives $27-16\theta_1+10\theta_2$ as the next squared radius where the origin
orbit grows.

A stronger all-seed lower bound comes from a cut-set certificate at
$r=1.615$. The generator found 79,876 circles and 113,412 maximal arcs and
the separate, float-free checker accepted the certificate. The
[certificate theorem](certificates.md#1-the-statement-being-certified)
implies finiteness at this radius and below. Together with
[attainment](../TDCSG/CriticalRadius/Attainment.lean), this gives
$1.615<\mathrm{criticalRadius}(7)$. The certificate was checked outside the
Lean kernel. An attempt to generate a certificate at $r=1.62$ reached the
500,000-piece cap.

For the boundary seed $x$ above, the exact search exhausts the orbit at
$r=1.623$ after 97,982 points. The same seed reaches the cap of 600,000 at
$r=1.623574$ (the published estimate), $r=1.623577$, and $r=\sqrt A$. These caps
give lower bounds on orbit size only. The three threshold calculations do
not yet provide a sharp all-seed lower bound or a proved upper bound near
$\sqrt A$.

## Reproduction

Use the local `tdcsg-orbit` executable. The first command reproduces the
155-point orbit and the sweep reproduces the first two jumps and confirms the
number of entering pairs. The two filtered orbit listings give a
representative entering point at each jump, without its displacement. Add
$1$ to each point and calculate its norm by $v\overline v$ modulo $\Phi_7$.

```sh
B=.lake/build/bin/tdcsg-orbit
$B orbit -n 7 --r2 touch --cap 100000 --no-conj
$B thresholds -n 7 --cap 1800000 --max-steps 25 --format lines
$B orbit -n 7 --r2 re:187,-150,-6 --cap 10000 --no-conj --format lines --conj-points |
  awk -F '\t' '$1 == "point" && $4 == "9,4,6,10,-3,16"'
$B orbit -n 7 --r2 re:5357,-3276,2852 --cap 350000 --no-conj --format lines --conj-points |
  awk -F '\t' '$1 == "point" && $4 == "49,26,10,54,2,55"'
$B certify -n 7 --r 1.615 --max-pieces 500000 --max-circles 150000 --out .lake/seven-1615.cert
$B check-certificate .lake/seven-1615.cert
$B orbit -n 7 --r2 re:115/4,-57/4,75/4 --start pow:1,-5,3,-6,3,-3 --scale 2 --cap 600000 --no-conj
```
