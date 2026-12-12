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
| 102 | `re:56697,-31934,37914` | | `pow:122,82,50,166,-39,208` (predicted) |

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
The difference is zero. This argument identifies the squared threshold. The
displacement listed for step 102 is an exact vector with that squared norm;
its membership in the entering pairs was not checked.

The first two entering points on the left circle approach
$x=-1+p\simeq 0.2927288-0.9822718i$ along the line $x+\mathbb R d$ under the
affine scaling $z\mapsto x+e(z-x)$. Rotating the line about $-1$ through
$-2\pi/7$ makes it vertical. Indeed,
$$
2\zeta^{-1}d=(-4,-8,9,-26,18,-17),\qquad
\operatorname{Re}(\zeta^{-1}d)=0,\qquad
\operatorname{Re}(\zeta^{-1}p)=\frac{-5+3\theta_1-3\theta_2}{4}.
$$
The scaling of these points does not yet give a group word or a family of
words that generates further jumps.

## Bounds and a test of the boundary seed

The existing theorem
[`criticalRadius_eq_norm_two_sub_exp_iff`](../TDCSG/CriticalRadius/LensBranch.lean)
reduces equality at $g(7)=|2-\zeta|$ to an infinite orbit of the origin there.
The exact search exhausts that orbit after 155 points, with 28 disk tests on
the boundary. The next origin threshold is $27-16\theta_1+10\theta_2$ in
squared radius. This is an orbit computation outside the Lean kernel.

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
