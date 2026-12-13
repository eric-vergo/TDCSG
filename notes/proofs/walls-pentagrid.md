# Five line families and the four-window set

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Write $d_j=\zeta^j$ and $C_j(x)=\operatorname{Re}(x\overline{d_j})$.
For an internal displacement $u$, draw the lines on which one of the
five heights
$$
H_j(x)=C_j(x)-\tfrac25 C_{2j}(u)
$$
is integral. An open cell has label $a$ when
$a_j-1<H_j(x)<a_j$ in every direction. The
[window theorem](../../TDCSG/Walls/PentagridWindow.lean) identifies
the projected labels of these cells with the four-window Penrose set
at every generic displacement.

## Why this displacement works

For real coordinates $t_j$, put $P(t)=\sum_j t_j d_j$ and
$I(t)=\sum_j t_j d_j^2$. The [Fourier identities](../../TDCSG/Walls/Pentagrid.lean)
are
$$
\sum_j H_j(x)=0,\quad P(H(x))=\tfrac52 x,\quad I(H(x))=-u,\qquad
5t_i=\sum_j t_j+2 C_i(P(t))+2 C_{2i}(I(t)).
$$
The first three follow by expanding each real part as half a number
plus half its conjugate and summing powers of fifth roots. In the
last identity the coefficient of $t_j$ is five for $j=i$ and zero
otherwise.

For a cell point take $t=a-H(x)$. Its coordinates lie in $(0,1)$,
sum to the weight of $a$, and satisfy $I(t)=I(a)+u$. Conversely,
given such coordinates, let $x=\frac25P(a-t)$. The three projections
of $H(x)$ and $a-t$ agree, so inversion gives equality. Weak strip
inequalities give the same correspondence for $[0,1]^5$. The
[cube-slice formula](../../TDCSG/Walls/PenroseSlice.lean) translates
the open case into the four pentagonal windows.

## Why a crossing involves exactly two families

A [generic shift](../../TDCSG/Walls/PenroseGeneric.lean) excludes
$2C_j(u)\in\mathbb Z[\varphi]$ for every $j$, by taking the zero label.
Every triple of directions has the form $i,i\pm1$ or $i,i\pm2$
modulo five. Write $A=H_i$, $B=H_{i+1}+H_{i-1}$ and
$C=H_{i+2}+H_{i-2}$. The adjacent and diagonal sums of unit directions
give
$$
2C_{2i}(u)=-B-3A+(2B+A)\varphi
          =C-2A-(2C+A)\varphi.
$$
Thus neither triple can have three integral heights.

For a closed-strip label, some remainder coordinate must therefore
lie strictly between zero and one. Its weight is one of $1,2,3,4$.
On those levels a generic shift selects the same labels in the closed
and open cube slices. Every closed-strip label consequently occurs
on an open cell, including each of the labels meeting at a crossing.
