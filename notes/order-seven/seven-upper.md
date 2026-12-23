# An infinite order-seven orbit at the candidate radius

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

The four-word construction gives an infinite orbit at physical radius
$$
2R=\sqrt{\frac{115-57\theta+75(\theta^2-2)}4},
\qquad \theta=2\cos(2\pi/7).
$$
This is the candidate from the [threshold sweep](seven-candidate.md). The
proof constructs infinitely many points in one normalized walk component
at radius $R$. It uses four words, a substitution on those words, and
four polygons specifying where the words can be used. Lean checks the
finite certificate in the kernel and proves that the explicit physical
seed is algebraic. This orbit supplies the model for the scaled copy that
proves $r_c(7)\le 1.6235766<2R$.
[Lean proof of the infinite orbit](../../TDCSG/CriticalRadius/SevenUpper.lean) ·
[Close-pair proof of the stricter bound](seven-close-pair.md)

## Normalized walk and chart symmetries

Write $\zeta=\exp(2\pi i/7)$ and $e=2\theta^2-3$. Then $0<e<1$.
In the [normalized walk](../coordinate-barriers.md#normalized-walk),
each layer is a copy of the closed disk of radius $R$. A switch of index
$k$ subtracts $\zeta^k$ from a left-layer point or adds $\zeta^k$ to
a right-layer point. A switch is allowed when its endpoint lies in the
other disk. We start on the left at
$$
u=\frac{-5+3\zeta-6\zeta^2+3\zeta^3-3\zeta^4+3\zeta^6}{4}.
$$
This is the boundary seed $u_*$ of the [four scaled returns](seven-candidate.md#four-scaled-returns-of-the-boundary-seed).
An infinite component of the normalized walk implies an infinite
physical orbit at radius $2R$. Indeed, at each switch one can choose
the current rotation orientation so that the switch uses the specified
root of unity. The physical orbit of a finite set of points could only
give finitely many normalized positions, since there are two centers and
seven orientations.

For $f,s\in\{0,1\}$ and $k\in\mathbb Z/7\mathbb Z$, let $g=(f,k,s)$
act by
$$
g(z)=(-1)^s\zeta^k C^f(z),\qquad C(z)=\bar z.
$$
The symmetry swaps the two layers if $s=1$. These actions preserve the
walk, including the sign of the switch on each layer. Their composition
and a group automorphism $H$ are
$$
(f,k,s)(f',k',s')=(f+f',\ k+(-1)^f k',\ s+s'),
\qquad H(f,k,s)=(f,-k,s),
$$
where $f$ and $s$ are added modulo two. Put $M=-C$. On offsets,
$Mg=H(g)M$. The chart centered at $gu$ uses $g$ to identify offsets
with the chart centered at $u$. In particular, applying $H$ to a chart
conjugates its rotation factor and leaves its conjugation and layer
labels as they are.

## Words and substitution

For each type $T$, the word in the table starts on the left at $u+x$
and ends at $g_Tu+x+\Delta_T$ on the layer specified by $g_T$. The
displacement $\Delta_T$ is $e^2/4$ times the cyclotomic integer whose
coefficients in $(1,\zeta,\ldots,\zeta^6)$ are listed in the table.
A word is written in the order of its switches.

| Type $T$ | $g_T$ | Coefficients for $4\Delta_T/e^2$ | Word | Substitution |
| --- | --- | --- | --- | --- |
| $A$ | $(1,1,1)$ | $(1,1,0,2,1,2,0)$ | `606543212` | `ABCBABCBA` |
| $B$ | $(1,5,0)$ | $(-1,-2,-1,1,2,1,0)$ | `543210543210` | `BCB` |
| $C$ | $(1,1,0)$ | $(-1,-1,-2,-2,-1,0,0)$ | `60653212` | `DBCBCBD` |
| $D$ | $(0,0,1)$ | $(0,0,-2,0,0,2,0)$ | `606545606` | `ABCBDBCBA` |

Equivalently, one can fold both layers onto the left disk by negating
the right-layer coordinate. A switch of index $k$ then acts by
$z\mapsto\zeta^k-z$. After folding the final vertex, apply
$C^{f_T}\zeta^{-k_T}$ and subtract $u$. This sends the starting offset
$x$ to $g_T^{-1}(x+\Delta_T)$.

For a substitution $T\mapsto T_1\cdots T_m$ define the chart $h_j$ and
accumulated offset $p_j$ at the end of its first $j$ letters by
$$
h_0=1,\qquad p_0=0,\qquad
h_j=h_{j-1}g_{T_j},\qquad
p_j=p_{j-1}+h_{j-1}\Delta_{T_j}.
$$
The certificate verifies the exact identities
$$
h_m=H(g_T),\qquad p_m=eM\Delta_T.
$$
At each letter the required starting offset in its own chart is
$$
L_j(x)=h_{j-1}^{-1}(eMx+p_{j-1}).
$$

## Domains and induction

Let $P_T$ be the convex hull of the listed vertices for type $T$ in the
[certificate below](#finite-certificate). The checks show that the
base word for $T$ is valid for every $x\in P_T$ and that
$L_j(P_T)\subseteq P_{T_j}$ for every letter of its substitution.

For every $n\ge 0$ and $x\in P_T$, there is a walk from the left at
$u+e^nM^nx$ to
$$
H^n(g_T)u+e^nM^n(x+\Delta_T)
$$
on the layer specified by $g_T$. The base case is the checked word.
For the induction step, the vertex just before letter $T_j$ has position
$$
H^n(h_{j-1})u+e^nM^n(eMx+p_{j-1}).
$$
This holds at the start because $h_0=1$ and $p_0=0$. Apply the
induction hypothesis to $T_j$ with input $L_j(x)$ and transform the
walk by $H^n(h_{j-1})$. Its start is the displayed vertex, by
$H^n(h_{j-1})M^n=M^nh_{j-1}$. Its endpoint has the same formula with
$j-1$ replaced by $j$. The two exact identities at the end of the
substitution give the desired endpoint at level $n+1$.

Now $0\in P_A$ and $\Delta_A\ne0$. The walks of even levels from $u$
reach the distinct positions $g_Au+e^{2j}\Delta_A$ for all $j\ge0$.
This proves $\mathrm{criticalRadius}(7)\le2R$.

## Finite certificate

Let $B_1=\sin(2\pi/7)$. A row with triples $a$ and $b$ specifies the
vertex $(a(\theta)+iB_1 b(\theta))/8$, where triples give coefficients
in ascending order. The polygon vertex lists are counterclockwise.

| Type | Vertex indices |
| --- | --- |
| $A$ | 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 |
| $B$ | 11, 12, 13, 3, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23 |
| $C$ | 21, 14, 15, 16, 17, 18, 19, 20 |
| $D$ | 11, 12, 13, 24, 25, 26, 22, 23 |

| Vertex | $a$ | $b$ |
| ---: | --- | --- |
| 1 | $(-71,133,-61)$ | $(-158,-200,262)$ |
| 2 | $(-37,-4,27)$ | $(116,104,-158)$ |
| 3 | $(0,0,0)$ | $(0,0,0)$ |
| 4 | $(-9,6,1)$ | $(8,36,-34)$ |
| 5 | $(-73,-15,59)$ | $(-34,-60,70)$ |
| 6 | $(64,137,-151)$ | $(210,86,-204)$ |
| 7 | $(-49,58,-15)$ | $(-104,-348,346)$ |
| 8 | $(0,0,0)$ | $(72,72,-104)$ |
| 9 | $(-37,-4,27)$ | $(-44,-32,54)$ |
| 10 | $(-71,133,-61)$ | $(230,272,-366)$ |
| 11 | $(-47,9,23)$ | $(-18,-8,18)$ |
| 12 | $(-74,-8,54)$ | $(-92,-16,72)$ |
| 13 | $(33,-14,-10)$ | $(-12,62,-42)$ |
| 14 | $(15,-2,-8)$ | $(28,10,-26)$ |
| 15 | $(-18,12,2)$ | $(20,-16,0)$ |
| 16 | $(-17,5,7)$ | $(2,-4,2)$ |
| 17 | $(-60,32,13)$ | $(-52,-38,64)$ |
| 18 | $(-11,-26,28)$ | $(-100,-2,66)$ |
| 19 | $(16,-9,-3)$ | $(-26,6,12)$ |
| 20 | $(34,-21,-5)$ | $(-26,6,12)$ |
| 21 | $(24,-8,-9)$ | $(20,14,-24)$ |
| 22 | $(-33,14,10)$ | $(12,-22,10)$ |
| 23 | $(-70,10,37)$ | $(-16,-22,28)$ |
| 24 | $(70,-10,-37)$ | $(16,62,-60)$ |
| 25 | $(47,-9,-23)$ | $(18,48,-50)$ |
| 26 | $(74,8,-54)$ | $(92,56,-104)$ |

The arithmetic uses $\theta^3=-\theta^2+2\theta+1$ and coordinate
pairs $(X,Y)$ representing $X+iB_1 Y$. With $\beta=1-\theta^2/4=B_1^2$,
multiply pairs by
$$
(X,Y)(X',Y')=(XX'-\beta YY',XY'+YX').
$$
In these coordinates $\zeta=(\theta/2,1)$, conjugation negates $Y$,
and squared norm is $Q(X,Y)=X^2+\beta Y^2$. Reduce all coefficients
to rational quadratics in $\theta$. Equalities are checked by comparing
the reduced coefficients. To check the sign of $a+b\theta+c\theta^2$,
use the isolating interval
$$
[l,r]=[1.246979603717467061050009,\ 1.246979603717467061050010].
$$
A zero coefficient triple has sign zero. Otherwise the rational lower
bound is $a+\min(bl,br)+\min(cl^2,cr^2)$ and the corresponding upper
bound uses maxima. All signs needed below are resolved by these bounds.

1. For each type $T$, compute the base positions $v_0=u$ and
   $v_i=v_{i-1}+(-1)^i\zeta^{k_i}$ for the word's indices $k_i$.
   Check that $v_{\lvert w_T\rvert}=g_Tu+\Delta_T$ and that the
   word length has parity $s_T$. For each $v_i$ and each vertex $x$
   of $P_T$, check $R^2-Q(v_i+x)\ge0$. Of the 434 gaps, the four
   zeros are the start and end tests for type $A$ at vertices 3 and 4,
   respectively, and type $B$ at vertices 3 and 16. The remaining
   gaps are positive. Convexity of the disk extends the checks from
   the vertices to every point of $P_T$.

2. Compute $h_j,p_j$ from the substitution and check the two final
   identities. For each vertex $x$ of $P_T$ and each letter $T_j$,
   compute $q=L_j(x)$. Use the ordered vertices
   $z_0,\ldots,z_{d-1}$ of the target polygon. For some
   $i\in\{1,\ldots,d-2\}$, all three determinants
   $$
   \det(z_i-z_0,q-z_0),\quad
   \det(z_{i+1}-z_i,q-z_i),\quad
   \det(z_0-z_{i+1},q-z_{i+1})
   $$
   are nonnegative. For every fan triangle, also check the strict sign
   $\det(z_i-z_0,z_{i+1}-z_0)>0$. The determinant uses the $(X,Y)$ coordinates,
   which have the same orientation as the complex plane since $B_1>0$.
   All 32 fan triangles have strictly positive determinant. Testing
   them in the displayed order gives a containing triangle for all
   260 images. By affineness each image of an entire
   polygon lies in the target polygon.

## Lean certificate

The Lean certificate stores each offset $x$ as the integer coefficients
of $16x$ in the powers of $\zeta$. It checks the words and substitutions
in the folded coordinates. Each word checks the disk inequality at its
start, at every switch, and at its endpoint. Each substitution starts at
$eMx$ for a source vertex $x$ and checks polygon membership before every
letter using the given fan triangle. Its final offset is compared with
$eM F_T(x)$, where $F_T$ is the base word followed by the folded change
of coordinates and subtraction of $u$.

Multiplication of the coefficient vectors uses cyclic convolution.
To compare two offsets, subtract the last coefficient from each entry
of each vector, using $1+\zeta+\cdots+\zeta^6=0$. The disk and
triangle checks reduce to integer quadratics in $\theta$ and use
$1.246979603717467<\theta<1.246979603717468$. Disk tests accept zero
gaps, including the boundary seed. Side tests accept points on an edge,
and each tested triangle must have strictly positive orientation.

The checked certificate gives `TDCSG.Seven.infinite_orbit_candidate`,
`TDCSG.Seven.infinite_GG_candidate`, and
`TDCSG.Seven.criticalRadius_le_candidate`.
