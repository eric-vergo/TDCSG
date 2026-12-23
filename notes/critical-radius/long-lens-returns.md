# A sixth-order upper bound from long lens returns

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Written proof outside Lean.

Let $A_r$ and $B_r$ turn the closed disks of radius $r$ centered at $-1$ and $1$
clockwise through $\theta=2\pi/n$ and fix the rest of the plane. Write
$r_c(n)=\inf\{r:\langle A_r,B_r\rangle\text{ is infinite}\}$,
$q=e^{-i\theta}$ and $g(n)=|2-q|$.

**Theorem.** There are absolute constants $C>0$ and $N\in\mathbb N$ such that for every
$n\ge N$ the group $\langle A_r,B_r\rangle$ has an infinite orbit at $r=g(n)+C\theta^6$.
In particular, as $n\to\infty$,
$$
0\le r_c(n)-g(n)=O(n^{-6}),\qquad
r_c(n)=1+\theta^2-\frac{7}{12}\theta^4+O(\theta^6).
$$

## Two-step connections

Put $x=2\theta$ and $h=\sec\theta-1$. All estimates below are as $x\to0^+$ through the
given orders, uniform in the specified bounded parameters. Enlarge the group by negation
and conjugation. Negation swaps $A_r$ and $B_r$, and conjugation inverts both rotations.
The added symmetries commute and normalize the original group, so each enlarged orbit is
a union of at most four original orbits of the same cardinality. It suffices to produce
an infinite enlarged orbit.

Define
$$
F(z)=h-e^{-ix}(z-h).
$$
The unrestricted left and right rotations are $A(z)=-1+q(z+1)$ and $B(z)=1+q(z-1)$.
Their composition satisfies $-B(Az)=-q^2z-(1-q)^2=F(z)$ because
$h(1+q^2)=-(1-q)^2$. The enlarged group thus realizes $z\mapsto F(z)$ whenever
$|1+z|\le r$ and $|1+F(z)|\le r$. The second inequality is precisely the right disk
test $|Az-1|\le r$, since $B$ preserves distance to $1$.

The transformations
$$
Q_\sigma(z)=\sigma h+e^{-2ix}(z-\sigma h),\qquad \sigma\in\{1,-1\},
$$
are $F^2$ and its conjugate by negation, respectively. For real $s$, introduce the
coordinates
$$
L_s(w)=he^{ix}(2is\sin x+w),\qquad R_s(w)=he^{-ix}(2is\sin x+w).
$$
Then $Q_\sigma(L_s(w))=R_{s+\sigma}(w)$, by
$1-e^{-2ix}=2ie^{-ix}\sin x$. Applying $Q_1$ and then $Q_{-1}^{-1}$ connects
$L_s(w)$ to $L_{s+2}(w)$ with the same $w$.

For fixed $D>0$, suppose $|s|\le7$ and
$$
|w|\le Dx^3,\qquad |\operatorname{Re}w|\le Dx^4. \tag{1}
$$
The endpoints of each $Q_\sigma$ step have norm $O(x^3)$, using $h=O(x^2)$.
Their left disk tests therefore cost at most $1+O(x^3)$, which lies below $g(n)$ for large
$n$ since $g(n)=1+x^2/4+O(x^4)$. For the middle test of $Q_1$, use
$$
1+F(L_s(w))=1+h(1+e^{-ix})-h(2is\sin x+w).
$$
The first two terms combine to $q(2-q)$, of modulus $g(n)$ and imaginary part $O(x^3)$.
The remaining perturbation has norm $O(x^3)$ and real part $O(x^6)$, so expanding the
squared modulus bounds it above by $g(n)^2+O(x^6)$. For $Q_{-1}$ apply the same estimates
after negation, using $-L_s(w)=L_{-s}(-w)$. Since $g(n)\ge1$, these connections and their
reverses are available at radius $g(n)+K_Dx^6$ for some fixed $K_D$.

## Three long returns

Let $M$ be the largest odd integer at most $\pi/x-2$ and put $k=(\pi/x-M)/4$, so
$1/2\le k<1$. For $j\in\{k,k+2,k+4\}$ put $m=M-4(j-k)$ and $a_j=(2j+1)x$.
For all sufficiently large orders $m$ is a positive odd integer and $mx=\pi-4jx$.
In particular $F^m(z)=h+e^{4ijx}(z-h)$. Substitution gives
$$
F^m(L_j(w))=R_{-j}\big(e^{2ia_j}w+i e^{ia_j}C_j\big),\qquad
C_j=4j\sin x\cos a_j-2\sin(2jx).
\tag{2}
$$
Here $C_j=O(x^3)$ uniformly because the linear terms cancel.

To verify every step of the long return, write
$$
1+F^l(L_j(w))=1+h+h e^{iu}V,\qquad
V=e^{2ijx}\big(1-e^{ix}(2ij\sin x+w)\big),
$$
where $u=-(l+2j)x$ for odd $l$ and $u=\pi-(l+2j)x$ for even $l$. For $0\le l\le m$
one has $a_j\le |u|\le\pi$. The smallest absolute phase for odd $l$ is at $l=1$.
For even $l$ it is at $l=m-1$, since $mx=\pi-4jx$.

Write $\alpha=\operatorname{Re}V$ and $\beta=\operatorname{Im}V$. The Taylor expansion
$$
V=1+(2j^2+2j)x^2+O(x^3)
$$
gives $\alpha-x^2>0$ for small $x$, $\beta=O(x^3)$ and $|V|^2=1+O(x^2)$. Since
$\sqrt{x^4+\beta^2}\le x^2+\beta^2/(2x^2)$,
$$
\begin{aligned}
\operatorname{Re}(e^{iu}V)
&\le(\alpha-x^2)\cos a_j + |V-(\alpha-x^2)|\\
&\le\alpha\cos a_j+O(x^4)\\
&=\operatorname{Re}(e^{-ia_j}V)+O(x^4)
 =\cos x-\operatorname{Re}w+O(x^4).
\end{aligned}
$$
The second line uses $1-\cos a_j=O(x^2)$ and the third uses
$\beta\sin a_j=O(x^4)$. Thus by (1) every left distance along the return satisfies
$$
|1+F^l(L_j(w))|^2
\le (1+h)^2+2(1+h)h\cos x+h^2+O(x^6)=g(n)^2+O(x^6).
$$
The error bound is uniform even though $m$ grows with $n$. Both tests for each $F$
step are among these distances. By enlarging $K_D$ to cover this estimate, all three
returns are available at radius $g(n)+K_Dx^6$ for inputs satisfying (1).

The identity $\overline{R_{-j}(w')}=L_j(\overline{w'})$ and the two-step connections
give a map from $L_k(w)$ to $L_k(J_j(w))$. Connect first from $L_k(w)$ to $L_j(w)$,
take the long return (2), conjugate, then connect back. The map in the $w$ coordinate is
$$
J_j(w)=e^{-2ia_j}\overline{w}-i e^{-ia_j}C_j.
$$
Each $J_j$ is an involution. From (1) its output has size $O(x^3)$ and real part
$O(x^4)$, since $a_j=O(x)$ and $C_j=O(x^3)$. Consequently, for inputs satisfying
(1) and any fixed bound on the number of $J_j$ applications, one may increase $D$
to cover every intermediate coordinate in such a composition. The corresponding
$K_D$ then covers every constituent move, including the connections back to $L_k$.

## An infinite orbit on a bounded segment

The maps $P_0=J_{k+2}\circ J_k$ and $P_1=J_{k+4}\circ J_{k+2}$ have the common linear
part $E=e^{-8ix}$. The constant term of $J_{j+2}\circ J_j$ is
$i e^{-ia_{j+2}}(e^{-4ix}C_j-C_{j+2})$. Thus $T=P_0\circ P_1^{-1}$ translates by
$$
v=i e^{-ia_{k+4}}\Delta,\qquad \Delta=C_k-2\cos(4x)C_{k+2}+C_{k+4}.
$$
The sine terms of $C_j$ cancel in $\Delta$ by the sum identity for the two arguments
$2(k+2)x\pm4x$. Applying the cosine addition formulas to the other terms yields
$$
\Delta=-16\sin x\sin(4x)\sin((2k+5)x).
$$
Hence $v\ne0$ for small $x>0$, with $|v|=O(x^3)$ and
$|\operatorname{Re}v|=O(x^4)$.

Conjugating $T$ by $P_0$ and by $P_0^{-1}$ gives translations by $Ev$ and $E^{-1}v$.
Their composition translates by $\tau v$, where $\tau=E+E^{-1}=2\cos(8x)$. Since $E$
is a root of unity, $\tau$ is an algebraic integer. For large $n$ it lies strictly between
$1$ and $2$, so it is irrational. The translations by $v$ and by $-\tau v$ are each
a fixed-length composition of the $J_j$, since $J_j^{-1}=J_j$. For every starting
coordinate $w=tv$ with $0\le t\le1+\tau<3$, the bounds (1) hold with a common constant.
Using the composition bounds above, choose one radius $g(n)+K_Dx^6$ that realizes both
translations on the entire segment.

Start at $w=0$, which represents the physical seed $L_k(0)$. Translate by $v$ when
$t\le\tau$ and by $-\tau v$ otherwise. This keeps $t$ in $[0,1+\tau]$. A repeated
coordinate would give $a-b\tau=0$ for nonnegative integer step counts $a,b$ with
$a+b>0$, which is impossible. Since $L_k$ is injective, the seed has an infinite
enlarged orbit and therefore an infinite original orbit. With $x=2\theta$ this is the
required upper bound.

The branching bound gives $g(n)\le r_c(n)$.
[Lean branching bound](../../TDCSG/CriticalRadius/LensBranch.lean)

Finally $g(n)^2=5-4\cos\theta=1+2\theta^2-\theta^4/6+O(\theta^6)$,
and the square root gives $g(n)=1+\theta^2-7\theta^4/12+O(\theta^6)$.
