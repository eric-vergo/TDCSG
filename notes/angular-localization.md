# Angular localization of infinite folded components

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

Written proof outside Lean.

Put $\theta=2\pi/n$ and $q=e^{i\theta}$. The folded graph in physical units
has vertices $Z$ with $|Z|\le r$. An edge joins $Z$ to $2q^l-Z$ if the
second endpoint is also in the disk. The root directions are the directions
of $q^0,\ldots,q^{n-1}$.

**Theorem.** Fix $C_0\ge0$. There are $C$ and $n_0$, depending only on $C_0$,
such that for $n\ge n_0$ and $r\le1+\theta^2+C_0\theta^4$, every vertex in
an infinite folded component has angular distance at most $C\theta^{4/3}$
from a root direction. For odd $n\ge n_0$ with $n_0$ sufficiently large,
the two switch states with the same displacement and opposite disk labels
cannot both lie in infinite components. These conclusions apply at the
critical radius by the long lens return bound.
[Folded graph](folded-potentials.md) · [Long lens returns](long-lens-returns.md)

In this radius range, $r^2<1+9\tan^2(\pi/n)$ also holds for sufficiently
large $n$. The square of the radius is at most $1+2\theta^2+O(\theta^4)$,
while the right side is $1+\tfrac94\theta^2+O(\theta^4)$.

## Coordinates along a ray

The case $r<1$ has no edges because the two endpoints would have sum
$2q^l$ and hence the sum of their norms would be at least $2$.
Assume $r\ge1$ and take an injective ray from a vertex in an infinite
component. This exists because the graph has degree at most $n$. Each
vertex on the ray has a neighbor and hence $2-r\le |Z|\le r$.

At the initial vertex take a nearest root direction $q^j$ and write
$$
Z=q^j(1+w),\qquad w=\theta^2 x+i\theta d.
$$
Initially $|d|\le r\sin(\theta/2)/\theta\le0.51$ for small $\theta$.
Whenever $|d|\le0.55$ and the real part of $q^{-j}Z$ is positive, the radial
bounds give $x=O(1)$ uniformly. The upper bound on $|Z|^2$ gives
$$
x\le 1-\frac{d^2}{2}+O(\theta^2). \tag{1}
$$
Every implied constant in the proof can be chosen in terms of $C_0$.

Suppose a vertex in these coordinates has a step with label $l$. Write
$\rho=|Z|$ and let $\alpha\in[-\pi,\pi]$ be the angle from $q^l$ to $Z$.
The test $|2q^l-Z|\le r$ implies
$$
1-\cos\alpha\le\frac{r^2-(2-\rho)^2}{4\rho}
\le\frac{r-1}{2-r}\le\theta^2+O(\theta^4).
$$
Thus $|\alpha|\le(\sqrt{2}+o(1))\theta$. The angle from $q^j$ to $Z$ has
absolute value at most $(0.55+o(1))\theta$. Since $\sqrt{2}+0.55<2$, there
is an integer $k\in\{-1,0,1\}$ with $l=j+k$ modulo $n$.

Use $j'=j+2k$ as the next chart index, with no rounding of the new angle.
For $k=0$ the update is $w'=-w$. For $k=\pm1$ it is
$$
w'=-q^{-2k}w+2(1-\cos\theta)q^{-k}.
$$
Call these steps middle and outer, respectively. The outer formula gives
$$
d'=-d+O(\theta^2),\qquad x'=-x+1-2kd+O(\theta^2). \tag{2}
$$
The real part of $1+w'$ stays positive for small $\theta$ since $x'$ is
bounded by this formula. As long as the bound $|d'|\le0.55$ holds, the
radial bounds again give the original uniform bound for $x'$.

Set $D=|d|$ at the initial vertex. Suppose $D\ge K\theta^{1/3}$, with $K$
to be chosen. Fix $\gamma=1/16$, choose a fixed $L$ with $2/L\le\gamma/4$,
and put $M=\lceil L/D^2\rceil$. We will use the first
$$
T=2((n+4)M+1)
$$
steps of the ray. At original step index $t$ put $\sigma=(-1)^t$.
The signed value $\sigma d$ changes by at most $O(\theta^2)$ per step, by
(2) and the exact middle update. The total change in this prefix is at most
$O(T\theta^2)=O(\theta/D^2)$. Its ratio to $D$ is at most $O(K^{-3})$.
Choose $K$ large enough to make this change at most $D/20$. These bounds
apply inductively through the whole prefix. The estimates for the next
step hold from the current chart, and the new estimate gives
$D/2\le |d'|\le (21/20)\cdot 0.51<0.55$, so the chart bounds apply at the
new vertex as well.

There are no consecutive middle steps on the injective ray because they
repeat the same involution. There is therefore at most one middle step
between two outer steps. Two consecutive outer steps with opposite $k$
also backtrack because their absolute labels are $j+k$ and $j+2k-k$.
For two outer steps of opposite $k$ separated by one middle, applying (2),
then negation, then (2) with $-k$ gives $x'''=-x+2+O(\theta^2)$. But (1)
and $|d|,|d'''|\ge D/2$ give
$x+x'''\le2-D^2/4+O(\theta^2)$, a contradiction for small $\theta$.
All outer steps in the prefix therefore use a single $k\in\{-1,1\}$.

Immediately after any outer step, (1) gives $x'\le1-D^2/8+O(\theta^2)$.
Combining (1) at the preceding vertex with (2) gives
$$
x'\ge d^2/2-2kd+O(\theta^2)\ge -0.94875+O(\theta^2).
$$
Consequently $|x'|\le1-\gamma D^2$ for small $\theta$, since $D\le0.51$ and
$\theta^2/D^2\to0$ uniformly in the range under consideration.

## Periodicity of the signs

Index the states immediately after outer steps by $m=0,1,\ldots,N$.
There are at least $(n+4)M+1$ such states in the chosen prefix, so take
$N\ge(n+4)M$. At these states write
$$
X_m=\sigma_m x_m,\qquad H_m=\sigma_m d_m,\qquad
W_m=\theta^2X_m+i\theta H_m.
$$
A middle step leaves $W$ unchanged because both the sign and $w$ reverse.
The update from one post-outer state to the next therefore satisfies
$$
\begin{aligned}
X_{m+1}-X_m &= 2k H_m+\sigma_{m+1}+O(\theta^2),\\
H_{m+1}-H_m &= O(\theta^2),\\
W_{m+1} &= q^{-2k}W_m+\sigma_{m+1}2(1-\cos\theta)q^{-k}.
\end{aligned} \tag{3}
$$
The last equality is exact. Throughout, $|X_m|\le1-\gamma D^2$.

In any consecutive block of $4M+1$ states, two of the first $M+1$ values
of $X$ differ by at most $2/M\le\gamma D^2/4$. This follows by partitioning
$[-1,1]$ into $M$ intervals of length $2/M$. Let $p$, with $1\le p\le M$,
be the separation of the two indices. For every pair of states $m,m+p$
in this block put
$$
\delta_m=\operatorname{dist}(X_{m+p}-X_m,2\mathbb Z).
$$
By (3), the difference between consecutive values of $X_{m+p}-X_m$
is an element of $2\mathbb Z$ plus an error of size $O(p\theta^2)$.
Indeed the two signs in that difference subtract to $0$ or $\pm2$, and
$|H_{m+p}-H_m|=O(p\theta^2)$. The distance to $2\mathbb Z$ is
$1$-Lipschitz and invariant under adding an even integer. Therefore
$|\delta_{m+1}-\delta_m|=O(p\theta^2)$ whenever the two pairs are in the
block. Propagating from the chosen pair in either direction gives
$$
\delta_m\le\gamma D^2/4+O(M^2\theta^2)\le\gamma D^2/2.
$$
The last inequality holds by further increasing $K$, since
$M^2\theta^2/D^2=O(\theta^2/D^6)=O(K^{-6})$.

Because $|X_{m+p}-X_m|\le2-2\gamma D^2$, the closest even integer is then
$0$, so $|X_{m+p}-X_m|\le\gamma D^2/2$. Applying (3) to two consecutive
pairs now bounds $|\sigma_{m+p+1}-\sigma_{m+1}|$ by
$\gamma D^2+O(M\theta^2)<1$. Thus the two signs coincide. The word of
$4M$ signs obtained by omitting the first state of the block has period
$p\le M$.

Every consecutive $4M$-letter block of $\sigma_1,\ldots,\sigma_N$ therefore
has a period at most $M$. Extend each such block to an integer-indexed
periodic word using one of its periods. Two successive extensions agree
on an overlap of length $4M-1\ge2M$. If their periods are $p_1,p_2$, this
overlap contains $p_1$ consecutive positions as well as their translates
by $p_2$. The first extension therefore also has period $p_2$, since its
values at all residues modulo $p_1$ agree with their $p_2$ shifts. Both
extensions now have period $p_2$ and agree on at least $p_2$ consecutive
positions, so they agree everywhere. Applying this to all neighboring
blocks proves that the whole sign word has a common period $p\le M$.

## The repeated state and the two layers

In the last equation of (3), each successive block of $p$ steps beginning
at post-outer state $1$ uses the same signs and hence the same affine map
$W\mapsto\mu W+\beta$, where $\mu=q^{-2kp}$. We have $2M<n$ for small
$\theta$, because $M=O(\theta^{-2/3})$. Thus $\mu\ne1$ and $\mu^n=1$.
The geometric sum of its first $n$ powers is zero. After $np$ outer moves
$W$ has returned to its value at state $1$. The sign has also returned,
and the chart index advanced by $2knp$, a multiple of $n$. Hence the
original vertex $Z$ has repeated, contradicting injectivity. There were
enough states because $1+np\le N$.

The initial coordinate must therefore satisfy $D<K\theta^{1/3}$. Since
$\arg(q^{-j}Z)=\arctan(\theta d/(1+\theta^2 x))$, its absolute value is
$O(\theta^{4/3})$.

For a switch state of displacement $z$ and disk label $c=\pm1$, the folded
coordinate in physical units is $Z=-cz$. Each switch gives one folded
edge, and every folded path lifts from either choice of starting label
by alternating the labels. The projection has fibers of size at most
two, so a folded component is infinite exactly when the switch component
from a preimage is infinite. For odd $n$, the direction of $-q^j$ is at
angular distance $\theta/2$ from the closest root directions. If the two
states $(z,-1)$ and $(z,1)$ had infinite components, the theorem applied
to $z$ and $-z$ would give $\theta/2\le2C\theta^{4/3}$, which fails for
small $\theta$.
