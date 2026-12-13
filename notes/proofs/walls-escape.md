# Escape from a mobile point

Authors: Eric Vergo, OpenAI GPT-6.3 Astra

For $n\ge 2$, if $x$ lies strictly outside either closed disk, a single word
acts globally by a nonzero translation $d$ and is active at $x+kd$ for every
integer $k\ge 0$. This is `TDCSG.Exterior.exists_escape` in
[Escape.lean](../../TDCSG/Walls/Escape.lean).

## Choosing the word

Let $a$ be the centre of a disk with $|x-a|>r$, and $b$ the other centre.
Write $u=x-a$, $\zeta=\exp(2\pi i/n)$ and $p_j=\zeta^j(a-b)$.
Choose $j$ in $0,\ldots,n-1$ maximizing the real inner product
$\langle u,p_j\rangle$. Put $p=p_j$ and $d=p-\zeta p$.
The vector $d$ is nonzero. Three inequalities control the tests.

* $\langle u,p\rangle\ge 0$ because the $p_j$ sum to zero.
* $\langle u,d\rangle\ge 0$ by comparison with the next vertex, cyclically.
* $\langle p,d\rangle=|d|^2/2$ since $p$ and $\zeta p$ have equal length.

Read the word from left to right. Turn clockwise $j$ times about $a$, once
clockwise about $b$, then $j+1$ times anticlockwise about $a$.
The unrestricted map in coordinates relative to $a$ sends $v$ to

$$
\zeta^{j+1}\bigl(b-a+\zeta^{-1}(\zeta^{-j}v+a-b)\bigr)=v+d.
$$

At $x+kd$ the first block has distance $|u+kd|\ge |u|$ from $a$.
The middle test pulls back to the centre $a-p$, so its distance is
$|u+p+kd|\ge |u+p|>|u|$. Both weak inequalities follow by expanding
squared norms using the three inner products above. Strictness follows
from $p\ne 0$. The final block preserves distance from $a$, so all its
tests have distance $|u+(k+1)d|\ge|u|$. This proves activity for every $k$.
The middle test comparison at $k=0$ needs no eligibility hypothesis and
gives `exists_far_turn` even on the boundary.

## A shift transverse to two rays

For $n>2$ the primitive root $\zeta$ is nonreal, since a real unit root
has order at most two. Given an unrestricted word translating by $d\ne0$,
precede it by one clockwise turn and follow it by the inverse turn about
the same centre. This gives a translation by $\zeta d$. Appending the
original word gives a second option, $\zeta d+d$.

Both candidates $c$ are transverse to $d$. For a second direction $e\ne0$
and slope $s\ne0$, the two images $sc$ cannot both be parallel to $e$.
Otherwise their difference $sd$ would be parallel to $s\zeta d$, forcing
$\zeta$ to be real. Thus one candidate works in both frames, as proved in
[Transverse.lean](../../TDCSG/Walls/Transverse.lean).

## Why orbit classification needs order greater than two

At $n=2$ and any $r>0$, put $x=1+ir$ and $y=1-ir$. Both have distance
$\sqrt{4+r^2}>r$ from the left centre. The unrestricted right half-turn
takes $x$ to $y$, but its physical action fixes $x$ on the right boundary.

Every physical word from $x$ stays among the points
$P_k=x+4k$ and $Q_k=-2-x-4k$ for integers $k\ge0$. An active left
half-turn exchanges $P_k$ and $Q_k$. An active right half-turn exchanges
$Q_k$ and $P_{k+1}$. The remaining right move at $P_0$ is fixed, as is
every inactive move. No $P_k$ has the imaginary part of $y$, and every
$Q_k$ has real part at most $-3$. Hence $y$ is unreachable. See
[HalfTurn.lean](../../TDCSG/Walls/HalfTurn.lean).
