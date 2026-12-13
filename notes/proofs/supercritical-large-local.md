# Local density for two large rotation orders

Eric Vergo and OpenAI GPT-6.3 Astra

Let $m,n\ge 7$, put $M=\min(m,n)$ and use equal disk radii $r$.
Every seed in the open ball

$$
B=\{z\in\mathbb C:|z|+1+100/M<r\}
$$

has an orbit whose closure contains $B$. In particular its orbit is infinite.
The orders can differ and need no common factor.
The Lean statements are
[`mem_closure_orbit_of_large_orders`](../../TDCSG/Supercritical/LargeLocal.lean#L359)
and [`infinite_orbit_of_large_orders_of_lt`](../../TDCSG/Supercritical/LargeLocal.lean#L397).
These conclusions concern the central ball. Extending density to the whole union
requires an additional argument taking seeds into that ball.

## Four translations with a common radius bound

Write $u=e^{-2\pi i/m}$, $b=e^{-2\pi i/n}$ and $d=7/M$.
Both $|1-u|$ and $|1-b|$ lie strictly between zero and one and are at most
$2\pi/M<d$. The unrestricted turns $A$ and $C$ about $-1$ and $1$ have
linear parts $u$ and $b$. Each moves zero by at most $d$, so each increases
the norm of any point by at most $d$. A word of $k$ such turns takes zero to
a point of norm at most $kd$. From a seed satisfying $|z|+1+kd\le r$, every
turn in this word acts inside its disk.

For two unrestricted words $f,g$ of length $k$ with $g(z)=f(z)+v$, start
at $y$ with $|y|+1+2kd\le r$. Their common input $f^{-1}(y)$ has norm
at most $|y|+kd$ since $f$ is an isometry. Thus both words are legal from
that input. Reversing the first path and following the second realizes
$y\mapsto y+v$. Interchanging the paths gives the negative step.

Now $C(A(z))-A(C(z))=w=2(1-u)(1-b)$, with $0<|w|\le 2d$.
Following both words by $j$ left turns gives the difference $u^j w$.
For $0\le j\le 3$ the words have length at most five. Hence
[the four steps](../../TDCSG/Supercritical/LargeLocal.lean#L122)
$\pm u^j w$ are legal for $|y|+1+10d\le r$.
On the open ball $|y|<D=r-1-10d$ these translations also preserve membership
in each orbit closure. Indeed, nearby points of the orbit remain in the
domain of the translation, and the translation is continuous there.

## An irrational rotation on a segment

Set $\alpha=2\cos(2\pi/m)-1$. It lies strictly between zero and one.
The cosine term $2\cos(2\pi/m)=u+u^{-1}$ is an algebraic integer strictly
between one and two, so it is irrational. Lean uses the
[irrationality result for orders at least seven](../../TDCSG/CriticalRadius/Nonempty.lean#L80).

Fix an orbit closure $S$ and $x\in S$ satisfying $|x|+2|w|<D$.
Take $j=0$ or $1$ and let $v=u^{j+1}w$. From $x+t v\in S$ with $0\le t<1$
apply the steps

$$
-v,\quad u^j w,\quad u^{j+2}w.
$$

The resulting point is $x+(t+\alpha)v$ since $\alpha u=1+u^2-u$.
If $t+\alpha\ge1$, apply $-v$ once more. Every intermediate point
lies within $2|w|$ of $x$. The first subtraction leaves coefficient
$t-1\in[-1,0)$, the second move adds one step length, and after the third
the coefficient is less than two. Thus the four available translations
[implement addition of $\alpha$ modulo one](../../TDCSG/Supercritical/LargeLocal.lean#L228).

Starting from $t=0$, the resulting parameters are dense in $[0,1)$.
Closedness of $S$ gives the whole segment, and replacing $w$ by $-w$ gives
the other half. The two choices of $j$ give directions $uw$ and $u^2w$.
Their quotient is nonreal. Every sufficiently small displacement from $x$
is a sum of short displacements along these directions, with the first
endpoint still satisfying the strict norm bound. Applying the segment
argument twice gives a neighborhood of $x$ in $S$.

## From a neighborhood to the ball

For $x\in B$ we have $|x|+2|w|<D$, since $10d+2|w|\le14d=98/M$.
Consequently $S\cap B$ is open and closed relative to $B$. When the seed
is in $B$, this intersection is nonempty, so connectedness gives $B\subseteq S$.
A finite orbit is closed and cannot contain a nonempty open ball.

The bound $100/M$ is sufficient. The argument makes no claim of optimality.
