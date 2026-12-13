# Exterior orbits from their endpoints

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $n\ge 3$ and $r\in\mathbb R$. Each exterior turn fixes its closed disk
and rotates the strict exterior. Write $G_n$ for the affine group obtained
by applying the turns everywhere, and let
$$
M_r=\{z: |z+1|>r\ \text{or}\ |z-1|>r\}.
$$
The [exterior orbit](../../TDCSG/Walls/Orbit.lean) of $x$ is
$$
\mathcal O_{n,r}(x)=
\begin{cases}
G_n x\cap M_r & x\in M_r,\\
\{x\} & x\notin M_r.
\end{cases}
$$
A boundary point of one disk remains mobile exactly when it lies strictly
outside the other. The word realizing a mobile endpoint can be chosen to
pass **every** exterior test and to have the prescribed global affine
formula, including its slope.

## Moving both endpoints out of the way

Take a word with affine formula $g(z)=sz+b$ and mobile endpoints $x$ and
$y=g(x)$. Its slope is nonzero since each turn is an isometry. Choose
[escape words](walls-escape.md) at $x$ and $y$ with displacements $d$ and
$e$. Each word can be repeated indefinitely at its own starting point.

We need a word translation $c$ transverse to $d$ such that $sc$ is
transverse to $e$. Put $\zeta=\exp(2\pi i/n)$. Conjugating the first
translation by a turn gives $\zeta d$, transverse to $d$ because $\zeta$
is nonreal. If $s\zeta d$ is parallel to $e$, then $sd$ is transverse to
$e$, so take $c=\zeta d+d$. Otherwise take $c=\zeta d$. These are the two
cases in [transverse_shift](../../TDCSG/Walls/Transverse.lean).
Conjugation by $g$ supplies a word translating by $sc$.

By the [detour lemma](walls-detour.md), for every sufficiently large
integer $K$ there are words $A,B$ active at $x,y$ with global translations
$Kc,Ksc$ respectively. Choose such a $K$ large enough for the original word
to be active at $x+Kc$. This is possible because $c\ne0$ and any fixed word
is active outside a bounded set. The full trajectory is
$$
x \xrightarrow{A} x+Kc \xrightarrow{g} y+Ksc \xrightarrow{B^{-1}} y .
$$
The last leg retraces an active word, so its tests also pass. For every
$z$, the identity $g(z+Kc)=g(z)+Ksc$ proves that the unrestricted action
of the concatenation is exactly $g$.

Conversely, deleting the inactive turns from any physical trajectory gives
an unrestricted word with the same endpoint. The complement of $M_r$ is
fixed pointwise and physical words are invertible, so no trajectory from
$M_r$ enters that complement.

## Which mobile orbits are dense?

For $x\in M_r$, [the density dichotomy](../../TDCSG/Walls/OrbitDensity.lean)
gives
$$
\overline{\mathcal O_{n,r}(x)}=\overline{M_r}
\quad\Longleftrightarrow\quad n\notin\{3,4,6\}.
$$

At orders $3,4,6$ the rotation factors belong to the triangular or square
integer lattice. Each unrestricted word is valid in the interior model for
some sufficiently large radius, since it makes finitely many tests.
The [lattice bound](../../TDCSG/Finiteness.lean) therefore writes each
endpoint as $ux+t$ with $u,t$ in the same lattice and $|u|=1$. Endpoints of
norm at most $R$ require $|t|\le R+|x|$, leaving only finitely many pairs.
The orbit is closed and cannot contain a neighbourhood of $x$.

For the other orders, fix a target $y$ anywhere in the plane. Choose an
auxiliary interior radius above the
[supercritical threshold](../../TDCSG/Supercritical/Equality.lean)
and large enough to contain both $x$ and $y$ in the left disk. Its interior
orbit from $x$ approximates $y$. Every such endpoint comes from an
unrestricted word, hence $G_n x$ is dense in the plane. Intersecting with
the open set $M_r$ gives density there at the original exterior radius $r$.

## Fivefold formula

At order five put $\zeta=\exp(2\pi i/5)$ and $E=\zeta-\zeta^2$. For mobile
$x$, [the exact orbit formula](../../TDCSG/Walls/OrbitFive.lean) is
$$
\mathcal O_{5,r}(x)=M_r\cap
\bigcup_{j=0}^{4}\left(\zeta^j(x+1)-1+2E\,\mathbb Z[\zeta]\right).
$$
The [global word formulas](../../TDCSG/Physics/CloudGlobal.lean) give
both inclusions before restriction to $M_r$. The five cosets can coincide,
for example when $x=-1$ is mobile.
