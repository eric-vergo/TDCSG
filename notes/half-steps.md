# Simple generators, their mirror lines and the half step

Authors: Eric Vergo, Claude · Apache 2.0, see [LICENSE](../LICENSE)

A *simple generator* turns the left disk counterclockwise by $2\pi\alpha/N$ and then the right disk
clockwise by $2\pi\beta/N$. In 2022 E. Vergo plotted single orbits of such generators, coloured each
point by the disk that placed it, and observed

1. a mirror line through both centers in the picture of both disks;
2. a mirror line in each colour alone, tilted by $\pi\alpha/N$ on the left and $-\pi\beta/N$ on the right;
3. for $\alpha=\beta$, that the left image and the mirrored right image line up, but share no point.

This note proves the exact statements behind all three, says when they fail, and studies when the two
colours of (3) fill the same region.

**The short answer.** The left turn followed by a reflection runs the generator backwards, which gives
the mirror lines. For equal turns the generator is the square of a simpler map $g$, the *half step*.
The two colours of (3) are the odd and the even points of one orbit of $g$.

| Claim | Status |
|---|---|
| Mirror lines (1), (2), for an orbit symmetric under $T$ | [Lean](../TDCSG/HalfStep.lean) (Section 3) |
| $f=g^2$ for equal turns; no common point on an infinite orbit | [Lean](../TDCSG/HalfStep.lean) (Section 4) |
| A code of odd period $q$ gives $f^qp=p$ | [Lean](../TDCSG/HalfStep.lean) (Section 5) |
| Even codes separate the colours; the ergodic alternative | written proof, not refereed (Section 5) |
| From a point where the circles meet, the colours spread over the same region | computed, not proved (Section 6) |

No search of the literature was made for this note. Maps that a reflection conjugates to their
inverse are well known as *reversible* maps.

## 1. Setting

Take disks of the same radius with centers $-c$ and $c$ on the real axis, $c>0$. The observations used
radius 1 and center distance $d=2c$; the rest of this repository uses centers $\mp1$ and radius $r=2/d$.
Let $|u|=|v|=1$, with no condition on the angles. Let

- $a$ multiply by $u$ about $-c$ in the closed left disk $L$ and fix all other points;
- $b$ multiply by $\bar v$ about $c$ in the closed right disk $R$ and fix all other points;
- $f=b\circ a$, the simple generator, with $u=e^{2\pi i\alpha/N}$ and $v=e^{2\pi i\beta/N}$;
- $S(z)=\bar z$, $M(z)=-\bar z$ and $\rho(z)=-z=SM(z)$.

$O$ is the two-sided orbit $\{f^kp:k\in\mathbb Z\}$. Running $f$ along $O$, the left disk places the
points $A=a(O\cap L)$, the *left image*, and the right disk places $B=b(a(O)\cap R)=O\cap R$, the *right
image*.

## 2. The reversal

$S$ preserves both disks and inverts every rotation about a real center, so $SaS=a^{-1}$ and
$SbS=b^{-1}$. Put $T=Sa$. Then

$$T^2=SaSa=1,\qquad aT=S,\qquad TfT=S\,a\,b\,a\,S\,a=S\,a\,b\,S=a^{-1}b^{-1}=f^{-1}.$$

In $L$ the map $T$ is the reflection in the line through $-c$ at angle $-\pi\alpha/N$; outside $L$ it is
$S$. Since $Tf^k=f^{-k}T$, one point suffices for the symmetry of a whole orbit:

**Lemma 1.** If $Tp\in O$ then $TO=O$.

This holds, among others, for the two centers and for every real point outside one of the disks. For
the left center and for real points outside $L$, $Tp=p$. For the right center and for real points outside $R$,
$bSp=p$, and $fT=baSa=bS$ gives $Tp=f^{-1}p$.

## 3. The mirror lines

**Theorem 2.** Suppose $TO=O$. Then

1. $A$ is symmetric in the line through $-c$ at angle $\pi\alpha/N$;
2. $B$ is symmetric in the line through $c$ at angle $-\pi\beta/N$;
3. $S$ exchanges $A\cap R$ and $B\cap L$;
4. $A\cup B$ is symmetric in the real axis.

*Proof.* $aO=STO=SO$, so $A=S(O\cap L)$. In $L$ the set $O$ is symmetric in the line at angle
$-\pi\alpha/N$, and $S$ turns this into (1). $O$ is also invariant under $fT=bS$, which in $R$ is the
reflection in the line at angle $-\pi\beta/N$; this is (2). Part (3) is $A\cap R=S(O)\cap L\cap R$ and
$B\cap L=O\cap L\cap R$. For (4) it remains to look outside the overlap. If $z\in A\setminus R$ then
$z=bz\in f(O)=O$, so $Sz\in SO\cap L=A$. If $z\in B\setminus L$ then $Sz=Tz\in O\cap R=B$. ∎

Part (3) explains why the overlap looks irregular in the plot of both disks. The picture is symmetric there
too, but the reflection exchanges the colours.

**When the lines are absent.** An orbit need not be symmetric under $T$. For $N=7$, $\alpha=1$, $\beta=3$,
$d=1$ the point $(1.0559,0.4468)$ has period 14, and its left image is off its mirror image by $0.197$.
So (1) and (2) are not true of every point. For the long orbits tested from random starts, the left image and
its reflection differ by at most 0.4 % in total variation on a $150\times150$ grid after
$3\cdot10^7$ steps, which suggests that their closures are symmetric. This is not proved.

## 4. Equal turns: the half step

Let $u=v$. Then $MaM=b$, so with $g=Ma$

$$\boxed{\,f=b\,a=MaMa=g^2.\,}$$

The half step $g$ turns the left disk and then exchanges the two sides. It reverses orientation, has
one circle of discontinuity instead of two, and $\rho g\rho=g^{-1}$, because $g=\rho T$.

The left image is $A=M(gO\cap R)$ and the mirrored right image is $MB=M(O\cap R)$. **Up to the common
mirror $M$, the two colours are the odd and the even points of the $g$-orbit of $p$ in the right disk.**

**Theorem 3.** $A$ and $MB$ have a common point only if $g^mp=p$ for some odd $m$. In that case
$A=MB$. In particular $A\cap MB=\varnothing$ whenever $O$ is infinite.

*Proof.* A common point gives $g^{2i+1}p=g^{2j}p$, so $g^mp=p$ with $m=2(i-j)+1$. Then $f^mp=g^{2m}p=p$
and $O$ is finite. Conversely $g^mp=p$ with $m$ odd gives $gO=O$. ∎

For finite orbits both cases occur. Take $p$ to be a point where the circles meet, radius 1:

| $N$ | $d$ | $g$-period | colours |
|---|---|---|---|
| 5 | 1 | 89 | the same set |
| 7 | 1.2 | 97 | the same set |
| 8 | 1.2 | 567 | the same set |
| 10 | 1.2 | 1777 | the same set |
| 9 | 1 | 100 | disjoint |
| 12 | 1.2 | 1398 | disjoint |

## 5. Do the colours line up?

The colours are disjoint as sets. Whether they fill the same region depends on the starting point.

**A symmetry test.** Let $X$ be a set with $TX=X$. Since $g=\rho T$, we have $gX=X$ if and only if
$\rho X=X$. For $X$ the closure of $O$, up to the action on the circles of discontinuity: when each
colour has its tilted mirror line, the colours fill the same region exactly when $O$ also looks the same
after a half turn about the midpoint.

**Islands.** The *code* of a point $p$ records for each $i\ge0$ whether $g^ip\in L$. An *island* is
the set of all points with a given periodic code. Let $q$ be the least period of the code.

**Theorem 4.**

1. If the code has an odd period $q$, then $f^qp=p$. So $f^q$ is the identity on the island.
2. If the least period $q$ is even, the odd and the even points of the $g$-orbit of $p$ lie in
   different islands.

*Proof.* (1) Along the code, $g^q$ is one isometry $G(z)=t+w\bar z$, and the code of $g^qp$ is again that
of $p$, so $g^{kq}p=G^kp$ for all $k$. $G^2$ is a translation. The orbit of $p$ is bounded, so the
translation is by $0$ and $f^qp=g^{2q}p=p$. (2) The code of $g^ip$ is the code of $p$ shifted by $i$.
Shifts by $i$ and $j$ agree only when $q\mid i-j$, so never for $i-j$ odd. ∎

So if some return of $f$ to an island is a rotation other than the identity, the least period is even, and the colours
sit in different islands. Islands with odd $q$ look like this: both colours visit every one of
them, at different points unless $p$ lies on the mirror line of $G$. In a sample of 4000
random points with codes followed for 40000 half steps, odd periods were rare: 50 points for $N=5$,
$d=0.9$ (periods 523 and 531), 14 for $N=8$, $d=1$ (period 71), and none for $N=13$, $d=1$ or
$N=\sqrt{41}$, $d=0.9$.

**Outside the islands** there is an alternative with nothing in between.

**Theorem 5.** Let $\mu$ be a $g$-invariant ergodic probability measure. Either $\mu$ is ergodic for
$f$, or there is a set $E$ with $\mu(E)=\tfrac12$, $f$-invariant and ergodic for $f$, such that $gE$
is the complement of $E$, up to null sets.

*Proof.* Suppose $E$ is $f$-invariant with $0<\mu(E)<1$. As $g^2E=E$, both $E\cup gE$ and $E\cap gE$ are
$g$-invariant, so of measure 0 or 1. The union has positive measure and the intersection has measure at
most $\mu(E)<1$, so $gE$ is the complement of $E$ and $\mu(E)=\frac12$. Every $f$-invariant set of
measure strictly between 0 and 1 thus has measure $\frac12$, so $E$ has no invariant part of
smaller positive measure. ∎

In the first case, for almost every starting point the colours are distributed in the same way. In the
second, they occupy sets with no overlap in measure. A lasting *partial* imbalance is
impossible, for almost every point of an ergodic measure.

## 6. Starting where the circles meet

The 2022 pictures were probably drawn from a point where the two boundary circles meet. The computation
supports this: for $N=13$, $d=1$ the orbit of that point reproduces the yellow wedges of the 2022 picture.

![Overlay for N = 13 after one million and after ten million steps](figures/half-step/overlay-13.png)

*$N=13$, $\alpha=\beta=1$, $d=1$, radius 1. Yellow: left image. Blue: mirrored right image. After
$10^6$ steps of $f$ (left) and after $10^7$ (right).*

After a million steps the colours are separated by a sharp zigzag line. Up to
$1.3\cdot10^6$ steps 18.5 % of the cells hold both colours. After $1.5\cdot10^6$ steps it is 83 %, and
after $1.7\cdot10^6$ it is 98 %: the orbit gets through once, and the colours mix. **The wedges are a long transient.**

This is not a rounding effect. [`overlap.cpp`](../scripts/half-step/overlap.cpp) keeps
the point in integer coordinates. In the first $10^7$ steps, 9 points lie on the circle to within
$3\cdot10^{-19}$, and all others are at least $5\cdot10^{-9}$ away from it, far above the evaluation error.

*Shared* is the share of the occupied cells of a $60\times60$ grid that hold both colours. *TV* is the
total variation distance of the colours on the grid.

| $N$ | $d$ | steps | shared | TV |
|---|---|---|---|---|
| 13 | 1 | $10^6$ | 0.185 | 0.94 |
| 13 | 1 | $10^7$ | 0.983 | 0.10 |
| 13 | 1 | $10^8$ | 0.991 | 0.43 |
| 13 | 1.4 | $10^7$ | 0.751 | 0.81 |
| 13 | 1.4 | $3.2\cdot10^7$ | 0.998 | 0.30 |
| 13 | 1.4 | $10^8$ | 0.998 | 0.32 |
| 7 | 1 | $10^6$ | 0.673 | 0.26 |
| 7 | 1 | $10^7$ | 0.941 | 0.29 |
| 7 | 1 | $1.5\cdot10^8$ | 0.903 | 0.20 |

The share can fall when the orbit enters new cells. In floating point the same happens for
$N=\sqrt{41}$, $d=0.9$ (0.974 after $10^6$ steps, 1.000 after $10^8$), and for $N=9$, $11$, $e$, $\pi$
and $\sqrt{50}$ at one distance each (at least 0.96 after $10^7$).

The TV distance does not settle. For $N=13$, $d=1$ after $10^8$ steps it is 0.43, but the first and the
second half of the *yellow* points alone differ by 0.42. The orbit spends long times near some islands,
and the imbalance of the colours is of the size of these fluctuations. So the data support a common
region and say nothing firm about equal distribution.

**Other starting points** behave differently (floating point, $8\cdot10^6$ steps):

| Start | $N=13$, $d=1$: shared | $N=\sqrt{41}$, $d=0.9$: shared |
|---|---|---|
| where the circles meet | 0.985 | 0.995 |
| midpoint | 0.991 | 0.997 |
| right center | 0.071 | 0.000 |

For $N=13$ the orbit of the right center closes up after 1 434 264 steps. For the midpoint,
$T0=g^{-1}0$: the tilted mirror exchanges the colours instead of preserving each of them.

## 7. Open questions

1. Is the orbit of the meeting point infinite in these examples? None of them closed up within the
   steps given, which proves nothing.
2. If it is, do the two colours have the same closure? By Section 5 it would be enough to show that this
   closure is symmetric under both $T$ and $\rho$.
3. What is the zigzag line? It looks like a chain of arcs that the orbit crosses very rarely. An exact
   description would give the time at which the colours mix.
4. For which $N$ and $d$ is there an island with an odd least period, and which $d$ give the
   meeting point an odd $g$-period?
5. Is the second case of Theorem 5 ever realised outside the islands?

## 8. Reproduction

```sh
g++ -O3 -march=native -o overlap scripts/half-step/overlap.cpp
./overlap 13 1 10000000 overlay.ppm     # Section 6, exact; a few seconds
g++ -O2 -o islands scripts/half-step/islands.cpp
./islands identities                    # Sections 2 to 4
./islands finite                        # table of Section 4
./islands census                        # Section 5
./islands starts                        # last table of Section 6
```
