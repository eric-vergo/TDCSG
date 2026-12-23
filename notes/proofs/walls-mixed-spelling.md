# Signed mixed-order spelling at a single site

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Take the [two-disk system of Hearn, Kretschmer, Rokicki, Streeter and Vergo](https://arxiv.org/abs/2302.12950)
at centres $-1,1$. Write $A,B$ for the unrestricted clockwise rotations
with slopes $\lambda=\exp(-2\pi i/m)$ and $\mu=\exp(-2\pi i/n)$. A block is one
integer power of either rotation. Products act from the right. The
[actual generators](../../TDCSG/Physics/SpinMaskWord.lean) act only
in the respective closed disks. A block is active if its starting
point belongs to its disk. Every constituent turn, including an inverse
turn, has exactly the same distance to that centre.

## Theorem

Let $m,n\ge 3$ and $r\ge 25$. Suppose an unrestricted word $w$ takes $x$ to
$y$, both in the closed disk union at radius $r$. There is an entirely
active word $u$ at $x$ with

* the same **integer** sum of exponents at each centre,
* the same unrestricted affine map everywhere,
* the prescribed lifted action on every spinor over $x$.

For $r>25$ and endpoints in the open union, one radius $t<r$ suffices
for all the active tests, with the actual action evaluated at $r$.
In particular both conclusions apply at 26. The orders need no
arithmetic conditions beyond the two lower bounds.

These are Lean theorems
[`signed_closed` and `signed_strict`](../../TDCSG/Walls/MixedSpelling.lean).
The last conclusion concerns the whole input fibre at one site.
Elsewhere the piecewise disk word can follow different branches.
The number 25 is a sufficient bound.

## Proof

**Two-ended clearance.** A whole block increases the norm by at most
two in either direction, since its centre has norm one. In a word
of $K$ blocks taking $x$ to $y$, at the $i$th chronological block
the distance to its centre is at most both
$\Vert x\Vert+1+2(i-1)$ and $\Vert y\Vert+1+2(K-i)$. Averaging gives the bound
$(\Vert x\Vert+\Vert y\Vert)/2+K$. Thus six blocks with endpoints of norm at most 19
pass all tests at 25, including equality.
[Word calculus and clearance](../../TDCSG/Walls/MixedSpellingWord.lean)

**Extract short translations.** Keep the representative $R(i,j)=A^iB^j$
for the pair of signed totals. This uses the representative insertion
idea of [Schreier's lemma, Hulpke, Lemma I.16](https://www.math.colostate.edu/~hulpke/CGT/cgtnotes.pdf#page=16).
Here the labels range over $\mathbb Z^2$, so we give the full argument
without a finite-index assumption. Direct subtraction gives
$$
 A^kB^j(z)-B^jA^k(z)=C(k,j)=-2(1-\lambda^k)(1-\mu^j).
$$
Consequently $A^kB^j(B^jA^k)^{-1}$ translates by $C(k,j)$ with
both totals zero. Conjugating by $A^i$ rotates that displacement by
$\lambda^i$ in at most six blocks. Its norm is at most eight.

Write the word built so far as a translation by $d$ after $R(i,j)$.
Appending $B^k$ on the **right** changes only $j$. Appending $A^k$
there increases $i$ by $k$ and adds $-\lambda^i C(k,j)$ to $d$.
Induction gives a two-block representative followed by a finite sum
of the above short translations. The rotation factor and the minus
sign both matter. Keeping just the plane slope would discard the
distinction between a full turn and the empty word.
[Exchange and decomposition](../../TDCSG/Walls/MixedSpellingMoves.lean)

**Choose a grid.** For order $m$ put $p=\lceil m/6\rceil$. Since $m\ge 3$,
$m/6\le p\le m/3$. Thus $h=\lambda^p$ has $|\Re h|\le 1/2$. Choose $q$ the
same way for $n$. The two chord lengths $|1-h|,|1-\mu^q|$ lie in
$[1,\sqrt3]$, so $e=C(p,q)$ is nonzero and $|e|\le 6$.
The vectors $e,eh$ span the real plane since $h$ is nonreal.
Both and their negatives have zero-total spellings of at most six
blocks. [Grid construction](../../TDCSG/Walls/MixedSpellingGrid.lean)

**Round about a chosen origin.** Write the relative site as
$e(a+bh)$ with real $a,b$. If $|a|\ge|b|$ and $|a|\ge 1$, decrease
$|a|$ by one toward zero. The squared norm divided by $|e|^2$
drops by
$$
 2|a|-1+2\operatorname{sgn}(a)b\Re h
 \ge 2|a|-1-|b| \ge 0.
$$
Interchange the coefficients in the other case. The decrease can
vanish at a tie, but $|a|+|b|$ decreases by one. Stop when both
magnitudes are below one. The residual squared norm is at most
$36(1+1+1)=108\le 11^2$. For integer inputs both final coefficients
are zero. Every intermediate endpoint has norm at most the norm
of the chosen origin plus the initial relative norm. This proves
active rounding whenever that sum is at most 19.
[Rounding and cleanup](../../TDCSG/Walls/MixedSpellingRound.lean)

**Assemble the word.** First suppose $\Vert x\Vert,\Vert y\Vert\le 4$. The representative
takes $x$ into norm at most eight. Round about zero immediately and
after each extracted translation. Before any rounding the norm is
at most $11+8=19$. The simulated endpoint differs from $y$ by a
grid vector $a$ with $\Vert a\Vert\le 11+4=15$. Round about $y$ to remove it
exactly. This second pass stays within $4+15=19$. The two-ended
clearance test applies to every operation.

For a general endpoint choose a disk containing it. At distance
$s>3$ from the current centre, [turn toward the other centre](../../TDCSG/Supercritical/DescentAngle.lean)
with angular error at most $\pi/3$. The squared distance to that
centre becomes at most $s^2-2s+4<s^2-1$. Repeat until within
three of a centre and hence four of zero. This also works for
$m=n=3$. At a rim the first power stays active with weak tests.
If $D_x,D_y$ are the descent words, spell $D_y w D_x^{-1}$
between the reduced points. Precede this by $D_x$ and follow it by
$D_y^{-1}$. The descent totals cancel exactly. For open endpoints
choose a common smaller radius at least 25 containing both, then
apply the closed argument there.
[Core and endpoint proof](../../TDCSG/Walls/MixedSpellingCore.lean)

**Spin.** Let $F(z)$ be the upper triangular shear with diagonal one
and upper right entry $z$. Put $D(p)=\mathrm{diag}(p,\bar p)$.
For totals $(i,j)$ the retained phase is
$p=\exp(-\pi i/m)^i\exp(-\pi i/n)^j$. Each active block transports the
moving frame by its corresponding diagonal factor. This follows
from the [one-step matrix identity](../../TDCSG/Family/SpinMatrix.lean),
induction on positive powers and inversion at the reversed endpoint.
Composition gives $F(y)D(p)F(-x)$ in fixed coordinates.
The unrestricted slope is $p^2$, so agreement at $x$ gives agreement
of the affine maps. Replacing $-1$ by $m-1$ at the left disk would
change the phase by $-1$ even at the centre. Our exchanges never
make this replacement. Full turns on the closed rim have exactly the
same sign as inside. The [actual bundle proof](../../TDCSG/Walls/MixedSpelling.lean)
includes arbitrary input vectors.

## Uniform replay and the remaining common-word problem

The Lean theorem `replay` takes an unrestricted word of phase one
sending zero to $d$ in the closed union at 25. For $r>25$ a single
word acts by $x\mapsto x+d$ with unchanged moving-frame coordinates for
every $\Vert x\Vert<r-25$. Each unrestricted prefix is an isometry, so every
test distance increases by at most $\Vert x\Vert$. This is a uniform local
translation available for isolating one site.

Simultaneous prescribed frames on arbitrary finite injective lists
remain outside these Lean theorems. Applying the single-site proof
separately can disturb sites already placed. In a local correction,
if the common suffix has slope $\eta$, a displacement $d$ before the
suffix becomes $\eta d$ after it. The next test is to formalize that
conjugation with strict clearance for a pair separated by one rim,
then prove corrections fixing the other sites and connect the
resulting open sets. Achieving a prescribed continuation along a
given path is another constraint. The sharp uniform radius is open.

## Reproducible checks

Run `lake build TDCSG.Walls.MixedSpelling`, then
[`lake env lean --run scripts/walls/MixedSpelling.lean`](../../scripts/walls/MixedSpelling.lean).
The script checks theorem applications at $(3,7)$ and $(3,3)$ and
prints the axioms of the main results. An independent integer
calculation uses $\omega=\exp(-\pi i/3)$ and $\omega^2=\omega-1$ for orders $(3,6)$.
It compares a long excursion of commuting translations with a short
active spelling at 25. Both endpoints have norm at most four.
All 1,816 sampled pairs of words agree in endpoint and both totals.
Six further controls distinguish a full turn from inactivity and
an inverse from its positive completion at the two centres, the
outermost rims and exterior sites. These finite tests check
conventions independently of the general existence proof.
