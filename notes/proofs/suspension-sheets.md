# Five disjoint sections and the words between them

Eric Vergo and OpenAI GPT-6.3 Astra

Use $\zeta=\exp(2\pi i/5)$, $E=\zeta-\zeta^2$ and the
[fivefold chord return](suspension-itinerary.md) $T$. For $0\le j<5$ define

$$
S_j(t)=1+\zeta^j(tE-1),\qquad -1\le t<1.
$$

The letter $b$ rotates clockwise about $1$, so $S_j$ uses $j$ inverse
right turns. All five sections lie in the closed right disk. The point
$-E$ lies on its circle and the integer disk test accepts $E$.
Strict convexity puts the open chord in the open disk. Rotation about
the centre preserves all these distances.

## Recovering the label from the point

[`sheet_injective`](../../TDCSG/Suspension/Sheets.lean) proves that
$S_j(t)=S_k(s)$ forces $j=k$ and $t=s$. For distinct labels cancel the
common rotation, swapping the pair if needed. This leaves

$$
tE-1=\zeta^m(sE-1),\qquad m\in\{1,2\}.
$$

There is at most one solution for each $m$. Subtract two solutions and
cancel $E$ to obtain $t-t'=\zeta^m(s-s')$. The imaginary part forces
$s=s'$ since neither multiplier is real. The identities
$\zeta+\zeta^4=\varphi-1$ and $\zeta^2+\zeta^3=-\varphi$ give
$(t,s)=(\varphi-1,1)$ for $m=1$ and $(0,\varphi)$ for $m=2$.
Both violate $s<1$. The first intersection explains why the choice of
endpoint matters.

## A prescribed sheet change

Let $w(t)$ be the chosen chord word. To move from label $j$ to any
specified $k$, execute $b^j$, then $w(t)$, then $(b^{-1})^k$.
[`sheetWord_valid` and `sheetWord_apply`](../../TDCSG/Suspension/SheetsWords.lean)
prove that every letter is active at the critical radius and that the
endpoint is $S_k(Tt)$. The global word is

$$
z\longmapsto S_k(Tt)+u_{jk}(z-S_j(t)),\qquad
u_{jk}=\zeta^k(\zeta^j)^{-1}.
$$

For $j=0$ put $D_j(t)=0$ and otherwise put $D_j(t)=|tE-1|$.
By `sheetWord_cost` the required radius of this word is exactly

$$
\max\{D_j(t),\operatorname{wordCost}(w(t),tE),D_k(Tt)\}.
$$

Indeed each rotation block has constant distance to its centre.
On every open branch this maximum is strictly below the critical
radius. Whenever the radius exceeds the maximum, `sheetMotion_coeff`
gives the multiplier $u_{jk}^{-m}$ on the Taylor coefficient of order
$m$. The slopes telescope by `sheetSlope_trans`.

The destination label is a free input to this construction. A gluing
rule can choose it. These statements alone imply neither a first return
to the union of sections nor invariance under arbitrary disk words.
