# Which fivefold orbits carry Penrose crops?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**A seed carries both prescribed Penrose crops exactly when its closed orbit
is infinite and the radius exceeds the first critical radius.** Write
$O_r(x)$ for the orbit of $x$ under signed turns of the closed disks
centred at $-1,1$. A forward turn rotates clockwise by $2\pi/5$. Put
$R=\sqrt{3+\varphi}$, $T(x)=\min\{r:O_r(x)\text{ is infinite}\}$,
$\zeta=e^{2\pi i/5}$ and $h_k=2(\zeta-\zeta^2)(\varphi-1)^k$.

[Hearn et al., pp. 32 and 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=4)
give the critical chord and mention quasicrystals above criticality.
The following Lean test fixes the placement and the observation. Hearn's
original seed and sampling remain unknown.

## A fixed anchor

In [`PenroseCropTransport`](../../TDCSG/Walls/GoldenDescentPenrose.lean)
choose one anchor $a$ before the crop radius $L$. At every sufficiently
large $k$, every corner $q$ of every tile meeting the closed crop in
either limiting tiling must satisfy $a+h_k q\in O_r(x)$. Each of the
ten signed fifth roots $d$ gets one translation word, valid at every
$a+h_k p$ with $|p|,|p+d|\le L+4$. Every letter must fire.

The [transport theorems](../../TDCSG/Walls/PenroseWindowTransport.lean)
distinguish closed and strict access to the anchor.

| Choice | Necessary and sufficient | Lean theorem |
| --- | --- | --- |
| Fixed $a$ | $a\in O_r(x)$ and $T(a)<r$ | `penroseCropTransport_iff` |
| Some $a$ | $R<r$ and $T(x)\le r$ | `exists_anchor_iff` |
| Some $a$ with a common smaller radius from $x$ | $T(x)<r$ | `exists_strict_penroseCropTransport_iff` |

The side words force $T(a)<r$ by the three-direction argument below.
Consequently $a$ itself carries the crops. Take a tile through zero.
Every presentation of it shares an extreme corner, so the placements
from $x$ and from $a$ meet. Hence $a\in O_r(x)$. Conversely, when
$R<r$ and $T(x)\le r$, [closed orbit descent](walls-cut-descent.md)
reaches arbitrarily small anchors. The first path can touch the rim.
One smaller radius then suffices from the chosen anchor for every crop.

For fixed $a$ joined to $x$ by an unrestricted word, the infimum is
$\max(T(x),T(a))$ (`fixed_anchor_price` in the script). With the anchor
free, the infimum $T(x)$ is attained exactly when $T(x)>R$. At attainment,
every site strictly reachable from a witness anchor has first price
$T(x)$ from $x$. A cheaper path would allow a strict return to the
anchor, contradicting preservation of $T$ along strict paths at the
seed threshold. This includes all late crossing-tile corners
(`PenroseCropTransport.corner_prices`).

## What a full lens costs

At scale $h\ne0$ and centre $c$, let $B\ge R/2$ replace $L+4$.
[Three directions](../../TDCSG/Walls/PenroseWindowLower.lean) suffice for

$$
r\ge T(c)+(B-R/2)|h|.
$$

Shrink each lens to $R/2$. The ball around each retained source of
radius $(B-R/2)|h|$ fits the original tests. The
[one-word ball identity](../../TDCSG/Continuation/RadiusPatch.lean)
subtracts that margin from the activation radius. Starting at $t=0$
in $[-\varphi/2,\varphi/2)$, add $\zeta$ then $\zeta^4$ if
$t<1-\varphi/2$, and subtract $1$ otherwise. The intermediate point
satisfies $|t+\zeta|^2\le(3+\varphi)/4$. This irrational rotation by
$\varphi-1$ modulo $\varphi$ forces an infinite orbit at $c$.

At $h=h_k$ the [upper bound](../../TDCSG/Walls/PenroseWindowCost.lean)
on the infimum is $T(c)+B|h_k|$. Descend near zero, apply a rotated
[translation word](physics-single-seed.md), and reverse the descent
from the shifted endpoint. Requiring all differences in $\mathbb Z[\zeta]$
makes this upper bound exact for every $B>0$, since arbitrarily small
golden steps remove the loss in the lower bound. The
[exact price is attained](walls-midpoint-lens.md) even when $T(c)=R$.
For just ten directions on a fixed physical disk
$B=\rho/|h_k|$, $\rho>0$, the infimum tends to $T(c)+\rho$
(`tendsto_sInf_penroseWindow`).

## Checks and limits

Run `lake build TDCSG.Walls.PenroseWindowTransport` and
[`lake env lean scripts/walls/PenroseWindow.lean`](../../scripts/walls/PenroseWindow.lean).
The script checks an infinite orbit without transport at $R$, the
[forty-site pin](walls-pin-germ.md), and finite matched and unmatched
rhomb patches below $R$. Those finite patches do not certify full
lenses. The proof does not decide the vertex-only test at all scales or
select a tiling from an unfiltered orbit. A next test is to compare the
minimum cost of a word on the whole lens with its cost restricted to
actual tile edges of the same displacement.
