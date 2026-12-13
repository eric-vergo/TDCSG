# Four pentagonal windows from the switch limit

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Let $K$ be the convex hull of the fifth roots of unity, $\varphi$ the golden
ratio, and $\tau=\varphi-1$. Write $P(a)$ and $I(a)$ for the physical and
internal projections and $Y(u)$ for the five-neighbor centers of the switch
pattern with displacement $u$ in the internal test. The extraction theorem
identifies $Y(u)$ as the set of projections of weight-one labels with
$I(a)+u\in K$. [Pentagon extraction](walls-pentagon-star.md)

The Penrose convention assigns the windows $K,-\varphi K,\varphi K,-K$
to the weight classes $1,2,3,4$ modulo five. We use the representatives
$1,2,-2,-1$. Adding the all-ones label takes weights $-2,-1$ to $3,4$ while
preserving both projections. In each plane the projected coordinates of the
all-ones label sum the five fifth roots of unity. Our internal test $I(a)+u$
corresponds to translating the window by $-u$. Moody uses $\zeta\mapsto\zeta^3$
for the internal projection, which is the complex conjugate of our
$\zeta\mapsto\zeta^2$. All four pentagons are invariant under conjugation,
so the corresponding shift of Moody’s window is $-\overline{u}$.
[R. V. Moody, *Model Sets: A Survey*, p. 84](https://sophia.repo.nii.ac.jp/record/2026231/files/2000020527_46.pdf#page=85) ·
[J. Mazáč, *Patch frequencies in rhombic Penrose tilings*, Fig. 5](https://journals.iucr.org/a/issues/2023/05/00/nv5007/)

The adjacent-shift operator $T$ multiplies physical projections by $\tau$
and internal projections by $-\varphi$. It maps the weight-one layer
bijectively onto the weight-two layer. Indeed, writing $\mathbf 1$ for the
all-ones label, $T^2a+Ta=a+\operatorname{weight}(a)\mathbf 1$. Hence a
weight-two label $b$ has the weight-one preimage $b+Tb-\mathbf 1$.
The nonzero physical multiplier and injectivity at fixed weight give
uniqueness. Negating labels changes the signs of their weight and both
projections. For a label map with physical and internal multipliers $p,c$,
the transported test is $c I(a)+u\in cK$, equivalent to $I(a)+u/c\in K$.

Consequently the closed four-window projection set with displacement $u$ is

$$
Y(u)\;\cup\;\tau Y(-u/\varphi)\;\cup\;(-\tau)Y(u/\varphi)
\;\cup\;(-1)Y(-u).
$$

The equality holds for every $u$, including displacements for which projected
labels hit window boundaries. It concerns the closed-window point sets.
[Lean four-window theorem](../../TDCSG/Walls/PenroseWindow.lean)
