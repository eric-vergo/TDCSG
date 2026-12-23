# A rare orbit marker and a narrow area test

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## The tip pair in an orbit chart

![Two fivefold chart crops and the physical overlap controlling their limiting patch frequency](../figures/physics/correlation-marker.svg)

The dark panel uses seed $5$, chart $0$, with an internal crop of radius $9$ at each disk
radius. A ring marks an anchor $u$. Its partner is $u-5$ in the internal chart and lies $10$
units to its left in the physical plane. The crops have $295$ and $363$ occupied sites at
$r=4$ and $r=9/2$. Requiring both endpoints inside the crop gives one and seven drawn links,
respectively. The theoretical frequency counts occupied anchors in the crop and tests their
partners in the full chart.

At four the whole chart shown has exactly one occurrence, at $u=0$. In every eligible chart
at four, existence of this pair is equivalent to nonrepetitivity and to belonging to the
physical orbit of $5$. The equivalence concerns the entire chart. Seeing the marker in a
finite crop suffices to certify the orbit.

In the physical diagram the marker requires $x$ and $x-10$ both to lie in the full window
$K_r$. For $4\le r<5$, only the facing disks can meet. The resulting acceptance body is
$\overline B(1,r)\cap\overline B(9,r)$, a singleton at four. The uniform patch-frequency theorem gives
the limiting fraction as the area of this body divided by the area of $K_r$. Thus the
fraction tends to zero at four, uniformly over eligible seeds, chart indices and crop
centres. Every enlargement above four gives a positive limit with the same uniformity.
The two drawn link counts are finite checks. [Uniform patch-frequency theorem](walls-patch-frequency.md)

The checked statements are `CorrelationPlate.marker_displacement`,
`marker_orbit`, `marker_transition`, `marker_body`, `marker_zero_uniform`,
`marker_positive_uniform` and `tip_crop_image`.

## Two sites in an area register

![Two internal crops at distant probes and the nested physical lenses](../figures/physics/correlation-lens.svg)

For a weight-zero label $a$, the physical displacement is $2\operatorname{proj}(a)$
and the internal displacement is $\operatorname{internal}(a)$. The plate uses two exact
chords. The columns give unsigned separations.

| Label difference | Physical distance | Internal distance |
|---|---:|---:|
| $[-2,4,-3,-3,4]$ | $2p=-5+7\sqrt5$ | $(5+7\sqrt5)/2$ |
| $[-14,14,-7,-7,14]$ | $2q=-35+21\sqrt5$ | $(35+21\sqrt5)/2$ |

In the chart seeded at $q$, label $0$ has physical endpoint $+q$. The right-hand site uses
label $-\texttt{farLabel}$, with internal coordinate $(35+21\sqrt5)/2$ and physical endpoint
$q+2\operatorname{proj}(-\texttt{farLabel})=-q$. Translating labels by $-\texttt{farLabel}$
registers the crop seeded at $-q$ as the crop around that right-hand site in the first
chart. Each crop has internal radius five and contains $139$ sites. The broken axis marks
the distance between the crops.

For half-separation $h\in\{p,q\}$ and common midpoint zero, joint occupation in sector $r$
integrates the input density over $L_r(h)$, the intersection of the acceptance windows
centred at the two sites. For $r\in\{4,5\}$ and the displayed chords, this is the
intersection of disks of radius $r$ centred at $\pm(h-1)$. Both radius-four lenses are
empty. At radius five, $5<p<q<6$ gives two positive-area lenses with $L_5(q)\subseteq L_5(p)$.
The lens is contained in the midpoint disk of radius $\sqrt{25-(h-1)^2}$, which tends to
zero as the physical chord approaches length $12$.

For the illustrated comparison, each input is uniform on the offset disk of radius three
in its own sector, with density $1/(9\pi)$. At the longer chord the hit probability is
zero for the radius-four input. For the radius-five input it is
$\operatorname{area}(L_5(q))/(9\pi)\in(0,1/9]$. With equal priors a hit therefore
identifies the radius-five input with posterior probability one. The unconditional hit
probability under those priors is at most $1/18$.

The area-register theorem treats an arbitrary isometric qubit encoding over finitely many
distinct radii above the fivefold threshold. It finds a fixed orthogonal logical pair
with equal-prior confidence of supremum one on a hit. It permits any required internal
separation and any erased set whose complement contains arbitrarily large observation
disks. The example on the plate attains one for its chosen states and probes. Across
encodings, the hit probability can be arbitrarily small even when the confidence supremum
is one. [Two-site confidence theorem and controls](physics-lens-projector.md)

The checked statements include `CorrelationPlate.chords`, `lens_shrinks`,
`far_reading`, `area_branch_mass`, `far_hit`, `far_posterior`, `probe_crop_image`
and `probe_registration`. The example illustrates sector selection by a joint hit.
The orbit marker is an exact observation of a discrete chart, while its limiting
frequency and the area-register probability integrate over different populations.

## Replay

The [Lean script](../../scripts/plates/CorrelationPlate.lean) checks public imports and
reports the axioms of the figure results. The finite tests use quadratic integers
for window membership. Only drawing coordinates and displayed distances are rounded.
The checker confirms all four site counts, the two drawn link counts, nesting of the
tip crops, the occupied probes and the reflection of their crops. It also compares
both saved SVGs byte for byte.

```sh
GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 lake env lean --run scripts/plates/CorrelationPlate.lean --check
```

Use `--plate` to redraw both SVGs.
