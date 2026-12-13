# A two-site encoding of the plane

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For each radius above the fivefold critical radius, all sufficiently deep
golden deflations give a lossless encoding in an ordered pair of disk sites.
For a Penrose address $p$, residual $u$, and fixed scale $\sigma>0$, the
two sites are $A(p)+\sigma u$ and $A(p)-\sigma u$, where $A$ is the deflated
internal coordinate about the critical seed. The mean recovers $A(p)$,
and the difference divided by $2\sigma$ recovers $u$. Each signed edge
direction has one disk word that moves both sites while preserving $u$.
If each measured site is within $\varepsilon$ of its true value, the
recovered residual is within $\varepsilon/\sigma$ of $u$.

## Disk bounds and the inverse

Choose a nearest Penrose vertex $p$ for each plane point $x$ and put
$u=x-p$. The covering radius gives $|u|\le\varphi-1<1$. Both sites lie
within $3|\mathrm{chordScale}(n)|+\sigma$ of the seed $-E$, which is at
distance at most the critical radius from each disk centre. Above the
critical radius, choose a scale $\sigma$ within the common edge-word
tolerance and leave enough room for the deflation term to tend to zero.
At radius $11/5$, depth $16$ and $\sigma=1/100$ meet both bounds.

The nearest-vertex choice is Borel, including at ties. The pair mean
identifies $p$ by injectivity of the deflated internal coordinate on the
chosen Penrose side. The scaled difference gives $u$, and their sum gives
$x$. The encoding and the inverse on its image are Borel. For one fixed
address the two coordinates depend affinely on $u$.

## Motion and precision

For a signed direction $d$, the existing uniform word translates
$A(p)+v$ to $A(p+d)+v$ for every admissible offset $v$. Apply this to
$v=\sigma u$ and $v=-\sigma u$ to move both sites by the same word. For
all sufficiently small common offsets $u$, the chosen addresses of
$p+u$ and $p+d+u$ are $p$ and $p+d$. The same word therefore transports
the pair encodings of these plane points across every occurrence of that
signed edge direction. For
errors $e_1,e_2$ in the sites, the error in the decoded residual is
$(e_1-e_2)/(2\sigma)$.

Exact decoding uses both complex site coordinates. The residual error
bound applies without deciding the address. Across all vertices there
is no uniform positive separation of the address means, since infinitely
many distinct means lie in a bounded region. Thus there is no uniform
measurement tolerance for exact decoding of the vertex across the whole
plane. [Lean proof](../../TDCSG/Walls/PlanePair.lean)

At a vertex both coordinates equal the mean. In the product metric
(the maximum of the two site distances), for every $\varepsilon>0$
two distinct vertices have encoded distance below $\varepsilon$.
Indeed, any sequence of distinct vertices gives bounded means and
therefore has a subsequence of converging means. One observation
can be exact for one of these vertices and within tolerance for another.
[Precision limit](../../TDCSG/Walls/PlaneFoldLimits.lean)
