# Word depth and endpoint cost on a placed Penrose side

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The experiment uses the closed fivefold action at radius $r=5/2$ with
disk centres $-1,1$ and zero as the reference seed. The placed side
comes from a rhomb through zero in either one-sided Penrose tiling,
after golden deflation into the central part of the zero orbit.
Hearn and coauthors describe the closed-disk action and report
quasicrystalline patterns beyond the critical radius. The seed,
registration and selection rule for Hearn's displayed orbit remain open.
[Bridges paper, pp. 30 and 36](https://archive.bridgesmathart.org/2023/bridges2023-29.pdf#page=2) ·
[Placement and original observation](../review/windows.md)

Suppose a supplied word of length at most $L$ reaches $x$ from zero.
For every $y\in\mathbb C$ with
```text
dist(x,y) < 1 / [550 (L + N + 1)^2]
```
all signed words of length at most $N$ give the same closed-disk
membership bits at $x$ and $y$. This includes the false bits of idle
letters. The least length from zero can be used for $L$ whenever it
is known. A bit discrepancy on a word of depth at most $N$ requires
$L+N+1\ge (550\,\operatorname{dist}(x,y))^{-1/2}$. An adaptive
probe contributes its prefix length plus one for the letter being
tested. Two runs with these depths bounded by $N$ take the same branch
at each query, for any number of queries. [Bit-depth bounds](../../TDCSG/Walls/PricedEdgeBasic.lean) ·
[Adaptive probes](../../TDCSG/Walls/PricedEdge.lean) ·
[Halting runs](../../TDCSG/Walls/EdgeTranscriptAdaptive.lean)

At a prefix of length at most $N$, the reference site is at depth
at most $n=L+N$. Its difference from the tested centre has a label
with physical norm $d$ and internal norm $d^\star\le 2n+1$.
The quadratic conjugate product
$(4d^2-25)(4(d^\star)^2-25)$ is an odd integer. The second
factor has magnitude at most $25(n+1)^2$. For $d\le 3$ the first
factor has magnitude at most $22|d-5/2|$. For $d>3$ the radial
gap exceeds $1/2$. Matching earlier bits makes both starting points
follow the same sequence of isometries and identities, so their distance
remains constant before the next decision. [Conjugate product and radial gap](../../TDCSG/Walls/PricedEdgeBasic.lean)

Fix either one-sided tiling. At every sufficiently large placement
index $k$, the selected rhomb side has endpoints $a,b$ in the central
orbit and a single all-active transport word $w$ from $a$ to $b$.
Write $L$ for the larger least length from zero to these two
endpoints, $D=\max(N,|w|)$ and $R=\sqrt{3+\varphi}$. With
$h_j=2E(\varphi-1)^j$ and $E=\zeta-\zeta^2$, the following
three inequalities suffice for a common shift:
```text
‖h_j‖ < 5/2 − R − max(‖a‖, ‖b‖)
‖h_j‖ < ‖h_k‖ / 4
550 (L + D + 1)^2 ‖h_j‖ < 1
```
The first puts both shifted endpoints in the central orbit.
The second keeps them outside the entire scaled vertex set. The
four-window bound gives internal norm at most four for the difference
of any two vertices, hence physical separation at least $\|h_k\|/4$
after scaling. The condition $j\ge k+3$ suffices for this clearance.
The third reproduces the records through $D$ from both endpoints.
The same word $w$, chosen before the depth and shift, legally takes
$a+h_j$ to $b+h_j$ with every letter active. The directed displacement
is unchanged. [Placed side and explicit cutoff](../../TDCSG/Walls/PricedEdge.lean)

For arbitrary distinct endpoints reached from zero with lengths
at most $L,M$, the product of their distance and
$\mathrm{longChord}(L+M)$ is at least one, at any common radius.
For a golden-shift competitor of an endpoint $a$, the sum of the
least lengths from zero to $a$ and $a+h_j$ is at least $2\varphi^j$.
The internal displacement has norm exactly
$2\,\mathrm{longChord}\,\varphi^j$. The upper bound from the central
depth window gives the same order on any fixed smaller central patch
containing the shifted endpoints. Thus for each fixed placed side,
a measured least length at either endpoint eventually distinguishes
the side from this sequence of unused translations. A supplied route
only bounds that minimum from above, and the shared transport word
has a different origin and destination. The bit-depth bound leaves the
optimal depth for distinguishing a given competitor and a general
edge-selection rule open.
[Endpoint separation and least length](../../TDCSG/Walls/PricedEdgeBasic.lean) ·
[Golden-shift cost bounds](../../TDCSG/Walls/PricedEdge.lean)

## Verification

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
  -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true scripts/walls/PricedEdge.lean
```

The [downstream script](../../scripts/walls/PricedEdge.lean) imports `TDCSG.Walls`.
It verifies the record `[true, true, false]` for `a⁻¹ a⁻¹ b` at
a nonzero seed close to zero. It also verifies that the same genuine
side and shared transport word admit competitors at arbitrary positive
closeness with both costs above any prescribed cap and matching bits
through any prescribed depth. The 19 axiom checks report only
`propext`, `Classical.choice` and `Quot.sound`.
Fresh kernel replay accepted the 17 public proof roots and both
downstream controls.
