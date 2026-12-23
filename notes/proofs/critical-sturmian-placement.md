# The least radius for prescribed mechanical returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Lean result.** Fix two spellings of the translations $ah$ and
$(a-1)h$ as global maps, with $h\ne0$ and irrational $0<a<1$. For
centres $-1,1$ and orders $m,n>1$, the common closed radii allowing
the lower mechanical record form a ray $[R,\infty)$. The same
placement works at $R$ for every starting phase. Both its base and
$R^2$ lie in $K=\mathbb Q(\exp(-2\pi i/\operatorname{lcm}(m,n)))$,
so $R$ is algebraic. Existence of some pair at some radius is
equivalent to $a\in K$. No claim of first visits is involved.

[Changing the starting phase](critical-sturmian-strict.md) makes
every selected letter strict at the same radius. At the minimum
there need be no common smaller radius, even on a late tail.

## Four endpoints, one disk

At equal orders write $v_b$ for the image of zero under word $w_b$.
The [selected branch theorem](transport-synthesis.md#which-slopes-occur)
uses sites $c+\{x+ia\}h$ and the bit
$\lfloor x+(i+1)a\rfloor-\lfloor x+ia\rfloor$. Every selected
letter must be active and the word endpoints must have infinite range.
Density and closedness force both words to work at the seam, even
from a phase that never reaches it. The words themselves determine
$h=v_0-v_1$ and the seam offset $-v_1$.

Let $P_b$ contain the centre of each successive letter pulled back by
the inverse of its preceding prefix. For a prefix $z\mapsto uz+t$
and centre $p$, this gives $(p-t)/u$. At a site $c+d$, the corresponding
constraint point for $c$ is $(p-t)/u-d$. Thus the entire test is
containment in the closed disk about $c$ of the finite set
$$
 P_0\ \cup\ (P_0+v_1)\ \cup\ (P_1+v_1)\ \cup\ (P_1-h).
$$
[SturmianPlacement](../../TDCSG/CriticalRadius/SturmianPlacement.lean)
proves this equivalence in `selectedCost_le_iff_placementTests`.
The points lie in $K$ by composition of turns, with no algebraicity
assumption on the input parameters. The set is nonempty since $ah\ne0$.

Minimize the greatest distance on the closed ball about any test point
whose radius is the cost there. No point outside improves that cost.
The [contact theorem](../../TDCSG/CriticalRadius/ThresholdContacts.lean)
puts the minimizing base in $K$, using a singleton, an antipodal pair
or three distinct contacts. For any contact $p$, the squared radius
is $(p-c)\overline{(p-c)}\in K$. Theorems `minimum_selectedCost` and
`minimum_tracks` give the optimum and its exact trajectory criterion.

## Unequal orders and finite menus

[SturmianPlacementMixed](../../TDCSG/CriticalRadius/SturmianPlacementMixed.lean)
uses signed blocks, read rightmost first. In `expand_mixed` each
block becomes a positive run of chronological letters at the common
order. A full turn preserves the required disk test even for a zero
exponent. The expansion preserves the global map and legality at every
radius. This proves `minimum_mixedTracks` and transfers slope necessity.

Conversely, put $u_j=\exp(-2\pi i/j)$. The commutator displacement
$D=-2(1-u_m)(1-u_n)$ is nonzero and has zero signed turn totals.
Conjugation by powers of the two generators rotates it by
$u_m^i u_n^j$. Bézout gives the common root $u_N$ for
$N=\operatorname{lcm}(m,n)$. Products and inverses of translations
therefore spell every element of $D\mathbb Z[u_N]$ with zero totals.
For $a=P/Q$ in the fraction field take $h=QD$ and use $PD,(P-Q)D$.
This is `spell_mixed_pair`. The equivalence `mixedTracks_iff` permits
arbitrary signed totals in the necessary direction.

At equal orders [minimum_menu](../../TDCSG/CriticalRadius/SturmianPlacementMenu.lean)
requires only one realized track in a finite menu. Rigidity supplies the
translations for every feasible pair. One pair attains the least radius
for all phases, including under a per-word length cap
(`minimum_length_budget`). Each pair determines at most one irrational
slope. At five the infinitely many slopes $\alpha/(k+1)$, with golden
$\alpha$, show that every finite cap misses some slopes in the field.

**Limit.** Even with the actions fixed, an excursion of $k+1$ repetitions
of the first word followed by its reversal forces two tests at distance
$k\|ah\|$. Hence optimal costs of equivalent spellings are unbounded
above (`unbounded_placement`). For admissible degree-four pairs
the [unrestricted infimum](critical-quartic-tracks.md) is the first
infinite-orbit radius. At the four equal orders it is algebraic.
The [height criterion](critical-spelling-reduction.md) tests
attainment. At five, determine whether a given length cap allows two
words at the golden slope on the critical chord. The
[existing return construction](transport-synthesis.md) uses three.

**Background.** [Akiyama, §1](https://arxiv.org/pdf/2103.13619)
reviews irrational rotation coding. [Welzl, §2](https://www.ibr.cs.tu-bs.de/courses/ws2122/ag/otherstuff/smallest-disk-welzl.pdf?lang=en)
gives the classical three-point support property for enclosing disks.

**Checks.** The [script](../../scripts/critical-radius/SturmianPlacement.lean) tests
the seam, the golden slope at $(3,5)$ and its exclusion at $(3,4)$,
zero signed totals at half that slope, the identity block at the rim,
and the length cap obstruction. It prints the theorem axioms.

```sh
lake build TDCSG.CriticalRadius.SturmianPlacementMixed TDCSG.CriticalRadius.SturmianPlacementMenu
lake env lean scripts/critical-radius/SturmianPlacement.lean
```
