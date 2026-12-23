# When can disk readings certify a location?

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For the fivefold action at radius four, each positive tolerance admits
one predetermined experiment that locates every point in the disk
union to that tolerance. No finite experiment can certify that a
point is the origin, even if we know it belongs to the orbit of zero. The
distinction persists for adaptive observations. It matters when a
geometric construction specifies which points to read and the
observer must find them.

## A criterion for finite certification

Use closed disks centered at $-1,1$. Each signed turn reports whether
the current point is in its disk and acts accordingly. An idle turn
still reports a bit. Write $B_w(x)$ for the chronological record on
word $w$. Given candidate sites $D$ and a target $S\subseteq D$, a
**positive certificate at $x$** is one word that returns every point
of the plane to itself and satisfies
$$
 y\in D,\quad B_w(y)=B_w(x)\quad\Longrightarrow\quad y\in S.
$$
Any finite list of experiments can be incorporated in a returning
word by retracing each excursion. A site is regular if no signed
word from it reaches either rim.

**Theorem.** At order five and $r\ge N_5=2\sqrt{4-\sqrt5}$ let
$D$ be any subset of the closed disk union. At each regular $x\in D$
there is a certificate exactly when some ball about $x$ intersects
$D$ only in $S$. Thus on a regular domain the sets with a certificate
at each member are precisely the relatively open sets.
[Proofs and definitions](../../TDCSG/Walls/TranscriptTopology.lean) ·
`Scan.certificate_iff_mem_nhds` and `Scan.certificates_iff_isOpen`

*Proof.* At a regular site each bounded record is locally constant
by [prefix stability](../../TDCSG/Walls/EdgeTranscriptBasic.lean).
Conversely, choose the [returning scan](../../TDCSG/Walls/Scan.lean)
for the radius of the supplied ball. Equal records force the distance
to be smaller than that radius, even at a rim. The word may depend
on $x$. The statement assumes no computability of the set or of the
choice of words.

**At the first critical radius** the same neighborhood criterion
holds for any equal order at a regular site with infinite orbit,
even against competitors in the whole plane. The
[critical localization theorem](../../TDCSG/Physics/Boundary.lean)
gives a word active throughout at that site and active throughout
only inside the requested ball. Matching its bits preserves this
property. Retracing it ensures a global return even for sites where
some turns idle. See `Scan.certificate_critical_iff_mem_nhds`.

**Two controls.** At $R=\sqrt{3+\varphi}$, the first critical radius
for order five, every site in the zero orbit has this localization
property. Elsewhere in the open union an entire ball gives identical
answers on every word. Deleting one point of that ball gives a
relatively open target with uncertifiable members. Conversely, at
four the left disk itself is certified within the union by the first
bit and a return. The point $3$ belongs to this target, but arbitrarily
small positive real shifts leave it while staying in the union.
[Lean tests](../../scripts/walls/RegistrationSynthesis.lean) ·
`critical_contrast` and `rim_counterexample`

### Why neither zero orbit meets a rim

For any fivefold radius, the [affine form](../../TDCSG/Physics/SingleSeed.lean)
gives $x-c=\zeta^i+2b$ at every zero-orbit site, for either center
$c$, a fifth root of unity $\zeta$ and an algebraic integer $b$.
Multiplying by the conjugate gives $|x-c|^2=1+2b'$ with $b'$ again
an algebraic integer. At four a rim would require $b'=15/2$.
At $R$ it would require $b'=1+\varphi/2$, forcing
$(\varphi/2)(\varphi-1)=1/2$ to be integral. Both are impossible.
The weaker test of integrality of $r^2$ alone excludes neither value.
See `dist_sq_eq_one_add_two_mul`, `offRims_four` and `offRims_critical`.

### What the observer can exclude

Now fix $r=4$ and restrict the zero orbit to $|x|<4-R$. Call this
domain $D_0$. It contains zero. Fix any target $T$ meeting every
bounded ball in finitely many points.

| Given in advance | What a finite record can do on $D_0$ |
|---|---|
| Two distinct candidates | One returning word separates them. |
| One marked site $z$ | Each $x\ne z$ has a certificate of inequality. No common finite depth suffices. |
| A tolerance $\varepsilon>0$ | One returning scan works on the whole union. For each extra depth and every $x\in D_0$, some other site in $D_0\setminus T$ matches this scan and every word through that depth. |
| Membership in $T$ | No member has a positive certificate. |

For the last two rows use [golden chord shifts](walls-edge-transcripts.md)
tending to zero. At each finite depth every sufficiently late shift
stays in $D_0$, avoids $T$ and preserves the record. The competitor
changes with depth. For a pair, shift both endpoints together to
retain the exact displacement. Any halting adaptive run asking disk
bits after arbitrary finite prefixes uses a finite maximum depth.
The same decision then occurs with both endpoints outside $T$.
This gives the radius-four obstruction even though the earlier
placed Penrose side with a shared transport word was tested at $5/2$.
No coordinates, tile marks or paths from the origin are supplied.
[Library](../../TDCSG/Walls/TranscriptTopology.lean) ·
`Halts.eventually_off_target_four`, `no_certificate_four` ·
[Tests](../../scripts/walls/RegistrationSynthesis.lean) ·
`localization_and_collision`, `fixed_pair`, `unbounded_depth`

## Which information survives registration?

**Rows and losses.** At $r\ge N_5$ a [single fivefold chart](one-chart-code.md)
realizes all eight binary triples repeated $c$ times per bit on
$3c$ ordered addresses. Each row occurs with bounded gaps in the
internal translation plane. An unavailable region with arbitrarily
large holes can be avoided by choosing the shifts after learning
that region. Once the qubit is encoded, a known erasure is correctable
exactly when one class is untouched and each class retains a copy.
At six sites the three opposite pairs fail despite identical lost
basis states, through a logical cross term. At nine sites 127 of 512
loss sets work. The amplitudes and decoder are supplied.

The [support bound](support-menu.md) limits distance by the largest
number of sites carrying every binary pattern under projection.
The eight selected nine-site rows attain their maximum distance three.
The [full fixed-radius window](two-disk-patterns.md) gives at most
$1+m+2m(2m-1)$ records on $m$ labeled sites, including contacts.
At eight sites this is $249<256$, giving the upper bound seven
for that larger class of encoders. Neither the count nor the upper
bound seven is known sharp. A moving seed queried along a disk word
uses a different observation from one common offset on a fixed list.

**Arithmetic dimension.** In the [physical orbit model](physical-support.md)
test $u_j-x_p\in O$ for addresses and shifts in the zero orbit $O$.
Every pair of orders $m,n\ge3$ realizes the nine-site rows at
$r\ge680$. At any such fixed radius, one injective address list
and eight fixed shifts work for *every* positive finite copy count
exactly when $L=\operatorname{lcm}(m,n)\notin\{1,2,3,4,6\}$.
The irrational number $2\cos(2\pi/L)$ supplies infinitely many
distinct bounded offsets. A fixed positive spacing even within the
first class caps the count uniformly in the orders. The supplied
encoder's distance stays $\min(c,3)$. Physical differences, internal
chart membership and chronological disk bits have separate tests.

The [physical comparison](referee-report-physical-support.md) also
shows why distinct sites can cost more to read. Within each bit class
of a simultaneous realization, any fixed finite list of shifts leaves
arbitrarily close copies indistinguishable. A further orbit shift
separates them. For one fivefold realization at $680$, no finite word
budget for reaching the shifts resolves every pair. This leaves open
the cost of testing each resulting difference for orbit membership.

For [rational progression readings](support-menu.md#when-two-incomplete-progressions-suffice)
in base $a^h$ with $a\ge2$ no perfect power, the dimension that
counts is $C=\sum_q\varphi(q)$ over the **distinct** phase orders
in the sampled rows. For rational polynomials of degree at most $D$
with zero constant term, the stated finite samples recover the totals
on chains of exponents related by the base exactly when
$C\ge h$ or $D<a^C$. At base sixteen, even modes and modes equal to
one modulo four together give orders $1,2,4$. Complex coefficients
allow cancellation at those sampled phases. Counting raw rows misses
the role of the coefficient field.

**Shared resources.** Four other tests expose the cost of asking one
object to work for many demands.

| Experiment | Shared requirement and limit |
|---|---|
| [Two crossing cuts](support-menu.md#two-crossing-cuts-on-actual-orbits) | On four orbit sites one specified summand must work on both cuts. The best worst-case rank fraction is $1/4$ for the two-term example, or $1/2$ after scaling by the term count. Even two dense orbits can supply distinct indices. |
| [Three translations](three-translation-bound.md) | For three distinct shifts, one weight dominating the sum of the other magnitudes, an absolutely summable signal of total mass at most $M$ and residual at most $\varepsilon$ everywhere, each weight $t$ satisfies $\lvert t\rvert\,\lvert c(x)\rvert^3\le4802\varepsilon M^2$. Three is the sharp uniform natural exponent. The optimal constant and the general strict triangle upper bound remain open. |
| [Smooth steering](smoothing-shared-cost.md) | With two fixed logistic turns, one forward word must serve a whole assignment. For any $m$ distinct inputs, some target tuple needs at least $2dm$ individual turns if $0<2\varepsilon\le2^{-d}$. A run of identical turns has at most linear gain in its length. |
| [Irrational chord](critical-mixed-chord.md) | At an admissible pair's first radius, a single irrational chord record with uniformly bounded active signed blocks per visit forces algebraicity. The word may change at every visit. Exponents reduce modulo the common order while retaining each disk test. Such a record at seven remains open. |

## Tests to try next

1. Give the disk observer a promised minimum spacing between candidates.
   At five above $N_5$, a scan at that spacing separates the list. Bound its length
   for the physical address constructions and compare with the cost of
   supplying paths from zero.
2. For the fixed window, seek eight-site obstructions stronger than
   counting and a realizable code of distance above three. Match the
   address and shift budgets on a periodic array as a control.
3. At base sixteen remove samples one at a time. Test the rank and
   smallest singular value of the real matrix of real and imaginary
   readings on chain totals. Compare with exact rational recovery.

## Verification

Run from the project root.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DautoImplicit=false -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true \
  scripts/walls/RegistrationSynthesis.lean
```

The [script](../../scripts/walls/RegistrationSynthesis.lean) imports `TDCSG`.
Its 22 axiom checks use only `propext`, `Classical.choice` and
`Quot.sound`. The comparisons use the separate hypotheses of the linked
proofs. The three proposed tests remain open.
See the independent checks of the [edge and figure](referee-report-edge-plate.md)
and the [physical orbit](referee-report-physical-support.md).
