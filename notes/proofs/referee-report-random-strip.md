# Referee report on random twists and crossing components

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the [random twist argument](smoothing-random-twist.md) and
the [strip argument](critical-strip-marker.md). Both written proofs
work under the hypotheses below. The two reductions use different
kinds of returns. Positive letter weights make a bounded steering
word useful on a random path. In the strip one needs returns with
**bounded gaps along an actual ray**, including after moving its
starting point. Density alone gives neither bound.

| Question | Lean checks | Written steps |
| --- | --- | --- |
| Finite stationary laws | Drift integration, clipping, support exclusion, minimality for the specified profiles | Construction of the cutoff family, hence its applicability at infinity |
| Random first hits | Absorbed finite-word estimates, block drift, convergence to hit probability one under drift hypotheses | Exterior coordinates, corrected drift, random paths, return times, maxima and occupation |
| Universal overlap maximum | Fixed lens, interior strict-orbit test, value along strict motion, abstract marker graph, displaced opposing disks | Reduction to a finite-width strip, perturbation of its links, field degree and conjugate ordering |

## Random letters

[Basic](../../TDCSG/Smoothing/Basic.lean) takes turns in revolutions,
with centers 0 and 1. The angular field uses radians, explaining
the $2\pi$ in
[logisticVelocity_sq](../../TDCSG/Smoothing/RandomTwistProfiles.lean).
In physical coordinates with center separation $d$, divide lengths
by $d$ and squared-radius widths by $d^2$. Thus a physical rate
$\gamma$ becomes $\gamma d^2$. From the hard-disk convention $-1,1$
the change is $z\mapsto(z+1)/2$. A clockwise turn has negative sign.
Changing the observation center by a bounded distance preserves
the $O(1)$ precision of the radius maximum. Squaring that maximum
can amplify the change.

With $0<p<1$, stationarity means equality to the mixture of the two
pushforwards. [RandomTwist](../../TDCSG/Smoothing/RandomTwist.lean)
permits singular finite measures. Each test has its own bound, while
the drift loss has a common bound. The cutoff inequality in the guide
gives exactly this form on adding the supremum of the weight to the
loss and using zero tests for the finitely many small indices. A
positive weight on a nonempty open set excludes dense support.
Both probabilities must be positive to deduce forward invariance
under both maps. The logistic corollary requires signed unit factors,
orders at least two, positive widths and the tests themselves.
The [cubic activation](../../TDCSG/Smoothing/SeparationProfiles.lean)
also supplies the small-turn, continuity and injectivity hypotheses.
Minimality allows independent signs. The exterior construction
requires agreement of the eventual signs at **equal decay rates**.
Opposite signs at equal rates give opposite signs of the potential
on the two real rays at large radius.

For the exterior calculation I used $q=1-p$, $t=|z|^2$ and
$s=|z-1|^2$, with the slower field at zero and positive there.
The signed logistic integral differentiates to minus the velocity.
The rate is $1/h$ for width $h$, or $2/h$ after the cubic activation,
whose leading term is quadratic. When $\alpha<\beta$ the faster
tail relative to the slower is bounded by
$\exp(-(\beta-\alpha)t+O(\sqrt t))$. This justifies dividing by
$V>0$ even with a negative fast field. With matching signs the
logarithmic derivative is a positive weighted average in $u_t$,
including the factor $s_t=1+O(t^{-1/2})$. Thus the inverse radial
coordinate is regular in both cases.

Write $A=e^{-\alpha u}$, $B=e^{-\beta u}$. In the following estimates
$O_*$ allows a factor $e^{C\sqrt u}$ as in the guide. The identities
$Yt=-2\sqrt t\sin\theta\,\omega_1(s)$ and $Ys=0$ give
$$
 Yu=\frac{p\omega_0(t)}{\alpha V}Yt,\qquad
 Xu=-\frac qp Yu,\qquad \rho w=\alpha A .
$$
Both radial coefficients are $O_*(B)$, including the one for the
slow field. Away from the zero rays on $|\sin\theta|\ge1/2$,
the reverse exponential bound gives $D^{-1}=O_*(B^{-2})$.
Differentiation of the ratios and inverse coordinate preserves these
bounds at every fixed order needed. This is where an estimate using
only the larger angular speed would lose the faster rate.

For $F'=g/D$, the first $X$ costs $O_*(1/B)$ in $XF$ and
each additional $X$ contributes $O_*(A)$. Through degree $K+1$,
$(e^X-I)S(X)$ leaves just $X$ on $F$. The remainder
$O_*(A^{K+1}/B)$ is $O_*(A)$ when $K\alpha\ge\beta$.
The mixed term in the other pullback is $-qY(XF)/2$.
Terms involving $YX^jF$ for $j\ge2$ cost $O_*(A^{j-1})$.
After cancelling the first derivatives the remaining term is
$qY((Yu)F')/(2p)$. Integrating against $\rho$ in angle gives
$(DF')'=g'$ by divergence. This fixes both the sign and the
factor $M^{-1}$ in the corrected drift. The angular primitive
is periodic because $1/w=\rho/(\alpha A)$. The second derivatives
along the two flows cost $O_*(A)$ and $O_*(B^2/A)$ respectively.
Unit-time evaluations stay inside a fixed collar for all sufficiently
high starting levels. This also makes the estimates uniform through
the cutoff transition.

### From finite words to occupation

[RandomTwistWords](../../TDCSG/Smoothing/RandomTwistWords.lean)
keeps the first hit forever, including time zero. Its two-boundary
bound for disjoint inner and outer targets is
$F(x)/(n\delta)+F(x)/M$ for missing the inner target, given the
band drift $-\delta$ or lower and the outer lower bound $M$.
The limit first selects an outer target, then lets the word length
grow. The block estimate uses the sum of the first $L$ means,
including time zero. Its upper bound must hold at each pre-hit
state **and both one-step images**. This is a survival bound.
The finite expected hitting time in the guide follows by summing
conditional drifts up to a bounded stop and passing to the limit.

I checked the infinite-path steps as follows.

1. For $g=1+e^{-\alpha u/2}$ the negative drift is uniform between
   fixed boundaries. The stopped upper-hit probability tends to
   zero as the outer boundary recedes. Restarting after each visit
   gives recurrence. Minimality and continuity on the return compact
   supply a finite steering menu with positive minimum success
   probability. On the one-point compactification both maps fix
   infinity since each preserves its distance to its own center.
   Every stationary probability there is concentrated at infinity
   in the minimal case. Telescoping gives uniform vanishing of
   expected compact fractions. Bounded martingale differences for
   countably many continuous tests give the almost-sure version at
   each fixed start.
2. Clipping the $g=u$ test preserves the global lower drift zero.
   Taking a block one step longer than the longest steering word
   counts the drift at arrival. Overshoots of fixed-length words
   are $o(1)$ at high levels. The two tails at integer levels are
   summable with suitably large margins $C\sqrt R$ in log time.
   Inversion and $u=t+O(\sqrt t)$ give the radius maximum
   $\sqrt{\log n/(2\beta)}+O(1)$ almost surely.
3. For a sufficiently distant start, a positive clipped test
   vanishing on the return compact excludes a finite mean by
   dominated convergence. With exact leading exponential tails,
   $\rho\to1$ uniformly and $M\to2\pi$. The negative drift bounds
   the total expected pre-return weight $e^{-\alpha u/2}$. This
   dominates the errors for every translated bump. The terminal
   collar and the start use the same lower integration limit for
   every bump. Telescoping therefore gives the sign
   $T(z)-\mathbb E T(Z_\tau)+\mathbb E\sum_{j<\tau}(P-I)T(Z_j)$
   for $C_z$. The cutoff loss is confined to a band of length
   two, giving $C_z>0$. Unit bands tend to expected occupation
   $2\pi C_z$. Below $(1-\varepsilon)\log n/(2\beta)$ the terminal
   truncation error per band is at most
   $n^{-\varepsilon+o(1)}O_z(\log n)$ by the upper truncated
   estimate. Summing and squeezing gives
   $\mathbb E_z(\tau\wedge n)\sim(\pi C_z/\beta)\log n$.
   This controls a sum of tails and gives no pointwise tail equivalent.
4. Under minimality, the broad cutoff gives expected compact
   occupation $O(n/\log n)$. To transfer the annulus bound, each
   success can be counted at most $L+1$ times by overlapping
   steering attempts. The negative drift then controls the total
   weighted error in the translated bump tests. Their uniform
   lower bound gives the same occupation bound per unit band,
   which controls both ends of the scaled radial interval.
   For tests supported below $1-\eta$ the normalized martingale
   variance is at most $n^{-\eta+o(1)}$ for radial derivatives
   and angular tests. The derivative tests force constant density
   in the interior. The endpoint estimates fix its mass and
   the angular primitive removes all mean-zero angular modes.
   Uniform scaled squared radius and uniform angle push forward
   to normalized disk area. The convergence here is in probability.

## The overlap maximum and the strip

Use $-1,1$ here, with orders at least three and least common multiple
$N$ equal to five or at least seven. Let $H=\mathbb Q(\zeta_N)$,
$P=H\cap\mathbb R$ and $d=[P:\mathbb Q]$. Suppose $U^2\notin P$ at
the universal closed overlap threshold $U$. For a minimal lifted
maximizing set on finitely many parallel lines, the argument needs
rational rank at most two for the bounded return increments. Under
that condition $U^2$ is quadratic over $P$, strictly below its other
conjugate. The bound on the rational degree of $U$ is $4d$. For
$d=2$ the rank condition is automatic, so a transcendental maximum
forces every relatively open piece in an occupied sheet to be
Zariski dense. The proof leaves that alternative open.

### From strict orbits to whole segments

[OverlapMono](../../TDCSG/Supercritical/OverlapMono.lean) gives
universal infinitude at equality. By
[FixedLens](../../TDCSG/CriticalRadius/FixedLens.lean) the seed
threshold $f$ is continuous, is attained with closed tests and has
a maximizer in the fixed lens of radius $A\le U$.
[OrbitDimensionLens](../../TDCSG/CriticalRadius/OrbitDimensionLens.lean)
puts $A^2$ in $H$, hence $P$, forcing $A<U$. At any interior overlap
seed, universal closed infinitude holds in a neighborhood. That is
the neighborhood hypothesis in
[OrbitDimensionStrict](../../TDCSG/CriticalRadius/OrbitDimensionStrict.lean)
for a finite strict orbit to imply $U^2\in P$. It follows that every
such seed has an infinite strict orbit. The same file preserves
$f=U$ on the closure of a maximizer's strict orbit. Strict paths
individually have slack. Infinitude at a single smaller common radius
does not follow.

I checked the uniform return argument also for **closed** rays,
needed after the perturbation. Active one-center powers are reversible
with the same source distance. Changes of center lie in the relevant
overlap. An infinite orbit requires infinitely many overlap sites
because the final one-center cycle has bounded length. A geodesic
ray in this locally finite graph has alternating centers. For a
hypothetical sequence of long simple segments approaching the rim,
choose the length of a fixed prefix after bounding the list of
possible limiting internal sites. At a single rim the incident
closer-center edge preserves the smaller distance and the other
distance must still be $U$ at the neighbor. Two prescribed distances
give identical or conjugate points. A fixed nontrivial power fixes
only its center, and its conjugate-image equation gives a line
through that center. Each line cuts the rims finitely. Add the
double-rim corners to the list. A prefix with more internal sites
than $N$ times this count forces repeated limiting sites with equal
slopes. Constant block labels then make the two prefix maps identical
on the whole plane, contradicting simplicity before taking the limit.

Take the compact core $\ell\le R$ above both $A$ and the uniform
return bound $R_0$, with $R<U$. Requiring strict tests and final
$\ell<R$ makes each return domain open relative to the compact set,
even at a source with $\ell=R$. Compact chain intersections give
minimality. Orbit closures are invariant on these domains by
continuity. Accumulation sets are invariant by local injectivity
and nonempty by the return bound. This proves perfection and
density of each partial orbit. A polynomial vanishing on an open
piece has an irreducible factor vanishing on a smaller piece.
A nonidentity same-sheet return within that piece gives a translate
with infinitely many common zeros. Coprime plane curves have only
finitely many intersections, so the two irreducibles coincide up to
a scalar, fixed by the leading homogeneous term. Periodicity along
the translation makes the polynomial constant in that direction.
A real zero gives a linear factor in the transverse coordinate.
Pulling the piece back by a finite cover of return domains gives
the parallel lines with a direction in $H$.

Distinct lines on a fixed sheet separate on the compact set.
Dense returns choose their offsets in $H$. All bounded return
increments along the line then lie in $P$. Visits with bounded
gaps and bounded physical coordinates force nondiscreteness, so
under the rank hypothesis their finitely generated group has
rank exactly two. For $G=g(\mathbb Z+\theta\mathbb Z)$ the integer
coefficient of $\theta$ has bounded jumps and escapes along a
subsequence in one sign. Each large integer in that direction is
within bounded distance of a visited coefficient. Comparing with
the corresponding dense fractional parts leaves finitely many
differences since both the integer discrepancy and physical
discrepancy are bounded. The finitely many translated compact
sections therefore cover an interval. One has interior. A strict
return into this interior can be inverted on a neighborhood of
every source on its line with $\ell<R$. The target neighborhood
lies in the set and the inverse ends strictly inside, giving local
fullness at the source. A line touching the core at only one point
is excluded by perfection. Connectedness and closedness now give
the entire clipped segment in each occupied state.

### Why a defect survives both perturbations

1. **Encoding.** Fix $R_0<L<R$. Include every tested word of one
   through $B$ blocks with both ends inside $\ell<L$, allowing
   intermediate core visits. The common height displacement cancels
   in the sheet-normalized translations. Thus matching the target
   line and membership of the increment in $G$ are independent
   of phase and displacement. At the original height the whole
   segments and strict invariance guarantee both. Irrational phase
   shifts give bounded gaps between copies of any open marker
   interval. Bounded physical coordinates give finite lists on
   bounded height ranges after relabeling at the phase seam. One
   must include the final core tests even for **unlisted** targets.
2. **Markers.** Grouping heights by a bound on the jumps prevents
   skipping a layer. A zero-crossing regular slab recurring on both
   sides confines all components to finite windows, impossible at
   the base. For a minimum positive count $c$, each crossing of
   a slab spanning two marker copies contains a crossing of each
   end marker by cutting the path at its last near and first far
   visit in traversal order. Thus $c$ distinct common images
   saturate both label maps. The
   [comparison and lift](../../TDCSG/CriticalRadius/StripMarkerLift.lean)
   require these maps explicitly. Tagging every vertex in the
   crossing components prevents an untagged excursion from crossing
   a marker. Noncrossing components can only return to the same
   gap. A same-side merger of two labels in this gap is excluded by
   injectivity of the comparison maps. All excursions from a tag
   are confined to finite neighboring slabs. These are the endpoint
   and finiteness hypotheses of the lift.
3. **Counting.** A terminal tag can be reached from each member
   of its component by increasing steps. Distinct terminals with
   infinite components would occupy distinct labels at every
   sufficiently low common marker. Thus $c+1$ missing successors
   suffice, counting multiple labels at one index separately.
   [StripMarker](../../TDCSG/CriticalRadius/StripMarker.lean)
   proves this for partial bijections. At width one a single cut
   leaves two infinite half-lines, so the strict count matters.
4. **Decrease at fixed height.** Every start in the smaller core
   is still a maximizing seed. An infinite component below $U$
   would give infinitely many physical sites at that radius by
   bounded multiplicity. Hence some consecutive link is deficient,
   since otherwise the successors could be concatenated within
   the connected marker components. Select markers using $I_0$,
   retain a fixed gap along a subsequence and take a phase limit.
   The strict limiting graph is contained in the later graphs
   because a passing test has slack. The markers persist, so the
   limit is deficient too. If all transverse equalities had one
   sign, shift to make them fail. Tangencies already fail on both
   sides. This would realize the same graph at a regular phase,
   contradicting saturation. The countable exclusions in choosing
   $L$ prevent any true and artificial tie together and any pair
   of distinct artificial quadratics tying. This forces opposing
   true ties, possibly from different vertices.
5. **Move at increased radius.** In the coordinates of the guide,
   put $\kappa=|\zeta_N-\bar\zeta_N|^2$. For centers $(a,v),(b,w)$
   with $a\ne b$, subtracting the distance equations gives
   $X=(a+b)/2-\kappa(h-(v+w)/2)(v-w)/(a-b)$. Substitution yields
   the stated quadratic $Q$ with leading coefficient
   $|t|^2\kappa(1+\kappa(v-w)^2/(a-b)^2)$. Since $U^2\notin P$,
   $h\notin P$. Coincident distinct center tests, three distinct
   ties, or a tangency tied with another center would put $h$ in
   $P$ by reflection or the linear bisector equations. If all
   contact derivatives have the same sign, move by $\lambda$ of
   that sign. The increment $|t|^2\kappa\lambda^2$ in squared
   radius equals the squared physical displacement. Tangencies
   stay inactive. For opposing disks the
   [gap lemma](../../TDCSG/CriticalRadius/StripMarkerGap.lean)
   cancels the linear horizontal term by positive weights and
   leaves a strictly positive normal contribution. At least one
   test fails strictly everywhere and both fail near the shifted
   bisector. The stronger common-direction Lean lemma assumes a
   transcendental radius and algebraic centers. The relative
   degree argument uses the individual gap lemma.
6. **Uniformity and recurrence.** Fix the comparison length from
   the larger marker interval $I_1$ before moving. A countersequence
   to containment has a fixed slab length and a convergent phase.
   Strict decisions persist. At an opposing pair, choose a nearby
   regular base side that retains the sole success if one occurs.
   At a single transverse direction choose the passing side.
   This proves containment, sufficient for partial bijections.
   Applying the same test to all one-layer starts rules out exits.
   Each displaced vertex is still in $\ell<L<U$, so it has an
   infinite **closed** geodesic at $U$. Compress that ray, using
   strict tests at the increased radius. This proves infinitude
   at every displaced vertex without assuming it belongs to the
   old maximizing set. At the deficient limit both opposing tests
   fail on a new open phase interval. All other decisions persist.
   The end phases lie in $I_1$ since their limits belonged to
   $\overline{I_0}\subset I_1$. Additional intervening markers
   cannot repair a deficient pairing by composing full links.
   Infinitely many disjoint copies now force a finite component.
   The return gap of the new defect need not stay bounded as the
   displacement tends to zero.

Hence two contact quadratics have opposite derivatives. Their
difference is nonzero of degree at most two, and $h\notin P$
forces degree two. The real conjugate $h'$ is distinct. In the
direction from $h$ to $h'$ one quadratic strictly increases by
convexity and the two agree at $h'$. This gives the strict ordering
for $U^2$, which generates $P(h)$ because it belongs to that field
and lies outside $P$. The displaced-vertex step requires universal
infinitude. Existence of one infinite seed at the first minimum
cannot supply this input.

## Independent checks

Lean 4.36.0 built `TDCSG` and all 23 example modules in 10,780 jobs.
It repeated eight unused-tactic warnings in `CriticalRadius/Eight.lean`
and twelve in `CriticalRadius/Twelve.lean`. All six reviewed modules
and both scripts also passed individual checks. The test driver
passed 4,654 orbit checks and checked 16 animations with zero engine
errors and no label gaps under three pixels. These tests cover
the engine and figures. The fresh clients below exercise the new API.

```sh
export GIT_ALLOW_PROTOCOL=file
caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG \
  $(find TDCSG -name '*Examples.lean' | sed 's/\.lean$//;s|/|.|g')
caffeinate -i env LEAN_NUM_THREADS=2 lake test
for file in TDCSG/Smoothing/RandomTwist*.lean TDCSG/CriticalRadius/StripMarker*.lean \
  scripts/smoothing/RandomTwist.lean scripts/critical-radius/StripMarker.lean
do
  caffeinate -i env LEAN_NUM_THREADS=2 lake env lean "$file"
done
```

| Defining modules | Theorems | Definitions | Inductives | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `RandomTwist` family | 54 | 18 | 1 | 1 | 1 |
| `StripMarker` family | 13 | 9 | 3 | 5 | 3 |

I compared the exported interface of `TDCSG` with that of
`TDCSG.Smoothing` plus `TDCSG.CriticalRadius.StripMarkerLift` and
`TDCSG.CriticalRadius.StripMarkerGap`. The same 108 public declarations
from the six modules appeared in both inventories. Each passed
`#check` and `#print axioms` through `TDCSG`, with an unstable-name
warning for the generated helper `mean.match_1`. The default kernel
accepted the 288,105,357-byte export from an empty environment.
I matched the name and declaration kind of each root. The dependency
closure included 34,404 theorems, 9,343 definitions, 933 inductives,
1,033 constructors and 935 recursors. Both printed and exported
axiom sets were exactly `propext`, `Classical.choice` and `Quot.sound`.

Use the [replay recipe](referee-report-physics-kernel.md#reproducing-the-replay)
with the [kind decoder](referee-report-walls-star.md#reproducing-the-replay),
the counts above and this selector.

```lean
  let selected (m : Name) := m.toString.startsWith "TDCSG.Smoothing.RandomTwist" ||
    m.toString.startsWith "TDCSG.CriticalRadius.StripMarker"
```

<details>
<summary>Fresh Lean checks through both import routes</summary>

The two-step example detects absorption. Two increments leave the
singleton at the second step, yet the first visit counts. The
decrement example has uniform drift $-2/3$ off zero. The last
example counts three terminals at only two indices.

```lean
import TDCSG

open Filter TDCSG.Smoothing.RandomTwist TDCSG.CriticalRadius.StripMarker
open scoped Topology

example : hitProbability (1 / 3) id Nat.succ {1} 2 0 = 8 / 9 := by
  norm_num [hitProbability, mean_succ, average, absorb]

example (x : ℕ) :
    Tendsto (fun n ↦ hitProbability (1 / 3) id Nat.pred {0} n x) atTop (𝓝 1) := by
  apply tendsto_hitProbability_one (F := fun k ↦ k) (M := fun k ↦ k + 1)
    (δ := fun _ ↦ 2 / 3) (t := fun k ↦ {n | k + 1 ≤ n}) (by norm_num) (by norm_num)
  · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · intro k
    norm_num
  · intro k
    positivity
  · intro k
    simp
  · intro k n hn
    exact_mod_cast (show k + 1 ≤ n from hn)
  · intro k n hn
    cases n with
    | zero => simp at hn
    | succ n => unfold drift average; simp; linarith
  · filter_upwards [eventually_ge_atTop x] with k hk
    simp
    omega

example (R v : ℝ) :
    HasDerivAt (logisticPotential (-1) 7 R 2) (-logisticVelocity (-1) 7 R 2 v) v :=
  hasDerivAt_logisticPotential _ _ _ (by norm_num) _

example :
    ∃ x ∈ ({(0,false), (0,true), (1,false)} : Finset (ℤ × Bool)),
      (component (fun i a b ↦ a = b ∧ i ≠ 0 ∧ (i ≠ 1 ∨ a = true)) x).Finite := by
  have h : Chain (fun i a b ↦ a = b ∧ i ≠ 0 ∧ (i ≠ 1 ∨ a = true)) :=
    ⟨fun e f ↦ e.1.symm.trans f.1, fun e f ↦ e.1.trans f.1.symm⟩
  apply h.finite_component
  · simp [Terminal]
  · decide
```

</details>

## Next tests

For random twists, the exact-tail occupation proof suggests using
a thin outer band to distinguish typical observations from long
excursions. A useful formal step is the angular correction with its
uniform Taylor remainder for unequal widths. For the strip, compute
the rational span of the bounded increments around cycles after
choosing offsets along a spanning forest. An example with rank
three would test where the finite set of labels per layer breaks
down. A finite marker observation in a boundary reconstruction
problem should retain the sheet and component labels, since the
two opposing test sites can differ.
