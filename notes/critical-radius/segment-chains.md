# Orbit closures from above and chains at a fixed radius

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

Lean proves the equivalence of orbit limits, chains and invariant pieces
both [at the critical radius](../../TDCSG/CriticalRadius/ChainEquivalence.lean)
and [under the independent shifts hypothesis](../../TDCSG/CriticalRadius/OrbitChain.lean).
[Spin returns and chords](spin-chords.md) tracks the rotation factor
around a chain.

Fix a matching order $n>0$. Write $O_s(x)$ for the orbit of $x$ at
radius $s$ and $X_s$ for the set of seeds with infinite orbit. At any
radius $R$, including $R=r_c(n)$, put
$$
 D_R(x)=\bigcap_{s>R}\overline{O_s(x)}\qquad (x\in X_R).
$$

An **active turn** at $z$ is a rotation through $2\pi/n$ or $-2\pi/n$
about a center $c\in\{-1,1\}$ with $|z-c|\le R$. Its inverse is active
at its endpoint. An **$\varepsilon$-chain** is a finite sequence in
$X_R$ in which each step is an active turn or a jump of length strictly
less than $\varepsilon$. Let $C_\varepsilon(x)$ be the points reachable
from $x$ by such chains. A subset of $X_R$ is **invariant** if it is
closed under all active turns, and **relatively clopen** if both it and
its complement in $X_R$ are relatively open.

Say that $z$ has **independent small shifts** if it admits pairs of
real-linearly independent [frame shifts](../../TDCSG/CriticalRadius/FrameTile.lean)
at $R$ with arbitrarily small sum of norms.

**Theorem (Lean).** Suppose $R=r_c(n)$ is an attained critical radius, or that
every point of $X_R$ has independent small shifts. For $x,y\in X_R$ the
following conditions are equivalent.

1. For every $s>R$, $y\in\overline{O_s(x)}$.
2. For every $\varepsilon>0$, $y\in C_\varepsilon(x)$.
3. No relatively clopen invariant subset of $X_R$ contains exactly one
   of $x,y$.

## Approximating turns as the radius decreases

[Orbit monotonicity](../../TDCSG/Monotonicity.lean) gives $X_R\subseteq X_s$
for $s>R$. Every point of $O_s(x)$ has the [same orbit](../../TDCSG/CriticalRadius/StrictOrbit.lean)
as $x$, so the whole orbit lies in $X_s$. The set of pairs $(s,z)$
with $z\in X_s$ is
[closed in radius and seed](../../TDCSG/CriticalRadius/SegmentAttainment.lean).
Indeed a finite orbit gives a [uniform finite bound](../../TDCSG/CriticalRadius/Attainment.lean)
nearby, even for a small increase of radius. Hence
$\overline{O_s(x)}\subseteq X_s$ and $D_R(x)\subseteq X_R$.
Each $X_s$ is compact since points outside the two closed disks are fixed.
For $R\le s\le R+1$ all these sets lie in a common compact ball.

Fix $\varepsilon>0$. For all $s>R$ sufficiently close to $R$, each
active turn at radius $s$ starting in $X_s$ can be approximated by a
turn with the same center and sign at radius $R$ in $X_R$, with both
endpoints within $\varepsilon/3$ of their counterparts. Otherwise take a
sequence of offending turns with $s\downarrow R$. Pass to a subsequence
with fixed center and sign and convergent starting points. The limit
belongs to $X_R$ and satisfies the closed disk test. Rotation about the
fixed center is continuous, so the limiting turn approximates both
endpoints and its endpoint belongs to $X_R$. This contradicts the choice
of the turns.

For such an $s$, take any $y\in X_R\cap\overline{O_s(x)}$. Follow a
word from $x$ to within $\varepsilon/3$ of $y$, dropping letters acting
outside their disks since they fix the current point. Replace each
remaining turn independently by an approximating turn in $X_R$. Adjacent
replacements have a gap of less than $2\varepsilon/3$. The initial and
final gaps to $x,y$ are also less than $\varepsilon$, so jumps give the
chain. If no turn remains, one jump suffices. This proves
$$
 X_R\cap\overline{O_s(x)}\subseteq C_\varepsilon(x)
$$
uniformly in $x$, without any bound on word length or any assumption on
frame shifts. In particular, condition 1 implies condition 2.

The [uniform approximation theorem](../../TDCSG/CriticalRadius/OrbitChain.lean),
`exists_gt_frameChain_of_mem_closure_frameEndpoints`, also preserves
a prescribed linear factor. Write $E_s(x,\alpha)$ for the endpoints of
valid words from $x$ whose global action has linear part $z\mapsto\alpha z$.
For every $\varepsilon>0$ there is one $s>R$ such that for **all**
$x,y\in X_R$ and **all** $\alpha$, membership of $y$ in
$\overline{E_s(x,\alpha)}$ gives an $\varepsilon$-chain from $x$ to
$y$ at $R$ with factor $\alpha$. Replacing a turn preserves its factor,
and each jump contributes $1$.

Even when condition 1 specifies no factor, one $\alpha$ works for
every jump bound. The factors for which $y\in\overline{E_s(x,\alpha)}$
form nested nonempty subsets of the finite set of $n$th roots of
unity as $s$ decreases to $R$. Apply the uniform theorem to a common
factor. This is
`exists_factor_frameChain_of_forall_gt_mem_closure_orbit`.

## Following chains using independent small shifts

Fix $s>R$ and write $F=\overline{O_s(x)}$. If $z\in F$ and a word is
[valid](../../TDCSG/CriticalRadius/Basic.lean) at $z$ at some radius $t<s$,
then its endpoint at $z$ belongs to $F$. To see this, take points
$a\in O_s(x)$ tending to $z$. The word is valid at $a$ at radius $s$
once $|a-z|<s-t$, by [validity under perturbation](../../TDCSG/Family/RepeatWord.lean).
Its global action is an isometry, so these orbit endpoints converge to
the desired endpoint. In particular $F$ is closed under active turns
at $R$.

Now suppose $z\in X_R\cap F$ has independent small shifts. For $R<t<s$
apply the
[local tube theorem](../../TDCSG/Family/SegmentTube.lean),
`HasSmallFrameBasis.ball_subset_closure_frameEndpoints`, with seed $z$.
The empty word gives the required initial translation endpoint. Thus
$B(z,t-R)$ lies in the closure of the translation endpoints from $z$ at
$t$. Every such endpoint lies in $F$ by the preceding argument. Taking
the union over $t$ gives $B(z,s-R)\subseteq F$. The words taking $x$ to
the approximating points $a$ may have any rotation factor.

If every point of $X_R$ has independent small shifts, we may therefore
follow every $(s-R)$-chain from $x$ inside $F$. In this case
$$
 C_{s-R}(x)\subseteq X_R\cap\overline{O_s(x)}.
$$
In Lean, [`FrameChain.mem_closure_frameEndpoints_le`](../../TDCSG/Family/FrameChain.lean)
also keeps the product of the linear factors fixed. A jump has factor
$1$, and the one-letter word for each active turn has that turn's factor.
Forgetting the product gives the inclusion above.

This proves that condition 2 implies condition 1 under the independent
shifts hypothesis. The [equivalence in Lean](../../TDCSG/CriticalRadius/OrbitChain.lean)
is `forall_gt_mem_closure_orbit_iff_forall_pos_exists_frameChain_of_hasSmallFrameBasis`.
It applies in particular whenever $X_R$ contains no
nondegenerate straight segment, by
[`hasSmallFrameBasis_of_no_infinite_orbit_segment`](../../TDCSG/Family/SegmentCubes.lean).

## Invariant pieces

For fixed $\varepsilon>0$ the chain relation is an equivalence relation
by reversibility and concatenation. Each class is invariant and relatively
open because it contains all points of $X_R$ within $\varepsilon$ of each
of its members. Its complement is a union of other open classes. Thus a
failure of condition 2 supplies a relatively clopen invariant separator.
Conversely, a separator and its complement are disjoint nonempty compact
sets, hence have positive distance. Active turns cannot cross between
them by invariance and reversibility. Jumps shorter than their distance
cannot cross either. This proves the equivalence of conditions 2 and 3.
The [Lean statement](../../TDCSG/CriticalRadius/OrbitChain.lean)
`forall_pos_exists_frameChain_iff_forall_isCompact_invariant`
expresses relative clopenness by compactness of both pieces in $X_R$.

## At the critical radius, including when there are segments

Assume $R=r_c(n)$ is attained. Fix $S>R$ and define a relation on $X_R$ by
$$
 x\sim_S y\quad\Longleftrightarrow\quad
 y\in\overline{O_t(x)}\ \text{for every }t>S.
$$
The freedom to use a radius strictly between $S$ and $t$ makes this a
closed equivalence relation.

Indeed, fix $t>S$ and put $u=(S+t)/2$. Reflexivity follows from the
empty word. For symmetry, given $x\sim_S y$, take words valid at $x$
at radius $u$ whose endpoints $b_j$ tend to $y$. Their
[inverses](../../TDCSG/Family/ShiftWord.lean) are valid at $b_j$ at $u$,
so they are valid at $y$ at $t$ for all large $j$. Their endpoints there
are at distance $|y-b_j|$ from $x$. For transitivity, if $x\sim_S y$
and $y\sim_S z$, then $y\in\overline{O_t(x)}$. Every endpoint of a
word valid at $y$ at $u$ belongs to that same closed set by the
perturbation argument above. Such endpoints approximate $z$.

For closedness let $x_j\sim_S y_j$ and $(x_j,y_j)\to(x,y)$. Choose a
word valid at $x_j$ at $u$ with endpoint within $1/j$ of $y_j$. For large
$j$ it is valid at $x$ at $t$, and its endpoint is within
$|x-x_j|+1/j+|y_j-y|$ of $y$. In each argument $t>S$ was arbitrary.
Finally, each active turn at $R$ stays active at every $t>S$, so its
endpoints are equivalent.

### Countably many classes at each fixed $S$

Write $\Delta=S-R$. At a point $x$ with independent small shifts the
tube argument gives $B(x,\Delta)\cap X_R\subseteq [x]_S$. Thus points
of this kind chosen from distinct classes are $\Delta$-separated in
the compact set $X_R$. Only finitely many classes meet this part.

Take any remaining point $x$. By failure of independence at some scale
there is a $\delta>0$ such that every pair of frame shifts of norms
less than $\delta$ is linearly dependent over $\mathbb R$. There are
[arbitrarily short nonzero shifts](../../TDCSG/CriticalRadius/FrameTileConverse.lean)
at $x$. Normalize one of norm below $\delta$ to a unit vector $V$.
All shifts shorter than $\delta$ lie in $\mathbb R V$. The vector $V$
is algebraic over $\mathbb Q$ since frame shifts are algebraic and the
norm of a nonzero algebraic complex number is algebraic.

We claim that
$$
 (x+\mathbb R V)\cap B(x,\Delta)\cap X_R\subseteq [x]_S.
$$
For $y=x+\lambda V$ in this set take shifts $h$ tending to zero,
nonzero and pointing toward $y$, using opposite shifts if needed. The
case $y=x$ is immediate. Repeat $h$ exactly
$\lfloor |\lambda|/|h|\rfloor$ times. At step $j$ starting from zero,
$j|h|+|h|\le |\lambda|<\Delta$, so the
[frame-shift margin lemma](../../TDCSG/Family/WordCubeThreshold.lean)
with offsets $jh,0$ realizes the step from $x+jh$ at radius $S$.
The endpoints approach $y$, proving the claim by orbit monotonicity.

There are only countably many possible **affine** lines $x+\mathbb R V$
in this argument. To locate each line, take a
[normalized switch walk](../../TDCSG/CriticalRadius/SwitchWalk.lean) at $x$
with pulled-back centers $a_i$ of infinite range and physical centers
$c_i\in\{-1,1\}$. With $\zeta=\exp(-2\pi i/n)$ the walk satisfies
$$
 a_0=c_0,\qquad |a_i-x|\le R,\qquad
 \zeta^{k_i}(a_{i+1}-a_i)=c_{i+1}-c_i
$$
for nonnegative integers $k_i$. Each translation by $c_i-a_i$ is a
[reachable frame](../../TDCSG/CriticalRadius/SmallFrameRank.lean) at $x$.
Cover the closed radius-$R$ disk about $x$ by finitely many sets of
diameter less than $\delta$. For two $a_i,a_j$ in one set with $c_i=c_j$,
their difference is a frame shift obtained from those two translations.
Hence $a_i-a_j\in\mathbb R V$. Grouping by covering set and physical
center proves that the signed heights
$\operatorname{Im}((a_i-x)/V)$ take only finitely many values, as in the
[parallel slice argument](../../TDCSG/Family/SegmentLine.lean).

The [critical height theorem](../../TDCSG/CriticalRadius/HeightField.lean),
`exists_countable_set_of_critical_slice_heights`, places these heights
in a single countable set $H_n$ common to all such walks and directions.
In particular $Y=\operatorname{Im}((c_0-x)/V)\in H_n$. The line used
for the repeated shifts is exactly
$$
 x+\mathbb R V=\{z\in\mathbb C\mid\operatorname{Im}((c_0-z)/V)=Y\}.
$$
There are only countably many triples $(V,c_0,Y)$. On each fixed line,
points assigned to it from different classes are $\Delta$-separated by
the claim, so compactness again allows only finitely many such classes.
Together these two cases give a countable quotient $X_R/{\sim_S}$.
In [Lean](../../TDCSG/CriticalRadius/CountClasses.lean),
`countable_image_of_constant_on_larger_orbit_closures` proves that
any map on $X_R$ constant on these classes has countable range.

### Separating the classes

The quotient is compact as a continuous image of $X_R$. To see that
it is Hausdorff, define the saturation of a set $A$ as the union of all
classes meeting $A$. For closed $A$ this union is closed, being the
projection onto the second coordinate of the compact set
$\{(x,y)\in A\times X_R\mid x\sim_S y\}$.
Two distinct compact classes have disjoint open neighborhoods
in $X_R$. Removing the saturation of each neighborhood's complement
gives disjoint saturated open neighborhoods of the two classes.

By Urysohn's lemma any two distinct points of this compact Hausdorff
quotient can be sent to $0$ and $1$ by a continuous function into
$[0,1]$. Its countable image misses some $b\in(0,1)$, so the points
where the function is less than $b$ form a clopen separator. Pulling
this set back gives a relatively clopen subset of $X_R$ invariant
under all active turns at $R$.

Thus condition 3 implies $x\sim_S y$ for every $S>R$. Given any $t>R$,
choose $R<S<t$ to obtain $y\in\overline{O_t(x)}$. This proves condition 1
and completes the critical case. The
[separation theorem](../../TDCSG/CriticalRadius/OrbitQuotient.lean)
`exists_clopen_separator_of_not_mem_closure_orbit` constructs the
invariant separator whenever condition 1 fails. Combining it with the
chain criterion gives the
[critical equivalence](../../TDCSG/CriticalRadius/ChainEquivalence.lean)
`forall_gt_mem_closure_orbit_iff_forall_pos_exists_frameChain`.

**Corollary.** Under either hypothesis of the theorem,
$$
 D_R(x)=\bigcap_{\varepsilon>0}C_\varepsilon(x)
       =\bigcap\{A\subseteq X_R\mid x\in A,\ A\text{ relatively clopen and invariant}\}.
$$
At the critical radius, the [two intersection identities](../../TDCSG/CriticalRadius/ChainEquivalence.lean)
are `iInter_closure_orbit_eq_iInter_exists_frameChain` and
`iInter_closure_orbit_eq_sInter_isCompact_invariant`.
These compact classes partition $X_R$. Each is saturated under the
radius-$R$ action, so it contains the full orbit of each of its members.
It also contains the whole connected component in $X_R$ of each member,
since no relatively clopen set can split a connected set.

## Lines and tubes

**Theorem (Lean).** At any radius $R$, each $x\in X_R$ satisfies at
least one of the following conclusions. The two may overlap.

1. Finitely many affine lines cover $D_R(x)$.
2. For every $t>R$ and every $y\in D_R(x)$,
   $\overline{B}(y,t-R)\subseteq\overline{O_t(x)}$.

The [lines and tubes theorem](../../TDCSG/Family/FrameReturnTube.lean)
is `coveredByLines_or_closedBall_subset_closure_orbit`.

If independent small shifts fail at $x$ at some $s>R$, all sufficiently
short shifts at this radius lie on a line $L$ through zero. Cover the
bounded orbit $O_s(x)$ by finitely many sets of diameter below that
cutoff. Group its [reachable frames](../../TDCSG/CriticalRadius/FrameThreshold.lean)
by covering set of the endpoint and by linear factor $\alpha$, an $n$th
root of unity. Two endpoints in one group differ by $\alpha$ times a
short frame shift, so that group lies on a translate of $\alpha L$.
The resulting finite union is closed and covers $D_R(x)$.

Otherwise $x$ has independent small shifts at every $s>R$. For
$y\in D_R(x)$, one linear factor $\alpha$ suffices to approximate $y$
from $x$ at every $s>R$. Indeed the sets of eligible factors are
nonempty, nested as the radius decreases, and drawn from a fixed finite
set. Write $E_t(x,\alpha)$ for the endpoints of active words of factor
$\alpha$ at $x$ and radius $t$. In fact
$$
 \overline{B}(y,t-R)\subseteq\overline{E_t(x,\alpha)}
 \qquad(t>R)
$$
by `exists_factor_closedBall_subset_closure_frameEndpoints`.

To see this, take $|z-y|<t-R$ and choose $s>R$ with $|z-y|<t-s$.
Find a word of factor $\alpha$ at radius $s$ sending $x$ to $p$ with
$|z-p|<t-s$. Its affine map sends $u=x+(z-p)/\alpha$ to $z$.
The tube theorem at $x$ puts $u$ in the closure of translation endpoints
from $x$ at $t$. Since $|u-x|<t-s$, the chosen word is valid at all
sufficiently close approximations to $u$ at radius $t$. Appending it
gives endpoints of factor $\alpha$ converging to $z$. Taking the closure
of the open ball proves the claim.

A sufficient condition for conclusion 2 is that at each $u>R$ reachable
frames from $x$ with **nonreal linear factor** have endpoints arbitrarily
close to $x$. For $R<u<s$ prepend such a frame returning within $s-u$
of $x$ to witnesses of arbitrarily short nonzero shifts $h$ at $x$ at
$R$. Both $h$ and $\beta^{-1}h$ are then shifts at $s$ and are independent
because $\beta\notin\mathbb R$. In the
[spin lift](../../TDCSG/Family/SpinReturn.lean) the tested factor $\beta$
is the **square** of the spin phase. A nonreal phase alone can have real
square, as for the phase $i$. The [shift argument](../../TDCSG/Family/FrameReturn.lean)
is `hasSmallFrameBasis_of_forall_gt_hasNonrealFrameReturns`.

## Fivefold exact and approximate returns

The [frame statements](../../TDCSG/Family/FiveFrameReturn.lean) and
[spin conclusions](../../TDCSG/Family/SpinReturnFive.lean) are proved in
Lean. The calculation below spells out the geometry.

Take $\varphi=(1+\sqrt5)/2$, $\zeta=e^{2\pi i/5}$, $E=\zeta-\zeta^2$,
$x=-E$ and $R=r_c(5)=\sqrt{3+\varphi}$. Here $|x-1|=R$. An
[exact return](../../TDCSG/Family/SpinReturn.lean) with phase outside
$\{1,-1\}$ would give a frame collision at this boundary point, forcing
[$5R/2$ to be an algebraic integer](../../TDCSG/CriticalRadius/FrameCollision.lean).
The [fivefold calculation](../../TDCSG/CriticalRadius/SplitExamples.lean)
excludes this. Since $|x+1|^2=5-3\varphi<R^2$, the left turn is active.
Both signs occur since [five left turns](../../TDCSG/Family/SpinLift.lean)
fix the base point and change the sign.

The inverse left turn takes $x$ to
$$
 -1+\zeta(1-E)=(1-\varphi)E,
 \qquad \varphi E=1-\zeta^3.
$$
On $tE$ for $-1\le t<1$, the [three chord words](../../TDCSG/CriticalRadius/Five/Chord.lean)
act by [translations](../../TDCSG/Family/SplitChordExamples.lean) realizing
$t\mapsto t+2/\varphi\pmod 2$. This irrational rotation gives
[dense endpoints](../../TDCSG/Family/FiveChordDensity.lean) on $[-E,E]$
from either starting point. Thus frames from $x$
with factor $1$ and those with factor $\zeta$ each have dense endpoints
there. In particular both phases $\pm e^{\pi i/5}$ occur in returns
arbitrarily close to $x$ at $R$, since prepending the five-turn loop
changes the sign. Within each family, arbitrarily short nonzero endpoint differences
give frame shifts after division by the common factor. Their directions
$E$ and $\zeta^{-1}E$ are independent already at $R$.

At every $r>R$ all ten phases occur in approximate returns. For tolerance
$\varepsilon>0$ choose a factor-$\zeta$ word valid at $x$ at $R$ with
return error $e<\min(r-R,\varepsilon)/5$. Its first four positive powers
are valid at $r$ since the error after $j$ copies is at most $je$ by
isometry. They give factors $\zeta,\ldots,\zeta^4$. The translation
family supplies factor $1$, and the loop supplies both signs for each.

The [approximate return theorem](../../TDCSG/Family/ApproximateSpinReturn.lean)
proves the power argument for arbitrary orders. At $R$ itself the
argument above supplies four approximate phases, $\pm1$ and
$\pm e^{\pi i/5}$. The classification of all ten phases is for $r>R$.
