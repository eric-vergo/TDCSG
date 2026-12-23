# Approximate collective memory with a budget of site orbits

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

How accurately must a moving memory be recovered before it costs as
much as an exact code? With one orbit and a fixed positive loss fraction
below half, a fixed small error changes the second term from a double
logarithm to a triple logarithm. We give a uniform bound through this
transition, including vanishing error. Its converse assumes simultaneous
control of finite lists of sites. The proof is written. Lean verifies
[the two-cut estimates](../../TDCSG/Physics/ApproximateOrbit.lean)
and [finite sign moments](../../TDCSG/Physics/ApproximateOrbitSigns.lean).

## 1. The model and rate

There are $m\ge1$ ordered slots. Each has an orthonormal basis of sites
with counting measure. Use $1\le b\le m$ infinite site orbits, called
colours. Each allowed word acts by the **same** monomial unitary in
all slots, $|x\rangle\mapsto z_x|g x\rangle$, where $|z_x|=1$ and
$g$ permutes sites within colours. The identity is allowed. Up to $e$
slots are traced out, $0\le e\le m$. This commutes with the motion
on the other slots. The decoder receives the remaining ordered slots
and the erased set, with no word label. There is no side channel.
The encoder and the family of decoders are fixed before the adversary
chooses the word and erased set. We allow quantum channels, including
mixed encoding. This is a point-register problem. Erasing all occupation
bits in a spatial region gives a different channel.

**Joint finite matching hypothesis for the upper bound.** Choose fixed
phases for the site basis. Every colour-preserving injection of any
finite list of distinct sites to distinct sites must be realized by
one allowed word on that list, with phases one in these gauges.
A common scalar on the list suffices. This includes simultaneous
matching across colours. For disk words or a spin lift on one
moving-frame line this hypothesis needs a separate proof for the
chosen orbits and rim convention. The construction allows every
common monomial motion preserving colours, with arbitrary phases.

Write $\Phi_K=K^{-1/2}\sum_i|i,i\rangle$ for a logical system
entangled with an untouched reference $R$. For the recovered logical
channel $\Lambda$, use either

* entanglement infidelity $1-F$, where $F$ is the overlap of
  $(\mathrm{id}_R\otimes\Lambda)(|\Phi_K\rangle\langle\Phi_K|)$
  with the target projector, or
* half diamond distance from identity, the largest half trace norm
  of the output difference on states with any untouched reference.

Let $K_{\rm ent}$ and $K_\diamond$ be the largest logical dimensions
at worst-case error at most $\epsilon$ for these respective tests.
The target measurement gives $1-F\le\tfrac12\|\Lambda-\mathrm{id}\|_\diamond$,
so $K_\diamond\le K_{\rm ent}$. At zero error an exact entangled
output gives the identity on all matrix units by taking reference
entries. Both tests then agree.

**Theorem.** Use natural logarithms. Put
$$
 c=(m-2e)_+,\qquad \delta=e/m,\qquad
 \ell=1+\log(m/b),\quad \theta=\delta\ell,\quad
 Q=\int_0^\ell\frac{dt}{1+\delta t}.
$$
Thus $Q=\log(1+\theta)/\delta$ if $e>0$ and $Q=\ell$ otherwise.
For $e>0$ and $\epsilon>0$ put
$$
 w=\log(1/\epsilon),\qquad Q_*=\min\{\ell,Q+\ell w/e\}.
$$
Set $Q_*=\ell$ if $e=0$ or $\epsilon=0$. Under joint finite matching,
for every fixed $0\le\epsilon_0<1/2$, both dimensions satisfy
$$
 \boxed{\log K=c\log(m/Q_*)+O_{\epsilon_0}(m)}
 \qquad (0\le\epsilon\le\epsilon_0)
$$
uniformly in all four parameters. For $2e\ge m$ the sharper bound
$K\le(1-2\epsilon)^{-1}$ needs no matching. The construction for
positive tolerance has half diamond error $o(\epsilon)$ uniformly
as $m\to\infty$. At zero tolerance we use an exact code.

For $b=1$, $e/m$ fixed in $(0,1/2)$ and fixed positive error,
$Q_*\asymp\log\log m$, giving $c(\log m-\log\log\log m)+O(m)$.
At zero error $Q_*=1+\log m$, in agreement with the
[exact rate](physics-weighted-orbit.md). More generally, suppose
$e/m$ stays bounded strictly below $1/2$. Along a sequence with
positive error and positive loss, the gain grows faster than $m$
exactly when $\theta\to\infty$ and $w/e\to0$. Indeed the gain
is $c\log(\ell/Q_*)+O(m)$.
For $b=m$, even the largest change in the logarithmic scale is bounded.
To express the rate in bits divide the entire estimate by $\log 2$.

## 2. Two decoders and a finite overlap bound

For $2e\ge m$, split the slots into two erasable sets. Apply the
two decoders independently on complementary inputs for the identity
word. Each target projector $P_j$ tests the same reference against
one of the outputs. Contracting the two entangled pairs gives
$P_1P_2P_1=P_1/K^2$, hence $\|P_1P_2\|=1/K$. For a unit vector
$x$, put $y_j=P_jx$ and $s=\sum_j\|y_j\|^2$. Then
$s^2\le\|y_1+y_2\|^2\le(1+1/K)s$ by the cross bound on their
ranges. Averaging gives $2(1-\epsilon)\le1+1/K$. This is the
two-output [singlet monogamy](https://arxiv.org/abs/0901.3626) test.

Now $2e<m$. We first derive a finite inequality without assuming
an isometric encoder or a uniform reference marginal on a selected
component. Throughout, a finite channel has an isometric dilation.
Indeed the positive matrix of output blocks on input matrix units
is a sum of outer products. Reshaping their vectors gives Kraus
operators $E_j$ with $\sum E_j^*E_j=I$ by trace preservation.
Stack the operators with orthogonal tags. Appending blank factors
and completing orthonormal bases gives a unitary realization.

### Selecting a support without conditioning on success

Use the encoded state of $\Phi_K$ and average the target overlap
over uniform $e$-sets. Compress the physical state to finitely many
basis strings and normalize. This costs arbitrarily little trace
norm. In a purification the retained squared norm tends to one,
and the norm distance to the normalized projection tends to zero.
For unit vectors $x,y$, subtracting their outer products in two
steps bounds the trace norm by $2\|x-y\|$. Partial trace and channels
contract trace norm on Hermitian differences by positivity and trace
preservation applied to the positive and negative parts.

For each letter in this finite alphabet choose a separate fresh pool
of $D$ sites of the same colour. Map each letter independently and
uniformly into its pool, then apply an independent uniform permutation
of all pool sites **within each colour**. Each resulting injection
can be implemented by matching. For a matrix unit between two strings
with different full supports, condition on all pool choices except
a letter occurring on only one side. That side averages $D$ orthogonal
strings, even if the letter occurs repeatedly. The resulting rank-one
operator has trace norm $D^{-1/2}$. Summing over the finitely many
entries including the reference, we can dephase full supports before
the experiment at arbitrarily small cost by increasing $D$.

On each support the experiment is a uniform colour-preserving
injection. Factor it in law as $j\circ g$, with $g$ a hidden uniform
colour-preserving permutation of that support and $j$ an independent
uniform injection into the pools. The decoder may sample $j$ on its
own and apply it on survivors. This factorization is only used after
dephasing. The original decoder is guaranteed for each implementing
word. Linearity of target overlap across support sectors and pure
components now selects a pure vector on one fixed support of $k$
letters, $1\le k\le m$, with mean deficit at most $\epsilon+\xi$
for arbitrarily small $\xi>0$. Every basis string present uses
every one of these letters. The reference and target still have
dimension $K$.

Purify $g$ in a register $S$, using the uniform superposition of
$|g\rangle$ tensored with the permuted vector. Call the result
$\Psi$. It is invariant under simultaneous relabelling of the
physical registers and left translation on $S$. Decoders ignore $S$.

### An additive estimate on any test

Take disjoint $e$-sets $A,B$ and let $C$ be the $c$ remaining slots.
Put $X=AS$, $Y=B$, $Z=C$. The decoder for losing $A$ acts on $YZ$,
that for losing $B$ on $XZ$. Put their blank factors in $Y$ and $X$
respectively, with trivial group action, including for empty cuts.
Dilate each decoder, project onto its entangled target and undo the
dilation. The resulting **unnormalized** vectors $u,v$ satisfy
$$
 \|\Psi-u\|^2=d_A,\quad \|\Psi-v\|^2=d_B,\qquad
 \rho^u_{RX}=I_R/K\otimes\sigma_X,\quad
 \rho^v_{RY}=I_R/K\otimes\tau_Y,
$$
where $d_A,d_B$ are the two deficits and the positive factors have
trace at most one. Projection separates the entangled pair from
everything else, and undoing the decoder acts on the traced side.

For any linear contraction $P$ put $p=\|P\Psi\|^2$. Then
$$
 p-d_A-d_B\le 2\Re\langle Pu,Pv\rangle.                 \tag{1}
$$
In fact the sum of the squared norms of $P(\Psi-u)$ and $P(\Psi-v)$
equals $p-2\Re\langle Pu,Pv\rangle+\|P(\Psi-u-v)\|^2$.
This is `testOverlap`. The estimate needs no division by $p$ or
individual success probabilities. We will average (1) even when
the retained mass is exponentially small.

### Which letters can still be permuted?

Select the exact supports $I,J$ of the two strings in $A,B$.
Let $F$ be the letters outside $I\cup J$, with $f_i$ in colour
$i$ and $f=\sum f_i$. Also require the $Z$ string to contain
all of $F$. This product projection $T$ commutes with the group
of permutations of $F$ within colours, of order $H=\prod_i f_i!$.
The group fixes the selected $Y$ pointwise and acts freely on
the selected $Z$ strings. On $XZ$ average its unitary action,
including the left translation on $S$. The average is an orthogonal
projection by inversion and multiplication in the group. Multiply
it by $T$ to obtain $P_{IJ}$. These projections are mutually
orthogonal because each has range in its own support event.
On $\Psi$, after the supports are fixed, both the $Z$ test and the
group projection hold automatically.

In $\langle u,P_{IJ}v\rangle$ use $Tu$ and $P_{IJ}v$.
Their $RX$ and $RY$ marginals respectively are bounded by the
previous products with $\sigma,\tau$ compressed to the selected
spaces. A projection on the traced side can only decrease a
marginal, as is seen by testing against any vector on the kept
side. The group projection acts on the traced side for $v$.

Diagonalize the compressed weights, retaining positive eigenvalues
$s_x,t_y$. Their sums are at most one. In the first vector every
zero-weight $x$ row vanishes, and in the second every zero-weight
$y$ row vanishes. Flatten $Tu$ with rows $(x,r)$ and columns
$(y,z)$ and $P_{IJ}v$ with rows $(y,r)$ and columns $(x,z)$,
where $r$ is the reference index. Divide rows by the square root
of their weight. The row Gram bounds give squared operator norm
at most $1/K$ on each cut.

On the second cut the domain is the conjugate column space.
For a fixed $x,z$ its $H$ conjugate translates are orthonormal
since the $z$ translates are distinct. They have the same image
by invariance. Their sum has squared norm $H$ and maps to $H$
times that image. Thus its single-column squared output norm is
at most $1/(KH)$. Use the full column space here **before** dropping
any zero-weight $x$ columns. The positive $x$ space need not be
invariant under translation.

At fixed $z$ write $U_{xyr},V_{xyr}$ for the two unscaled arrays
on positive indices. The preceding estimates give
$$
 \sum_{x,r}|U_{xyr}|^2/s_x\le 1/K,\qquad
 \sum_{y,r}|V_{xyr}|^2/t_y\le 1/(KH).
$$
Multiply by $t_y,s_x$ respectively and sum. Cauchy–Schwarz with
these reciprocal weights bounds the absolute cross overlap on
the slice by $1/(K\sqrt H)$. This is `crossSlice`.
The theorem `crossOperator` allows different translate counts
on different slices. There are at most $k^c$ slices.

For a threshold $f_0$, sum the $P_{IJ}$ with $f\ge f_0$ to get
$P$. If $H\ge H_0$ on these events, (1) and at most $4^k$ support
pairs give, averaging over uniform disjoint cuts,
$$
 \mathbb E p-2(\epsilon+\xi)
 \le \frac{2\cdot4^k k^c}{K\sqrt{H_0}}.                  \tag{2}
$$
Here $p$ is precisely the probability that $C$ contains all
occurrences of at least $f_0$ letters. Each erased set has the
uniform marginal law. We may pass to $\xi\downarrow0$ along a
subsequence with constant $k$ whenever the bound on $\mathbb E p$
is uniform for strings on $k$ letters. In particular $f_0=0$ gives
$p=H_0=1$ as a baseline. This also bounds every finite $K$ at
each fixed $m$.

## 3. Optimizing the converse

Write $\gamma=c/m>0$. For a uniform $c$-set $C$ and $t\le c/2$
specified slots, the containment probability satisfies
$$
 P_t=\prod_{j<t}\left(1-\frac{2e}{m-j}\right)
 \ge \exp(-4\delta t/\gamma).                               \tag{3}
$$
Use $\log(1-x)\ge-x/(1-x)$ and $c-j\ge c/2$. Containment
indicators of disjoint sets have nonpositive covariance, since
conditioning on one reduces the remaining sampling fraction.
For $f\ge f_0\ge b$ the multinomial count gives
$$
 H\ge f!/b^f\ge f_0!/b^{f_0},\qquad
 \log H\ge f_0(\log(f_0/b)-1).                             \tag{4}
$$
The factorial inequality follows by integrating $\log x$.

### Typical cuts

First bound $\log K$ by $c\log(m/Q)+O_{\epsilon_0}(m)$.
Put $u=kQ/m$. If $\gamma u\le16$, the baseline (2) suffices
since $\gamma\log(16/\gamma)$ is bounded. Bounded $\ell$ is
also immediate from $u\le\ell$. Otherwise at least $k/2$ letters
of each string have multiplicity $t\le2m/k<\gamma Q/8\le c/2$.
By (3) their containment probabilities are at least
$(1+\theta)^{-1/2}$, using $\delta Q=\log(1+\theta)$.
Their sum of indicators has mean at least
$L=k/(2\sqrt{1+\theta})$ and variance at most its mean.
Here $L\to\infty$ uniformly since $k>16m/Q$ and
$Q,\theta\le1+\log m$. Chebyshev's inequality at
$f_0=\lfloor L/2\rfloor$ gives $\mathbb E p\ge1-4/L$
after averaging over basis probabilities. Thus the left of (2)
stays bounded away from zero.

For sufficiently large $\ell$,
$f_0\ge k/(8\sqrt{1+\theta})$ and
$\log(f_0/b)\ge\ell-1-\log(8Q\sqrt{1+\theta})\ge\ell/2$.
Also $\ell/\sqrt{1+\theta}\ge Q$, by $2\sinh(x/2)\ge x$
at $x=\log(1+\theta)$, including the limiting case zero.
Equation (4) therefore gives $\log H_0\ge aum$ for an absolute
$a>0$. The excess in (2) over the desired logarithmic bound is
at most $c\log u-aum/2+O_{\epsilon_0}(m)=O_{\epsilon_0}(m)$.

### Rare cuts and very small errors

The previous estimate suffices if $e=0$, $\theta\le1$ or
$\ell w/e\le Q$, because $Q_*\le2Q$ in each case.
For $\epsilon=0$, use $w=+\infty$ in this paragraph when $e>0$.
In the remaining case, including zero error,
$$
 w>m\log(1+\theta)/\ell\ge (\log 2)m/\ell.
$$
Set $v=\min(1,w/e)$, $w'=ev$. Then
$\ell v\le Q_*\le2\ell v$. Put $u=k\ell v/m$.
The baseline suffices if $\gamma u\le128$ or $\ell$ is bounded.

Take $f_0=\lfloor\gamma vk/32\rfloor$. In each basis string
choose that many letters of multiplicity at most $2m/k$. Their
positions number at most $cv/16$. Equation (3) gives
$\mathbb E p\ge\exp(-w'/4)$, since the chosen letters may
depend on the string. Thus $\mathbb E p-2\epsilon$ is at least
$\exp(-w'/4)/2$ uniformly for large $m$. Its logarithmic cost is
$O(m)$ even at zero error. Here $f_0\ge\gamma um/(64\ell)$ and
$\log(f_0/b)\ge\ell-1-\log\ell$. For large $\ell$, (4) gives
$\log H_0\ge a'\gamma um$ with absolute $a'>0$. The excess in
(2) is at most $c(\log(2u)-a'u/2)+O(m)=O(m)$.
This proves the upper bound. For $2e<m$ it only needed the
mean entanglement guarantee over uniform $e$-sets for each word.

## 4. A common inner space and an exact endpoint

It remains to construct codes when $2e<m$. Pick a block size $q$,
$k=\lfloor m/q\rfloor$, $n=qk$. Use the first $n$ slots and pad
the others by a fixed product. We work for large $m$ with $k\ge1$.
When $n\ge e$ it suffices to handle exactly $e$ losses on the
data slots. Discard the remaining padding and, if necessary, extra
data slots according to a fixed rule. Choose $k$ different sites
distributed as evenly as possible among the colours, with counts
$k_i$. Partition the $n$ ordered positions into $k$ unordered
blocks of size $q$, with $k_i$ blocks of colour $i$.
For each such coloured partition $P$, the column $|P\rangle$
is the normalized uniform sum over all bijective assignments of
sites to blocks within colours. The column supports are disjoint.
There are
$$
 J=\prod_i k_i!,\quad T=n!/(q!)^k,\quad D=T/J
$$
assignments per column, total labelled strings and orthonormal
columns respectively. Since $n!\ge(n/\exp(1))^n$ and $q!\le q^q$,
$T\ge k^n\exp(-n)$.

**Undoing unknown motion.** Each assignment acquires the same
phase $\prod_x z_x^q$ over the chosen sites. In any column matrix
unit, partial trace keeps exactly the terms with equal erased
lists. Both remaining strings then have identical counts of every
site. Measuring the support of the surviving string is harmless
even on off-diagonal entries with a reference. Inject that support
uniformly back into the chosen alphabet within each colour and
forget the injection. Indeed a hypothetical inverse relabelling
followed by a uniform permutation within each original colour
would leave the no-motion survivor state unchanged. All columns
were invariant under such permutations before loss. On the
measured support the composition has exactly the stated injection
law. This works even when entire blocks disappear. On impossible
outcomes the decoder can output a fixed state. With counting
measure the mutually orthogonal support projections sum to the
identity, and every trace-class input uses only countably many
outcomes. Thus it remains to handle erasure alone.

**Exact branch $Q_*=\ell$.** Take $q=\lceil\ell\rceil$.
Then $\log J\le k\log\lceil k/b\rceil\le k\ell\le m$.
The inequality on the ceiling follows from $\lceil k/b\rceil
\le 1+m/b\le\exp(\ell)$. One has $\log k=\log(m/\ell)+O(1)$,
and padding costs $O(q\log m)=O(m)$. For $n\le 2e$ this
already makes $c\log(m/\ell)=O(m)$, so dimension one suffices.

For $n>2e$, fix a cut into erased $A$ and surviving $B$.
Any coloured equality pattern on $B$ has at most $k^e$
extensions to full columns. Give surviving blocks fixed names
within each colour and name missing blocks by first occurrence
in $A$ within that colour, using the remaining names. The $e$
names at erased positions determine the extension. The same
naming convention on $A$ alone gives at most $k^e$ patterns there.
Put $L_0=2^n k^e$. Greedily keep a column and remove all columns
with the same survivor pattern at any cut, including itself.
At least $D/L_0$ remain. Their distinct-column cross terms vanish
after tracing out $B$ at every cut.

The erased marginal of a single column depends only on its
pattern on $A$. In a ket assignment, the labels on touched
blocks are a uniform injection within each colour. For the bra
to agree on $B$ it must fix all labels on blocks meeting $B$.
It can permute labels of entirely erased blocks freely within
colours. Those blocks are exactly the size-$q$ classes on $A$.
Consequently the indicator vector of erased patterns over all
cuts, of dimension at most $L_0$, determines these marginals
linearly.

We need the following affine partition fact. Among $N$ points
in $\mathbb R^d$ there are $r=\lceil N/(d+1)\rceil$ disjoint
groups with a common convex combination. Here is the
[Sarkaria tensor proof](https://arxiv.org/abs/1712.06119).
For $r>1$, take $(r-1)(d+1)+1$ points $x_j$, append a coordinate
one and form one set per point of vectors $(x_j,1)\otimes v_i$,
where $v_i$ are the $r-1$ coordinate vectors and the negative
of their sum. Each set contains zero in its convex hull.
In dimension $d'=(r-1)(d+1)$, among choices of one vector from
each of these $d'+1$ sets, minimize the distance from zero to
the convex hull. If the closest point $y$ is nonzero, its
supporting face lies in $\langle y,x\rangle=\|y\|^2$.
It is a combination of at most $d'$ selected vectors there,
by removing affine dependences until independent. Replace an
unused choice by a vector of nonpositive inner product with
$y$ from that set. Moving slightly toward it decreases the
distance, a contradiction. Thus zero is a convex combination.
Grouping by $v_i$ gives equal sums of the weighted $(x_j,1)$
in every group. Each has total weight $1/r$. Rescale to get
the assertion. For $r=1$ it is immediate.

Apply this fact to the retained pattern vectors. In each group
take a superposition with coefficients the square roots of the
convex weights. All erased marginals agree and all cross terms
on the erased side vanish. Hence the entangled input has marginal
$I_R/K$ times a fixed erased state. The purification argument
below gives perfect recovery. This yields
$K\ge D/(2L_0^2)$ and therefore
$\log K\ge(n-2e)\log k-O(m)=c\log(m/\ell)-O(m)$.

## 5. One sign array for all cuts

Suppose $Q_*<\ell$. In particular $0<w<e<m/2$. Take
$$
 q=\lceil128 Q_*\rceil,\quad h=\lfloor m/\ell\rfloor,
 \qquad K_0=\lfloor k^{n-2e}\exp(-32m)\rfloor.
$$
Rounding matters. At $b=m$ and $e/m=1/4$ one has
$Q=4\log(5/4)<1$. The integral gives
$2\log(3/2)\le Q\le Q_*\le\ell$, so $q\le130Q_*$
(and $\lceil16Q\rceil\le18Q$). In particular $k\ge m/(260Q_*)$
for large $m$, $\log k\ge\ell/2$ uniformly for large $m$ since
$\ell\le1+\log m$, and
$$
 (n-2e)\log k=c\log(m/Q_*)+O(m).
$$
Indeed $m-n<q$ and $q\log m=O(m)$.
If $c\log(m/Q_*)$ is at most a sufficiently large absolute multiple
of $m$, use dimension one. Otherwise $n>2e$ and we may assume
$K_0\ge\exp(10m)$ by taking this multiple large enough.
As $\log(1+\theta)\ge\theta/(1+\theta)$,
$$
 \log J\le k\ell\le(m+e\ell)/128\le m/128+2e\log k,
$$
which, together with $T\ge k^n\exp(-n)$, gives $K_0\le D$.

### A different good set for each cut

For a fixed erased $e$-set $A$ call a partition good if at most
$h$ blocks avoid $A$. Sample an ordered uniform partition and
forget the ordering within colours. This gives the uniform law
on columns. For $h+1$ specified blocks the probability of avoiding
$A$ is at most $(1-e/n)^{q(h+1)}$ by sampling without replacement.
If $h+1>k$ there are no bad columns. Otherwise the union bound
gives a bad fraction
$$
 \eta\le\left(\frac{\exp(1)k}{h+1}\exp(-\delta q)\right)^{h+1}
 \le (\exp(1)/128)^{h+1}\exp(-128w).                       \tag{5}
$$
Indeed $k/(h+1)\le\ell/q\le(1+\theta)/128$,
$\delta q\ge128(\log(1+\theta)+\ell w/m)$ and $h+1>m/\ell$.

Let $\omega_{AB}=D^{-1}\sum_{P\ \mathrm{good}}|P\rangle\langle P|$
of trace $1-\eta$. In the survivor marginal $\omega_B$, a row
string has at most $k^e$ labelled completions. Each completion
fixes the ket assignment and partition. The equal erased list
then fixes the bra labels of every touched block, including a
fully erased one. If $h_i$ blocks of colour $i$ were untouched,
at most $\prod_i h_i!\le\lceil k/b\rceil^h\le\exp(m)$ bra
assignments remain. Each term weighs $1/T$. The maximum absolute
row sum bounds the operator norm by applying the eigenvalue
equation at a largest coordinate. Hence
$$
 \operatorname{tr}\omega_B^2\le\|\omega_B\|
 \le\exp(2m) k^{-(n-e)}.                                    \tag{6}
$$
Only in this estimate do we omit bad columns. Their identities
may change with the cut.

### Decoupling with independent signs

Choose independent uniform signs $\xi_{iP}$ throughout the array
and form the unit vector
$$
 \Psi=(K_0D)^{-1/2}\sum_{i,P}\xi_{iP}|i\rangle_R|P\rangle .
$$
For the current cut retain only good columns in a vector $v$ of
squared norm $1-\eta$. Put
$\Delta=\operatorname{tr}_B|v\rangle\langle v|-I_R/K_0\otimes\omega_A$.
For any complex array $a$ on sign indices,
$$
 \mathbb E\left|\sum_{s,t}(\xi_s\xi_t-[s=t])a_{st}\right|^2
 =\sum_{s<t}|a_{st}+a_{ts}|^2
 \le 2\sum_{s,t}|a_{st}|^2.                                \tag{7}
$$
Distinct unordered pairs are orthogonal by flipping an unpaired
sign. This gives `pairMoment`, `signMoment` and `complexSignMoment`
with the average multiplied by the cube size. In each reference
block $(i,j)$ apply (7) entrywise to
$X_{PQ}=\operatorname{tr}_B|P\rangle\langle Q|$, using only the
indices $(i,P),(j,Q)$ for good columns and zero elsewhere. With
$M_P$ the $A$-by-$B$ coefficient matrix, $X_{PQ}=M_PM_Q^*$, so
$$
 \|X_{PQ}\|_2^2
 =\operatorname{tr}(M_P^*M_P M_Q^*M_Q)
 =\operatorname{tr}(\rho_B^P\rho_B^Q).
$$
Here $\|\cdot\|_2$ is Hilbert–Schmidt norm. The transposes of
both survivor marginals cancel by trace cyclicity. Summing over
the $K_0^2$ blocks gives
$$
 \mathbb E\|\Delta\|_2^2
 \le 2 D^{-2}\sum_{P,Q\ \mathrm{good}}\|X_{PQ}\|_2^2
 =2\operatorname{tr}\omega_B^2.
$$
Cauchy–Schwarz on the singular values in dimension $K_0 k^e$
and (6) yield $\mathbb E\|\Delta\|_1\le\sqrt2\exp(-15m)$.
This step is related to
[Klesse's random-code estimate](https://arxiv.org/abs/quant-ph/0701102).

There are $M=\binom ne\le2^m$ cuts. Choose one array with the
sum of these trace norms at most $2^m\sqrt2\exp(-15m)$ by
averaging. Restore the bad part on each cut at trace norm cost
at most $2\sqrt\eta$ by the outer-product expansion. Normalizing
$\omega_A$ costs $\eta$. Thus for every cut the reference and
erased marginal is within trace norm
$$
 d\le2^m\sqrt2\exp(-15m)+2\sqrt\eta+\eta=o(\exp(-20w))
$$
of $I_R/K_0$ times a state on $A$, using the uniform upper bound
(5) for $\eta$. The little-oh follows from $w<m/2$ and
$m/\ell\to\infty$. Restoring the bad part **before** summing
over cuts could lose the estimate when $w$ is bounded.

## 6. Converting to a code with a uniform reference guarantee

Tracing out $A$ shows that the reference marginal is within $d$
of $I_R/K_0$. In a Schmidt expansion of $\Psi$ replace each
$\sqrt{\lambda_i}$ by $1/\sqrt{K_0}$, completing missing
physical directions in the partition space since $K_0\le D$.
The squared vector cost is at most
$\sum_i|\lambda_i-1/K_0|\le d$. The new vector is the image of
$\Phi_{K_0}$ under one isometric encoder, using conjugate
reference coordinates in the Schmidt basis. For every cut the
product approximation now costs at most $d'=d+2\sqrt d$ in trace norm.

**Purification estimate.** For finite density matrices
$\rho,\sigma$, let $P=\sqrt\rho$, $Q'=\sqrt\sigma$, $D'=P-Q'$
and $J'=\operatorname{sgn}D'$. The finite
[Powers–Størmer inequality](https://doi.org/10.1007/BF01645492)
follows here from
$$
 \|\rho-\sigma\|_1
 \ge\operatorname{tr}J'(PD'+D'Q')
 =\operatorname{tr}|D'|(P+Q')
 \ge\operatorname{tr}(D'^2).
$$
For the first inequality diagonalize $\rho-\sigma$ and use
$\|J'\|\le1$. For the last, on a unit eigenvector of $D'$ with
eigenvalue $t$, the diagonal of $P+Q'$ is at least $|t|$.

The vectors of entries of $P,Q'$ purify the two states with
squared distance at most their trace norm difference. Any other
purification of $\rho$ has the same row Gram, so mapping its
rows to those of $P$ is an isometry on their span. Pad the target
purifying space and extend this isometry to the whole domain.
For $\rho$ the actual $RA$ state and $\sigma=I_R/K_0\otimes\tau_A$,
this is a decoder acting on $B$ only. The canonical target is the
desired entangled pair times a purification of $\tau_A$. The
squared norm outside the target subspace is at most $d'$, so
$1-F_A\le d'=o(\exp(-10w))$ for every cut. This argument also
proves the zero-error decoding step in Section 4.

**A simultaneous subspace.** Entanglement fidelity on the uniform
input alone need not control the worst input at large dimension.
Compare [Barnum, Knill and Nielsen](https://arxiv.org/abs/quant-ph/9809010)
on passing to a subspace. Here one subspace must work for all $M$
channels. In a Kraus list for each corrected channel,
$F_A=\sum_j|\operatorname{tr}E_j/K_0|^2$ by direct contraction
with $\Phi_{K_0}$. Rotate the list unitarily to put the trace
vector in one coordinate, giving an operator $E_A$ with
$\operatorname{tr}E_A/K_0=\sqrt{F_A}$. Each is a contraction.
Then $D_A=I-(E_A+E_A^*)/2$ satisfies $0\le D_A\le2I$ and
$\operatorname{tr}D_A\le K_0 d'$.

Choose $\lfloor K_0/(2(M+1))\rfloor$ orthonormal vectors
successively. Require each to be orthogonal to the previous
vectors and all their images under all $D_A$. The available
space has dimension $s\ge K_0/2$. In an orthonormal basis there
take an independent signed sum divided by $\sqrt s$. Its mean
quadratic form for the compression $H$ of $D_A$ is
$\operatorname{tr}H/s\le 2d'$. Equation (7) gives variance
$4\sum_{i<j}(\Re H_{ij})^2/s^2\le2\|H\|_2^2/s^2\le8/s$.
By Chebyshev and a union bound, the chance of exceeding
$2d'+\exp(-3m)$ on any cut is at most
$16M\exp(6m)/K_0<1$ for large $m$. Thus every choice can be
made. The selected compressions are diagonal by construction,
so the bound holds throughout their common span.

For any pure input there with an arbitrary reference, compare the
corrected isometry to the ideal vector tensored with the distinguished
Kraus tag. Their squared distance is twice the expectation of
$D_A$, at most $4d'+2\exp(-3m)$. Trace out the tags and return
to the subspace, sending leakage to a fixed state. By contraction
and purification the half diamond error is at most
$\sqrt{4d'+2\exp(-3m)}=o(\epsilon)$ uniformly. The decoder family
and the subspace are selected using all flags in advance. The actual
flag chooses the decoder at run time. The support measurement in
Section 4 handles every word with this same family. Finally the
subspace dimension costs $O(m)$ in logarithm, giving the lower
bound and completing the proof.

## 7. A finite consequence, checks and limits

**A two-decoder dimension test.** Even without any symmetry, if
one decoder uses $YZ$ and another uses $XZ$ on a state of $RXYZ$,
their entangled-target fidelities satisfy
$$
 F_{YZ}+F_{XZ}\le 1+\dim(Z)/K .
$$
Indeed for a pure state form $u,v$ as in Section 2. Their nonzero
normalizations have the required product marginals with unit trace
weights. With no projection and the trivial group, the slice argument
gives $|\langle u,v\rangle|\le\|u\|\|v\|\dim(Z)/K$, also true
if either vector vanishes. For $s=\|u\|^2+\|v\|^2$, we have
$s=\langle\Psi,u+v\rangle$, hence
$s^2\le\|u+v\|^2\le(1+\dim(Z)/K)s$. Average over pure components.
For $d$-dimensional slots and $2e\le m$ this gives a finite
[Singleton-type bound](https://arxiv.org/abs/2010.07902)
$(1-2\epsilon)K\le d^{m-2e}$ using only mean entanglement fidelity
over uniform loss sets. This also sharpens the baseline in (2)
to $(1-2\epsilon)K\le k^c$ after support selection. An arbitrary
finite-dimensional common register can play the role of $Z$.

**Reducing the randomness.** The full sign cube in (7) can be
replaced by an explicit family. For $N$ sign coordinates assign
distinct binary words $x$ of length $d=\lceil\log_2 N\rceil$.
Tag each word with the binary vector
$$
 t(x)=(1,x_1,\ldots,x_d,(x_i x_j)_{i<j}).
$$
For a uniform seed $z$ of length $1+d+\binom d2$ take signs
$(-1)^{z\cdot t(x)}$ with arithmetic modulo two.
Every set of at most four distinct tags is linearly independent. A vanishing
sum must have even size by the first coordinate and cannot consist
of two different words. Four words summing to zero in the linear
coordinates have the form $x,x+a,x+b,x+a+b$ with independent
$a,b$. Some two coordinates $i,j$ have
$a_i b_j+a_j b_i=1$ by rank two. The sum in that quadratic
coordinate is therefore one. This proves independence, so the
corresponding at most four seed dot products are uniform. In
particular the mean and second moment calculations for both sign
choices still hold. The main array can use $O(\log^2(K_0D))$
seed bits. This is an existence proof and does not find a good
seed efficiently.

**Reproduction.** Run the [script](../../scripts/physics/ApproximateOrbit.lean)
from the repository root.

~~~sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG.Physics.ApproximateOrbit TDCSG.Physics.ApproximateOrbitSigns
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean scripts/physics/ApproximateOrbit.lean
~~~

The script checks a negative overlap attaining the weighted bound,
a zero projection and the sharp factor two in (7). It enumerates
the eight centered sign values $8,0,-8,0,0,-8,0,8$. In six slots
with three pairs and colour counts $(2,1)$, the 90 labelled strings
give 45 columns. For all $64\cdot45^2=129600$ cut and column
matrix units the script tests equality of survivor counts, invariance
with multiplicities under the two relabellings and the identity
between the squared cross norm and the marginal trace product.

Separate finite enumerations checked the uniform injection into the
original alphabet after moving the three labels to $7,5,3$, 256 row
bounds ($0\le h\le3$), and 48 sign averages on two pairs (all cuts
and $K_0=1,2,3$). The covariance check used all $1\le m\le22$,
$0\le c\le m$, $t,s\ge1$ with $t+s\le m$, giving 31,878 tests
of $P_{t+s}\le P_tP_s$. For word lengths $1\le d\le6$ all unordered
pairs of distinct words had different tag sums. A grid of 1,512 parameter tuples including
zero loss, half loss and $b=m$ tested rounding and tail inequalities.
These enumerations are checks. The six Lean theorems concern
contractions, weighted arrays and finite sign sums. The channel
reductions, marginal estimates, affine partition argument,
purification and asymptotic optimization have written proofs.

**Limits and next tests.**

1. Separate controllability of each colour cannot replace joint
   matching. On copies of the same alphabet let the same relabelling
   and phases act in all copies. The code $|i,x\rangle^{\otimes m}$
   at fixed $x$ coherently preserves the copy index at zero loss.
   With arbitrarily many copies this violates a bound based only on
   a per-string budget of one colour. In contrast the proof above
   extends to at most $b$ colours *per string* among a larger family
   with joint matching across that family. After support selection
   there are at most $b$ colours left. Test matching directly on
   finite probes including rim sites before applying this rate to
   a given disk action.
2. Conditioning on a small support or cut probability can magnify
   the original error. The linear support average and (1) avoid
   this. Likewise a single typical set for all cuts is unnecessary.
   An implementation still needs a coherent partition encoder.
   A next test is to find a good seed for the quadratic tags
   without enumerating the entire seed space.
3. If $s$ flagged losses and $t$ unknown faults allow replacement
   by fixed states after motion, an observer with $s+t$ losses
   can reinsert fixed states at $t$ of them and reveal only the
   other $s$ positions. This gives an upper bound from the flagged
   model. The [exact relative-error argument](physics-collective-memory.md)
   uses $s+2t$. Whether an analogous strengthening holds for
   approximate correction remains open here. The rate also leaves
   terms of order $m$ unresolved.
