# Simultaneous ranks with a fine mesh and a large modulus

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

A cut can leave many shared labels entirely on one side. Charging a
sparse error to that cut can cost exponentially more than the error's
relative squared norm. The argument here handles those internal labels
by applying permutations to many copies at once. It works for arbitrary
complex summands, even when only their sum lies on the prescribed mesh.

## The finite theorem in Lean

Take a finite set of occurrences, each bearing a label with a finite
nonempty alphabet. The [shared tensor](../../TDCSG/Tensor/Shared.lean)
$Y$ has coefficient one for each consistent address and zero elsewhere.
The labels appearing at least once are independent. Write
$M=\|Y\|_F^2$, the product of their alphabet sizes. For a cut $S$ let
$D_S$ be the product for the labels meeting both sides. This is the
rank of the matrix with the $S$ coordinates as rows.

Take $h\ge1$ cuts such that every two are disjoint or nested. Repetitions
are allowed. Choose integers $b,q\ge0$, $\ell\ge\max_S D_S^2$, and set
$t=4h\ell$, $\delta=2^{-16h}$. Assume

$$
 Y=Z+G+E,\qquad Z=\sum_{j=1}^m T_j,\qquad
 Z\in 2^{-b}\mathbb Z,\qquad G\in 2^q\mathbb Z,
 \qquad 256\|E\|_F\le\|Y\|_F,
$$

where the grid conditions apply entrywise in the displayed bases. Thus
$E$ also lies on the fine mesh. Require

$$
 2^q>4\cdot 2^b t^{2h}M.
 \tag{1}
$$

Assign one cut $S_j$ to each term. **Some cut $S$ satisfies**

$$
 \sum_{j:S_j=S}\operatorname{rank}(T_j)_S>\delta D_S.
 \tag{2}
$$

For $m\ge1$, **one actual summand** has rank at least $\delta D_S/m$
on **every** cut. Otherwise assigning each term to a violating cut
would contradict (2). See [assigned and recovery](../../TDCSG/Tensor/LaminarPower.lean)
in the namespace `TDCSG.Tensor.Laminar.Power`. No cut splitting all
labels is required. The proof gives a sufficient modulus and a uniform
fraction. Neither constant is asserted sharp.

## Integer coefficients from a finite group

We first give a construction that works in all dimensions at once.
Let $\Gamma$ be a finite group, $n=|\Gamma|$, and take a family of
subgroups closed under conjugation. It even suffices that each
conjugate contain some allowed subgroup. In any unitary representation
$\rho$ let $B_\rho$ be the span of vectors fixed by at least one
allowed subgroup.

**Lemma.** There is an integer class function $c$ on $\Gamma$ such that

$$
 P_\rho=1-\frac1n\sum_{g\in\Gamma}c(g^{-1})\rho(g)
$$

is the orthogonal projection onto $B_\rho^\perp$ for every $\rho$.

On rational functions on $\Gamma$ let $L_g f(x)=f(g^{-1}x)$. Let $W$
be the span of functions invariant under left translations by some
allowed subgroup. Left translates preserve the span by the conjugation
hypothesis, and right translates preserve it directly. Put
$c(g)=\operatorname{tr}(L_g|_W)$. Cyclicity makes this a class function.
Its values are rational algebraic integers, hence integers. Indeed
the eigenvalues are roots of unity because $g$ has finite order.
The [rational trace proof](../../TDCSG/Tensor/LaminarPowerTrace.lean)
uses Mathlib's integrality of characters and integral closedness of
the integers.

Two elementary identities determine the action.

1. The function $g\mapsto c(g^{-1})$ lies in $W$. In a basis $b_i$
   for $W$, extend each dual coordinate $\lambda_i$ linearly to all
   rational functions. Then
   $c(g^{-1})=\sum_i\lambda_i(x\mapsto b_i(gx))$ is a linear
   combination of right translates of the $b_i$.
2. For an allowed $H$, the map $\sum_{u\in H}L_{ug}$ has image in
   the $H$-fixed space, hence in $W$. Its trace there equals its full
   trace. Nonidentity left translations have zero diagonal, so
   $\sum_{u\in H} c(ug)=n\,\mathbf1_{g\in H}$.

The first identity gives $x-P_\rho x\in B_\rho$ by changing variables
in each invariant sum. In the average $\sum_{u\in H}\rho(u)P_\rho x$,
the coefficient from the character sum at $\rho(g)x$ is
$n^{-1}\sum_{u\in H}c(g^{-1}u)=\mathbf1_{g\in H}$ by the second
identity. Thus the average vanishes. Taking an inner product against
any $H$-fixed vector and using unitarity proves $P_\rho x\perp B_\rho$.
This proves the [projection formula](../../TDCSG/Tensor/LaminarPowerProjector.lean).
In particular $nP_\rho$ is integral in a permutation basis.

## Applying the tests to copies

Suppose (2) fails. Let $r_S$ be the sum on its left, so
$2^{16h}r_S\le D_S$. For each cut let the symmetric group of the $t$
slots permute the $S$ coordinates among the copies, leaving the
other coordinates in place. An allowed subgroup permutes the slots
within each color on a designated subset of at least $\ell$ slots,
using at most $r_S$ colors, and fixes all other slots. Take every such
subset and coloring. This family is closed under conjugation.

Write $P_S$ for the lemma's projection. For disjoint cuts their slot
actions commute. For $S\subseteq U$, a slot permutation on $U$
conjugates each permutation on $S$ by the same slot permutation.
The class function makes $P_S$ invariant under this conjugation.
Hence all the tests commute. Their product $P$ is contractive and
$(t!)^h P$ has integer entries. See the
[commutation and denominator proofs](../../TDCSG/Tensor/LaminarPowerSlots.lean).

Consider any product with at least $h\ell$ slots equal to $Z$ and
arbitrary arrays in the other slots. Expand those copies of $Z$ by
writing each $T_j$ as a sum of $\operatorname{rank}(T_j)_{S_j}$
products of one left and one right factor. In every expanded term
at least $\ell$ slots pay at the same cut $S$. Color these by the
chosen left factor, including the identity of the summand. At most
$r_S$ colors occur. Permuting left factors within colors fixes the
term, so $P_S$ kills it. Commutation now gives zero for the entire
product under $P$. The [rank argument](../../TDCSG/Tensor/LaminarPowerRank.lean)
uses the actual column-space basis of each flattening.

## Exact loss and its dimension bound

At a single cut write $D=D_S$, $r=r_S$. Let $a,b'$ count the internal
assignments on the two sides. Then $M=ab'D$. The nonzero entries of
the flattening are precisely those at
$((u,k),(v,k))$ with $a$ choices of $u$, $b'$ of $v$ and $D$ of $k$,
up to injective reindexing and zero padding.

On the $D^t$ crossing words let $\sigma$ permute slots, and use the
same family of subgroups. For each slot permutation $g$,

$$
 \langle Y^{\otimes t},\rho_S(g)Y^{\otimes t}\rangle
 =(ab')^t \operatorname{tr}\sigma(g).
$$

Indeed the crossing word must be fixed by $g$ while both internal
words are free. Apply the character formula to $1-P_S$ and use
orthogonality. The trace of the corresponding word projection is
its rank. Thus the [exact loss](../../TDCSG/Tensor/LaminarPowerMass.lean) is

$$
 \|(1-P_S)Y^{\otimes t}\|_F^2=(ab')^t\dim B_\sigma.
$$

For $r=0$ the space is zero. Otherwise, reducing the designated
subset to exactly $\ell$ slots only shrinks its stabilizer, so the
smaller tests suffice to span the fixed vectors. There are at most
$2^t$ subsets and $r^\ell$ colorings. For a fixed coloring two words
are in the same orbit precisely when they agree outside the subset
and their multisets of color-letter pairs agree inside. To see
sufficiency, match the positions of each pair bijectively and fix
the exterior. Orbit indicators therefore give the
[dimension estimate](../../TDCSG/Tensor/LaminarPowerDimension.lean)

$$
 \dim B_\sigma \le 2^t r^\ell D^{t-\ell}
                    \binom{rD+\ell-1}{\ell}.
$$

Since $rD\le D^2\le\ell$ and $2\ell\le t$, the binomial coefficient
is at most $2^t$. The relative loss of squared norm is at most
$2^{2t}(r/D)^\ell\le 2^{-2t}$. Telescoping the product of contractions
bounds the loss of length by $h2^{-t}\|Y\|_F^t$. As $4h\le t\le 2^t$,
the [joint lower bound](../../TDCSG/Tensor/LaminarPowerBound.lean) is

$$
 \|P Y^{\otimes t}\|_F\ge \tfrac34\|Y\|_F^t.
 \tag{3}
$$

## Why unbounded divisible errors cannot pay

Put $y=\|Y\|_F$ and $C=3y/2$. Expand the $t$ slots as $E$ or
$Y-E=Z+G$. A product with exactly $s$ occurrences of $E$ has norm
at most $256^{-s}C^t$. For $s<t/4$, further expand $Z+G$. Fewer than
$t/2$ copies of $G$ leave at least $t/4=h\ell$ copies of $Z$, which
the joint test kills. In every remaining term at least $t/2$ factors
have grid $2^q\mathbb Z$, and the rest have mesh $2^{-b}$. Thus
after applying $(t!)^h P$ the original single product has grid

$$
 2^{-bt}(2^{q+b})^{t/2}\mathbb Z=2^{(q-b)t/2}\mathbb Z.
$$

Keeping the extra $b$ bits on each divisible slot gives exactly the
single factor $2^b$ in (1). The projected, scaled product has norm at
most $(t!)^h C^t\le(t^h 2y)^t<2^{(q-b)t/2}$, by (1). Every entry
must vanish. Here the norm estimate applies to the product **before**
separating $Z$ from $G$. Neither needs an individual norm bound.
The [mixed product estimate](../../TDCSG/Tensor/LaminarPowerGrid.lean)
also allows general meshes and slot counts.

The products with $s\ge t/4$ together contribute at most

$$
 2^t\,256^{-t/4} C^t=(81/256)^{t/4}y^t <\tfrac34 y^t,
$$

contradicting (3). This proves (2).

## Tree prices and the two regimes

Give the cuts nonnegative weights $w_S$ and put $L_*=\sum_S w_S$.
Write $W$ for the weighted sum of binary log ranks. On tree cuts
this charges each shared label its log alphabet size times the length
of the subtree joining its sites. If $T_j$ is obtained by local site
maps from a shared source $B_j$, its cut ranks are bounded by the
corresponding source ranks. The sources may all differ. Taking logs
for the single recovered summand gives

$$
 W(Y)\le W(B_j)+L_*(\log_2 m+16h).
$$

For $Y^{\otimes k}$ group the $k$ copies of each label into a tuple.
Each cut rank and the squared norm become their $k$th powers, and
the target price becomes $kW(Y)$. The
[Lean price theorems](../../TDCSG/Tensor/LaminarPowerPrice.lean)
give the finite inequality and, under the eventual finite hypotheses
and $\log m_k=o(k)$, a source of price at least $k(W(Y)-\eta)$ for
each $\eta>0$ and all sufficiently large $k$.

**Combining the regimes on paper.** Set $D_*=\max_S D_S$ for the
base tensor and choose $\ell_k=D_*^{2k}$. Condition (1) is exactly

$$
 q_k>b_k+2+2h\log_2(4h)+k(4h\log_2D_*+\log_2 M).
$$

Suppose $q_k\ge1$, $b_k/q_k\to0$, the relative errors tend to zero
and $\log m_k=o(k)$. Along the indices failing this inequality,
eventually $b_k\le q_k/2$, so $q_k=O(k)$ and $b_k=o(k)$. If one
compatible cut splits every used label, the
[sampling argument](tensor-laminar-field.md#growing-grid-precision-by-sampling-alphabets-written)
on that subsequence gives a rank fraction $\rho_k/m_k$ with
$-\log_2\rho_k=o(k)$. On the other indices the constant $\delta$
suffices. Thus the price loss is $o(k)$ throughout. In particular
this applies after [uncrossing a single planar support](tensor-laminar.md#uncrossing-and-an-exact-polygon-criterion-written)
when some cut of the family splits it. The sampling and geometric
deductions are written arguments.

## A triangle without a common splitting cut

The [Lean example](../../TDCSG/Tensor/LaminarPowerTriangle.lean)
uses one independent wire of alphabet size $2^{28}$ on each edge of
a triangle. Each vertex has two ports. The three singleton vertex
cuts are disjoint on ports. A site cut splitting every edge would
two-color an odd cycle, which is impossible. Nevertheless $D_S=2^{56}$
on every vertex cut and $M=2^{84}$. With $\ell=2^{112}$,
$t=12\cdot2^{112}<2^{116}$, $b=100$ and $q=882$, (1) holds strictly.
One of two arbitrary summands must have rank at least $128$ on all
three cuts simultaneously. The large integers enter only through
cardinalities. The proof never enumerates the tensor.

For $q_k$ below the displayed threshold and no common split, the
argument leaves a gap. On the triangle with wire size $n$, a charge
for an arbitrary sparse correction at a vertex pays with denominator
$n^2$ while the support size is $n^3$. This factor $n$ grows
exponentially under powers. The permutation estimate replaces the
charge at the expense of the factorial denominator. A useful next
test is whether smaller integral operators can annihilate enough
mixed terms while retaining controlled length at all three cuts.
The result concerns classical coefficient arrays and yields no
coherent quantum decoder.
