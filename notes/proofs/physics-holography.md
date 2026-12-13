# What a bank of spin readings can recover

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see LICENSE

Imagine two detectors, one at each disk centre. Prepare a coherent record
of which disks contain the input. For $r>1$ the three real inputs give

| Input | Left detector | Right detector |
| --- | --- | --- |
| $-r$ | 1 | 0 |
| $0$ | 1 | 1 |
| $r$ | 0 | 1 |

If the input is promised to lie in the span of $|-r\rangle,|0\rangle$,
the **right** detector suffices to recover an arbitrary qubit. The output
is $|1\rangle(\alpha|0\rangle+\beta|1\rangle)$. On the span of
$|0\rangle,|r\rangle$ the **left** detector suffices, with the order
of its basis reversed. On the whole three-dimensional space neither
detector suffices. Both promises include $|0\rangle$. One needs to know
the allowed subspace to choose the surviving detector.

[Steinberg, Feld and Jahn](https://arxiv.org/abs/2304.02732) study
state-dependent failure of complementary recovery in hyperinvariant
tensor networks. The question carried over here is which boundary region
can recover a specified logical space. Here the boundary consists of
readout registers. Their placement is explicit extra data. We have no
hyperbolic tiling, conformal correlation law or gravitational dual.
The promise concerns a whole linear subspace and allows arbitrary
superpositions in it.

All named results below are in `TDCSG.Physics.Holography`, except where
another namespace is given.

## Which sign is read?

A probe $t=(g,c)$ transports the point by a group element and tests the
disk centred at $c=\pm1$. For $n\ne0$, $r>0$, the $n$th power of the
spin matrix at $gp$ is $(-1)^{b_t(p)}I$ with
$b_t(p)=[|gp-c|\le r]$. The lift group contains the corresponding
spin sign with identity action on the plane (`reading_spin`,
`reading_lift`). To record a sign as a bit one needs a phase reference.
For example, applying the sign on one arm of a coherent control prepared
in $|+\rangle$ and then applying a Hadamard to the control gives $|b_t\rangle$.
This last circuit is an interpretation. The formal model starts with the
two orthogonal bit labels. A global sign of an isolated spinor would be
unobservable.

`pair_probes` evaluates the table above. `subspace_recovery` proves both
recoveries and both failures using the same table.

## Two different recovery questions

Write $A,B$ for the two banks of readings on a finite logical alphabet
$X$. The record sends $|x\rangle$ to $|B(x)\rangle|A(x)\rangle$.
This is an isometry when the joint labels distinguish $X$.

* Every diagonal observable is a function of the visible label $A$
  exactly when $A$ is injective. A collision prevents even the indicator
  of a single label from descending (`diagonal_iff`).
* After discarding $B$, every complex outer product is recoverable
  exactly when $A$ is injective **and** $B$ is constant
  (`recoverable_iff`). The positive direction specializes the
  [patch decoder](physics-code.md) to one sample per label.
  On the retained support this decoder is a basis relabelling.
  If $B(i)\ne B(j)$, erasure sends $|i\rangle\langle j|$ to zero.
  If $B$ is constant and $A$ collides, two diagonal matrix units
  have the same image. Neither failure can be repaired by any function
  of the reduced matrix satisfying the outer-product identities.

For example, on the two endpoints each single detector gives all
classical label information. Either erasure kills their coherence.

## A finite bank and the plane

At the critical radius every finite sample of $m$ distinct infinite-orbit
points admits a bank of at most $m^2$ probes separating them
(`separating_bank`). Choose a test for each ordered pair, allowing a
dummy for a repeated point, then remove duplicates. The coherent atlas

$$\sum_{x\in X}|A(x)\rangle\,|x,B(x)\rangle$$

has Schmidt rank $|A(X)|$ across the displayed cut (`rank_atlas`).
Rows with different visible labels have disjoint support thanks to the
reference $x$. Taking one column per nonempty row gives an identity
minor. Thus the separating bank has full rank. For $m>1$, copying its
labels into another bank would prevent quantum recovery after losing
that copy.

Identifying a point among all plane points is stronger. For a critical
infinite-orbit point, `local_bank` supplies a finite all-positive bank
whose matching inputs are within any prescribed positive tolerance.
For fixed $n\ne0,r>0$, a single finite bank identifies $p$ exactly
among all points iff a returning word has validity domain $\{p\}$
(`unique_bank_iff`). The [word isolation theorem](physics-boundary.md)
then requires an algebraic radius. In contrast to a single transported
probe, a whole word admits a simultaneous positive bank whose region is
an intersection of prefix disks. Its frontier consists of the portions
of their circles satisfying every other disk constraint, including
possible isolated contacts (`word_bank`, `bank_frontier`). This gives
actual circle geometry for the accepted region. It does not impose a
cyclic order on the detector registers.

## A placed tensor measurement

For a full assignment $f(x)$ of register values, `placed` puts unit
amplitude on each distinct assignment. If the complementary registers
distinguish $X$, the rank across $U$ counts the distinct restrictions
$f(x)|_U$ (`rank_placed`). This uses the project's `Tensor.flatten`
directly and allows different register alphabets.

For two distinct assignments let $D$ be the registers on which they
differ. The binary log rank is one precisely when the cut separates
some pair of elements of $D$, and zero otherwise (`logRank_placed`).
At direction $t$ the contributing thresholds form an interval whose
length is the projected width of the disagreeing positions. For a
placement $z$, `cutValue_placed` gives

$$
\operatorname{cutValue}=\tfrac12\int_0^\pi
\operatorname{width}_t(z(D))\,dt=\operatorname{delta}(z(D)).
$$

For the two endpoint inputs this equals the distance between the two
detectors (`cutValue_endpoints`), hence $2$ at the disk centres.
Co-locating the detectors gives zero integrated value with identical
erasure behaviour. The table alone cannot determine planar placement.

For comparison, `TDCSG.PermutationWires.renyiTwo_eq_sum` counts
crossing permutation wires with multiplicity. Here even many
disagreements across a cut carry just one binary choice in the
two-record superposition. The rank sees whether the cut splits that
choice. For larger alphabets there is no general equality between log
rank and Rényi entropy without information on the nonzero spectrum.
