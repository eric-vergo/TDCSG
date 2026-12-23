# One unknown deletion on the logistic rim

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

With two consecutive observations and one unlocated loss, the largest
physical code has **8** messages at intermediate precision and **14** at
fine precision. When the retained time is specified in advance, the
corresponding [sample counts](rim-scale.md) are 8 and 18.
For longer windows, unknown loss costs a factor of order the window length
relative to the intact count at either scale.

## Channel and bounds

Use unit disks at zero and one with positive squared-radius logistic
turns. The [two-sided layer](rim-resolution.md) $K_h$ consists of seeds
of orbits satisfying $-3\le (|z_j|^2-1)/h\le 3$ at every integer half step.
The word $W$ makes $2n$ left turns followed by $2n$ right turns, $n>0$.
Each message selects one seed in $K_h$.
Observe $W^i x$ at $i=0,\ldots,m$ and delete one reading,
possibly the first or last. Keep order and discard the time stamp.
For deletion $a$ put $u_a(k)=k+\mathbf 1_{k\ge a}$. A code must satisfy

$$
\forall x\ne y,\quad \forall a,b\in\{0,\ldots,m\},\quad
\exists k<m,\qquad |W^{u_a(k)}x-W^{u_b(k)}y|>\varepsilon .
$$

Let $M$ be the largest size. The [Lean bounds](../../TDCSG/Smoothing/RimDeletion.lean)
give a witness for the lower inequality and an upper bound on every code.

| Scale | Width | Tolerance | Lower | Upper |
|---|---|---|---|---|
| Intermediate | $0<h\le 1/10000$ | $0.73h\le\varepsilon\le0.76h$ | $(m+1)M\ge 7^m$ | $(4m+11)M\le 8\cdot7^{m+1}$ |
| Fine | $0<h\le 1/100$ | $134h^2<\varepsilon<h/4$ | $(m+1)M\ge 9^m$ | $(4m+17)M\le 18\cdot9^{m+1}$ |

Both statements include $m=0$, when the largest size is one.
For $m=3$, $h=1/10000$, $n=7$, the
[public checks](../../scripts/smoothing/RimDeletion.lean) give $86\le M\le835$
at the intermediate scale and $183\le M\le4072$ at $h/8$.
The intermediate tests take the lower bound at $0.73h$ and the upper
bound at $0.76h$. The uniform theorems apply throughout the interval.

Writing $q,d$ for $8,7$ or $18,9$, the intact count is $qd^m$.
The bounds imply $M=\Theta(d^m/(m+1))$ and
$\log M=m\log d-\log(m+1)+O(1)$. These asymptotic statements are
written consequences of the finite inequalities. The rate is per observed
word time at the specified tolerance. Topological entropy is a separate
[quantity](rim-trace.md).

## Different clocks

The letters are the side and the two incident [readings](rim-scale.md),
either large-stay flags or ternary marks. The conjugacy carries each
word iterate to two shifts. Shift the two itineraries **independently**
and apply the geometric distance test at index zero.
Then distance at most $\varepsilon$ is equivalent to equality of letters,
even for different original times. This is the point of
`calibrated_intermediate` and `calibrated_fine`.
In `Calibrated.collision_iff` any common symbolic output means all
paired physical distances are at most $\varepsilon$ for some pair of
loss positions. Thus `Calibrated.separated_iff` transports the code
criterion in both directions, including possible duplicate intact records.

The public test `shifted_collision` realizes fine records $ab$ and $ba$
with opposite sides, incoming switch and outgoing small stay.
At either common observation time the seeds are strictly distinguishable.
Crossed comparisons are both within tolerance. Requiring $a=b$ for the
two deletion positions would miss this obstruction.

## A code and its converse

Choose a numbering of the $q$ letters from zero. For a length $m+1$
record $x_0,\ldots,x_m$, group by the two residues

$$
\sum_{i=0}^m x_i\pmod q,\qquad
\sum_{i=0}^{m-1}(m-i)\mathbf 1_{x_i\le x_{i+1}}\pmod{m+1}.
$$

This uses [Tenengolts' nonbinary construction](https://doi.org/10.1109/TIT.1984.1056962)
with binary weights counted from the right. See also the signature and
forward weights in [Lemma 5](https://arxiv.org/pdf/2506.07607#page=4).
[Lean proves the correction property](../../TDCSG/Smoothing/RimDeletionChecksum.lean).
The first residue determines the lost symbol given the survivors.
One symbol loss deletes one comparison bit for $m>0$, by transitivity.
If the surviving bits contain $t$ ones, reinserting a zero increases
the weighted sum by at most $t$, while a one increases it by at least
$t+1$. Both increments are in $[0,m]$. The increment determines the
original bit string, with positions inside identical runs immaterial.
Two candidate insertions of the same symbol with the same comparisons
would give a monotone sequence from that symbol back to itself through
the intervening letters. Only equal letters can intervene.

Take a largest residue class among intact separated representatives.
`Calibrated.extract` proves at least a $1/(q(m+1))$ fraction remains.
The chosen residues and numbering are fixed when agreeing the codebook.
No message-specific tag is sent. Given exact survivor letters, a decoder
can enumerate insertions, test the residues and look up the original
record in the agreed codebook. The theorem proves uniqueness for this
procedure. It supplies neither a numerical implementation of the
itinerary map nor a guarantee for arbitrary additive measurement noise.

For the converse count insertions **within** the
[allowed language](../../TDCSG/Smoothing/RimDeletionLanguage.lean).
Two distinct codewords cannot yield one common extension. Removing both
inserted positions gives a common deletion output. If positions coincide,
the words already agree. Avoid inserting the next letter except at the
end, so different positions in the same word give different extensions.

| Available insertions | Before first | Per internal gap | After last |
|---|---:|---:|---:|
| Intermediate | at least 5 | at least 4 | at least 6 |
| Fine | at least 8 | at least 4 | at least 9 |

For instance, adjacent large flags on equal sides allow five intermediate
bridges before excluding a duplicate. At fine precision a legal pair
fixes the common side between the two readings. A bridge must return to
that side, so there are five mark pairs of even switch parity.
`choices_middle` and `choices_fine` check all local choices.
[Disjointness](../../TDCSG/Smoothing/RimDeletionPacking.lean) and
`chain_bound` now suffice. Every extended word is determined by first
side, outside marks and $m+1$ links, giving at most $qd^{m+1}$ options.
No assumption that a deletion preserves adjacency is used.
For related constrained-source bounds see
[Kulkarni and Kiyavash](https://arxiv.org/abs/1211.3128).

## Two readings

In the [downstream proofs](../../scripts/smoothing/RimDeletion.lean) every legal
pair occurs physically, by the intact count and the link bound.
A message with equal letters consumes one possible survivor. Every other
message consumes two. The available sets must be disjoint. If $L$ of the
$q$ letters permit repetition then $2M\le q+L$.
All eight intermediate letters repeat. Ten fine letters repeat, namely
those with equal switch bits. Pair each remaining upper-side letter
with its lower-side counterpart. The four resulting pairs are legal
and exhaust the remaining eight letters. Thus `intermediate_two` and
`fine_two` attain the bounds.

Run `lake build TDCSG` and
`lake env lean -DwarningAsError=true scripts/smoothing/RimDeletion.lean`.
The nineteen axiom checks use only `propext`, `Classical.choice` and
`Quot.sound`. The optimal leading constants for longer codes, exact
counts of distinct deletion outputs and multiple unknown losses remain open.
