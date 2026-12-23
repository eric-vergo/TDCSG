# Square-tiled returns at order seven and above

Eric Vergo and OpenAI GPT-6.3 Astra

For any finite square gluing there is an irrational $s$ in $(0,1)$
for which the bottom-edge map at velocity $(s,1)$ is realized by
finitely many legal disk words on an injectively labelled section.
[Seven.lean](../../TDCSG/Suspension/Seven.lean) proves two sufficient bounds.

| Order | Physical radius | Lean theorem |
| --- | --- | --- |
| $7$ | $r\ge 1.623576492$ | `Origami.realize_seven` |
| $n\ge 7$ | $r\ge 29$ | `Origami.realize_of_seven_le` |

The bound at seven includes equality. Its optimality is open. The
direction $s$ comes from the [packing construction](suspension-origami.md).
The result concerns selected disk words. Other words may also return
to the section, and an intermediate point may already lie on it.

## An irrational rotation on the whole chord

Let $u=\exp(-2\pi i/n)$, $v=2(1-u)$, $\tau=2\cos(2\pi/n)$ and
$D=1+\tau$. For $n\ge7$, the algebraic integer $\tau$ lies strictly
between 1 and 2, so it is irrational. Thus $\delta=D^{-1}$ is irrational
and lies in $(0,1)$. At radius 29 the following identities hold on
the entire segment $0\le x<D$, reading the letters from left to right.
Lowercase letters denote clockwise turns and uppercase letters their
inverses.

| Word | Start | End |
| --- | --- | --- |
| `Ab` | $xv$ | $(x+1)v$ |
| `ABaaaB` | $xv$ | $(x-\tau)v$ |

[Nonempty.lean](../../TDCSG/CriticalRadius/Nonempty.lean) proves both
identities in `translations_twentyNine_of_seven_le`. Indeed $\|xv\|\le12$,
each global turn adds at most 2 to the norm, and the centres have norm 1.
The six-letter bound $12+2\cdot6+1\le29$ covers every disk test.

Set $P(t)=tDv$ on $[0,1)$. Since $v\ne0$, this chart is injective.
Use the first word for $t+\delta<1$ and the second otherwise.
The two output coordinates in units of $v$ are $Dt+1$ and $Dt+1-D$,
so the endpoint is always $P(\{t+\delta\})$. Equality wraps to zero.

## Two copies at seven

The [order-seven close pair](../order-seven/seven-close-pair.md) gives a nonzero
complex scale $C$ and a group element implementing the model right
turn on the scaled right disk whenever the model radius $R\ge0$ and
the target radius $r$ satisfy

$$
(1+R)\frac{0.000000665}{1.5636}
\le r/2-0.81178713.
$$

This applies first from $29$ to $1.62361$, then from $1.62361$ to
$1.623576492$. In each copy, negation exchanges the two generators.
Inside each model disk take the implementing permutation and outside
take the identity. Inverses and compositions preserve the finiteness
of these choices. Thus for each model word $w$,
[`exists_list_simulators`](../../TDCSG/CriticalRadius/ChordCopy.lean)
provides a finite list of target words such that for each $z$ some
word in that list takes $Cz$ to $Cw(z)$.

Apply this to the words for the rotation and concatenate the lists.
The new chart is $CP(t)$ and the step remains $\delta$. This argument
preserves the return at every parameter, including the wrap point.
The second copy simply multiplies the chart by another nonzero scale.

## Why the same words work as the radius grows

A target word represents a permutation on the whole plane. Some of its
letters may act trivially because the current point is outside their
disk. Enlarging a disk can activate those letters. For a given starting
point, [`exists_active_sublist`](../../TDCSG/CriticalRadius/PositiveReturns.lean)
discards exactly the letters whose disk tests fail along that trajectory.
The retained letters are legal, including on closed boundaries, and
give the same endpoint there. They need not define the same permutation
on the rest of the plane.

There are only finitely many sublists of the finite collection of words.
Every retained test continues to pass at larger radii, so the same
sublist works at every such radius for its chosen point. These are the
claims of `legalChordRotation_seven` and `legalChordRotation_of_seven_le`.
Finally [`Origami.realize`](../../TDCSG/Suspension/OrigamiRealize.lean)
packs the labelled edges into the chord and concatenates a bounded
number of these moves for each return. At a top-right corner the
horizontal gluing precedes the vertical gluing.
