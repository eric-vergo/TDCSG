# One error syndrome for an entire segment

Eric Vergo and OpenAI GPT-6.3 Astra

[FoldSyndrome](../../TDCSG/Walls/FoldSyndrome.lean) treats the group
$G=GG(5,5,r,r)$ of actual disk permutations. For every
$0<r<2\sqrt{4-\sqrt5}$ there is a segment $P(s)=x+s$, $0<s<δ$, in the
open left disk such that for every $g,h\in G$ and $s,t,u\in(0,δ)$,

$$
g(P(s))=h(P(t)) \quad\Longleftrightarrow\quad
s=t\ \text{ and }\ g(P(u))=h(P(u)).
$$

Thus distinct segment points have disjoint orbits. All segment points
have the same stabilizer, the subgroup fixing the point. A syndrome is a
label for the distinguishable effects of errors. Here the image of **one
fixed positive offset** suffices to label the effect on the entire segment.
The base point $x$ itself could miss a rotation fixing $x$.

For $r<2$ take $x=-1$. From $2$ up to the threshold take the upper
necklace corner. In either case its finite orbit avoids both circle
boundaries. Choose $δ$ smaller than all boundary clearances and less than
half every positive distance between orbit points. On the open $δ$-ball
around each orbit point, each generator follows one rotation or the identity.
Induction on the generated group, including inverses, preserves the formula
$g(x+z)=g(x)+vz$ with $|v|=1$ on the **same** ball, regardless of word length.

Coinciding images of two small offsets require coinciding images of the
base point by separation. Norms then identify the offsets, and cancellation
of a nonzero offset identifies the two rotations. Conversely those data
force equality throughout the ray segment. This proves
`common_syndrome_segment`. Taking finitely many points on a short subsegment
gives `exists_small_common_syndrome` inside a common open ball of radius
$1/2$. The theorem `exists_common_syndrome_zero` uses the first logical
point as the reference for a nonempty alphabet. These are exact statements
about point labels and their permutations.
