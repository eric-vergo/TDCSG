# Square-tiled returns in a disk action

Eric Vergo and OpenAI GPT-6.3 Astra

One injective irrational rotation section with finitely many legal disk
words suffices to realize the bottom-edge returns of **every finite square
gluing**, at the same radius. For fixed degree the gluings can share the
same section, irrational direction and finite collection of words.
In particular this gives selected returns of every positive genus.
The packing changes the direction. At order five there is also a direct
construction for up to five squares that keeps the original direction.

## Which return?

Glue the right edge of square $i$ to the left edge of $h(i)$ and its top
to the bottom of $v(i)$ by translations. The two permutations act on
$d$ labels. Use velocity $(s,1)$ with $0<s<1$. In time one the trajectory
from bottom coordinate $u$ reaches the next horizontal seam. It crosses
a right edge first exactly when $u+s>1$. Away from vertices, the
vertical coordinate rules out an earlier bottom-edge visit.

Keep a separate copy of $[0,1)$ for each label. At $u+s=1$ cross right
before crossing up, obtaining $(v(h(i)),0)$. Thus on this labelled section

$$
F_s(i,u)=\bigl(v(h^{\lfloor u+s\rfloor}(i)),\{u+s\}\bigr).
$$

Braces denote fractional part. The convention selects one continuation
at a corner where the geometric flow may be singular. At $u=0$ the
label specifies an outgoing sector even when many corners represent the
same surface point. To invert, recover $u$ by subtracting $s$ modulo one,
undo $v$, then undo the now known power of $h$.
[Origami.lean](../../TDCSG/Suspension/Origami.lean) proves bijectivity
and the corner rule.

## Packing a single rotation

Assume that $P:[0,1)\to\mathbb C$ is injective and that for every $t$
some word from a fixed finite set is legal at $P(t)$ and carries it to
$P(\{t+\tau\})$, with $\tau$ irrational. Choose a positive integer $k$
with

$$
0<L=\{k\tau\}<1/(d+1).
$$

Positive multiples are dense modulo one. The construction in
[OrigamiPack.lean](../../TDCSG/Suspension/OrigamiPack.lean) uses this
fact only for the choice of $k$. Put

$$
N=\lfloor L^{-1}\rfloor+1,\qquad s=N-L^{-1},\qquad
Q(i,u)=P(L(i+u)).
$$

Then $N>d$, $s$ is irrational in $(0,1)$, and the intervals of length
$L$ are disjoint and inside $[0,1)$. Given $(j,w)=F_s(i,u)$ set
$f=\lfloor u+s\rfloor$ and $m=N+j-i-f$. Since $f$ is zero or one,
$1\le m\le N+d$. The arithmetic behind the construction is

$$
L(i+u)+mL=L(j+w)+1.
$$

So $mk$ **forward** moves of the original rotation carry $Q(i,u)$ to
$Q(j,w)$. Even a jump to a smaller label requires no backward step.
The proof of `pack_rotation` makes the uniform bound independent of
$h,v$. The proof of
[`realize_uniform`](../../TDCSG/Suspension/OrigamiRealize.lean)
concatenates the original legal words up to that bound and verifies
validity at the intermediate points. It produces a common finite set
of actual disk words. The corollary `realize` gives the existence form
`O.Realized n r s`.

For example, take $\tau=(\sqrt5-1)/2$ and $d=5$. The choice $k=5$
gives $L=5\tau-3$, $1/L=5\tau+8$, $N=12$ and $s=4-5\tau$.
On the staircase below, starting at $(0,1/2)$ gives $f=1$, $j=2$,
$m=13$, hence 65 original rotation steps. Already the first block of
five moves sends $Q(0,1/2)$ to $Q(1,1/2)$. This is an intermediate
visit to the packed section. In general the realization selects a
return among disk words and makes no claim of first return in the
disk system. It also leaves the actions of other words unrestricted.

## Keeping the fivefold direction

Use the [five disjoint rotated sections](suspension-sheets.md) with
$t=2u-1$ and $s=\alpha=(\sqrt5-1)/2$. The physical point labelled
$(i,u)$ is $S_i(t)$, where we use labels $0,\dots,d-1$ for $d\le5$.
Undo the rotation, execute the fivefold chord word, and rotate to the
new label $j$. In
[OrigamiWords.lean](../../TDCSG/Suspension/OrigamiWords.lean),
`encode_injective` recovers both coordinates, `word_cost` gives the
maximum of the source, chord and target costs, and `word_length`
gives $i+5+\lfloor u+\alpha\rfloor+j$ letters before cancellation.

For any number of steps `journey_valid` checks the concatenation at
the critical radius, and `journey_apply` gives the encoded iterate.
If the initial and final labels are $i,j$, the global affine word
has multiplier $\zeta^j/\zeta^i$ by `journey_global`. This statement
about the global word does not assert that nearby points pass the
same disk tests. Strict inequalities on regular branches permit the
germ transport in the sheet construction.

## Computing genus from the gluings

[OrigamiCells.lean](../../TDCSG/Suspension/OrigamiCells.lean) pairs
each side with the side across its seam. The pairing is a fixed-point-free
involution. Choosing the positive normal representative identifies
the quotient with two edges per square. To inspect a vertex, follow
successive quarter-circle sectors. From a bottom-left corner cross the
bottom, left, top and right seams, in that order. The next bottom-left
corner is labelled

$$
C(i)=h v h^{-1} v^{-1}(i).
$$

The link is the permutation of all $4d$ sectors obtained by these
individual crossings. Its orbits give the vertex quotient. If all
labels reach a fixed label under $C$, `single_link` proves that all
sectors reach a fixed sector. Consequently there is one vertex.
Every invariant nonempty set of labels contains that fixed label
and all its predecessors, so the gluing is transitive. Counting faces,
edges and vertices gives $\chi=1-2d+d=1-d$.

[OrigamiExamples.lean](../../TDCSG/Suspension/OrigamiExamples.lean)
checks the following examples. Read products right to left.

| Shape | $h$ | $v$ | $C$ | $\chi$ | Genus |
|---|---|---|---|---:|---:|
| L | $(0\ 1)$ | $(0\ 2)$ | $(0\ 1\ 2)$ | $-2$ | 2 |
| Staircase | $(0\ 1)(2\ 3)$ | $(1\ 2)(3\ 4)$ | $(0\ 3\ 2\ 1\ 4)$ | $-4$ | 3 |

For any $g\ge0$ take labels modulo $2g+1$, set $h(i)=i+g$ and
$v(i)=-i$. These permutations glue by translations like every other
example. The reflection acts only on labels. Now $C(i)=i+2g=i-1$,
so every label reaches zero. The theorem `dihedral_cells` gives
transitivity, one quotient vertex, $2(2g+1)$ quotient edges and
$\chi=-2g$.

**Scope of verification.** Lean checks the finite gluing data, link
traversal, cell counts, arithmetic and word actions. The following
topological interpretation is a written argument. Paired sides have
ordinary disk neighborhoods. A circular link gives a disk at the vertex,
with total flat angle $4d\cdot\pi/2=2\pi d$. The translated edges
preserve orientation of the charts, and transitivity connects the
square interiors across seams. Thus the finite quotient is a closed,
connected, orientable surface. Its genus is $1-\chi/2$, giving $g+1$
in the family above. This identifies the surface supplying the selected
return. It does not identify the full continuation surface of the disks.

For the permutation description and covering interpretation see
[Weitze-Schmithüsen, §2](https://arxiv.org/pdf/1208.1936#page=4).
For the commutator, cone angles and genus see
[Ralston and Troubetzkoy, Theorem A.1](https://arxiv.org/pdf/1201.3738#page=18).
The starting corner and direction of traversal can change the commutator
by conjugation or inversion, which preserve cycle lengths.
