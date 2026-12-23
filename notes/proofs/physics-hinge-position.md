# Permutations and relative spin signs on a hinge register

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

[Lean entry point](../../TDCSG/Physics/HingePosition.lean) · [Replay](../../scripts/physics/HingePosition.lean)

A strict hinge register consists of two full disk cycles of orders $N,M$
meeting only at the joint $j$. For $N,M\ge 2$,
`HingeSpin.Register.exists_word_iff` gives the alternating group when both
orders are odd and the symmetric group when either order is even. For
every chosen word $w$, `HingeSpin.relative_masks` gives every input sign mask
when either order is odd and exactly the even masks when both orders
are even. A mask $S$ means the new word acts on each full fibre as $w$ acts
after negating the input spinor at the sites of $S$.

## Permuting the sites

For $x$ on the left away from $j$ and $y$ on the right away from $j$, choose
powers $a,b$ of the two turns sending $j$ to $x,y$ respectively. With the
rightmost operation first, $aba^{-1}b^{-1}$ sends $j\mapsto x\mapsto y\mapsto j$
and fixes the other sites. For $x,y$ on the same side, choose $z$ on the other
side. Conjugating $(j\,y\,z)$ by $(j\,x\,z)$ gives $(j\,x\,y)$, whose inverse
gives the other orientation. Products of cycles through $j$ generate all
three-cycles. The sign of a full cycle changes with the parity of its
length, which decides whether the group also contains odd permutations.

Sai, Viglietta and Uehara give the abstract positional classification for the
1-connected $(a,b)$-puzzle in Theorem 1, with a quadratic bound in unit shifts.
The Lean argument checks the actual disk evaluations on the strict register.
[Cyclic Shift Problems on Graphs](https://doi.org/10.1587/transinf.2021FCP0010) ·
[Two-Disk Compound Symmetry Groups](https://arxiv.org/abs/2302.12950)

## Correcting the spin action

If $t$ is a full-turn mask word, performing $t$ before $w$ realizes the
relative input mask and preserves the plane action of $w$ everywhere.
[Full-turn masks](physics-hinge-spin.md)

Conversely, if $u$ realizes a mask relative to $w$,
performing $u$ and then undoing $w$ fixes every registered site and acts by
the indicated signs there. At two even orders, the product of first-line
phases is the sign of the registered permutation. That permutation is
the identity for the relative word, so the word must negate an even
number of fibres. `HingeSpin.even_of_fibre_signs` needs only the action at
the registered sites.

The constructions give linear bounds in the number of sites when a signed
power counts as one block. The mixed three-cycle uses four blocks. The
same-side conjugation uses at most twelve, and any three-cycle uses at
most three cycles through the joint. Decomposing an even permutation into
an even number of transpositions uses at most $n-1$ transpositions on
$n$ sites, and each pair is a product of at most two three-cycles. At
most one additional generator accounts for an odd permutation when allowed.
For the correction, flipping a pair that includes the joint uses four
blocks. A general pair uses at most eight. An odd mask can first be
combined with the mask of a single odd full turn and then handled as
an even mask. This gives at most $4n+1$ correction blocks. These are
bounds from the written constructions.

The replay checks the four-block word $ABA^{-1}B^{-1}$ at orders $(4,3)$
and radius two. It cycles $0,1,4$ in that order. Multiplying the commutator
on the right by the five-block singleton mask performs that mask first and
changes the sign of transport from $4$ to $0$. At orders $(3,3)$, the replay excludes a transposition
and allows a relative singleton. At orders $(2,2)$, it excludes a relative
singleton and realizes a pair relative to one positive left step.
