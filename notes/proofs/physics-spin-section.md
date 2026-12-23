# When spin lifts respect composition

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

[Lean entry point](../../TDCSG/Physics/SpinSection.lean) · [Public replay](../../scripts/physics/SpinSection.lean)

**A spanning tree suffices.** Suppose the allowed turns include at least
two full cycles covering the finite register, ordered so each cycle
after the first meets the preceding union at one site. Additional
cycles may overlap arbitrarily. One can choose an attained spin lift
of each attained permutation compatibly with composition **if and only
if the number of sites is odd or some allowed cycle has odd length**.
[Tree.spanning_iff](../../TDCSG/Physics/SpinSectionSpanning.lean)
proves this including cases where the additional turns enlarge the
position group.

Each [turn](../../TDCSG/Physics/SpinSectionBasic.lean) is a single
cycle of length $m\ge2$ with constant active phase $z$, $z^m=-1$.
It fixes the other sites with phase one. Signed words act rightmost
first. A row records the phase at each input. For the actual two-disk
[hinge](../../TDCSG/Physics/SpinSectionHinge.lean) of orders at least
two, a compatible choice always exists. Indeed two even lengths give
odd union size. The theorem gives disk words and equality on every
spinor over each registered site. It makes no claim of equality
elsewhere on the plane. The replay specializes to orders $(4,3)$,
radius two.

## Exact fibres on the tree

[Tree.positions](../../TDCSG/Physics/SpinSectionPosition.lean)
gives the alternating group for all odd lengths and the symmetric
group otherwise. Across the final joint, a turn on the new cycle
and a word on the old union have commutator a three-cycle when both
move the joint. Products give every three-cycle through it. For the
broader rotating-puzzle setting see [Yang](https://doi.org/10.1016/j.disc.2011.03.011).
The proof here uses the specified generators.

Choose [site frames](../../TDCSG/Physics/SpinSectionFrame.lean) $d_i$
by matching at each joint. For a tree alone, over a reached $p$,
[Tree.fibre](../../TDCSG/Physics/SpinSectionFibre.lean) gives exactly
$$
s_i=\epsilon_i d_{p(i)}/d_i,\qquad \epsilon_i\in\{1,-1\}.
$$
If every length is even, require $\prod_i\epsilon_i=\operatorname{sgn}(p)$.
Otherwise all sign masks occur. A lap marks its support. Comparing
it to a conjugate by a three-cycle isolates a pair straddling the
support. Products generate every even mask, and an odd lap gives
the other parity. At odd size, constant signs equal to the permutation
sign give the required product. At even size a transposition's selected
lift must have product one on the exchanged pair. Commutation with
swaps of fixed sites forces equal signs there, hence total product
one. [prod_swap](../../TDCSG/Physics/SpinSectionTransfer.lean) works
for any commutative phase group.

## Closing loops

The obstruction uses only the total and all permutations. It persists
under adding even turns. If positions stay the same, an added odd lap
can supply the missing parity. See [Tree.extension](../../TDCSG/Physics/SpinSectionSplit.lean).
The remaining case starts with an all-odd tree, hence at least five
sites and odd size. Every new even cycle has a fixed site $r$.
In the old frames its residual phase $u_i=s_i d_i/d_{p(i)}$ satisfies
$u_r=1$ and $\prod_i u_i=-1$.

[correct_turn](../../TDCSG/Physics/SpinSectionCorrection.lean)
compares the new turn after a pure even permutation $g$ with the
conjugate permutation after the turn. This realizes the diagonal
ratio $u_i/u_{g(i)}$. Take $g$ a three-cycle sending $x$ to $r$.
A second comparison moving $x$ through two spare labels isolates
$u_x$ and its inverse on a pair. Move the inverse to $r$ and multiply
over $x$. A sign at $r$ supplies the missing total, so the whole
residual row can be cancelled. This proves availability of the old
frame ratios even on the new odd permutation.

[Controls](../../TDCSG/Physics/SpinSectionLoops.lean) include a triangle
of half-turns which splits despite having no squared phase frame.
The four-site path fails to split, as does its closure by another
edge. A three-cycle repairs it. On five sites the replay adds a
transposition across two triangles and obtains its old frame ratios.
The exact tree fibre formula concerns the tree alone.

## Transfer and its limit

For a transitive action on finite sites with phases in a commutative
group, choose $t_i(o)=i$. A multiplicative row assignment has the form
$$
f(g,i)=d_{gi}\,\chi(t_{gi}^{-1}g t_i)\,d_i^{-1},
$$
where $\chi$ is the character read at the base site on its stabilizer.
[normal_form and transfer_apply](../../TDCSG/Physics/SpinSectionTransfer.lean)
identify the product with Mathlib’s `MonoidHom.transfer`.
Compare [Barrera Acevedo, Ó Catháin, Dietrich and Egan, Proposition 3.1](https://alco.centre-mersenne.org/item/10.5802/alco.426.pdf#page=6)
on induced monomial representations. If the fibre consists of *all*
rows with product $\sigma(g)$, a compatible choice exists precisely
when $\sigma$ is such a transfer.

For the [two-square action](../../TDCSG/Physics/SpinSectionSquare.lean),
restoring the colour offsets checks completeness in quarter turns.
The prescribed total lies outside the transfer image at every base site,
by the [three-pair exchange](smoothing-square-extension.md).

For a failed sufficiency test, keep only [four-site path words](../../TDCSG/Physics/SpinSectionRestricted.lean)
with the same phase at every input. Their position group is transitive.
All rows have total one, the transfer of the trivial character.
Yet the exchange $(01)(23)$ must square to minus one. The replay
independently enumerates 192 lifts over 24 positions, of which eight
uniform rows lie over four positions. Both uniform lifts of the
exchange square to minus one. These counts are computational.

## Verification and open case

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG.Physics.SpinSection
caffeinate -i lake env lean --run scripts/physics/SpinSection.lean
```

The replay checks the axioms of 50 public theorems and three applications.
All 53 passed kernel replay. For families without a spanning tree,
the next question is which phase fibres follow from the position
group and the specified generators alone.
