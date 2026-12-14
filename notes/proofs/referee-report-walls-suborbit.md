# Referee report on finite support under permutation errors

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For one register with phase-free group errors, let $k$ sites support
$d\ge2$ orthonormal logical columns. Suppose the stabilizer of each listed
site has at least $n>1$ distinct images of each other listed site. The
Knill–Laflamme equations imply $k(k-1)>n d(d-1)$. In the tenfold closed disk
action, the bound requires at least six sites for a qubit throughout the
closed union at radius two and above. From $U_{10}$ it gives the same
bound on supports contained in the active core.
[Support theorem](../../TDCSG/Walls/Suborbit.lean) · [Proof guide](walls-suborbit.md)

## Proof checks

1. **Physical overlap.** The $(a,b)$ overlap of the code columns after
   errors $g,h$ sums $\overline{C_{ia}}C_{jb}$ over $g(f_i)=h(f_j)$.
   Applying $g^{-1}$ gives precisely the matrix entry of
   $C^*K(g^{-1}h)C$. This includes collisions outside the list. For
   example, if both errors send a single listed site to the same
   unlisted site, the relative kernel is the identity even though both
   restricted kernels vanish. The entire group of errors supplies every
   relative element using the identity for the first error. The scalar
   equations compare diagonal logical overlaps and set all off-diagonal
   logical overlaps to zero.
   [Definitions](../../TDCSG/Walls/SuborbitBasic.lean) ·
   [Pairwise equivalence](../../TDCSG/Walls/Suborbit.lean)
2. **Exact finite average.** The tuple of all listed sites with finite
   orbits has a finite joint orbit, contained in the product of its
   coordinate orbits. This joint orbit contains the original tuple,
   including the empty tuple. Choose one representative per joint orbit
   value. For each representative, each infinite-orbit source and each
   listed target, a forbidden common left factor lies in a left coset of
   an infinite-index stabilizer when it exists. By the finite coset
   covering theorem a single factor avoids all forbidden cosets. It
   permutes the joint finite orbit, so each coordinate still has equal
   fibers under the uniform average. Thus a finite orbit of size $m$
   contributes weight $1/m$, counting even its sites outside the list.
   Infinite orbits have zero columns in the same average. For the site
   stabilizer, the distinguished site has weight one, and injectivity of
   the list gives its singleton block. Every other block has nonnegative
   weight at most $1/n$.
   [Construction](walls-suborbit-average.md) ·
   [Lean average](../../TDCSG/Walls/SuborbitAverage.lean)
3. **Strict trace inequality.** Let $s_q=\|C^*e_q\|^2$ and let
   $\alpha_q I$ be the scalar compression of the stabilizer average.
   Testing that average on $C^*e_q$ gives $\alpha_q\ge s_q$ when
   $s_q>0$. When $s_q=0$ the trace lower bound follows by
   nonnegativity of the other blocks. The trace after subtracting the
   singleton term is at least $(d-1)s_q$ and at most $(k-1)/n$.
   The upper estimate bounds each squared norm of a compressed block
   indicator by the squared norm of that indicator, then uses the
   diagonal budget of the blocks. Summing over $q$ uses $\sum_q s_q=d$.
   In the equality case, every positive-weight block indicator belongs
   to the code, since its projection has full norm. The diagonal budgets
   are then equalities at every site. They give the code vector
   $(\mathbf 1-e_q)/n$ for every $q$ by summing weighted indicators.
   Since $k>1$, the vectors $\mathbf 1-e_q$ span the whole $k$-dimensional
   space. Equality would give $d=k$, contradicting $n>1$ and $d>1$.
   The proof uses positivity and the diagonal budgets and allows
   overlapping blocks in the abstract trace theorem.
   [Trace proof](../../TDCSG/Walls/SuborbitTrace.lean)
4. **Closed disk endpoints.** The witnesses are powers of a conjugated
   generator in the closed action group. In the general equal-order
   theorem the order is admissible, the radius is strictly above the
   universal infinitude threshold and all listed sites lie in the closed
   union. Five and seven use the attained necklace thresholds. At ten,
   every site must be active to use the overlap-threshold result, because
   each ordered pair uses its first site as the moving site. At radius
   two the closed union is active, including the centres and rims. For
   $d=2$, the strict bounds at orders five, seven and ten give minima
   of four, five and six sites respectively. At ten, $k=5$ would give
   equality, so the strictness of the trace argument matters.
   [Endpoint corollaries](../../TDCSG/Walls/Suborbit.lean) ·
   [Cycling theorem](walls-phase-ten.md)

## Independent controls

Nine fresh examples importing only `TDCSG` passed. A two-dimensional
code on eight sites uses two blocks of four and the normalized block
indicators, with every listed row nonzero. The product of the two
permutation groups fixes both columns, and a swap within the moving
site's block gives separation by two images while fixing the other site.
I checked the group equations and the pairwise overlaps in Lean. A
single-site example checks an output collision outside the support.
The full permutation group of $\mathbb N$ gives a zero average on a
two-site list, exercising the empty finite-orbit tuple and infinite
columns. The other five checks apply the admissible-order theorem and
the fivefold, sevenfold and two tenfold endpoint statements. In
particular the radius-two example rules out the five-site equality case.

Both author controls also passed through `import TDCSG`. One mixes a
singleton with an infinite orbit that contributes two listed sites. The
other lists two of three sites in a transitive orbit and verifies that the
nonzero entries are $1/3$. Independently, exact rational enumeration of
the two-triple code from the guide gave identity logical overlaps for all
1,296 ordered error pairs from the 36 permutations. The six stabilizer
averages matched the orbit formula and the off-site orbit sizes were two
and three.

## Scope and next test

The bounds leave existence at the displayed sizes open for disk words.
If every off-site stabilizer orbit on an invariant site set is infinite,
the exact average restricts on any finite list containing $q$ to the
projector onto that site. This is a concrete route from an orbit question
to failure of scalar compression. A written conditional argument extends
it to square-summable logical states by truncating two orthonormal columns
and bounding the compression error uniformly over permutations. The
geometric question is whether, for each proposed finite suborbit, a
conjugated turn fixing $q$ carries one of its points outside the suborbit.
[Open questions and truncation argument](walls-next.md#8-can-a-stabilizer-move-every-other-point-infinitely-often)

## Public verification

With Lean 4.36.0, `GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
passed 9,662 jobs with the existing unused-tactic warnings in the
order-eight and order-twelve critical-radius files.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 checks. PILean checked 16 animations with zero errors and
zero label gaps below three pixels.

All 21 public declarations matched `#print axioms` by name and
`leanexport` 3.1.0 by name and kind. The three generated equation
theorems are included. Both audits reported only `propext`,
`Classical.choice` and `Quot.sound`. `leanchecker --from-export` accepted
the 284,213,600-byte stream in the empty default kernel. The stream had
31,100 distinct theorems, 9,051 definitions, 870 inductive types,
970 constructors and 872 recursors. The reviewed sources contain zero
proof placeholders and zero uses of `native_decide`.

| Defining module | Theorems | Definitions |
| --- | ---: | ---: |
| `Suborbit` | 9 | 0 |
| `SuborbitAverage` | 5 | 0 |
| `SuborbitBasic` | 0 | 5 |
| `SuborbitTrace` | 2 | 0 |

## Reproducing the replay

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
with the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
and the selector below. Use `LEAN_NUM_THREADS=2` and match theorems and
definitions against the export by name and kind.

```lean
  let selected (m : Name) := [
    `TDCSG.Walls.Suborbit, `TDCSG.Walls.SuborbitAverage,
    `TDCSG.Walls.SuborbitBasic, `TDCSG.Walls.SuborbitTrace].contains m
```
