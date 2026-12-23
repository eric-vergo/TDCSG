# Independent review of planar chord-grid rigidity

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Verdict.** The [general proof](walls-chord-grid.md) and
[finite argument](walls-chord-grid-finite.md) together establish the
claim for all $N\ge3$ with an exact computational step. For $N$
distinct planar sites, the regular squared chord grid and ordered mean
two force a regular polygon of circumradius one. There is no requirement
on grid multiplicities. The [Lean program](../../scripts/critical-radius/ChordGrid.lean)
is an executable search. Neither its correctness nor the geometric
theorem has a Lean kernel proof here.

## Geometric reduction

* Subtracting the centroid gives $\mathbb E|Z|^2=1$. Expansion for two
  independent samples gives
  $\mathbb E T_2(1-D/2)=\operatorname{Var}(|Z|^2)+|\mathbb E Z^2|^2$.
  Doubling is a field automorphism at every odd order, including three.
  It fixes the rational mean relation. This forces common radius one.
  At prime order, centering and the prime cyclotomic polynomial exclude
  repetitions. At composite order, repeating a regular divisor polygon
  (a pair of antipodes suffices at even order) preserves the tests.
* The smallest positive spacing rules out collinearity. Conjugating
  the Gram matrix preserves a nonsingular principal block and rank two.
  Extending its vanishing remainder one argument at a time needs only
  the separate bidegree bound. It makes no assertion of positivity in
  the transformed plane. The leading monomial of the distance polynomial
  pairs complementary exponents in each coordinate. Lower powers lie
  strictly to one side of this diagonal. Thus the coefficient matrix is
  invertible, giving at least $((k+1)^2-4)/2$ independent relations.
* On a common irreducible curve with both coordinates varying, the
  forbidden projections and vanishing partial derivatives exclude only
  finitely many points. The two nonzero extreme Laurent coefficients
  then give a second point at the prescribed double root. Differentiating
  with that point fixed gives a null vector orthogonal to a nonisotropic
  velocity. In a nondegenerate complex plane the vector is zero. At the
  first point the quadratic factors of the Chebyshev difference take
  values $(t_1-t_j)^2$. The surviving quadratic expands to
  $b^2((x^2+y^2-b^2)^2-4(1-b^2)y^2)$, giving the two unit circles.
* Three distinct powered circle images fix the target isometry. The
  modes $\pm(k-1)$ are absent from distances to any further image.
  Their two coefficients force the extra site onto the circle or its
  centre, including when one null coordinate vanishes. At least three
  real circle sites remain even at order four. Their equations force
  a real centre. A centre site would give a smaller mean squared radius
  than the centroid, which is impossible.

## The strict dimension bound

For coprime $f,g$ of full bidegree $(u,v)$, all relations between them
are multiples of $(g,-f)$. This gives dimension $2uv$ in the large
diagonal quotient. Interpolation there counts distinct common zeros
even if the intersection has multiplicities. The $h-2$ classes from
the original space persist under the stated multiplications. On the
line $z=\alpha$, for example, a nonzero specialized relation needs
degree at least $v$ in $w$. When that degree is available, the lift
of the relation fits as soon as $i+1\ge u$. The specified path of
multiplications always satisfies one of the two injection conditions.

For $u,v\ge2$, propagation through $(1,1)$ is essential. If the three
images there span only $h-2$ dimensions, cancellation identifies the
two inclusion maps on the original classes with multiplication by
$L$ and $M$ after endomorphisms $A$ and $B$. The two orders of inclusion
give $LMAB=LMBA$ there. Only multiplication by $LM$ needs to be
injective. A joint eigenvector would produce a relation with coefficients
of bidegree at most $(1,1)$, too small for a nonzero multiple of
$(g,-f)$. The resulting equal rational functions of separate variables
are constant, even for zero eigenvalues. This contradicts the nonzero
class and proves strictness.

A zero residual degree gives no residual common zeros. Each removed
isotropic line contributes at most one real site. Otherwise the strict
bound at full degrees, or the degree loss itself, gives upper bounds
$13,35,69,173$ for $k=3,5,7,11$. For $k=13,17$ the smaller primes
already have product greater than $2k^2$. In the inclusion and exclusion
estimate from seven smaller primes onwards the initial main term is
$92160/\sqrt{2\cdot510510}>65$ and grows by more than twofold per prime.
This leaves exactly $4,6,8,10,12,18,24,30,60$.

## Finite arithmetic and reproduction

The anchor reduction uses products of ordinates in the localized
cyclotomic ring. A nonzero reduced diagonal gives a common square class
for every ordinate by the rank-one minors. If all diagonals vanish then
every product vanishes. Positive labels stay nonzero and distinct, so
the reduction neither identifies sites nor changes folded distances.

I replayed the repository program from the checkout root.

```sh
GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean --run scripts/critical-radius/ChordGrid.lean
```

It exited successfully. Trial division covers $2$ through $p-1$, and
the powers test excludes every smaller positive exponent. The positive
base and candidate loops include the diameter. Nonzero distances have
inverses, and each subtraction of residues in natural numbers has enough
added copies of $p$. The byte conversion only stores labels at most 30.
The distance arithmetic and sums use natural numbers. Peeling has fuel
for every strict decrease. With $r+1$ choices left in a list of size
$m$, the loop tries precisely indices $0$ through $m-r-1$ when $m>r$,
including the unique first choice at equality $m=r+1$. Each extension
adds both anchor edges and all new internal edges once. A mean survivor
must pass the full folded-label test or the run aborts. The last output
column repeats the survivor count after this assertion.

I independently enumerated all $p^2$ coordinate pairs for each base
and each of the two forms in memory in Python. I chose the greatest
nonsquare for the second form. The search used the entire graph
without degree pruning. It used greedy colour classes as a clique bound,
branching in reverse colour order so that each remaining prefix uses at
most the current number of colours. I counted the degree core separately.
For each full clique I recomputed the entire ordered sum including the
anchors, then tested whether label one forms a single cycle and whether
all distances agree with cyclic separation along it.

The two computations agreed on every row of the
[replay table](walls-chord-grid-finite.md#replay), including the additional
orders $14,16,36,42$. Across 280 graphs there were 98,440 candidates,
21,378 after degree pruning, 8,699 full cliques and 267 mean survivors.
Every survivor was regular. Each base gave two survivors except the
diameter, which gave one. As a control, order six with prime seven and
root three gave 45 full cliques, 35 mean survivors and just five regular
ones. A modular survivor alone cannot certify a real configuration.

## Scope of the character application

Even characters give the claimed coefficients at positive indices by
orthogonality, with no conjugation of the weight. At even order the
diameter derivative of $V$ is $-N^2/2$, so correcting it preserves
interior interpolation and the factor $4-D$ supplies the second zero
at the diameter. The rounding argument requires a gap only for the
finitely many table means at fixed $N$. It gives a detector with a
modified polynomial off the grid. It does not prove a stability bound
uniform in $N$, recognition by the canonical character alone, or a
claim about which disk words visited the sites. A useful next check
is a kernel certificate for the nine required finite graphs, with the
order-six small-prime control testing rejection of a nonregular survivor.
