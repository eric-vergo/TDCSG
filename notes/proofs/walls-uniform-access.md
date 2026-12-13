# Finite tests and the diameter of point codes

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $D_r$ be the union of the closed disks of radius $r$ about $-1$ and $1$.
Write $G_r=GG(5,5,r,r)$ and $S=2\sqrt{4-\sqrt5}$. For $r>0$ the following
conditions are equivalent.

1. $r\ge S$.
2. For each $ε>0$ there is a finite $F\subset G_r$ such that points of $D_r$
   agreeing on every question “does $g$ fix this point?” for $g\in F$
   have distance less than $ε$.
3. For each $ε>0$ there is a length $B$ such that every two-site point code
   in $D_r$ satisfying the Knill–Laflamme equations for all words of length
   at most $B$ has diameter less than $ε$.

[UniformAccessSeparation](../../TDCSG/Walls/UniformAccessSeparation.lean)
proves these equivalences in `finite_stabilizer_tests_iff` and
`wordBall_diameter_iff`. The upper bound `wordBall_diameter` works for
**all alphabets at once**, including infinite ones, and all larger budgets.
Length counts the two generators and their inverses. The proof gives no
numerical rate for $B$ as $ε$ decreases.

## Reaching an open limit

Disk turns can jump at the boundary. A sequence of inputs converging to $p$
need not have its images under a fixed turn converge to the image of $p$.
[UniformAccess](../../TDCSG/Walls/UniformAccess.lean) handles the choices
of branch by taking limits along an ultrafilter. For any yes-or-no test
on the indices, one of its answers holds eventually in this sense.
Finitely many eventual statements hold simultaneously.

Take any common order $n$ for which every orbit in $D_r$ is infinite.
For a varying input $x_i\in D_r$ and a finite forbidden set $E$, some
**single** group element sends the family to a limit in the open union
outside $E$. To see this, take the limit $p$ of $x_i$ by compactness.
Keep pairs $(y,u)$ realized by a fixed group element acting eventually as

$$g(x_i)=y+u(x_i-p).$$

Its limiting value is $y$. Starting from $(p,1)$, any active turn about
$c$ rotates $y$ about $c$ and $u$ about zero. The possible factors lie
in the finite rotation orbit of $1$ about zero.

Suppose there is no desired limit. Every realized limit lying in both
closed disks lies in $E$ or on both boundary circles. Form a finite set
from $p$, $E$ and the circle intersections. Adjoin each of their rotation
cycles in every disk containing the starting point. Keep the realized
pairs with first coordinate in this enlarged set and second coordinate
in the finite orbit of $1$. This list is closed under each eventually active
turn. Continuing in one disk stays on its cycle. Changing disks requires
a limit in both disks, where both cycles were included.

At a single index satisfying all the finitely many branch decisions, the
values of these pairs form a finite set containing the input and mapped
into itself by both generators. Each generator is injective, so it permutes
this set. That input has a finite orbit, a contradiction.

In fact `allInfinite_iff_finite_access` characterizes this hypothesis for
nonempty $D_r$. For each finite $E$ there are a finite family of moves
and a common $δ>0$ such that every input has a move ending in $D_{r-δ}$
at distance at least $δ$ from every member of $E$. Otherwise take failing
inputs along an ultrafilter with the tested families increasing to the
group and $δ$ tending to zero from above. The single move just obtained
eventually passes both bounds. Conversely a finite orbit could itself be
chosen as $E$. All moves act at radius $r$.

## From limits to a finite test family

At $r\ge S$, choose the eight necklace vertices as $E$. Suppose each fixed
test eventually agrees for two varying inputs. If both are eventually
constant, [stabilizer injectivity](walls-fold-stabilizer.md) identifies
their values. Otherwise apply the access result to a coordinate which is
not eventually constant. Its moved values eventually avoid their own limit,
since the move is a permutation. The moved second coordinate also has a
limit by compactness.

[UniformSeparation](../../TDCSG/Walls/UniformSeparation.lean) shows that the
moved limits agree. Conjugating the tests preserves eventual agreement,
and the move eventually preserves the distance between inputs. Thus the
original distance tends to zero. Testing on all finer ultrafilters gives
this conclusion for arbitrary filters in `EventuallySync.tendsto_dist_zero`.
If no finite tests worked at tolerance $ε$, choose one counterexample
for each finite family ordered by inclusion. Each test eventually agrees,
yet every distance is at least $ε$.

Finally [FiniteErrors](../../TDCSG/Walls/FiniteErrors.lean) places a finite
test family in one word ball. Comparing every test with the identity in
the Knill–Laflamme equations gives exactly the required agreement. Using
tolerance $ε/2$ bounds the supremum of pairwise distances strictly below
$ε$. Below $S$, two distinct points from the [common syndrome
segment](walls-fold-syndrome.md) pass all tests together and satisfy the
equations for every budget.

The conclusion concerns the spatial diameter of point codes. For every
fixed finite budget a whole open subball of sites still works. No conclusion
about arbitrary superpositions follows from this argument.
