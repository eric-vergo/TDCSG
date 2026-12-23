# A quantum memory on the smooth triangle

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Statements

Use the three-site chart at squared transition radius two, width
$1/c$, $c=\log(1+2\sqrt3/3)$, order three and two positive twists.
Apply the same forward word to $k>0$ distinguishable slots. A spin
amplitude travels on the continuous half-angle line, including at the
center. There is no additional register.

1. On each input string, a word shifts every letter by the same member
   of $\mathbb Z/3$ and acts by a phase depending only on the occupancy.
   For a fixed shift, the complex span of forward coefficients contains
   every function of occupancy. A finite set of words suffices.
2. For arbitrary orthonormal columns, exact Knill–Laflamme correction
   is equivalent to scalar compression of each shift restricted to
   each input occupancy.
3. Let $N(a,b,c)$ count strings of occupancy $(a,b,c)$.
   The largest logical dimension is the maximum, over $a+b+c=k$,
   of $N$ unless all counts are equal, in which case use $N/3$. This same
   dimension permits the decoder to read the cyclic shift. The
   equal-triple bound also holds for codes with support in other sectors
   if this sector has any nonzero amplitude.

**Scope.** Lean proves the occupation span, the equivalence of
the scalar overlap tests, the capacity in terms of sector sizes,
orthogonality for different shifts and the sufficient
pair budget $2L\ge k+5$. The recovery interpretation,
the explicit factorial maximization and the
**sharp** pair budgets below have written proofs. The distinction
between span and correction matters even for this orbit.
Import `TDCSG.Physics` to use the theorems.
Run `lake env lean --run scripts/physics/TriangleMemory.lean` to
[check](../../scripts/physics/TriangleMemory.lean) the low-cap row lengths,
hexagon inclusions and exceptional witnesses through cap nine,
and the first nine capacities by counting strings.
[Independent review](referee-report-triangle-clock.md)

## 1. From the smooth steps to a finite test

Use the [center convention](smoothing-square-lift.md#1-which-angle-is-lifted)
of the continuous positive turns. In
[TriangleMemoryOrbit](../../TDCSG/Physics/TriangleMemoryOrbit.lean),
`step_left` rotates $0,1,2$ by one step, multiplying the amplitude
by $u=e^{\pi i/3}$. The other generator fixes every site.
By `step_right` it gives only site zero the phase
$$
q=\exp\!\left(2\pi i\frac{2495+1602\sqrt 3}{26364}\right).
$$
The center is the actual point $1\in\mathbb C$. The two remaining
sites are on the zero-turn circle. The chronological word identity
is `physical`. By `z_pow_injective`, distinct powers of $q$ never
coincide. This also holds for negative exponents by cancellation.

Write $A$ for the left generator, $B$ for the right. If $m$ copies
of $A$ have occurred, a $B$ marks precisely input letter $-m\bmod3$.
Index the counts by the required shift, so
$n_i(x)=\#\{j:x_j=-i\}$. A word with $m$ turns and $v_i$ such marks
at shift $i$ acts by
$$
|x\rangle\longmapsto
u^{km}q^{v\cdot n(x)}|R_m x\rangle,
\qquad (R_m x)_j=x_j+m\pmod3 .
$$
Changing all $v_i$ by the same integer gives a global scalar.
For $k>0$ distinct exponent classes give distinct projective
operators, by testing constant strings. Thus there are infinitely
many projective errors. Exact identification of every one with
finitely many parallel slots would require infinitely many orthogonal
outputs. The readout below promises only $m\bmod3$.

For fixed final shift $s$ use $2+((s-2)\bmod3)$ turns, visiting
all three letters. Interleave any nonnegative mark counts.
[TriangleMemorySpan](../../TDCSG/Physics/TriangleMemorySpan.lean)
proves `mem_samples_iff`. Through $k$ marks the coefficients span
exactly all functions of the counts. Indeed, for a target $a$ with
$\sum_i a_i=k$, the Vandermonde product
$$
\prod_{i=0}^2\prod_{h=0}^{a_i-1}(q^{n_i}-q^h)
$$
vanishes at every other occupation and is nonzero at $a$. This
uses $k+3$ letters for diagonal words, $k+4$ for all shifts.
A separate written bound uses at most
$4+\lceil 2(k+1)/3\rceil$ letters. Allow $d$ marks after reserving
up to four turns. On counts $(a,b,k-a-b)$ the coefficient for mark
counts $(i,j,\ell)$ is proportional to
$(q^{i-\ell})^a(q^{j-\ell})^b$. A dependence would therefore give a
nonzero polynomial of total degree at most $k$ vanishing at all
these points for $i+j+\ell\le d$. At fixed $i-\ell=h\ge0$ the
second exponent runs from $-\lfloor(d-h)/2\rfloor$ to $d-h$
without gaps. For $i-\ell=-h$ the interval shifts by $-h$.
In order $0,1,-1,2,-2,\ldots$ the line numbered $t$ from zero has
$1+\lfloor3(d-\lceil t/2\rceil)/2\rfloor$ points. This is at least
$k-t+1$ through $t=k$ if $d=\lceil 2(k+1)/3\rceil$.
Successively removing the linear factors of these parallel lines
forces the polynomial to vanish identically.

For columns $J_i$, the pair overlap after words $w,v$ is a sum of
the compressed matrix entries
$$
G_{ij}(a,s)=\sum_{n(x)=a}\overline{J_i(R_s x)}J_j(x),
\qquad s=\operatorname{shift}(v)-\operatorname{shift}(w),
$$
weighted by the coefficient of $v$ on $x$ times the conjugate
coefficient of $w$ on $R_s x$. This follows by matching actual
output strings in [TriangleMemoryKL](../../TDCSG/Physics/TriangleMemoryKL.lean),
`overlap`. By `kl_iff`, every such overlap is scalar in the logical
indices exactly when each $G(a,s)$ is scalar. This is the
Knill–Laflamme criterion for exact subspace correction.

To see the recovery interpretation, use one logical column to
define a syndrome vector for each word, namely that column's output.
The scalar equations identify the Gram matrix of all logical outputs
with that of the corresponding basis vectors tensored with their
syndromes. The map between the two families therefore extends to an
isometry of their spans. Discarding the syndrome recovers the state.
Conversely, an isometric dilation of a common exact recovery must
send each pure logical input after each word to that input tensored
with some environment vector. Applying linearity to sums of basis
vectors forces this vector to depend only on the word. Taking inner
products recovers the scalar equations.

For a finite test split the $k$ factors across the two words. On the first side
rotate their indices back by $s$ and conjugate. The zero set is
unchanged. Both words can visit every site with turn counts $(2,2)$,
$(2,3)$ or $(3,2)$ according to the relative shift. Thus
`short_iff` gives sufficiency of $2L\ge k+5$ for a cap $L$ on
**each** word.

## 2. Arbitrary length and simultaneous motion readout

The compression $G(a,0)$ is positive. Whenever this sector occurs
it is a nonzero multiple of the identity, so all logical columns
remain independent there. If $a$ is unbalanced, one can also use
the entire sector. The three translates have pairwise disjoint
occupations.

For $a=(d,d,d)$ split the strings into cyclic triples by choosing
the first letter to be zero. The action on each triple is free
because $k>0$. For each cube root $r$ of unity the compression
$G(a,0)+rG(a,1)+r^2G(a,2)$ factors through one coordinate per
triple. Summing gives $3G(a,0)$, so at least one of the three has
full logical rank. This proves the factor of three even for a code
using other sectors. See `Blocks.rank_balanced` in
[TriangleMemoryRank](../../TDCSG/Physics/TriangleMemoryRank.lean).
Keeping just the representatives attains the bound. In both cases
the map from shift and selected string to output string is injective.
Its inverse on basis states extends coherently, giving a motion
label and the unchanged logical state up to a common phase.
Measuring the motion label leaves superpositions intact.
[TriangleMemory](../../TDCSG/Physics/TriangleMemory.lean) proves
`Blocks.bound`, `decode`, `basis_reads`, `capacity_iff` and
`readout_iff`.

Write $N(a,b,c)=k!/(a!b!c!)$ by choosing positions of each letter.
An exchange from a large count $a$ to a smaller $b$ increases $N$
by $a/(b+1)$ when $a>b+1$. Thus the largest attainable dimension is
$$
\begin{array}{c|c}
 k & D_{\max}\\ \hline
 3d\ (d\ge1) & N(d-1,d,d+1)\\
 3d+1 & N(d,d,d+1)\\
 3d+2 & N(d,d+1,d+1).
\end{array}
$$
In the first row every balancing chain ends with the displayed
unbalanced triple up to permutation before reaching equality.
Its ratio to the ordinary balanced count is $d/(d+1)>1/3$.
The first nine dimensions are $1,2,3,12,30,60,210,560,1260$.
Stirling's formula gives $\log_2 D_{\max}=k\log_2 3-\log_2 k+O(1)$.

## 3. Sharp word budgets for the error pairs (written proof)

Let $L$ be the common upper bound on the lengths of two independently
chosen forward words, including the empty word. There are two distinct
tests. The first asks if the complex span of their adjoint products
already equals the unrestricted span. The second asks if **every**
isometric code correcting the short list corrects the full list.
For positive $k$, each column in the table gives the greatest $k$
for which its answer is yes, and all smaller positive $k$ work.

| $L$ | Full pair span | Same correctable codes |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 0 | 1 |
| 2 | 2 | 2 |
| 3 | 4 | 5 |
| $L\ge4$ | $4L-9$ | $4L-8$ |

For instance, at eight slots a cap of four letters suffices for
exact correction tests, although one diagonal direction is missing.
The table concerns a common coherent word on the slots. Separate
unknown words in each slot give a different channel.

### Which frequencies occur?

Each relative shift $s$ occupies disjoint matrix entries since $k>0$.
For words with shifts $t,t+s$ the available exponents are
$$
 e=v-u,\qquad v\in T_{t+s},\quad u\in R_s T_t ,
$$
where $R_s$ moves the marked coordinate $i$ to $i+s$. Here $T_j$
is the union, over $0\le m\le L$ with $m\equiv j\pmod3$, of the
nonnegative triples of sum at most $L-m$ supported on indices
$0,1,\ldots,m$ modulo three. This is exact by interleaving.
Relative shift two follows from one by adjoints. A linear dependency
among the occupation columns is precisely a homogeneous degree $k$
polynomial vanishing on all
$(X,Y,Z)=(q^{e_0},q^{e_1},q^{e_2})$. A common translation of the
frequency set multiplies the columns by nonzero constants, preserving
rank. Adding an integer to all three entries of any one frequency
changes only the sample's scalar.

Set $d=L-2\ge2$. The diagonal pairs include the hexagon $H_d$ of
all differences of two nonnegative triples of sums at most $d$,
modulo common translation. These use $t=2$. Equivalently
$$
 |2e_i-e_j-e_\ell|\le3d
 \quad (\{i,j,\ell\}=\{0,1,2\}).
$$
Necessity follows by subtraction. For sufficiency normalize and
sort to $(0,y,x)$ with $0\le y\le x$. Subtract $y$ if both gaps
are at most $d$. If $y>d$, subtract $d$ and use $x+y\le3d$.
If $x-y>d$, subtract $x-d$ and use $2x-y\le3d$. In each case the
positive and negative parts separately cost at most $d$.

For relative shift one the samples include $H_d-\mathbf e_2$, where
$\mathbf e_i$ is the coordinate unit. Write $e=v-u$ with disjoint
positive and negative parts of cost at most $d$.

* If $v_2>0$, take $(v-\mathbf e_2,u)$ at $t=2$.
* If $v_2=u_0=0$, take $(v,u+\mathbf e_2)$ at $t=1$.
* Otherwise $v=(0,b,0)$ and $u=(a,0,c)$ with $a>0$.
  Take $((0,b+1,0),(a-1,0,c))$ at $t=0$. Its difference is
  $e-\mathbf e_2+(1,1,1)$.

These pairs list the positive part first and already express the
negative part in rotated coordinates.

### Interpolating the hexagon

Use a product of factors $q^{n_i}-q^h$ with $m_i$ factors in
coordinate $i$. Its monomials lie in an integral box of side
lengths $m_i$. Multiplication by a Laurent monomial lets us place
the box anywhere, preserving the zero set on occupations.
If $m_i\le2d$ and $M=\sum_i m_i\le4d-1$, a placement fits in $H_d$.
Indeed for a box center $c$ the left side of the hexagon inequality
is at most
$$
 |2c_i-c_j-c_\ell|+(M+m_i)/2 .
$$
Choose $c_i=0$ for even sides and $1/2$ for odd. When $M\le4d-2$
there is at least one unit of slack. At $M=4d-1$ either all sides
are odd or just one is odd. In the latter case the odd side is at
most $2d-1$, with one unit of slack, and the even sides need only
half a unit.

For $k\le4d-1$, first isolate each occupation with all counts at
most $2d$ by the Vandermonde product in §1. For the remaining
corners proceed in increasing order of the largest count $a>2d$.
Write the target as $(a,b,c)$ in the appropriate order. Use factors
killing the first count at $0,\ldots,k-a$, the second below $b$
and the third below $c$. A remaining occupation with its largest
count elsewhere is killed by the first condition. If its largest
count is in the first coordinate and at least $a$, the other two
tests force the target. Earlier isolated occupations can be
subtracted. The side lengths are $(k-a+1,b,c)$ of sum
$2(k-a)+1\le4d-1$, all at most $2d$. This proves full span.

At $k=4d$ the hexagon has **exactly three** independent missing
directions. To see the upper bound on the deficiency, do the
central occupations first. For the full product, even sides can
all be centered at zero. If two sides are odd, center both at
$1/2$ unless the even one is $2d$. When the even side is $2d$,
center the odd ones at opposite half units. This works unless an
odd side is $2d-1$, leaving just the six permutations of
$(2d,2d-1,1)$. For each choice of the coordinate carrying one, the
product with side lengths $(2d-1,2d-1,1)$ and all factors starting
at zero retains both exceptional occupations and only one other
occupation $(2d-1,2d-1,2)$ already handled. Thus there is at most
one free coefficient per pair in a dependence. The same corner
argument as before determines all other coefficients from these,
since $a>2d$ gives $2(k-a)+1\le4d-1$.

For the three actual dependencies use the cyclic variants of
$$
 F_X=\left(Y+Z-(q^d+q^{-d})X\right)
       \prod_{h=1-2d}^{2d-1}(Y-q^h Z).
$$
On $H_d$ the difference $e_1-e_2$ is at most $2d$ in absolute
value. Equality forces $e_0$ to be the midpoint, so $F_X$ vanishes.
The variants are independent. A gap $2d$ between the two indicated
exponents with the third strictly between them but away from their
midpoint gives just that variant nonzero. Here
$q^d+q^{-d}\ne0$ since $q$ has infinite order.

### Additional samples and the one remaining relation

The following triples isolate the indicated polynomial in exactly
this way. For shift one the table **includes** the translation
$+\mathbf e_2$ bringing its hexagon back to $H_d$. The turn
counts refer to the first and second words respectively.

| Shift | Polynomial | Exponents | Turns |
|---:|---|---|---|
| 0 | $F_Y$ | $(d+1,0,1-d)$ | $(3,0)$ |
| 0 | $F_Z$ | $(d+1,1-d,0)$ | $(3,0)$ |
| 1 | $F_X$ | $(0,-d-1,d-1)$ | $(1,2)$ |
| 1 | $F_Y$ | $(d+1,0,1-d)$ | $(2,0)$ |
| 1 | $F_Z$ | $(d,-d,1)$ | $(2,0)$ |

Subtract the translation and use the positive and negative parts
in the two allowed mark sets to check the table. Thus both
nonzero shifts have full rank. For shift zero, $F_X$ still
vanishes on every pair. At $t=0$, marks on indices one or two
cost three turns, so $|e_1-e_2|\le2(d-1)$. At $t=1$ the two
one-turn words only visit zero and one, yielding a bound $d+1$.
If either word uses at least four turns the bound is at most
$(d+1)+(d-2)$. At $t=2$ the hexagon argument applies.
Hence the diagonal deficiency is exactly one. Multiplying a
vanishing polynomial by any monomial preserves vanishing, proving
failure of full span for every larger $k$.

### Why one missing direction is harmless

At $k=4d$ quotient compressed matrices by the scalar matrices.
By the one-dimensional diagonal dependency, the images of the
diagonal sector compressions are a common matrix class times
the coefficients of $F_X$. In particular $Y^k$ and $Z^k$ both
have nonzero coefficients. If that class were nonzero both
monochromatic strings would carry nonzero encoding rows. Yet
a shifted sector maps one of these strings to the other. Its
compression is a nonzero outer product of the two rows, of
rank one. This cannot be scalar for logical dimension at least
two. The shifted test is available by the preceding full rank
argument. Dimension one always satisfies scalar compression.
Thus the two correction criteria agree at this first deficiency.

At every $k\ge4d+1$ use the real coefficients of
$X^{k-4d}F_X$. Reality follows by pairing opposite exponents in
the product. They sum to zero at $(1,1,1)$ and there are no
monochromatic terms. Select one string for each nonzero term,
with all selected strings in different cyclic orbits. This is
possible since each nonmonochromatic occupation has at least
$k$ strings, and a cyclic class of occupations has at most
three members. For balanced counts only one string is needed.
Encode two columns on the respective positive and negative terms
with amplitudes proportional to the square roots of the absolute
coefficients. The normalizations agree. All nonzero shifts have
zero compression and the diagonal overlaps agree on the short
list by polynomial vanishing. An exact occupation projection
distinguishes the two columns, so unrestricted correction fails.

### The small caps

For $L=2,3$ enumerate $T_t$ as above. After subtracting $e_2$ from
the three entries, the row lengths at consecutive fixed $e_1-e_2$
for shift zero and fixed $e_0-e_2$ for shift one are

| $L$ | Shift zero | Shift one |
|---:|---|---|
| 2 | $2,5,2$ | $4,4,1$ |
| 3 | $4,5,7,5,4$ | $4,6,6,7,4,1$ |

On each such line the other coordinate takes distinct values.
Remove lines in descending length. A degree $r$ polynomial
vanishing at more than $r$ points on a line contains its linear
factor, reducing the remaining degree. This proves both full
span claims and shift one's full rank at $L=3,k=5$. There the
only diagonal relation is $\prod_{h=-2}^2(Y-q^h Z)$, by removing
all five lines. The monochromatic argument applies and multiplication
by a positive power of $X$ gives the counterexamples above five.

At $L=2$ normalize $Z=1$. Every diagonal sample has $X=1$, $Y=1$
or $(X,Y)=(q,q^{-1}),(q^{-1},q)$. Thus
$(X-Z)(Y-Z)(X+Y-(q+q^{-1})Z)$ vanishes.
Multiply by $X^{k-3}$ and use the two-column construction for every
$k\ge3$. There is at most one monochromatic term, so the selection
of disjoint cyclic orbits still works. At $L=1$ the
relation $Y-Z$ already works. For $k\ge2$ multiply by $X^{k-1}$.
The two occupations admit distinct cyclic orbits also at $k=2$.
For one slot the short diagonal tests isolate site zero. A code
of dimension at least two must avoid it, leaving at most the
plane of the two other sites. The cyclic shift compresses to
rank one on that plane. Finally $L=0$ tests only the identity,
so any two strings in different sectors give a counterexample.

## 4. Further tests

The pair threshold does not determine the least length of the
**forward** spanning family. Nor does it give a stability constant
for noisy overlaps. Vandermonde factors can become small as the
center powers nearly return. A separate operational question is
the first length at which the *maximum dimension* reaches its final
value. The two-column counterexamples certify a change in the set
of codes, without proving a larger capacity.
