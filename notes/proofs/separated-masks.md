# Shared affine cuts on separated crossing copies

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

For every copy count $n$, each closed fivefold disk orbit at the necklace
radius contains $4n$ distinct sites where varying one oriented affine
cut shared across copies realizes exactly $n+1$ words from the
crossing menu. The words put
ones in a prefix of the ordered copies and zeros in the rest. Over this
menu the sharp simultaneous fraction for one summand of the fixed
expansion is $4^{-\lceil n/2\rceil}$. The full labelled rank profile
also determines the summand word. [Lean geometry](../../TDCSG/Tensor/SeparatedMasks.lean)
[Lean rank calculations](../../TDCSG/Tensor/SeparatedMasksRank.lean)

## Geometry of the menu

Each copy uses the four labels of the crossing tensor. In both local cuts
the first row has the same included site and the same excluded site.
The second row switches which site is included. Label the copies by
$j=1,\ldots,n$. Before scaling, put the first-row sites at
$\pm(0,j)$ with the positive site included. Put the second-row sites
at $\pm(j,-j^2)$ with the positive site included for letter one.
All points are distinct. The line through the origin with normal
$(k+\tfrac12,1)$ realizes the prefix of length $k$, since its
projection on the positive second-row site has the sign of
$k+\tfrac12-j$. Every site has strict clearance from each witnessing
line.

For necessity let $A_i$ be the difference of the included and excluded
first-row sites and $D_i$ the difference of the second-row sites oriented
toward letter one. Write $L$ for the linear part of any candidate affine
cut. The offset cancels in each difference. An attained word forces
$L(A_i)>0$ and forces $L(D_i)$ to have the strict sign prescribed by its
letter. If $i<j$, the identity
$$
  \det(D_i,A_i)L(D_j)
    =\det(D_j,A_i)L(D_i)+\det(D_i,D_j)L(A_i)
$$
rules out $L(D_i)<0<L(D_j)$. The first two determinants are positive
and the third is negative. This argument applies even when the cut
passes through an excluded site. Cover's homogeneous dichotomy count
uses sign regions of normals in general position. Here the determinant
identity enforces the particular order of the signs under the first-row
constraints. [Cover, §II](https://www-isl.stanford.edu/people/cover/papers/paper2.pdf)

Scaling by $1/(2(n+1)^2)$ puts the template in the unit ball. Distinctness,
the required determinant signs and the strict witness inequalities
persist on an open neighborhood of the tuple. The tuple lies in the
closed disk union since the left center is at distance one from the
origin and the fivefold necklace radius exceeds two. At that radius
every orbit in the union is dense. The configuration approximation theorem
uses product closure to select one orbit point per site in the open
neighborhood. The resulting injective placement exists for every seed in
the union. [Fivefold density](../../TDCSG/Supercritical/FiveEndpoint.lean)

## Recovery and rank readout

On a prefix mask $p_k$ the target rank is $4^n$ and the rank of
term $w$ is $4^{d(w,p_k)}$, with $d$ the Hamming mismatch count.
The two endpoint counts sum to $n$, so one is at most
$\lfloor n/2\rfloor$. The alternating word starting with zero has
count $\lfloor n/2\rfloor+(k\bmod 2)$ at every prefix length and
attains the bound. The normalized factor is $1$ for even $n$ and
$1/2$ for odd $n$, using all $2^n$ terms.
[Product flattenings](../../TDCSG/Tensor/CrossingPowerRank.lean)
[Van Loan, §1](https://doi.org/10.1016/S0377-0427(00)00393-9)

Increasing the prefix length by one changes exactly one letter of the
cut. The mismatch count jumps by $+1$ for a zero at that position in the
summand word and $-1$ for a one. The corresponding rank increases by a
factor four or decreases by the same factor. For two copies the words
$10$ and $01$ both have rank four at the repeated cuts. At the middle
prefix their ranks are one and sixteen. The shared prefix menu therefore
distinguishes more words even though its optimal recovery factor agrees
with the endpoint-only result. [Downstream examples and axiom checks](../../scripts/tensor/SeparatedMasks.lean)

The site and copy labels are supplied to the observer, and the two bit
registers in each copy are prepared independently in the tensor model.
The disk orbit supplies the sites. The sharpness and inverse statements
concern the specified expansion and the two-choice crossing masks,
with the prefix length supplied for each rank. The behavior of other
affine cut patterns and of independent local side reversals is open here.

    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build +TDCSG.Tensor
    env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false -DwarningAsError=true scripts/tensor/SeparatedMasks.lean
