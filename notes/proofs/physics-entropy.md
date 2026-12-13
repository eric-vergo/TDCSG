# What entanglement measures on an orbit window

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Each directed edge crossing a point cut contributes **one ebit**, the
entanglement of one maximally entangled pair of bits. On an infinite
orbit the vertical cut of the depth-$m$ word ball gives at least
$\lfloor m/(4n)\rfloor$ ebits. Which cut we take matters. The cut by
membership in the rotating disk always gives zero.

## From the coefficient matrix to the spectrum

Use the [orbit tensor](../orbit-tensors.md) with incoming and outgoing
ports at each point and zero ports outside the window. Write $M$ for its
matrix across disjoint sides $A,B$. Count $a,b$ directed edges wholly
inside each respective side, and $c$ directed edges between the sides
in either direction. These counts include loops in $a,b$ and both
directions of a two-cycle in $c$ when it straddles the cut.

For each of the $2^c$ crossing assignments, exactly $2^a$ valid rows
realize it. The remaining choices are precisely the bits emitted on
edges inside $A$. The incoming ports read those bits from their unique
predecessors or read crossing bits or boundary zeros. The same argument
gives $2^b$ columns. After reordering rows and columns, the matrix has
$2^c$ disjoint all-ones blocks of size $2^a\times2^b$ and zeros elsewhere.
Thus the uniform state has squared norm $2^{a+b+c}$ before normalization.

[Entropy.lean](../../TDCSG/Physics/Entropy.lean) proves the counts and
works directly with the left reduced state
$\rho=MM^*/\operatorname{tr}(MM^*)$. It proves

$$
\rho^*=\rho,\qquad \operatorname{tr}\rho=1,\qquad
\rho^2=2^{-c}\rho,\qquad \operatorname{rank}\rho=2^c.
$$

The image is precisely the eigenspace of weight $2^{-c}$. The remaining
weights are zero. Consequently $\operatorname{tr}(\rho^2)=2^{-c}$ and
the Rényi entropy of order two, $-\log_2\operatorname{tr}(\rho^2)$,
equals $c$. This includes empty sides. The flat spectrum gives the same
von Neumann entropy by summing $-p\log_2 p$ over nonzero weights. Lean
evaluates the Rényi-2 formula.

## Reconstruction with point labels

For a fixed window let $S(T)$ be the entropy separating the labels in
$T$ from the rest. For distinct labels $i,j$ the number of directed wires
between them, counting either direction, is

$$
m_{ij}=\frac{S(\{i\})+S(\{j\})-S(\{i,j\})}{2}.
$$

An edge to a third point cancels in the numerator. Each wire joining the
two selected labels contributes twice. Conversely, summing $m_{ij}$ over
$i$ on the first side and $j$ on the second gives the entropy. Thus the
full labelled data determine exactly the undirected multiplicities
between distinct points. Loops make no contribution, and reversal of
every wire preserves every entropy. Moving the labels while preserving
multiplicities and cut membership also preserves entropy. A cut selected
by spatial position can change membership under such a move.
[EntropyGeometry.lean](../../TDCSG/Physics/EntropyGeometry.lean)

## Word balls and disk cuts

For the left generator at equal order $n$ and radius $r$, separate
$\operatorname{Re}z\le -1$ from $\operatorname{Re}z>-1$. The
[word-ball rank bound](../../TDCSG/CriticalRadius/OrbitRankGrowth.lean)
and the spectrum above give the lower bound on every infinite orbit.
Unbounded entropy on these balls is equivalent to infinitude of the
seed's orbit. If the order admits an infinite group at some radius,
there exists such a seed precisely for $r\ge r_c(n)$. Below the threshold
the finite group order bounds every cut entropy for every seed, since
each crossing uses a distinct source in the orbit.

For a disk $D$ and a transport $g$, test whether $gx\in D$. This gives
the same entropy as testing $D$ on the moved window with wires
$gfg^{-1}$. Whenever the test is invariant under $f$, no wire crosses.
In particular the left rotation preserves left-disk membership. At
$n=2,r=1$ it swaps $0$ and $-2$ in one orbit. Only $0$ lies in the right
disk, so the right-disk cut on these two points gives two ebits.
[EntropyOrbit.lean](../../TDCSG/Physics/EntropyOrbit.lean)
