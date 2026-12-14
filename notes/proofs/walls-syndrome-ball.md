# When a disk of point labels corrects every disk word

Eric Vergo and OpenAI GPT-6.3 Astra

Let $m,n$ be admissible orders and $r>0$. For a set $A$ of point labels
in the two closed disks, require
$$
g(x)=h(y)\quad\Longleftrightarrow\quad x=y\text{ and }g(z)=h(z)
$$
for all group elements $g,h$ and $x,y,z\in A$. The following three
conditions are equivalent.

1. The radius is strictly below the union threshold $T(m,n)$.
2. Such a set exists as an open ball in the union of the open disks.
3. Such a set exists as a measurable subset of the closed union with
   positive planar area.

Here $m,n\ge3$ and their least common multiple is either five or at
least seven. The orders may differ. The radius $T(m,n)$ is the first
radius where every orbit in the closed union is infinite. The
[threshold theorem](../../TDCSG/Supercritical/Thresholds.lean#L147)
includes the endpoint and gives the same condition on the open union.

## Point labels and the error condition

Each point labels one orthogonal basis state. A disk word permutes
these labels. The **syndrome** records which words give the same image
of a reference point. The displayed condition says that images of
distinct logical labels never coincide, and that the syndrome does
not reveal which logical label was sent.

The [equivalence with Knill–Laflamme](../../TDCSG/Walls/SyndromeBall.lean#L43)
uses the whole set $A$ as the logical alphabet. For each finite family
of words the pairwise error matrices on these labels are scalar
multiples of the identity. Conversely, it suffices to apply those
equations to the family consisting of $g$ and $h$ with reference label
$z$. The set $A$ is fixed across all choices of error family. Area
measures the size of this collection of point labels in the plane.
The code uses the point basis, with its counting-measure inner product.

## Below the threshold

The [local result](../../TDCSG/Walls/SyndromeBall.lean#L267) works for
any two nonzero orders. Every open neighborhood of a point with finite
orbit contains a ball satisfying the collision condition. The proof
uses two finite orbits.

1. By [stability](../../TDCSG/Supercritical/Stability.lean#L101) the
   finite-orbit points form an open set. Intersect it with the chosen
   neighborhood. Within this intersection choose $q$ whose entire orbit
   misses both boundary circles. Such a point exists because the group
   is countable, its words [preserve area](../../TDCSG/Walls/MeasureTransport.lean#L64),
   and the circles have area zero. Countability follows by embedding
   the mixed-order group in the equal-order group at the least common
   multiple.
2. Choose a ball $B(q,\delta)$ inside that open intersection. Shrink it
   so every orbit point of $q$ has distance greater than $\delta$ from
   each circle, and distinct points of the orbit have distance greater
   than $2\delta$ from one another. Each letter acts uniformly on each
   such ball around an orbit point. Induction through products and
   inverses gives a single formula on $B(q,\delta)$ for every word,
   $g(x)=g(q)+u_g(x-q)$ with $|u_g|=1$.
3. Choose $t\ne q$ in the ball. If $g(t)=h(t)$, the distance between
   $g(q)$ and $h(q)$ is less than $2\delta$. Hence $g(q)=h(q)$.
   Subtracting the two affine formulas at $t$ now gives $u_g=u_h$.
   Thus agreement at $t$ forces agreement on the entire ball.
4. The orbit of $t$ is also finite. Choose $\varepsilon>0$ so that
   $B(t,\varepsilon)$ stays inside the first ball, with distinct images
   of $t$ separated by more than $2\varepsilon$. Any collision between
   images of the smaller ball forces agreement at $t$, hence agreement
   throughout the ball. Injectivity gives equality of the original
   labels.

For $0<r<T(m,n)$ the open union is nonempty and has a finite-orbit
point. The local result therefore supplies the required ball.

## At and above the threshold

Fix $p\in A$ where $A$ is measurable with positive area. If $g(p)\ne h(p)$,
the collision condition forces $g(A)$ and $h(A)$ to be disjoint.
An infinite orbit of $p$ would give countably many pairwise disjoint
copies of the same positive area inside the bounded invariant union.
This contradicts finite area. Thus
[every point of the code has finite orbit](../../TDCSG/Walls/SyndromeBall.lean#L70),
which excludes all radii at or above the threshold.

The [ball](../../TDCSG/Walls/SyndromeBall.lean#L311) and
[positive-area](../../TDCSG/Walls/SyndromeBall.lean#L329) criteria
follow since a nonempty open ball has positive area. This obstruction
leaves open the possibility of a zero-area code with infinitely many
logical labels.
