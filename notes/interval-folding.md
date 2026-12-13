# Directed folds and rigidity of critical interval quotients

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean, under the hypotheses of
[Finite quotients and pruning for critical line walks](interval-pruning.md).
In particular the radius is assumed transcendental and the boundary
condition holds. The results below concern the resulting finite
quotients. The directed path substitutions on either side determine
all the marked endpoints up to translation in each connected component,
given the marked initial diagram and its periods. A further consequence
is that **neither sequence of substitutions can be eventually periodic**.

## Quotients and the two directed graphs

Write $x$ for the outward endpoint vector. For small $u>0$ let $Q(u)$
be the metric graph obtained from the large diagram at
$x-u\mathbf1$ by identifying finite occurrence classes and suppressing
bivalent vertices. Use $u$ outside the rational span of the entries of
$x$ and the real algebraic numbers. We recall the
[quotient and projection properties](interval-pruning.md#directed-paths-between-splits).

* Edges are directed by increasing coordinate. A right mark is a split,
  with one incoming and two outgoing edges. A left mark is a merge,
  with the opposite degrees. There are $m$ of each kind and the total
  length is $2mu$.
* Signed lengths around closed walks are algebraic. A directed path
  from a split $i$ to a split $k$ has length $x_k-x_i+\alpha$ with
  $\alpha$ algebraic. A directed path from a merge $v$ to a split $k$
  has length $x_k+x_v-2u+\alpha$. At fixed $u$ the combinatorics and
  these algebraic offsets persist for nearby endpoint vectors.
* For $0<v<u$ put $t=u-v$. Each copy of the old large diagram
  translated by $\lambda\in[-t,t]$ maps to the new diagram. It induces
  a map on quotients preserving directed paths and their lengths.
  In particular the $+t$ map preserves split marks and their two
  distinct outgoing germs. The $-t$ map preserves merge marks and
  their two distinct incoming germs. Maps with the same extreme
  sign compose under successive expansions.

Each component of $Q(u)$ is strongly connected for sufficiently
small $u$. Indeed, before bivalent vertices are suppressed, put
on each open edge the size of its finite class. These positive
integers tend uniformly to infinity by the
[finite-shape gap](boundary-branches.md#the-coefficient-of-one-endpoint)
with arbitrarily large fixed cutoff. At each cut the imbalance of
incoming and outgoing sums has magnitude at most $M+1$, where $M$
bounds small classes. This follows by deleting the endpoint at
the cut, which leaves two large pieces or one large piece and at
most one small piece. There are at most as many cuts as original
endpoints. A nonempty cut with all crossing edges directed one
way would have unbounded imbalance, impossible by summation.
The vertices reachable from any one vertex therefore exhaust its
component. In particular every edge lies on a directed circuit.

There are no directed circuits consisting entirely of splits or
entirely of merges, by the class-size argument in the linked proof.
Make the **right graph** $S(u)$ on the splits. From each split
start along either outgoing edge and follow the unique exits of
merges until the next split. Call each resulting path an arrow,
with its full length. This is the combinatorial graph obtained by
contracting the edges leaving merges. Those edges form a forest
with one split in each tree, since each merge has a unique outgoing
edge and there is no circuit of merges. The contraction preserves
the fundamental group. A homotopy inverse takes each arrow along
its full path. In the reversed orientation do the same on the
merges to obtain the **left graph** $T(u)$. Both graphs have two
outgoing arrows at each vertex, hence $2m$ arrows each. Every
arrow lies on a directed circuit by strong connectivity of $Q(u)$.

Projection by $+t$ sends each right arrow to a directed path between
splits in $Q(v)$, hence to a nonempty word of right arrows there.
The two words starting at each split begin with distinct arrows.
The analogous left words use $-t$. Let $A_{uv},B_{uv}$ be the
two matrices counting the letters of the words, with rows indexed
by old arrows. If $r_u,\ell_u$ are the right and left length
columns then
$$
                 r_u=A_{uv}r_v,\qquad \ell_u=B_{uv}\ell_v. \tag{1}
$$
All this works component by component.

## Changes at a collision

We give the local evolution, including why the word maps induce
isomorphisms on fundamental groups. Between any two fixed parameters
as above there is a uniform finite class bound by inclusion in the
larger windows. Only finitely many translated endpoint comparisons
are needed to compute the class diagrams throughout. The same-side
comparisons are fixed, and a change in the others can occur at only
finitely many parameters. We can also use intermediate parameters
at which the finite comparisons between distinct endpoints are strict.

Here is the metric update when expanding by $t$. By
[thickening](interval-pruning.md#thickening-the-quotient) the new
quotient consists of classes of $(q,\lambda)$ with $q\in Q(u)$
and $-t\le\lambda\le t$. Moving forward on an edge by $h$ and
decreasing $\lambda$ by $h$ represents the same class. At every
node this gives an interval $[-t,t]$ directed by increasing
$\lambda$. An edge of length $d>2t$ leaves a segment of length
$d-2t$ joining the upper end of its source interval to the lower
end of its target interval. For $d<2t$ it identifies the final
$2t-d$ of the source with the initial $2t-d$ of the target.
These lengths are in the quotient metric since the coordinate
along a lifted label is the old coordinate plus $\lambda$.

For a sufficiently small step with $2t$ less than every edge length,
suppressing bivalent vertices changes each edge length by
$(\sigma_{\rm target}-\sigma_{\rm source})t$, where $\sigma$ is
$1$ on splits and $-1$ on merges. Thus only an edge from a split
to a merge can shrink to zero. These formulas continue up to
the first zero. Indeed on any interval before such a zero the
minimum length has a positive lower bound on compact subintervals,
so one can advance in small steps, regardless of changes involving
only suppressed vertices.

Edges reaching zero together have disjoint ends. Two sharing a
single end would give equal lengths to distinct endpoints on the
same side up to an algebraic offset, excluded at $x$. Two parallel
ones of equal length would give a two-edge cycle in the
[critical thickening forest](interval-pruning.md#thickening-the-quotient),
since all edge lengths there are less than $2u$. Take a step across
a zero so small that the other edges are longer than $2t$.
The identification formula gives the following change on an edge
$e:s\to p$, with $s$ a split and $p$ a merge.

* The incoming edge of $s$ and the other incoming edge of $p$ now
  enter $p$. The other exit of $s$ and the exit of $p$ now leave $s$.
* The middle segment is directed from $p$ to $s$ and has length
  $2t-|e|$.

Here an edge incident twice to this neighborhood keeps both of its
updated ends. Contracting the middle edge before and after the
change gives the same graph. The two extreme projection maps induce
that identification up to homotopy. This can also be seen by
contracting the node intervals joined by the overlap in the metric
update. Each such union is a tree, and each surviving edge is traced
once between these trees. Thus projection induces an isomorphism on
fundamental groups. The same conclusion holds on the right and
left graphs by the tree contractions defining them.

In the right graph let $a$ be the arrow leaving $s$ along $e$.
Among the other arrows let $D$ consist of those passing through
$p$ via its other incoming edge. These arrows previously shared
the continuation from $p$ to the next split with $a$. Now each
of them ends at $s$, and $a$ continues from $s$ along the former
exit of $p$. Identifying arrows by their starting germs, the
substitution for the old paths in the new ones is
$$
       b\longmapsto ba\quad(b\in D),\qquad
       b\longmapsto b\quad(b\notin D). \tag{2}
$$
It follows by tracing the $+t$ copy across the overlap. In
particular the affected arrows shorten by the length of $a$.
For the left graph use the reversed picture. Simultaneous
changes can be factored in either order as combinatorial changes.
Indeed the incident ends are disjoint, so the same local
replacements of through paths apply at each neighborhood.
The intermediate graphs have no new circuit consisting of merges
only or splits only, since the new exit of the changed merge leads
to the changed split, whose new entrance comes from that merge.
Thus the intermediate arrow decompositions are defined. Formula
(2) shows that both matrices in (1) are integral and unimodular
up to relabeling.

## A finite normal form and indefinite shortening

There is an alternative to processing the collisions in their
geometric order. Fix a smaller parameter $v$. Use the projected
right arrows as words on $S(v)$, with their initial endpoints
still marked in the current graph on the splits. If two words
end at the same split and one is a proper suffix of the other,
remove that suffix from the longer word and redirect its arrow
to the start of the shorter one. Keep all other words. Any
sequence of these operations, continued until none is possible,
**ends at exactly the arrows of $S(v)$**. Thus every order gives
the same final factorization of the old arrows as paths there.

Each operation preserves the two distinct first letters at each
source and gives a graph map from the old graph to the new one
of the form (2) with just one affected arrow. It is a homotopy
equivalence, since in the inverse one can follow the old longer
arrow and then the inverse of the shorter arrow. This works also
for loops. The resulting word map to $S(v)$ therefore still
induces a surjection on fundamental groups. Total word length
decreases at every step.

At termination, subdivide the words into letters, initially
using separate internal vertices for different words. At each
target identify all identical terminal subwords ending there,
matching each suffix letter for letter. This does not identify
any original source with an interior vertex, since no whole
word is a proper suffix of another. Equal whole words would
have the same source and first letter, also impossible for
distinct arrows. The resulting map into $S(v)$ is an immersion,
meaning it is injective on incident edge germs at each vertex.
At old vertices outgoing letters are distinct and equal incoming
letters have been identified. At interior vertices there is
one outgoing letter and distinct incoming letters by the same
suffix construction. No vertex has undirected degree one. The
map still induces a surjection on fundamental groups since the
original word map factors through it.

Such an immersion is an isomorphism here. In a connected component
two vertices with the same image would be joined by a reduced
path mapping to a reduced loop. Surjectivity supplies a loop at
the first vertex with the same reduced image. Uniqueness of
lifting a reduced word from a fixed start forces the vertices
to coincide. Every base edge lies on a directed circuit and
thus on a reduced loop, which lifts by surjectivity once its
base vertex is in the image. All base vertices are already in
the image since the splits retain their marks. This proves the
isomorphism. In particular there are no interior vertices left,
as the original split vertices already account for all vertices
of $S(v)$. All terminal words have one letter, as claimed.

This permits indefinite shortening by successively using targets
$v$ decreasing to zero. Each target yields its own finite normal
form. An operation justified at one target remains valid at
all smaller targets by composition of the substitutions. There
must be infinitely many operations since all final arrow lengths
are bounded by $|Q(v)|=2mv$ and are strictly positive. The same
proof applies on the left. This gives an infinite sequence with
a test on **words**. The order of the two lengths alone does
not enter the test.

## Pairing the two substitutions

Identify a left arrow also with its path read in the original
orientation, from a merge to the next merge. This convention
preserves its length and makes signs of periods agree. Reversing
the order in the left substitution words does not affect their
count matrices. Let $P_u$ have rows indexed by left arrows and
columns by right arrows. For a right arrow count each arrival at
a merge on the path, recording the left arrow determined by its
last edge into that merge. This gives the corresponding column
of $P_u$. Its entries are zeros and ones, since no merge can
repeat on a right arrow. Define $J_u$ in the reverse direction
by recording departures from splits on a left arrow.

On circulations these are inverse maps between the right and
left graphs. Indeed extend a right circulation to $Q(u)$ by
using the full arrow paths. Its values on the edges leaving
splits give the original circulation, and these values determine
the others by conservation at merges and absence of merge-only
circuits. Its values on the edges entering merges give $P_u$
applied to that circulation. The reversed argument gives $J_u$.
For a signed integral right circulation $z$ we therefore have
$$
 P_v A_{uv}^{\mathsf T} z=B_{uv}^{\mathsf T} P_u z,
 \qquad r_u^{\mathsf T} z=\ell_u^{\mathsf T}P_u z. \tag{3}
$$
The first follows from homotopy of the two projections, using
the intermediate $\lambda$ copies, and the second by summing
lengths against the same circulation in $Q(u)$. On a graph the
integral circulations are the first homology group, since there
are no two-dimensional cells.

There is an exact correction to (3) for arbitrary arrow counts.
Let $\partial$ take each right arrow to its target minus its
source, and let $D_i$ be the directed path from the last merge
before split $i$ to $i$, using the unique entrances to splits
in reverse to find it. Write $\Delta_i=|D_i|$. There is a
nonnegative integral matrix $K$ with one column per split such
that
$$
        P_v A_{uv}^{\mathsf T}=B_{uv}^{\mathsf T}P_u+K\partial .
                                                               \tag{4}
$$
To construct its column at $i$, follow the $-t$ projection of
$D_i$ and then the path at $i$ with $\lambda$ increasing from
$-t$ to $t$. This path from a merge to the split $i$ has length
$\Delta_i+2t$. Count its arrivals at merges as for $P_v$, ignoring
the final incomplete passage to the split.

Indeed for an old right arrow $a:i\to k$, follow $D_i$ and $a$.
This is the sequence of complete left paths recorded in $P_u a$,
then $D_k$, where $a$ also denotes the unit count vector.
Projecting this concatenation at $-t$ and appending the change
of copy at $k$ gives the same directed path as changing copy at
$i$ just after projecting $D_i$ and then projecting $a$ at $+t$.
For a directed segment this equality follows by sliding along
the segment and decreasing $\lambda$ by the same distance.
Equivalently in the segment times $[-t,t]$ the class depends
only on arclength plus $\lambda$. Subdivide at nodes to get the
path assertion. Counting merge arrivals gives
$B_{uv}^{\mathsf T}P_u a+K_k=K_i+P_v A_{uv}^{\mathsf T}a$,
proving (4).

## Divergence of every column sum

Fix $u$ sufficiently small. As $v$ decreases to zero the minimum
column sum of $A_{uv}$ tends to infinity, and likewise for $B_{uv}$.

For the right graph use the copy translated by $+t$. On an
expanded large interval at $v$ the copy misses only the lower
collar of length $2t$. Take $u$ so small that an occurrence joining
two points in these collars necessarily aligns their lower ends
exactly. To see this, use the finite list of differences between
the lower ends at the critical diagram after applying each shift.
These differences are unchanged by uniform erosion. Take $2u$
smaller than every nonzero absolute difference. On an edge
within the collars the distance from the lower end is thus
preserved. Each connected component restricted to the collars
has at most one vertex per diagram interval.

The degree and the number of diagram intervals are bounded.
Consequently each finite class with $n$ vertices contains at
least $(n-C)/(1+C D)$ vertices of the translated copy, with
$C$ the number of intervals and $D$ a degree bound. Indeed
every connected piece outside the copy has at most $C$ vertices,
and unless it is the whole class it touches some vertex in the
copy. The sizes $n$ tend uniformly to infinity. Classes at the
fixed old parameter have bounded sizes. Hence every point of
$Q(v)$ has a number of preimages tending uniformly to infinity
under the $+t$ projection from $Q(u)$.

Every open edge of $Q(u)$ occurs in at least one right arrow by
strong connectivity. For any right arrow of $S(v)$ choose a
point in the interior of its first edge avoiding the images of
old nodes. Each preimage in the old quotient supplies at least
one traversal of this new arrow by an old right arrow. A single
traversal cannot account for two preimages since it passes the
chosen point only once. This proves the column sum bound. Use
the upper collars and the $-t$ projection for the left bound.

## Length systems and periods

Take a sequence $u_0>u_1>\cdots$ tending to zero and use the
substitutions between successive quotients. A coherent nonnegative
right length system consists of columns $z_n\ge0$ satisfying
$z_n=A_{u_n u_{n+1}} z_{n+1}$. Let $W_S$ be the real span of the
initial columns of all these systems. Use $W_T$ for the analogous
left space. Every such system, including signed linear combinations,
tends to zero. For nonnegative columns the sum of the entries of
$z_0=A_{u_0 u_n}z_n$ bounds the sum of the entries of $z_n$
multiplied by the minimum column sum. Use the preceding result,
then take linear combinations.

A length column has periods given by evaluation on integral
circulations. The period map is injective on $W_S$. More generally
it is injective on the space
$$
 E_S=\{z\mid A_{u_0 u_n}^{-1}z\longrightarrow0\}.
$$
Indeed zero periods make a column the differences of vertex
potentials along arrows, by integration along paths from a base
vertex in each component. Transport to any later graph keeps
the same potentials on the marked vertices, since the old paths
are subdivided without changing their endpoints. This transported
column is exactly the inverse matrix image by unimodularity.
With finitely many potentials, all differences tending to zero
implies that eventually all differences on arrows vanish. Hence
the original column is zero. The same holds on the left.

After identifying circulations by $P_{u_0}$, the two cones of
coherent nonnegative length systems have exactly the same periods.
In particular the period identifications give a linear isomorphism
between $W_S$ and $W_T$ carrying one cone onto the other.

For the proof take a nonnegative right system $z_n$. At level
$n$ assign the left lengths $J_{u_n}^{\mathsf T}z_n$, then
transport back to each earlier level by the left substitutions.
They are nonnegative and have the prescribed periods at each
such level, by (3). At a fixed earlier level every left arrow
lies in a directed circuit, so its assigned length is bounded
by the prescribed period on that circuit. A diagonal subsequence
gives a coherent nonnegative left system with those periods.
The inverse construction uses $P_{u_n}^{\mathsf T}$, and uniqueness
in both directions follows from the period injection.

In particular the kernels of the two actual period maps on
integral circulations match under $P_{u_n}$ and are carried
isomorphically by the transpose substitutions. The period
injection for arbitrary coherent lengths does not say that
every other length system vanishes on this same kernel.

## Recovering the opposite endpoints

The right substitution words and the algebraic periods of the
initial marked quotient recover the relative positions of all
marks in each connected component, given the initial combinatorics
and algebraic path offsets. First the periods determine the
initial right lengths uniquely by the injection on $E_S$.
The subsequent right lengths follow by inversion. This already
determines all differences among right positions in each
component from the path formulas and connectivity.

Fix a merge $p$ of $Q(u_0)$. Follow its unique continuation to
the next split $k$, a path of length $d$. Use the two incoming
edges of $p$ to obtain two directed paths ending with this
common segment, starting at splits, and each reaching $p$
after length greater than $2u_0$. Extend backward as necessary
using directed circuits by strong connectivity. The paths
are words of right arrows. Write $C_n$ for the length of the
longest common terminal word of their two images at level $n$,
using right lengths there.

The common terminal segment in $Q(u_n)$ has length exactly
$$
                      d+2(u_0-u_n).
$$
Indeed expand by $t=u_0-u_n$. The last $2t$ before $p$ in
each $+t$ projection follows the common path at $p$ with
$\lambda$ increasing from $-t$ to $t$, by the same sliding
identity as for (4). Immediately before it the incoming germs
are the two images at $-t$ and are distinct. This uses the
chosen length bound on both prefixes. The segment starts at a
merge and ends at the split $k$. Reading only whole right arrows
misses at most the initial part from that merge to the next split.
Its length is at most $|Q(u_n)|$, since there is no circuit of
merges only. Thus
$$
  0\le d+2(u_0-u_n)-C_n\le 2mu_n,
  \qquad
  \lim_n C_n=d+2u_0=x_k+x_p+\alpha. \tag{5}
$$
Here $\alpha$ is the algebraic offset for the original common
segment. This determines the left position relative to the
right positions. The remaining freedom is a common horizontal
translation in each component, adding a constant on the right
and subtracting it on the left. In particular the same marked
right directive sequence on a common cofinal set of levels,
with the same algebraic offsets and periods, cannot realize
two distinct such relative configurations.

## An algebraicity test

If $W_S$ or $E_S$ has a basis with real algebraic entries, then
the actual right lengths are algebraic. Indeed in that basis
the period equations have algebraic coefficients and algebraic
right side, and the actual solution is unique by injectivity.
The same argument holds on the left. In any component containing
at least two splits the right conclusion contradicts the
exclusion of algebraic differences between distinct endpoint
positions. Every component has at least two splits and at least
two merges. The counts of splits and merges agree there by the
degree sums. With just one of each the circulation rank would
be two, whereas the period rank is at least three by
[the large diagram bound](interval-pruning.md#large-components).

This excludes eventual periodicity of the right matrix sequence,
even up to consistent relabeling. In that case after the finite
prefix the decaying space is the stable space of the inverse
of one period product. The intervening finitely many inverse
matrices do not affect convergence to zero. Over the complex
numbers the stable space is the sum of the generalized
eigenspaces of eigenvalues of modulus below one, by Jordan
form. An integral unimodular period product has algebraic
eigenvalues, and these eigenspaces have bases over the complex
algebraic numbers by linear elimination. Passing to real and
imaginary parts and transporting through the prefix gives the
forbidden real algebraic basis. Likewise the left sequence
cannot be eventually periodic.

## Scope

The finite normal form uses directed path images in a smaller
quotient. The two initial length comparisons of
[directed shortening](interval-pruning.md#two-steps-of-shortening)
do not by themselves specify all later suffix inclusions.
Rigidity for a fixed sequence leaves open whether changing
opposite endpoints can change the sequence while preserving
the one-sided lengths and the critical hypotheses. Neither
the stable-space test nor the duality proves algebraicity for
all line walks.
