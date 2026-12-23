# Finite quotients and pruning for critical line walks

Authors — Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

This is a written proof outside Lean. It uses the hypotheses of
[Moving the endpoints of recurrent line walks](bridge-recurrence.md).
In particular, there is a critical line walk, the boundary condition
holds, and the critical radius is assumed transcendental. The boundary
condition holds at order seven.

## Result

Use the restricted interval graph, outward endpoint vector $x$, and
$2m$ marked endpoints from the linked proof. There are $m$ right marks
and $m$ left marks. The graph has finitely many bounded label intervals.
An edge of shift $s$ from label $i$ to label $j$ connects coordinate $z$
to coordinate $z+s$ whenever both vertices are present. All shifts are
real algebraic numbers. Write $w$ for a nearby vector of outward
endpoints, so a label with ends $i,j$ has interval $[-w_i,w_j]$.

**Theorem.** There is a finite bipartite multigraph on the right and
left marks, with exactly $3m$ edges. Each edge $e=ij$ has weight
$$
 c_e(w)=w_i+w_j-\alpha_e>0
$$
for a real algebraic constant $\alpha_e$. On node $i$ place the
interval $[0,M_i]$ where $M_i$ is the largest weight there. Edge $ij$
connects coordinates $a,b\ge0$ with $a+b=c_e$. The following hold.

1. For every $w$ in a neighborhood of $x$, the original graph has an
   infinite component if and only if this graph does.
2. At $x$ every component of occurrences is an infinite tree. At
   each node there is a unique largest incident weight, and exactly
   two incident edges are **not** largest at their opposite node.
3. At $x$ the following operation runs forever. Choose a globally
   largest edge $e=ij$. Let $ij'$ and $i'j$ be the next largest at its
   ends, of weights $h_i,h_j$. Replace $e$ by $i'j'$ of weight
   $h_i+h_j-c_e$. This weight is strictly positive and introduces
   no duplicate. The global maximum tends to zero.

In particular the graph at each stage of this process gives a
presentation with the same number of nodes and edges. Equivalence in
a neighborhood holds for any fixed finite number of stages. There is
no assertion of a single neighborhood working for the infinite sequence.

We first construct a finite directed metric graph whose thickening
describes the critical windows. It explains the numbers in the theorem.
A direct conversion to a bipartite graph with more labels is given at
the end.

## Large components

We recall the needed facts from the
[endpoint analysis](bridge-recurrence.md#the-large-components-and-their-moving-endpoints).

* No two distinct endpoint positions at $x$ differ by an algebraic
  number. The degree near each endpoint is at most two. There are no
  edges from a label to itself.
* For a fixed $M\ge1$, every finite component at $x$ has at most
  $M$ vertices. Near $x$ there are no sizes from $M+1$ through $2M+1$.
  Call components with more than $M$ vertices large.
* The set of large roots on each label is a finite union of closed
  intervals. The diagram on these maximal intervals, with copies of
  the shifts between them, has period rank at least three in each
  connected component. Periods are signed shift sums around closed
  walks of the finite diagram.
* Write $H(w)$ for the integral of reciprocal component size over the
  large roots, taking zero on infinite components and summing Lebesgue
  measure over the labels. For $w$ near $x$ with every coordinate
  strictly smaller,
  $$
  H(w)=\sum_{i\ \mathrm{marked}}(x_i-w_i). \tag{1}
  $$
  Indeed these systems fit in strictly subcritical slices. Their
  positive cycle rank is at most the critical one by inclusion, and
  at least that rank by persistence of a finite basis. Thus the extra
  discarded measure $G$ of the linked proof vanishes.

Here are details on varying the large intervals. The ball test for a
large component uses a finite union of intersections of translated
windows. All endpoints in this test are original endpoints plus
algebraic offsets. At $x$ ties can occur only for the same endpoint
and offset, so all comparisons persist in a neighborhood. Each
nonempty intersection has positive length since its two ends use
different original endpoints. Every maximal interval in the union
has a lower end coming from a lower endpoint and an upper end from
an upper endpoint. The same is true of the occurrence intervals of
the diagram by intersection after translation. Thus under uniform
outward motion by $t$ entirely in this neighborhood, **every** large
interval and **every** nonempty occurrence interval gains $t$ at each
end. Empty intersections stay empty and distinct maximal intervals
on one label stay separated. In particular no new connections need
to be added to the diagram.

## A finite metric graph

Choose $\varepsilon>0$ sufficiently small and outside the rational
span of the entries of $x$ and the real algebraic numbers. At
$y=x-\varepsilon\mathbf1$ the large diagram has uniformly finite
components. Quotient its intervals by connectivity of occurrences.
The result $Q$ is a finite metric graph, oriented by increasing
coordinate on each interval.

To verify this, cut all intervals at the classes containing an
original label endpoint in the large diagram. There are finitely
many such classes, each finite. Any other class has strict tests for
all its vertices and their possible neighbors. An equality at a
neighbor would put an endpoint in the class since the windows are
closed. The class therefore continues by common translation on
both sides with its entire finite pattern unchanged. This also
shows that every endpoint of a large interval belongs to a cut
class. On the complementary open intervals the translated patterns
are locally constant, hence constant. Their copies match for the
whole open interval since a first cut met in one copy is a cut in
every copy by closedness. Identify copies by translation to form
open edges and use the cut classes as vertices. Lengths agree on
the copies. In particular the total length is $H(y)$, since summing
the reciprocal weights counts each open edge just once.

A cut class $C$ contains only one original endpoint $p$, by the
choice of $\varepsilon$ and the endpoint exclusions. On the inward
side the germ of $C$ is a single large class. On the outward side
the germs are exactly the large components of $C\setminus\{p\}$.
Indeed all other tests for $C$ and its neighbors are strict.
At least one such component is large by the size gap and the
degree bound, and there are at most two. The number is two precisely
when this endpoint is marked. To see this, increase its outward
coordinate by a small amount $d>0$. All graphs in a neighborhood
have a common finite size bound by containment in slightly larger
strictly subcritical windows. Two distinct new vertices cannot be
in one component for sufficiently small $d$, by the finite list of
offsets under this bound. The local pattern at each added vertex
is the one just described. If $k$ old large components join there,
the change in $H$ is $(1-k)d$ by counting each class once on its
translated copies. A label endpoint in a small class also has
its pattern unchanged on the added interval, and contributes
nothing to $H$. Compare both cases with (1).

Suppress bivalent vertices. A right mark is a split, with one
incoming edge and two outgoing edges. A left mark is a merge, with
the opposite degrees. There are no components that are circles.
Indeed the periods of the diagram agree up to sign with the
signed lengths of closed walks in the quotient. For a diagram
circuit choose one occurrence of each step, and connect consecutive
occurrences by horizontal segments on their common interval.
Projecting the segments gives a closed walk of signed length minus
the sum of the shifts. Conversely lift each edge piece of a closed
walk by choosing a copy, joining successive lifts by graph paths
in the common class. Signed lengths and shifts again sum to zero.
A circle would give period rank at most one. Thus $Q$ has $2m$
vertices and $3m$ edges, and
$$
 |Q|=2m\varepsilon.
$$

The same quotient with the same combinatorics works at
$y'=w-\varepsilon\mathbf1$ for all $w$ sufficiently near $x$.
Use the common finite size bound there, and stability at $y$ of
the finitely many translated endpoint comparisons for class patterns
and their order. The lengths vary. The signed length of a walk
from one node to another equals the difference of their actual
endpoint positions at $y'$ plus a fixed algebraic offset. This
follows by lifting the edge pieces and joining within classes as
above, starting and ending at the original endpoints.

## Thickening the quotient

First use $w=x$. Write $l_e$ for the length of a directed edge
$e:u\to v$ of $Q$. For $0\le t\le\varepsilon$ let $Q_t$ have window
$[0,2t]$ at every node and shift $l_e$ along $e$. Then the large
diagram at $y+t\mathbf1$ and $Q_t$ have an infinite component
simultaneously. For $0<t<\varepsilon$ their integrals satisfy
$$
 H(y+t\mathbf1)=\chi(Q_t)+\sum_e(l_e-2t)_+, \tag{2}
$$
where $\chi$ uses all components of $Q_t$ and $a_+=\max(a,0)$.

In fact the expanded diagram is the union of copies of the original
diagram translated by $\lambda\in[-t,t]$, identifying equal vertices.
This works also for edges by the expansion of occurrence intervals
proved above. First take connectivity in each copy, giving
$(q,\lambda)\in Q\times[-t,t]$. The remaining equivalences are
generated by moving along an oriented edge by signed distance $s$
and changing $\lambda$ by $-s$, staying within both intervals. Such
a motion on a single label keeps the expanded vertex fixed. Conversely
equal vertices in two copies come from just such a motion on that
label. Every motion along a quotient edge lifts piecewise on labels
by subdividing at the suppressed bivalent vertices, with changes of
copy of an edge piece allowed within a class.

At nodes use coordinate $z=t-\lambda$. Traversing a whole edge
adds $l_e$ to $z$. Partial traversals returning to their starting
node make no change. Thus the classes meeting nodes correspond
exactly to components of $Q_t$. A class missing nodes lies on a
single open edge. In coordinates $s$ from the initial node it has
$s+\lambda$ constant, strictly between $t$ and $l_e-t$. Each such
class has only finitely many expanded vertices, since a lifted
piece on any one copy has constant expanded coordinate. The same
argument applies to the finitely many incident segments for each
node state in a finite node component. Conversely infinitely many
node states give infinitely many expanded vertices by using one
fixed representative per node. This proves the infinitude assertion.

For (2), choose one representative per node component by ordering
the nodes and then the coordinates. Map it to the expanded diagram
using a fixed representative of the node and translation by
$\lambda$. For classes missing nodes use $\lambda=0$ and one
chosen copy on each edge piece. These maps are piecewise isometries
and together pick one representative per expanded component.
All tests here are finite interval tests. Indeed the expanded
diagram has a uniform finite size bound, and the node components
have a bound too by the fixed representatives. On any such
diagram the measure of a measurable set of representatives is
the reciprocal-size integral, by summing the common changes of
variable by translation over each finite class pattern. This gives
(2). The thickening argument also applies to $y'$ and its varying
quotient, with (2) valid when the expanded system is uniformly finite.

At $t=\varepsilon$ all components of the expanded large diagram
are infinite. Thus every component of $Q_\varepsilon$ is infinite
and $l_e\le 2\varepsilon$ for each edge. No signed walk between
nodes has displacement exactly $2\varepsilon$. For distinct end
nodes this would equate two distinct original endpoint positions
at $x$ up to an algebraic offset and an integer multiple of
$\varepsilon$, impossible by our choices. For equal nodes the
signed length is algebraic. In particular $l_e<2\varepsilon$.

The graph $Q_\varepsilon$ is a forest. Indeed for $0<t<\varepsilon$
its smaller version $Q_t$ is uniformly finite, so the
[forest identity](interval-cycle-rank.md#fundamental-cycles-in-a-uniformly-finite-graph)
gives
$$
 \chi(Q_t)=4mt-\sum_e(2t-l_e)_++D_t ,
$$
with $D_t$ the total discarded measure. Substitution into (2)
gives $H(y+t\mathbf1)=|Q|-2mt+D_t$. Hence $D_t=0$ by (1).
A simple cycle at $t=\varepsilon$ cannot touch both ends of the
window, since the path between contacts would have displacement
$2\varepsilon$. Translate it to fit with positive width for some
$t<\varepsilon$. Its last edge in the clearance order would be
discarded throughout a positive interval, a contradiction.

## Short directed paths

Write $W=2\varepsilon$. Call a directed path short if its length
is less than $W$. Repeated nodes are allowed. For each node $v$
choose shortest directed paths $A_v$ from any split to $v$ and
$B_v$ from $v$ to any merge, with lengths $a_v,b_v$. They exist.
If all predecessors of $v$ including $v$ were merges, that finite
set would have two incoming edges per node from within the set,
but only one outgoing edge per node. The other direction is
symmetric. At a split $A_v$ is empty, and at a merge $B_v$ is empty.

At a split $u$, **both** outgoing branches from $(u,0)$ are
infinite. Dually both incoming branches at a merge $v$ at $(v,W)$
are infinite. To check this, take $M$ as in the
[size gap proof](boundary-branches.md#the-coefficient-of-one-endpoint),
which bounds finite components at $x$ also for every assignment
of open and closed endpoints. At the original right mark $p$ of
a split, delete just that endpoint at $x$. In the union of translated
copies only $\lambda=\varepsilon$ contains $p$, as it is the extreme
coordinate of its label. In this copy the cut class at $p$ splits
into two large pieces after deletion, one for each outward germ.
There are exactly two by the degree bound. Each remains in a
component of more than $M$ vertices after deletion and so in an
infinite component by the choice of $M$.

In the thickening description the deletion separates $(u,0)$ into
two vertices, one incident to each of its outgoing edges. Indeed
there is no motion backward along an incoming edge there, since
$\lambda=\varepsilon$. A label segment going forward from a
surviving representative of the cut class belongs to the outward
germ of its piece, by the translated class test at the cut. Each
piece has such representatives. The deleted endpoint itself has
no forward continuation on its own label. All other copies and
all other identifications are unchanged. Thus each piece gives an
infinite branch by the same finite-piece argument as for
thickening. The branches cannot join, since $Q_\varepsilon$ is a
forest.
The argument at a left mark reverses the signs.

For every edge $e:u\to v$,
$$
 a_u+l_e+b_v<W. \tag{3}
$$
Equality is excluded by the signed walk test. If $u$ is a split
and $l_e+b_v>W$, the forward branch along $e$ from $(u,0)$ could
meet no merge. It would consist only of splits with a unique
incoming edge, and have finite depth since all lengths are positive.
This contradicts the branch property. The case of a merge $v$
is dual. In the remaining case $u$ is a merge and $v$ a split.
If the sum exceeds $W$, choose $0\le z\le W-l_e$ with $z<a_u$
and $z+l_e>W-b_v$. The directed past of $(u,z)$ then consists
only of merges with a unique outgoing edge, and the directed
future of $(v,z+l_e)$ only of splits with a unique incoming edge.
Both have finite depth, giving a finite component. This proves (3).

Make a bipartite graph $B$ on the splits and merges, placing one
edge for every short directed path $P$ from a split $i$ to a merge
$j$. The list is finite by positivity of the lengths. It is unchanged
for $w$ near $x$, since lengths stay bounded below and there is no
path of length exactly $W$ at $x$. Inequality (3) also persists,
using the same chosen paths even if a shortest path changes.
By the endpoint formula for signed lengths,
$$
 c_P(w)=W-|P|=w_i+w_j-\alpha_P
$$
with $\alpha_P$ algebraic. Give $B$ the intervals and occurrence
rule of the theorem. Coordinates are $z$ on a split and $W-z$
on a merge, so each edge occurrence realizes its path in the
thickening with $t=\varepsilon$.

These short paths also recover the periods of $Q$. Each
$A_u e B_v$ and $A_v B_v$ is short by (3), using $a_v=0$ or
$b_v=0$ and an incident edge for the latter assertion at $x$.
For a circulation $(n_e)$ on $Q$, write $d_v$ for the common
incoming and outgoing sum at $v$. As signed chains on $Q$,
$$
 \sum_e n_e[A_u e B_v]-\sum_v d_v[A_v B_v]=\sum_e n_e[e].
$$
The left side uses a circulation on $B$, by cancellation at the
starts of the $A_v$ and ends of the $B_v$. Also $B$ has the same
connected components on nodes as $Q$, since $A_v B_v$ joins
the two assigned ends for each $v$ and $A_u e B_v$ joins the
assignments across $e$. Consequently the initial number of short
paths is at least $3m$ by the finite graph circulation dimensions.

## Directed paths between splits

Write $Q(\varepsilon)$ for the finite quotient at
$x-\varepsilon\mathbf1$, so that $Q(\varepsilon)=Q$ in the
construction above. Here $Q(\delta)$ will always mean another
finite quotient, distinct from the graph of occurrences $Q_t$
used in thickening. Use sufficiently small positive parameters
outside the rational span specified for $\varepsilon$. Nodes are
identified by their marks.

From each split follow each outgoing edge, continuing at merges
on their unique outgoing edge until the next split. These paths
give a directed graph on the splits with two outgoing arrows each.
A path from split $i$ to split $k$ has length
$$
                    x_k-x_i+\alpha
$$
with $\alpha$ algebraic by lifting. For fixed $\varepsilon$ these
formulas and the graph persist under small perturbations of $x$.
In particular varying just the left endpoints preserves these
lengths.

To justify termination at a split, there is no directed circuit of
merges only for sufficiently small $\varepsilon$. Before bivalent
vertices are suppressed, put on each open edge the number of copies
in its finite class. At a merge the outgoing number is the sum of
the incoming numbers plus one, by inserting the cut endpoint.
At a bivalent vertex the change in either direction has magnitude
at most $M+1$, since deleting the cut endpoint leaves one large
piece and at most one small piece. The number of cut vertices
is bounded by the original number of endpoints $N$. Every large
class has size greater than $N(M+1)$ for all sufficiently small
$\varepsilon$, by the size gap for any fixed upper cutoff in
[the finite-shape argument](boundary-branches.md#the-coefficient-of-one-endpoint).
Thus on a simple directed circuit containing merges but no splits
even one merge would force a greater increase in the number of
copies than all the possible decreases. This is impossible.
A bivalent circle has already been excluded. Reversing the
argument excludes a circuit of splits only.

### Projection under expansion

For $0<\delta<\varepsilon$, let $t=\varepsilon-\delta$. Map
$Q(\varepsilon)$ to $Q(\delta)$ by using the translated copy at
$\lambda=t$ in the thickening argument. The map is well defined
on classes. Each directed path maps to a directed path of the
same length. Indeed subdivide into pieces carried by single
label intervals. After translation each piece still moves along
its label by increasing coordinate and projects to such a path,
with a further finite subdivision at the new cut classes. These
maps compose since the translations add. A split goes to the
split with the same mark, as the corresponding original right
endpoint moves by $t$.

The two outgoing germs at each split remain distinct under this
projection. At the split's cut class the two large pieces after
removing the endpoint each contain one of its two neighbors.
The translated pieces persist after removing the corresponding
new endpoint. They must be in different pieces there, since
there are still two pieces and only two neighbors. Therefore
the two outward germs map to different outward germs.

Here and below paths are parametrized by length, and a suffix is
a final segment with this parametrization. If two directed paths
end at the same point, their projections have a common suffix of
length at least
$$
                \min(2t,\text{length of each path}).
$$
In fact the point at distance $r\le2t$ back from the end in
either image is the image of the common endpoint under the
copy at $\lambda=t-r$. This follows by moving forward along
the last $r$ of the old path and decreasing $\lambda$ by the
same distance, as in thickening. Applying this to the prefixes
before an already common suffix of length $d$ gives a common
suffix of length at least $d+2t$, capped by the shorter full
length.

### Two steps of shortening

At a split $k$ with at least two incoming arrows, the last edge
into $k$ starts at a merge $v$. Otherwise the unique incoming edge
from a split would be the only arrow. Let $d$ be that final edge
length. All incoming arrows share it. Each of the two incoming
edges $e:u\to v$ is preceded by $A_u$ of (3), so $A_u e$ has
length less than $2\varepsilon$. It starts at a split and has
no intermediate split by shortestness of $A_u$. Appending the
last edge gives two distinct incoming arrows to $k$ of lengths
less than $d+2\varepsilon$.

In what follows we track only the chosen arrows from
$Q(\varepsilon)$ and their shortened versions. Their projections
may pass intermediate splits in $Q(\delta)$, so we still call
them arrows of the tracked graph even in that case.

Consequently, after projection to all sufficiently small
$Q(\delta)$, the shortest incoming arrow $P:s\to k$ is a suffix
of every incoming arrow, and the second shortest $T$ is a suffix
of every incoming arrow other than $P$. There are no ties for
these two choices. Equal lengths from distinct splits would give
an algebraic difference of their positions. Equal lengths from
the same split in this range would give identical projected paths
despite distinct outgoing germs.

Keep $P$ and shorten every other incoming arrow at $k$ by
removing the suffix $P$, making its target $s$. This gives
positive lengths by ordinary subtraction. It is realized by
directed paths on the smaller quotient, and the two outgoing
germs at each source remain distinct. The same operation can
now be made at **any** node with at least two incoming arrows,
after further projection if necessary.

Indeed the shortened arrows at $s$ all have the suffix $T'$
obtained from $T$ by removing $P$. Consider also any old arrow
$D$ still ending at $s$, including $P$ itself if $s=k$. Append
$P$ to $D$ before projecting. This path ends at $k$ and shares
the final edge of length $d$ with $T$. Project far enough that
$d+2t$ exceeds the length of $T$. Then either the projection
of $DP$ is a suffix of that of $T$ or conversely. Removing $P$
makes $D$ and $T'$ comparable by the suffix relation. Thus at
$s$ every incoming arrow is comparable to $T'$. A shortest one
is a suffix of them all, since two suffixes of a single path
are ordered by length. It is unique by the same position and
germ arguments. Other nodes with two or more incoming arrows
retain the first suffix property. This proves the second step.

These statements have a counterpart with the two sides exchanged,
reversing the orientation and using the $-t$ copy. For iteration,
a sufficient condition before a step on $Q(\eta)$ is that all
the incoming paths at the chosen node share a final segment of
length $d$, their second shortest path $T$ has length less than
$d+2\eta$, and the first suffix property holds elsewhere after
projection. Indeed $DP$ still shares that final segment with
$T$, so the same proof applies. The proof does not
give that bound for arbitrarily iterated shortening.

## Components of the short-path graph

Each component of the thickening at $t=\varepsilon$ meets $B$,
also for the nearby quotients. At a split $u$ a state $z$ belongs
to $B$ if $z\le W-b_u$. Otherwise follow the unique incoming
edge $e:v\to u$ backward, which is possible by (3). It leaves
coordinate $z-l_e>a_v$ at $v$. If $v$ is a merge this is a
state of $B$ by $A_v$. Otherwise repeat whenever needed. The
coordinate decreases by at least the minimum edge length, so the
procedure terminates. At a merge use the reversed argument. The
distance to $B$ in graph steps is uniformly bounded.

Two states of $B$ connected in the thickening are connected in
$B$. Take a path and break it at changes of direction relative to
the orientation of $Q$, after removing immediate reversals. A turn
between two outgoing edges occurs at a split, and between two
incoming edges at a merge. If the path starts backward at a split,
prepend a reverse passage from a merge to that split along a
witnessing short path for the initial state. This extends the
backward run, with the added endpoint already connected to that
state in $B$. For a forward start at a merge prepend a forward
passage. Use the corresponding extensions at the final end.
Each run now gives a directed split-to-merge path or its reverse,
with length at most $W$, hence strictly less. These runs give the
required connection. The reverse implication holds by realization.

Thus components correspond, preserving infinitude by the bounded
distance property and finite degree. For uniformly finite systems
the reciprocal integrals agree, since representatives in $B$ give
representatives in the thickening by a coordinate isometry on each
node. At $x$ all components of $B$ are infinite. For $w$ strictly
inward and sufficiently near $x$, formula (2) at $t=\varepsilon$
for the quotient at $y'$ has no residual strips since all lengths
are less than $W$. Hence
$$
 \chi(B(w))=H(w). \tag{4}
$$

## Subtracting at the largest edge

Parallel edges of identical weight can be merged without changing
connectivity. After this simplification all incident weights at
$x$ are distinct by the exclusion of algebraic differences between
endpoint positions on the same side. This remains true after each
operation below, since weights still have the form in the theorem.
Equality for the same pair of nodes is an identity of affine
formulas. Each finite sequence of local comparisons therefore
persists near $x$. Ties between disjoint edges in selecting a
global maximum do not matter, since only maximality at the two
ends is used in a single operation.

Choose $e=ij$ maximal at both ends and put $c=c_e$. Use second
weights $h_i,h_j$ as in the theorem, taking zero if there is no
second edge. Delete $e$. If $h_i+h_j>c$ insert $i'j'$ of weight
$h_i+h_j-c$, merging any duplicate. This new weight has the stated
form by substitution. It is smaller than both $h_i$ and $h_j$.
The new maxima at $i,j$ are $h_i,h_j$ and all others stay the
same, using zero at an isolated node.

Indeed a point of $e$ with coordinates $a,b$ has $a+b=c$.
If $a>h_i$ or $b>h_j$, that end is a leaf. When both inequalities
are reversed weakly, the old path through $e$ from $j'$ to $i'$
connects coordinates $h_i-a$ and $h_j-b$ with sum $h_i+h_j-c$.
Every nonnegative pair with that sum arises in this way. Thus
on the retained vertices the new edge replaces just this use of
$e$, with the two second edges still present. Removed vertices
are leaves. If $h_i+h_j<c$, both ends are leaves on an open strip
of length $c-h_i-h_j$, giving isolated two-vertex components.
At equality one connection at a singleton can be omitted without
affecting infinitude, but equality with two second edges is
excluded at $x$ by the formula for the new weight and the
endpoint exclusions. A missing second edge also gives strict
inequality. In the positive case every old component keeps
vertices and the components correspond, preserving infinitude and,
in uniformly finite systems, the reciprocal integral by taking
representatives on retained vertices. In all cases every new
connection already existed in the old graph.

Start at $x$ and choose a global maximum each time. All components
are infinite, so the update is always positive and this property
persists. There are only finitely many duplicate removals since
each reduces the edge count. After these removals the operation
preserves the excess
$$
 \sum_e c_e-\sum_i M_i, \tag{5}
$$
since both sums decrease by $2c-h_i-h_j$.

The global maxima decrease weakly to zero. To prove this, suppose
their limit $L$ is positive. Start after the last duplicate removal.
The total weight sum is bounded below, so $2c-h_i-h_j$ tends to
zero. Hence also $h_i+h_j-c\to L$. Far enough along this sequence
each of these new weights is greater than $L/2$. Fix that finite
stage and move every original endpoint inward by a common
$d>0$ small enough for the stage to persist, for all current weights
to stay positive and for $2d<L/2$. Every current weight decreases
by $2d$. The same subsequent updates are now possible forever,
since the common subtraction preserves comparisons and subtracts
$2d$ from each new weight.

This is impossible in a system with all components finite. Follow
the sum of the sizes of the components of $(i,0)$ over the fixed
nodes. No size can increase. At every positive update $(i,0)$
loses the old leaf $(j,c)$, since the new maximum at $j$ is
strictly smaller. Thus the sum strictly decreases. The inward
system has all components finite by subcritical containment and
preservation of infinitude through the finite sequence of
reductions, proving the assertion about $L$.

## The forest after duplicate removal

At a stage beyond the last duplicate removal the occurrence graph
at $x$ is a forest. A simple cycle would have positive translation
width, using opposite translations on the two parts of $B$. For
this test one may use half-lines $[0,\infty)$ at the nodes, since
the edge equations imply the upper bounds at every incident vertex.
A singleton translation interval would require a split and a merge
both at coordinate zero. The intervening path gives a signed
alternating sum of weights zero, hence $x_i+x_j$ algebraic for a
right and a left mark, impossible.

Place a proposed cycle throughout a fixed interval of positive
translation width. At each update every occurrence of the removed
edge used by the cycle has both ends within the second maxima,
since a cycle cannot use a leaf. Replace this traversal by the
path using the two second edges and the new edge. This works over
the entire translation interval. The resulting closed walk has
a nonzero signed occurrence chain. Indeed if the cycle uses the
removed edge, distinct occurrences give distinct occurrences of
the fresh edge and there is no duplicate. Otherwise the cycle
itself persists. Extract a simple cycle with a nonzero traversal
from the supported circulation by orienting the edges with the
signs of their coefficients. Equalities of occurrences are unchanged
by translation, so this same cycle works throughout the interval.
Iteration preserves the positive width, contrary to the global
maximum tending to zero.

Fix one such stage. For all nearby strictly inward $w$ the graph
is a subgraph of the critical forest, since each weight comes
from an endpoint pair. More precisely, to see the inclusion shift
the coordinate on node $i$ by $x_i-w_i$ toward larger values.
This puts all occurrences in the critical graph and is injective.
The graph at $w$ is uniformly finite. Thus its reciprocal integral
is minus (5) by the forest count, reversing coordinates on the
merge part to express edges as translations. By (1), (4), and
preservation of the integral under the finite updates,
$$
 \sum_e c_e(w)-\sum_i M_i(w)=\sum_{i\ \mathrm{marked}}(w_i-x_i).
$$
This holds on a full-dimensional open set with the same incident
maxima as at $x$. Comparing coefficients at a node $i$ gives
$$
 \deg(i)-1-\#\{e\text{ incident to }i\text{ and maximal at the other end}\}=1 .
$$
Thus exactly two incident edges are not maximal at their opposite
ends. Counting these incidences gives $2|E|-2m=4m$, so $|E|=3m$.
The conclusion also holds for any choices between equal global
maxima from this forest stage onward. Indeed an update in a
forest cannot create a cycle, even before merging duplicates.
Each traversal of the new edge expands back to a three-edge
path using the removed edge. Distinct occurrences use distinct
removed occurrences, so any simple cycle using the new edge
would give a nonzero circulation in the old forest. A duplicate
would itself give a cycle of length two. The argument that the
maximum tends to zero now applies to any sequence of choices.
This proves the theorem.

## A direct conversion for arbitrary intervals

There is also an elementary conversion preserving infinitude without
the critical hypotheses. Use two nodes $i^-,i^+$ for every nonempty
window $[a_i,b_i]$, joined by an edge of weight $b_i-a_i$. A physical
coordinate $z$ corresponds to $z-a_i$ and $b_i-z$ at these nodes.
For each shift $s_e:i\to j$ introduce private nodes $u_e$ on the
minus side and $v_e$ on the plus side. Join $u_e$ to $i^+$ with
weight $b_i-a_i$ and $v_e$ to $j^-$ with weight $b_j-a_j$. Finally
join $u_e$ to $v_e$ with weight $b_j-s_e-a_i$ if nonnegative,
keeping zero weights as singleton edges.

Within the two copied windows the last equation is precisely
$(z-a_i)+(b_j-z')=b_j-s_e-a_i$, or $z'=z+s_e$.
Any part of a private node beyond its copied window has degree
one. Deleting such leaves and isolated pairs and contracting
the coordinate copies therefore preserves infinitude in both
directions. The number of copies per original vertex is bounded
by the fixed graph size. This construction allows tied weights
and does not give the marked forest conclusion on its own.

## Scope

The decreasing sequence of weights need not preserve a common
neighborhood of the original windows. The proof does not exclude
a change in the selected second edges, or a loss of an edge,
arbitrarily far along the process under a small transverse
motion. It therefore does not settle algebraicity for all line
walks, or existence of a line walk at every critical radius.
