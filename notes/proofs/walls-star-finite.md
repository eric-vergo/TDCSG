# From a bounded edge code to a smaller radius

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Let $F(x)=c+dx$ with $d\ne0$. Suppose that at radius $r>0$ every directed
edge of a one-sided Penrose vertex set can be traversed in at most $B$
letters after applying $F$ to the internal coordinates. Write
$\delta_i=I(e_i)$ for the five internal steps.

The [compact patch theorem](../../TDCSG/Walls/StarFinite.lean) gives a
finite set $E$ of internal coordinates. For every compact
$K\subseteq\overline B(0,6/5)$ disjoint from $E$, there is one $s<r$
such that
$$
 x,x+\delta_i\in K
 \quad\Longrightarrow\quad
 F(x+\delta_i)\in\mathcal O_{5,5,s,s}(F(x))
$$
for all five directions. The points in $K$ need not be internal coordinates
of actual vertices.

## Why finitely many exceptions suffice

The [translation lemma](../../TDCSG/Walls/StarFiniteCover.lean) works
on any open region $U$ in the plane. Suppose that on a dense subset of
$U$ an actual word of length at most $B$ takes $x$ to $x+v$. Delete the
inactive letters along each trajectory. What remains is valid at $x$ and
its unrestricted affine action takes $x$ to $x+v$.

Only finitely many words have length at most $B$. If the unrestricted
action of one of them differs from the translation $z\mapsto z+v$, the
two affine maps agree at at most one point. Collect these coincidences in
a finite set $Q$. Each remaining translation word has a closed validity
domain, the intersection of the closed disks obtained by pulling each test
back under the preceding turns. Thus $Q$ together with finitely many
closed domains covers the dense subset, hence all of $U$.

Take $x\in U\setminus Q$ and suppose no translation word is strictly valid
there. Some valid word must then have a test centre $a$ with $|x-a|=r$.
All domains using that centre lie inside $\overline B(a,r)$. The union
of the domains omitting $a$ is closed. If it missed $x$, an entire
neighbourhood of $x$ in the open set $U\setminus Q$ would lie in
$\overline B(a,r)$. This is impossible at a boundary point.

So another valid word omits $a$. It too must have a tight test, now at
some $b\ne a$. Consequently $x$ lies on two distinct test circles. Each
pair has at most two intersections and only finitely many centres occur.
Adding these crossings to $Q$ accounts for all possible exceptions.

## A common smaller radius

For direction $i$, the [edge density lemma](../../TDCSG/Walls/StarCodeLens.lean)
supplies a dense set of actual edge sources in the open lens
$$
 \{x: |x|<5/4,\ |x+\delta_i|<5/4\}.
$$
Apply the translation lemma to its open image under $F$, using
$v=d\delta_i$. Pull the exceptional points back under $F$ and take the
union over the five directions.

For a compact patch $K$ as above, the set of encoded sources
$F(K\cap(K-\delta_i))$ is compact and lies in the corresponding open
image because $6/5<5/4$. Each point has a translation word of length at
most $B$ whose largest test distance is strictly below $r$. This distance
is continuous in the source, so the same word works near the point at
some smaller radius. Take a finite subcover and then the maximum of the
chosen radii across all directions. Validity is monotone in the radius,
so every chosen word works at that common radius.
