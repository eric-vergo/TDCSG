# One returning word localizes a critical seed

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

Fix a rotation order $n$ and put $r=r_c(n)$. Suppose $p$ has an infinite
orbit at $r$. **For every $\varepsilon>0$ there is a word $w$ valid at
$p$ whose entire validity region lies in $B(p,\varepsilon)$.** Its
global action is the identity. At order seven there is such a seed on
one of the two original boundary circles.

Validity asks if every turn finds the current point in its specified
closed disk. Skipping an inactive turn fails this test, even when the
final point would be unchanged. The word depends on $p$ and the required
precision. This is a certificate for a proposed seed. It gives no
uniform search procedure for an unknown seed from a single bit.

## Why three paths suffice

A reachable frame $z\mapsto uz+b$, $|u|=1$, comes from a path valid at
$p$. If its next turn uses the disk at $c=\pm1$, the final check pulls
back to the disk at $a=(c-b)/u$. Collect all such active centers in $A$.

Fix $0\le s<r$. No radius-$s$ disk encloses $A$. Otherwise its center
$q$ could follow every reachable frame of $p$ at radius $s$, by
induction on the steps. These frames would form a finite set by
subcritical finiteness. Evaluating them at $p$ contradicts the infinite
orbit.

The closed radius-$s$ disks centered in $A$ thus have empty intersection.
The compact version of Helly's theorem in the real plane selects at most
three of them with empty intersection. For each selected center take a
path to its frame and append the turn that checks its disk. Every $q$
passing these complete words satisfies

$$
|p-q|^2 < 4(r^2-s^2).
$$

Indeed, if the bound failed, the midpoint of $p,q$ would be within $s$
of each selected center by the parallelogram identity. Choosing
$s=\sqrt{\max(0,r^2-\varepsilon^2/4)}$ gives the claimed precision.

Run each selected word and retrace it in reverse order with inverse
letters. The reverse steps remain valid because each turn preserves
its disk. Concatenating these excursions tests the conjunction and
returns to the starting point. For the set $W$ of distinct selected
words the length is exactly $2\sum_{v\in W}|v|$. Prefix tests count
towards this length. The bound of three concerns the number of paths.

[Boundary.lean](../../TDCSG/Physics/Boundary.lean) proves
`exists_three_words_dist_sq_lt`, `exists_returning_word`,
`exists_returning_word_subset_ball` and
`exists_boundary_seed_returning_words_seven`.

## Exact recovery and the cost of precision

For any $n\ne0$ and $r>0$, the following conditions on $p$ are equivalent.

1. Finitely many conjugate disk tests, with both positive and negative
   answers allowed, distinguish $p$ from every other point.
2. One returning word has validity region $\{p\}$.
3. Some finite length bound suffices to localize $p$ by one positive
   word at every precision.
4. For some $L$, the table of all yes and no validity answers for words
   of length at most $L$ determines $p$.

By [IsolationContacts](../../TDCSG/Family/IsolationContacts.lean),
condition 1 says that the finite set of active centers at distance
exactly $r$ from $p$ has unique enclosing center $p$ at radius $r$.
Their open disks have empty intersection. Helly selects at most three
open disks still having empty intersection. Their closed disks meet
only at $p$, since a second point would put the midpoint strictly
inside all three. The same retracing construction proves 2.

Condition 2 implies 3. A point matching the table in 4 would pass all
the words supplied by 3, so 3 implies 4. Finally the alphabet is finite
and each word uses finitely many conjugate disk tests. This gives 1.

Consequently exact recovery requires both $p$ and $r^2$ to lie in the
rotation field $\mathbb Q(e^{2\pi i/n})$, and in particular $r$ must be
algebraic. If either field membership fails, each fixed length bound
admits another point matching the **whole** bounded table. This
conditional statement leaves open which alternative holds for a given
critical seed of order seven.

## Which arcs occur

For each letter in $w$, pull its center back by the inverse of the
preceding global prefix. The resulting set $D$ has at most $|w|$
elements. For the validity region $V_w(r)$,

$$
V_w(r)=\bigcap_{a\in D}\overline B(a,r),\qquad
\partial V_w(r)=V_w(r)\cap\bigcup_{a\in D}\partial B(a,r)
\quad(r>0).
$$

A point satisfying every test strictly has an open neighborhood of
valid points because there are only finitely many tests. Equality
at even one test excludes interior membership. Thus the boundary
retains only the parts of each circle allowed by every other test,
including possible singletons.

[BoundaryExact.lean](../../TDCSG/Physics/BoundaryExact.lean) proves the
equivalences and frontier formula. All new theorem names are in `TDCSG.CriticalRadius`.
