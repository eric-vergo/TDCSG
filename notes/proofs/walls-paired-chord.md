# Common disk words on two critical chords

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

## Statements

1. At $R=\sqrt{3+\varphi}$ there are two injective sequences of sites in
   the two-disk union. At each index of either sequence a word of at most
   24 actual letters advances that index and fixes the entire other sequence.
2. Thus the ordered pairs at indices $(i,j)$ embed the square quadrant
   with a common word of at most 24 letters per edge.
3. An injective quadrant with some finite common word budget exists exactly
   for $r\ge R$, even if one allows sites anywhere in the plane for the
   necessity direction.

[Definitions](../../TDCSG/Walls/PairedChordBasic.lean)

## A word which leaves a whole interval fixed

Use the [fivefold chord](suspension-itinerary.md) and its
[second rotated sheet](suspension-sheets.md). Write
$E=\zeta-\zeta^2$, $S(t)=1+\zeta^2(tE-1)$, $d=2\varphi-2$,
$c=1-d$, $L=2-d$ and $U=[c,c+L)$. Use the two windows $S(U)$ and
$-S(U)$. Both sites see every letter. Each site tests its own current
position against the closed disk for that letter.

The following words are read left to right. Capital letters are inverses
and dashes mark inactive turns. The moving column starts on the original
chord at $tE$. For branches 1, 2 and 3 the respective closed intervals
are $[-1,1-\varphi]$, $[1-\varphi,c]$ and $[c,1]$. The fixed column
starts at $-S(u)$ for any $u\in[c,c+L]$.

| Branch | Common word | Moving site | Fixed site |
| --- | --- | --- | --- |
| 1 | `BabAABAB` | `B-bAABAB` | `-ab--BA-` |
| 2 | `abaaBAbb` | `abaa-Abb` | `ab--BA--` |
| 3 | `abaBAB` | `abaBAB` | `ab-BA-` |

The reduced moving words are the usual three chord words. The other
column reduces to the empty word. To start at $S(t)$ prepend `bb` and
to finish on this sheet append `BB`. Both blocks act only at the moving
site. Write $W_{31}$ for `bb`, branch 3, branch 1, then `BB`, and
likewise for the other itineraries.

Put $v=13-8\varphi$ and $w=5-3\varphi$. The [certificates](../../TDCSG/Walls/PairedChordWords.lean)
check the following **full** words on the closed versions of their
moving intervals and the closed opposite window, including all ties.

| Moving interval | Word | Length | Change of $t$ |
| --- | --- | --- | --- |
| $[c,v)$ | $W_{31}$ | 18 | $4\varphi-6$ |
| $[v,w]$ | $W_{313}$ | 24 | $6\varphi-10$ |
| $(w,c+L)$ | $W_{323}$ | 24 | $6\varphi-10$ |

At $v$ the short word would land at $c+L$, outside the half-open
window. The chosen word lands at $c$. At $w$ the two long words
agree on the result. Their active letters can differ.
[Endpoint and mask checks](referee-report-walls-paired.md#exact-segment-check)

A search can use pairs of directed segments as states. Start with the
two input segments. For each letter rotate a segment when both endpoints
pass the closed-disk test, leave it alone when an exclusion test succeeds,
and discard a transition when neither test succeeds. The target translates
the first segment and keeps the second. In the search for the three short
building blocks, one can first use the full branches of the original chord
and try different sheets for the second segment. The search is unnecessary
to verify the displayed witnesses.

## The inactive tests

The [checker](../../TDCSG/Walls/PairedChordCheck.lean) follows two endpoints
$p,q$ of each current segment in $\mathbb Z[\zeta]$. Two inside tests
suffice for an active letter by convexity. For an idle letter about $a$ it
certifies
$$
  |q-a|^2\ge R^2+1/4,\qquad |5q-4p-a|^2\le R^2.
$$
If $p+s(q-p)$ were inside for $0\le s\le1$, interpolating from that point
towards $5q-4p$ with coefficient $(1-s)/(5-s)$ would put $q$ inside too.
This proves strict exclusion even at the endpoints. Both types of step
preserve the affine parameter. The final two endpoint identities therefore
prove each entire interval identity. The masks in the first table explain
the construction. The formal check computes its own decisions directly on
the three full words.

## Infinite tracks and sharpness

The two changes are $L(\varphi-1)$ and $L(\varphi-1)-L$. Thus for any real
starting phases $x,y$ take
$$
  P_i(x)=S(c+L\{x+i(\varphi-1)\}),\qquad
  (i,j)\longmapsto (P_i(x),-P_j(y)).
$$
Braces denote fractional part. Irrationality gives distinct phases, and the
sheet is injective. The word for index $i$ fixes every $-P_j(y)$, even
when $y$ varies. Exchanging the two centres in the words conjugates their
actions by negation and gives the other control. No two sites coincide,
since the first control moves exactly one of them.
[Track theorems](../../TDCSG/Walls/PairedChordTrack.lean)

Below $R$, one row already contradicts finiteness of the product of the two
starting orbits. Above $R$, two different displacements in the same
[plane chart](walls-plane-fold.md) give distinct sites with common
edge words. [Sampling a quadrant](../../TDCSG/Walls/PairedChordSample.lean)
costs at most ten such edges per step. This proves the
[threshold](../../TDCSG/Walls/PairedChord.lean) even with distinct sites
in the disk union. The constant 24 is an upper bound at equality.

## Further consequences to check

1. The three full words generate a subgroup fixing the entire opposite
   window pointwise. Its orbit from each moving parameter contains the
   infinite track. How much larger is that orbit?
2. Count active clockwise turns positively and inverses negatively. The
   displayed masks give $5$ or $-5$ on the moving site and zero on the
   fixed site. For a spin lift this suggests a minus sign on the moving
   site alone. Prepending five right turns should cancel that sign,
   since those turns are active only on the moving site. These spin
   assertions have not been formalized here.
