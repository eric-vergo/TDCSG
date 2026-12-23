# Fixed points and entropy on the two-sided logistic rim

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

For unit disks at zero and one, common order $n>0$, positive rotation and
$0<h\le 1/100$, write $W$ for the word of $2n$ left turns followed by
$2n$ right turns. On the [two-sided layer](smoothing-rim.md) $K_h$,
where every integer half step satisfies $|(|z_j|^2-1)/h|\le 3$, Lean proves

$$
\#\{a\in K_h: W^m a=a\}=9^m+1\quad(m>0),\qquad
h_{\rm top}(W,K_h)=\log 9.
$$

[The count](../../TDCSG/Smoothing/RimTrace.lean) is
`card_layer_fixed`. [The entropy](../../TDCSG/Smoothing/RimTraceEntropy.lean)
is `entropy_layer`, in natural units per $4n$ letters, using Mathlib's
`Dynamics.coverEntropy` on the complex plane with starting set $K_h$.
Both use `conjugacy_word`, which transports the original disk iterate to
$2m$ shifts by [the rim conjugacy](../../TDCSG/Smoothing/RimTopology.lean).
The count includes all shorter periods dividing $m$ and counts starting
sites. The narrower [strip count](../../TDCSG/Smoothing/RimPeriodic.lean)
is $2\cdot 4^m$.

## What a repeated reading can hide

At each half step `mark` records a switch of imaginary side, a stay with
winding one, or a stay with the other permitted winding. Every bi-infinite
ternary sequence lifts uniquely for each initial sign by `exists_mark`,
`itinerary_ext` and `unique_signedCode`. These signs describe actual
points above and below the axis by `SignedCode.mem_side`.

Suppose the marks repeat every $2m$ half steps. If the block has $d$
switches, `SignedCode.transport` multiplies the initial side by $(-1)^d$
under $W^m$. Thus an odd block exchanges the two physical points and an
even block fixes both. In either case $W^{2m}$ fixes both
(`SignedCode.return_iff`). This sign is a classical binary reading.
The [period_two test](../../scripts/smoothing/RimTrace.lean) alternates a switch
and a stay with winding one. The mark pair repeats on every word while
the physical point has least word period two.

For $k$ half steps let $a_k,b_k$ count the even and odd blocks.
Appending the last symbol gives `countParity_succ` and `parity_counts`

$$
(a_0,b_0)=(1,0),\quad (a_{k+1},b_{k+1})=(2a_k+b_k,a_k+2b_k),
\qquad a_k+b_k=3^k,\quad a_k=b_k+1.
$$

The periodicity test `shift_fixed_iff` requires periodic marks and
even parity. Hence `card_shift_fixed` counts $2a_k=3^k+1$ fixed
itineraries at $k>0$. This specializes the endpoint counting method
of [Bowen and Lanford, §2](https://people.math.harvard.edu/~knill/history/lanford/papers/BowenLanford.pdf#page=2).

## Two bounds in the physical metric

We use the separated and spanning sets of
[Bowen, §1](https://doi.org/10.1090/S0002-9947-1971-0274707-X).
At a single positive resolution, nearby layer points have the same
first three sign and winding readings by compactness and discreteness
(`mark_scale`). They therefore agree on two outgoing marks. Choosing a
point per ternary block of length $2m$ gives $9^m$ disjoint dynamical
balls at half that resolution (`separated_layer`).

Conversely, for any positive tolerance, agreement on a window $[-r,r]$
of sign and winding readings suffices for closeness (`window_scale`).
Otherwise nested compact sets give two separated sites with identical
entire itineraries. One side at $-r$ and $2(r+m)$ consecutive marks
fix all windows around times $0,2,\ldots,2m-2$ by `eq_on_block`.
This gives at most $2\cdot 9^r 9^m$ centres (`spanning_layer`).
The factor independent of $m$ disappears in exponential growth.

The argument fixes $h$. It gives no uniform resolution as $h$ shrinks,
no entropy formula on the whole plane or on the forward strip survivor,
and no theorem here for negative rotation. A next test for the boundary
and information tracks is to bound the endpoint error tolerated in
decoding a mark pair as a function of $h$, retaining the initial side
as a separate observation.

## Verification

Run `lake build TDCSG.Smoothing` and
`lake env lean -DwarningAsError=true scripts/smoothing/RimTrace.lean`.
The [public tests](../../scripts/smoothing/RimTrace.lean) check 730 versus 128
at $m=3$, the two parity classes 365 and 364, entropy at $n=7$,
$h=1/200$, and the exchanged pair. The fifteen axiom checks use only
`propext`, `Classical.choice` and `Quot.sound`.
