# Stable classical orbit readout

Eric Vergo and OpenAI GPT-6.3 Astra

[FoldStable](../../TDCSG/Walls/FoldStable.lean) proves that for $r>0$ there
is a globally 1-Lipschitz real function invariant under every fivefold disk
word and nonconstant on the closed disk union exactly when

$$r<S=2\sqrt{4-\sqrt 5}.$$

For $r\ge S$ continuity alone forces constancy on the disk union, since
each orbit there is dense. The endpoint belongs to this case.

For $r<S$ choose a slightly larger radius $t$. If $r<2$, take $t<2$ and
use the singleton orbit of the left center. Otherwise choose $t<S$ and
use the finite necklace orbit. Either choice gives a finite orbit $O$ at
$t$ with a point $p$ in the open left disk at $r$. Set

$$f(x)=\min(t-r,\operatorname{dist}(x,O)).$$

The distance function and its truncation are 1-Lipschitz. When a generator
turns $x$, any reference point closer than $t-r$ also turns in the larger
disk, preserving their distance. This gives forward invariance of each
sublevel set. Finite order supplies inverse invariance, so every disk word
preserves $f$. This part works for any two nonzero orders and nonempty
invariant set at the larger radius.

Along a sufficiently short segment $p+s$ with $s\ge0$, isolation of $p$
gives $f(p+s)=s$. The theorem `robust_symbols` places any finite nonempty
alphabet on this segment at spacing $3ε$. A coordinate error of norm at
most $ε$ around **any** image under the disk group still decodes correctly.
The allowed noise bound depends on radius and alphabet size. This is a
classical existence result. It does not establish a quantum recovery map or
a finite-precision algorithm to evaluate the readout.
