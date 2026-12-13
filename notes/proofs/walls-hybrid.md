# A joint classical and quantum decoder

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Every synchronized pair fold admits a single Borel decoder for the residual
and the orientation. It works when independent disk words act on the two
sites and when the observed pair is reversed.

For a known erased register of the nonconstant complement code, a single
decoder works across the whole plane. The surviving tuple gives the same
classical residual as the original point, and tracing out the physical
syndrome recovers every logical matrix unit at that residual. The collective
word on the surviving registers can depend on the erased bit. This includes
the four-site qutrit.

## Decoding the ordered pair

Enumerate triples consisting of two inverse words and one choice of order.
Each candidate moves the observed sites by the two words and then applies
the chosen order. The set on which a candidate returns to the fold image
is Borel, since finite disk words are Borel and the fold is a measurable
embedding. Choose the least successful candidate on the union of these
sets. On a valid observation the actual inverse words give a success. The
inverse fold and the nearest-address residual map yield the decoded residual.

Every success exhibits two orbit relations between its tentative input and
the true one. Swap exclusion forces the orientation, and the independent
orbit law forces the residual. The Borel decoder extends to all pairs and
its value is specified on every valid observation. The first-success rule
uses the exact complex sites and Borel membership in the fold image.
[Pair decoder](../../TDCSG/Walls/HybridPairDecoder.lean)

## Decoding the surviving registers

For $N=n+2$ even, a nonconstant complement pair leaves both symbols after
erasure. The surviving bit pattern normalized to the erased bit has even
weight. Its length is odd, so the observed label of odd multiplicity is
the image of the erased bit, and the other label has even multiplicity.
Reading the tuple in that order gives the logical word and the ordered
physical syndrome. This basis decoding works for every distinct pair of
complex labels, before using any knowledge of the plane point. Applying
the pair decoder to the physical syndrome gives the residual and tells
whether the erased bit was zero or one.

The coherent decoding separates the logical basis coordinate from the
syndrome without measuring the individual survivor labels. To recover
the logical state, retain the residual of the syndrome as a classical
output and trace over the syndrome. On a residual event $U$, each branch
contributes half of the input matrix unit when the residual lies in $U$.
The two erased-bit branches sum to the entire unit. Every matrix entry
uses the same decoder and the same classical event family. The finite
mixture law follows by summing these entries over the input points.
[Hybrid erasure decoder](../../TDCSG/Walls/HybridErasure.lean)

The dimension is $2^{N-2}-1$. In particular, the representatives `0011`,
`0101`, and `0110` preserve all nine qutrit matrix units, including the
off-diagonal ones, at every fixed plane input. [Complement code](walls-erasure-code.md)

## What the output retains

The original Penrose address cannot be recovered after an unknown common
disk word. Two different vertices have the same residual zero, and a common
word can send the encoded sites of the first vertex exactly to those of the
second. Those two possible inputs then have identical observed pairs. The
same ambiguity remains after erasure.

The syndrome trace removes coherences across different residuals. Each
ordered syndrome determines one residual, so a pair of syndrome labels
from different residuals contributes zero to the trace. At equal residual,
an outer product between two branches survives only when the two ordered
syndromes agree. Thus the recovery preserves a logical superposition for a
fixed plane input and reports the residual as classical information.
[Hybrid trace formula](../../TDCSG/Walls/HybridErasure.lean)
