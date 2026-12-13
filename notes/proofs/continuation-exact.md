# Exact motion domains at the fivefold threshold and in the analytic hull

Authors Eric Vergo and OpenAI GPT-6.3 Astra

Let Ω be the union of the two open disks of radius r about −1 and 1.
A represented motion is an affine isometry given by some word in the
global turns. Its strict domain consists of the starting points where
some word with that global action passes all disk tests strictly.
The identity is available everywhere by the empty word.

## Fivefold strict domains

Take n = 5 and r = necklaceRadius 5. Write N for the eight points of
the necklace. For any represented g different from the identity,

    x ∈ strictDomain(g)  ↔  x, g(x) ∈ Ω and (x ∈ N ↔ g(x) ∈ N).

The first and last turns force both endpoint conditions. A strict path
and its reverse stay within one strict orbit. Since N is a whole strict
orbit, the membership condition follows. For endpoints outside N, the
supercritical endpoint construction supplies the desired strict motion.

Suppose both points lie in N. Take strict paths from x to the upper
corner and from there to g(x), with slopes a and b. At that corner the
two forward turns give a strict loop whose slope c is a primitive fifth
root of unity. If the prescribed slope is m, then m/(ba) is a fifth root
of unity, hence cᵏ for some k. Insert k copies of the loop. Its composite
with the two paths has slope m and value g(x) at x. These data determine
the global affine map.

[FiveExact.lean](../../TDCSG/Continuation/FiveExact.lean) proves the
slope argument for a primitive loop of any order, then specializes to
the necklace in `five_strictDomain_iff`.

## Analytic hull

Suppose n = 5 or n ≥ 7 and r > sec(π/n). Close strict domains under
composition, inversion and extension of a label through connected
open subsets of its endpoint overlap. Then

    Hull(g, x)  ↔  g = id or (g is represented and x, g(x) ∈ Ω).

Each rule preserves representability. A nonidentity label must have
both endpoints in Ω. This follows by induction, dropping identity
factors at composition and using the endpoint overlap at extension.

Conversely put δ = (r − 1)/7. The hull admits a nonzero translation
vector v with (2n + 1)|v| ≤ δ, together with all its rotations through
multiples of 2π/n, on both closed disks of radius 1 + 5δ.
For endpoints of norm at most δ the recentering proof applies. After
each letter, an integer combination of the rotated vectors returns the
current point to the δ-ball. The accumulated correction remains in
their integer span, since a turn permutes the rotated directions. At
the end a final walk cancels the correction exactly. The bounded walk
lemma keeps the steps inside the enlarged disks. This argument uses
only strict letters, composition and reversal of translations.

For general interior endpoints, hull translations by s and t take x
and g(x), respectively, into the δ-ball. The label z ↦ g(z − s) + t
is represented because the two translations and their inverses are.
Apply the small-endpoint result at x + s, prepend translation by s
and append translation by −t. The composite is g everywhere.

The formal proofs are [RecenterRules.of_small_endpoints](../../TDCSG/Continuation/AttainmentRecenter.lean)
and [hull_iff](../../TDCSG/Continuation/AnalyticHullExact.lean). The hull
allows analytic extension. Its endpoint criterion alone does not supply
a strict word.
