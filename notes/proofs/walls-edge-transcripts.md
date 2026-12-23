# Finite disk transcripts of Penrose edges

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

Fix the closed fivefold disk action with centres $-1,1$ and seed $0$.
Write $R=\sqrt{3+\varphi}$ for the first infinite-orbit radius and set
$r=5/2$. Choose either one-sided Penrose tiling and a placed rhomb
containing the origin. After sufficiently deep golden deflation, a
side of this actual placed rhomb has both endpoints in the open ball
of radius $r-R$ in the zero orbit. The side and arbitrarily near pairs
of unused orbit sites have the same directed displacement and admit
the same all-active word taking the first endpoint to the second.
[`placed_penrose_edges` and `exists_placed_edge_at_five_halves`](../../TDCSG/Walls/EdgeTranscriptAdaptive.lean)

For every finite depth, such a pair can also match the complete
membership record of both endpoints for all signed words up to that
depth. A membership bit uses the actual action, including idle turns
and the closed-disk convention. The competitors are common translates
of the side by nonzero golden chord shifts tending to zero, and both
endpoints lie outside the entire scaled vertex set. The transport word
is chosen before the depth and works on all sufficiently small shifts
in the sequence. The crop form of the result holds for any $r>R$ with
$r^2$ nonintegral over $\mathbb Z$, for each bounded crop and all
sufficiently deep scales.
[`eventually_penrose_edge_collision` and `eventually_penrose_edge_transport`](../../TDCSG/Walls/EdgeTranscript.lean)

The stability proof uses the finitely many disk tests at prefixes of
bounded length. Away from a rim, each test survives a small change
in the starting point. Matching the earlier membership bits preserves
distance under the actual earlier turns, giving the induction on
prefix length. In the zero orbit the squared distance to either centre
is algebraically integral, by the cyclotomic form of the sites and
complex conjugation. The square $25/4$ therefore excludes rim contacts
at every depth. Central orbit membership persists along the golden
module shifts, and local finiteness of the scaled tiling excludes both
shifted endpoints from the target for all sufficiently small nonzero
shifts in the sequence.
[`OffRims.eventually_same`](../../TDCSG/Walls/EdgeTranscriptBasic.lean) ·
[`offRims_of_not_isIntegral` and `eventually_collision`](../../TDCSG/Walls/EdgeTranscript.lean) ·
[Central zero-orbit characterization](../../TDCSG/Physics/SingleSeed.lean)

A deterministic adaptive rule can query either endpoint by applying
any finite signed word there and asking the membership bit for one
more letter. A halting run on the side uses finitely many probes, so
the maximum queried prefix length plus its final letter bounds the
record needed to reproduce that run. Every finite acceptance therefore
also accepts arbitrarily near unused pairs, even with the displacement
fixed. The competitor cutoff can depend on the run. The observation
model supplies disk bits, with coordinates, arrow marks and the words
that originally reached the sites from zero outside the model. The
argument compares bounded records for each depth separately. At radius
one the left-disk bit at zero changes under arbitrarily small positive
real shifts, which checks the role of rim exclusion.
[`Halts.exists_depth` and `Halts.exists_off_target`](../../TDCSG/Walls/EdgeTranscriptAdaptive.lean) ·
[Joint adaptive and transport test and rim control](../../scripts/walls/EdgeTranscript.lean)

For the relation between finite records and open sets, see the
[returning-word criterion](registration-synthesis.md). The
[independent tests](referee-report-edge-plate.md) require a nonempty
shared word and check an adaptive rule that both accepts and rejects.

## Verification

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG.Walls
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DautoImplicit=false -Dlinter.mathlibStandardSet=true -Dlinter.style.longLine=true \
  scripts/walls/EdgeTranscript.lean
```

The script imports `TDCSG.Walls`. The 17 axiom checks report only
`propext`, `Classical.choice` and `Quot.sound`.
