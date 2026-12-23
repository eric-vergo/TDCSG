# Recovering the start of a closed rim record

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At either calibrated rim resolution, one unlocated deletion and an unknown
cyclic start leave room for a closed code of optimal order $d^N/N^2$ at all
sufficiently large intact lengths $N$. Here $d=7$ at intermediate resolution
and $d=9$ at fine resolution. For every $N\ge 68$ the construction gives
a finite physical family $A$ with
$$
d^{N-68}\le 2N(N-66)|A|.
$$
In Lean, $m=N-68$, so the intact record has length $m+68$ and
`Separated` and `Closed` are indexed by the surviving length $m+67$.
The intermediate hypotheses are $0<h\le 1/10000$ and
$73h/100\le\epsilon\le 76h/100$. The fine hypotheses are
$0<h\le 1/100$ and $134h^2<\epsilon<h/4$. Both require a nonzero
parameter $n$ for the sampled rim word. The results are
`Centered.intermediate_lower` and `Centered.fine_lower`.
[RimCentered.lean](../../TDCSG/Smoothing/RimCentered.lean)

The upper bound has a main term with denominator
$\lfloor N/2\rfloor(4(N-1)+b)$ and an error term
$N^2q^{N-\lfloor N/3\rfloor}$, where $q$ is the alphabet size.
At both scales $q^2<d^3$, so the error is $o(d^N/N^2)$.
Together the bounds give $\Theta(d^N/N^2)$ for the maximum cardinality
at each fixed calibration. The matching claim is the order of growth.
Closure means that the finite symbolic record obeys the transition rule
across its seam. Physical separation is in the calibrated metric along
the sampled rim word. Actual periodic orbits and an optimal leading
constant remain separate questions. [Closed upper bound](rim-shift-upper.md)

## Balancing and padding

Start with every legal linear payload of length $m+1$.
There are $q d^m$. Each side of the rim supplies two distinct
self-loop letters $a,b$ from the two stay marks, with a legal edge
$b\to a$. Score $a$ by $1$, $b$ by $-1$ and each other letter by
zero. The two sides' score functions have disjoint supports. The sum
of the absolute scores of any word under the two functions is bounded
by its length. One fixed side therefore has at least half the records
with absolute total at most $(m+1)/2$ under its score. Insert one
bridging letter to close each word. Its new length is $m+2$ and its
absolute mean is at most $3/4$.
[RimCentered.lean](../../TDCSG/Smoothing/RimCentered.lean),
[RimCenteredLanguage.lean](../../TDCSG/Smoothing/RimCenteredLanguage.lean)

Cut each closed payload at a minimum of its centered prefix sums,
where the contribution of a letter is its score minus the mean.
Every new prefix sum is nonnegative, including prefixes that cross
the original end, because the total centered score vanishes. The
chosen rotation index and the rotated payload together recover the
original payload. Forgetting that index costs at most a factor $m+2$.
The minimum argument is proved directly in Lean.
[RimCenteredBasic.lean](../../TDCSG/Smoothing/RimCenteredBasic.lean),
[Dvoretzky and Motzkin's cycle lemma](https://doi.org/10.1215/S0012-7094-47-01423-3)

For a rotated payload $w$, use the padded word $a^{32}u w v b^{32}$.
The two bridges $u,v$ provide legal adjacencies, and the last letter
joins the first by the edge $b\to a$. Let $\mu$ and $\nu$ be the
payload and padded means. Both have magnitude at most $3/4$.
After the first bridge and $j$ payload letters, the padded centered
sum is at least
$$
32+s(u)-33\nu+j(\mu-\nu).
$$
At $j=0$ this is at least $31-33\nu$. At $j=|w|$ it equals
$32+33\nu-s(v)$ because the padded score is $|w|\mu+s(u)+s(v)$.
Both endpoint bounds exceed two. The affine bound therefore exceeds
two at every cut through the payload and at the cuts immediately
inside the bridges. The two constant guards cover the remaining cuts.
[RimCenteredSurvivor.lean](../../TDCSG/Smoothing/RimCenteredSurvivor.lean)

## Recovery after deletion

Suppose the lost letter has score $c$. A prefix of the surviving word
of length $i$ corresponds to an intact prefix of length $i+e$,
where $e\in\{0,1\}$ indicates whether that intact prefix includes
the deletion. The surviving mean is $(N\nu-c)/(N-1)$. The new
centered sum minus the old one is
$$
(c-\nu)\left(\frac{i}{N-1}-e\right).
$$
Its magnitude is at most two. The Lean proof aligns prefixes and
suffixes so the side without the deletion is unchanged as a list.
It bounds the effect of the mean shift on that side and uses that the
total centered score is zero. Cuts within either guard have the
strict sign directly from their constant score and the surviving
mean strictly between $-1$ and $1$. Thus all proper nonempty centered
prefix sums of the survivor are positive.
[RimCenteredSurvivor.lean](../../TDCSG/Smoothing/RimCenteredSurvivor.lean)

Any other cyclic start has a proper prefix back to the original cut
whose centered sum is negative. A common cyclic deletion output
therefore forces equal linearly ordered survivors. The repository's
ordinary single-deletion checksum uses the symbol sum modulo $q$
and the weighted ascent sum modulo $N$. Keep a largest class among
the $qN$ possible checksum values. The symbol sum recovers the
missing letter and the ascent checksum separates surviving insertion
positions up to equality of their reconstructed words. The Lean
proof uses `checksum_unique` for this step. Finally, `realize`
takes the symbolic code to a physical family of the same size and
transfers its closure and separation. The costs of choosing a side,
forgetting a rotation and choosing a checksum class give the stated
bound.
[RimDeletionChecksum.lean](../../TDCSG/Smoothing/RimDeletionChecksum.lean),
[RimShiftRealize.lean](../../TDCSG/Smoothing/RimShiftRealize.lean),
[Tenengolts's nonbinary single-deletion code](https://doi.org/10.1109/TIT.1984.1056962)

The seam argument compares cyclic rotations of complete survivors.
Mutually uncorrelated codes impose a prefix–suffix condition across
words. The centered property concerns the cuts of each survivor. For a fixed
budget of $t$ deletions, the displayed identity suggests using guards
of length $16(t+1)$. Iterating it bounds the change in each aligned
centered sum by $2t$. Both guards still survive and the affine
interior bound exceeds $2t$. This is a written extension of the
seam argument. A checked physical size bound would also need a
linear multiple-deletion packing argument for the padded language. [Levy and Yaakobi on mutually uncorrelated codes](https://arxiv.org/abs/1804.05371)

## Public checks

The downstream script imports `TDCSG`. It checks the two calibrated
72-letter examples with at least three intermediate-scale seeds and
at least eight fine-scale seeds. It also checks all deletion positions
of one guarded symbolic payload, a cyclic loss collision whose
specified linear survivors differ, and failure of strict positivity
for a flat score. The two physical bounds and the centered-cut
lemmas depend only on `propext`, `Classical.choice` and
`Quot.sound`. [RimCentered.lean](../../scripts/smoothing/RimCentered.lean)

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/smoothing/RimCentered.lean
```
