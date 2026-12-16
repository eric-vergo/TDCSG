/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude, OpenAI GPT-6.3 Astra
-/
import VersoManual
import VersoBlueprint
import TDCSG.CriticalRadius.Five
import TDCSGBlueprint.TwoDisks
import TDCSGFigureTheorems

open Verso.Genre Verso.Genre.Manual Informal PILeanVerso

#doc (Manual) "Proof of the main theorem" =>

%%%
tag := "main-theorem"
%%%

This chapter joins the two halves. Let $`R=\sqrt{3+\varphi}`. Part I shows that $`GG_5(r)` is
infinite for every $`r\ge R`, and Part II shows that it is finite for every $`r<R`. Together they
decide every radius, which is the {bpref "critical_radius_five"}[main theorem] stated in
Chapter 2: $`GG_5(r)` is finite if and only if $`r<R`, and the critical radius of order five is
exactly $`R`.

::::proof "critical_radius_five" (uses := "subcritical, threshold_infinite, critical_radius_of_iff")
:::figure TDCSGFigures.radiusThreshold (label := "threshold-classification") (inline := true) (links := TDCSGFigures.radiusThreshold_full) (alt := "Two half-lines meet at R. The finite half ends at an open ring and the infinite half begins at a filled dot.")
The open ring excludes $`R` from the finite half. The filled dot includes it in the infinite half.
:::

For real $`r<R`, the {bpref "subcritical"}[finite half] gives a finite group. For
$`r\ge R`, the {bpref "threshold_infinite"}[infinite half] gives an infinite orbit of zero,
so the group is infinite. Equality belongs here because the words on the chord can turn points
on the boundary of a closed disk.

Thus $`GG_5(r)` is finite exactly when $`r<R`. The radii with an infinite group form the closed
half-line $`[R,\infty)`, whose infimum is $`R`. By definition this is the critical radius.
::::

The equivalence is the Lean theorem `TDCSG.CriticalRadius.finite_GG_five_iff`, and the value of
the critical radius is `TDCSG.CriticalRadius.criticalRadius_five`; both appear in the Lean panel
of the main theorem. The library records three further consequences.

:::corollary "five_corollaries" (lean := "TDCSG.CriticalRadius.sSup_setOf_finite_GG_five, TDCSG.CriticalRadius.infinite_GG_five, TDCSG.CriticalRadius.infinite_orbit_zero_five") (uses := "critical_radius_five, threshold_infinite")
The supremum of the radii $`r` at which $`GG_5(r)` is finite is $`R`. For every $`r\ge R`,
the critical radius included, the group $`GG_5(r)` is infinite and the orbit of zero is infinite.
:::

:::proof "five_corollaries"
By the main theorem the radii with a finite group form the open half-line $`(-\infty,R)`, whose
supremum is $`R`. The other two statements are the infinite half.
:::

Both endpoints of the threshold are therefore settled: below $`R` every orbit is bounded by one
number depending only on $`r`, and at $`R` a single orbit, that of zero, is already infinite. The
Lean proof `TDCSG.Five.finite_GG_of_lt` uses density and compactness to obtain a block length
without needing its explicit value.
The written proof of the finite half, the note
{repoFile "notes/proofs/sharp-lower-bound-n5-pentagrid.md"}[Integer coordinate barriers for the fivefold disk rotations]
(`notes/proofs/sharp-lower-bound-n5-pentagrid.md` in the repository), makes the bound explicit.
For $`0\le r<R`, Lemma 4 of that note in Section 3 says that every
$`M` consecutive levels contain a good level (the note writes $`N` for $`M`). Its proof takes
for $`M` a Fibonacci number at most $`2L/\eta`, and the last paragraph of Section 4, “Uniform
confinement and the group”, evaluates this as $`M\le16\sqrt5/\delta`, where
$`\delta=R^2-r^2`. This $`M` plays the role of $`2K+1` for the recurrence bound $`K` of
Chapter 6. By the paragraph “Orbits are uniformly bounded” of Section 4, every orbit then has at
most $`1+10(2M+7)^5` points. Lean proves the explicit recurrence estimate
(`TDCSG.Five.exists_fib_isGoodLevel`) and the orbit bound for the same block size
(`TDCSG.Five.exists_fib_encard_orbit_le`).

To see the count, fix $`0\le r<R`. The same $`M` works for every window, coordinate and
block start. Each reachable coordinate lies between $`-M-3` and $`M+3`, inclusive.
That gives $`2M+7` choices in each of five positions. Each label goes with two possible
centers and five directions in the {bpref "subcritical"}[orbit formula]. Allow one more
point for the seed itself. Different triples can give the same point, so this count gives
an upper bound.
