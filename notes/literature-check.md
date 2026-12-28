# Independent check of the literature behind the critical-radii paper

Authors: Claude

This note checks the citations, the novelty claims and the related-work section of
[critical-radii.tex](../paper/critical-radii/critical-radii.tex) and
[critical-radii.bib](../paper/critical-radii/critical-radii.bib), and tests
[literature-critical-radii.md](literature-critical-radii.md). Web sources were opened on 21 December 2026.
A search cannot prove that a result is new.

## Main findings

1. **Unpublished prior claims by coauthors of the 2023 paper.** On 10 July 2023 the forum user *benpuzzles*
   (Benjamin Streeter, by context) announced a proof that $GG_{10}$ is infinite at $\sqrt{4-\varphi}$, by an infinite orbit of the
   origin, and "asymptotic upper and lower bounds on the jumbling transitions for all n>=7". He said a journal submission was planned.
   ([Archived page 14 of the thread](http://web.archive.org/web/20240530071122/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=650).)
   The post states no bounds and gives no proof. No paper or preprint was found. It bears directly on the upper bound at
   $n=10$ and on both large-order theorems. The draft and the earlier note do not mention it.
2. **No proof of finiteness up to the critical radius was found for any order**, so that claim survives.
3. **The equivalence "infinite group iff infinite orbit" was a named open problem on the forum before 2023**, with the method the
   draft uses suggested there. No proof was found, but credit is missing.
4. **One wrong citation.** Bédaride and Cassaigne is volume 84, pages 303–324, not volume 83, pages 301–323.

## 1. Bibliography, entry by entry

"Opened" means the text was available and the relevant parts were read or searched, unless a narrower scope is given.

| Key | Source opened | Result |
| --- | --- | --- |
| hkrsv | Local PDF; [arXiv](https://arxiv.org/abs/2302.12950); [Bridges archive](https://archive.bridgesmathart.org/2023/bridges2023-29.html) | Correct. See the two wording problems below. |
| wu | [Repository record](https://repository.tudelft.nl/record/uuid:ee0c82fe-e3a1-4e5c-b922-e46b40885948) and full PDF | Correct. The title page gives the first name, Jinny. "Treats $k$ disks numerically" is too broad: the estimates are for three disks, one four-disk example, and two disks (Table 5.1). |
| fp2023 | [Directory](https://github.com/google-deepmind/formal-papers-2023/tree/HEAD/arxiv/2302.12950), README and all eight Lean files; not built | Correct. The repository changes, so cite a commit. |
| tdcsg | [Repository page](https://github.com/eric-vergo/TDCSG) resolves; contents not checked against the paper | The author field is the project name. Name the authors. |
| engel | [PDF](https://www.puzzleatomic.com/circlemanpart2.pdf) | Correct (first printing December 2019). Pages 98, 102–106 and 141–171 read. |
| gossow | [AMSI PDF](https://vrs.amsi.org.au/wp-content/uploads/sites/92/2020/01/gossow_martin_vrs-report.pdf) | Data correct. The description is incomplete, see section 3. Add the URL. |
| lv14 | [1406.6910](https://arxiv.org/abs/1406.6910) | Preprint data correct. Published as *Renormalization of one-parameter families of piecewise isometries*, Dynamical Systems 31 (2016), 393–465, [DOI](https://doi.org/10.1080/14689367.2016.1153605) (Crossref data). |
| lv15 | [1508.05885](https://arxiv.org/abs/1508.05885) | Correct. No journal version was identified. |
| ah | [1102.4310](https://arxiv.org/abs/1102.4310) | Preprint data correct; the scaling constant is a Pisot number. Published in Discrete Contin. Dyn. Syst. 33 (2013), 4375–4400, [DOI](https://doi.org/10.3934/dcds.2013.33.4375) (Crossref data). |
| bc | [0912.5263](https://arxiv.org/abs/0912.5263); [journal page](https://academic.oup.com/jlms/article-abstract/84/2/303/815867) | **Wrong volume and pages.** The journal gives 84 (2011), 303–324. The wrong numbers are in the arXiv journal reference. |
| schwartz | [1006.2782](https://arxiv.org/abs/1006.2782) | Correct. |
| ruk8 | [1712.01130](https://arxiv.org/abs/1712.01130) | Correct; the text is in Russian. English: Doklady Math. 98 (2018), 334–337 (Crossref data). |
| ruk10 | [1812.01433](https://arxiv.org/abs/1812.01433) | Correct; the text is in Russian. Published in Chebyshevskii Sbornik 20(2) (2019), 411–446 (Crossref data). |
| agpr | [1805.00245](https://arxiv.org/abs/1805.00245); [journal page](https://doi.org/10.1017/etds.2018.112) resolves | Correct: 40 (2020), 1153–1179. |
| bfs | [2607.28893](https://arxiv.org/abs/2607.28893) | Correct. |
| pete | [math/0507457](https://arxiv.org/abs/math/0507457); [journal page](https://doi.org/10.1214/07-AOP373) resolves | Correct. It uses a height function, as the draft says. |
| hooper | [1103.6046](https://arxiv.org/abs/1103.6046) | Data correct. The description does not fit, see section 3. |

No entry was impossible to open.

**Wording about the 2023 paper.**

- The introduction applies the quotation about the limit point and the disk boundary to $n=8,10,12$. In the paper it follows the
  constructions for 8 and 12 only. For 10 the paper gives a trigonometric derivation like the one for 5.
- After Theorem 2 the paper says that a proof is omitted for space that the single generator $ab^{-1}$ behaves in the same way at $n=5$.
  That is an announced element of infinite order in $GG_5$ at the critical radius. Placeholder A and the open question
  on elements of infinite order should say so.

## 2. Novelty claims

Search terms not recorded in the earlier note included "jumbling", "unbandaging", "doctrinaire", "Gizmo Gears", the coauthors'
names with "asymptotic" and "sequel", finite orbits of piecewise isometry groups, and arXiv date-limited queries
(2023 to December 2026) for piecewise isometries, piecewise rotations and outer billiards. GitHub code search was also used.

### Finiteness below the four closed forms

No earlier proof found.

- **Wu's thesis states the exact value for $n=5$ and does not argue it.** After Theorem 3 (infinite at $\sqrt{3+\varphi}$)
  it says that the 2023 paper gives this as the exact critical radius. That paper proves only the upper bound.
- **The DeepMind directory proves no lower bound.** Its statements on critical radii are `infinite_twoDiskOrbitComplex_five_zero`,
  `infinite_twoDiskGroup_five_algRadiusFive` and `criticalRadius_five_le`. It also proves both directions of the crystallographic dichotomy,
  monotonicity in the radius, that the group is finite when one radius is at most 1, the four minimal polynomials, the
  exact distance of the constructed point for $n=10$ and of the limit points for $n=8,12$, and a
  three-disk example. The earlier note omits the limit points. No infinitude is proved at 8, 10 or 12. No `sorry` or added axiom was found by text search.
- **The forum supports novelty as of June 2022.** The user *will_57*, whose profile links to William Kretschmer's web page, wrote on
  22 June 2022 that finiteness below the radius could not be proved, even for $n=5$
  ([page 13](http://web.archive.org/web/20240530071124/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=600)).
- Enright gave a heuristic for finiteness below $\sqrt{3+\varphi}$: a shrunken disk makes the point miss a move and return (Engel, pp. 143–144). It is not a proof.
- The search index describes a public repository `eric-vergo/critical-radius-five`, with a proof for $n=5$ and a pull
  request for 8, 10, 12. It returns 404. It appears to be the same project's earlier home. If so it is not competing work,
  but the paper may want to record the earlier public date.

### Infinite at the closed forms

For $n=5$ this is known, as the draft says. For $n=10$ see main finding 1: an unpublished proof is claimed. For 8 and 12 no proof was
found; the constructions were conjectural.

### Infinite group, infinite orbit, and the critical radius

No proof found. The history is richer than the draft says.

- 2013: Hearn asserts without proof that a jumbling configuration has a boundary point with infinite image (Engel, p. 72).
- 2016: will_57 asks how to exclude finite but unbounded orbits on the boundary (Engel, pp. 158–160).
- 2 February 2022: will_57 calls the question open and suggests showing that the set of points with at most $k$ images is open
  ([page 11](http://web.archive.org/web/20230429111332/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=500)).
  Lemma `lem:near` is a version of this step, with a weaker bound that suffices.
- Monotonicity in the radius was proved by Hearn on the forum (Engel, p. 106), before the 2023 paper.

### Boundary orbits

Two arguments by will_57 are missing from the draft and the note, which stop at Engel's page 156.

- Pages 157–158: at $n=5$ and the critical radius, almost every point of the segment has an infinite orbit that never meets the
  boundary. This answers his own question. The Lean module
  [`BoundaryFreeOrbit`](../TDCSG/CriticalRadius/BoundaryFreeOrbit.lean) proves existence of such orbits for general $n$, so it extends his result and should credit him.
- Pages 162–164: at any radius, an infinite orbit that avoids the boundary comes arbitrarily close to it.

By my own reasoning, not found in a source, the second argument and Lemma `lem:near` give more than Corollary `cor:boundary`:
the set of points with infinite orbit is closed, so at **every** radius with an infinite group some boundary point has an infinite orbit.
This should be checked before use.

### Density threshold

No statement of $2\sqrt{4-\sqrt5}$, of $T(n)$, or of any threshold for all orbits to be dense was found.

### Order seven

No proved bound or exact value found. All earlier figures are numerical or conjectural.

- Hearn: 1.6235789 to 1.623579. This lies above the proved upper bound 1.623576155884372, so it is refuted.
- Rokicki, 3 October 2022: the orbit of the origin is finite at 1.62357411063, with 37,238,893,877 points in the overlap
  of the disks, and has more than $2.5\cdot10^{11}$ points in the overlap at 1.623575 (page 13; he counted only there). The first is a computation for one point, not a bound for the group.
- Vergo, 2022: a construction giving 1.6231892…, later doubted on the forum.
- Enright, May 2024: a cubic with root 1.62357492…, offered as a guess (page 14).

### Large orders

No published asymptotics found, but see main finding 1. In April 2022 Streeter conjectured from data that $\sec(3\pi/n)$ is an upper bound for all $n>6$
([page 12](http://web.archive.org/web/20230429111335/https://twistypuzzles.com/forum/viewtopic.php?t=25752&start=550)).

### Mixed orders

Nothing found on $(2,n)$ being twice $(n,n)$.

## 3. Related-work section: credit and accuracy

**Missing credit**

1. Streeter's 2023 announcement, main finding 1. The authors should ask him and the other coauthors what was proved.
2. The closed forms for 8 and 12 are Streeter's, posted 15 May and 21 June 2022 (pages 12 and 13). The draft traces only 5 and 10 to their source.
3. The forum history of the infinite-orbit question and will_57's boundary arguments, section 2 above.
4. **Gossow, Section 7.** Theorem 7.5 is a crystallographic dichotomy for the unrestricted rotations. Conjecture 7.2 says that the set of cut
   centres for two disks of radius 2 is infinite exactly for noncrystallographic angles. This predates Theorem 1 of the 2023 paper. The earlier note says there is nothing on
   thresholds and misses the conjecture. By my reading that set is the orbit of the two centres at
   radius 4. Since $4\ge T(n)$, Theorem `thm:second` would then prove the conjecture. This needs a check, and is worth a sentence if right.
5. W. Kretschmer, *Groups in Circle Puzzles*, Game & Puzzle Design 3(2), 2017, 15–26. The 2023 paper names it as the start of the group-theoretic study.
   Its [first page](http://gapdjournal.com/issues/issue-3-2/gapd-3-2-03-groups-sample.pdf) is free and was read; the rest was not.
   It concerns finite groups of circle puzzles.
6. Outer billiards for the dodecagon: Rukhovich, [1809.03791](https://arxiv.org/abs/1809.03791). The paper cites 8 and 10 but not 12, though its sentence covers all
   quadratic orders. For the pentagon the usual first reference is Tabachnikov, *On the dual billiard problem*, Adv. Math. 115 (1995), 221–249 (Crossref data only).
7. Optional: Peres and Rodrigues, Ergodic Theory Dynam. Systems 45 (2025), 2194–2232, [DOI](https://doi.org/10.1017/etds.2024.53), prove
   non-trivial embeddings of almost every interval exchange of genus at least 2 (abstract read).

**Overstated or inaccurate**

1. "The groups were introduced in" the 2023 paper. The name and general definition were. The two-disk systems and critical radius were studied on the
   forum from 2013 (Bram Cohen asked for the smallest radius, Engel p. 70) and by Gossow in 2020.
2. "Counting signed crossings … is also the approach" in Hooper. That paper uses renormalization and a drift argument. The sentence fits Pete.
3. The abstract says the four values "were known from constructions". For 8 and 12 they were conjectural. "Known or conjectured" is accurate, and
   the proof of infinitude at 8 and 12 also appears new.
4. "This settles one of the questions" on Engel's pages 153–156. Say which: whether an infinite orbit in the interior forces one on the boundary.
   The corollary covers the critical radius only. The other question there was answered on pages 157–158.

The sentence that no earlier finiteness proof was found is fair and suitably hedged.

## 4. Limits

- Archived forum pages 10–14 were searched by keyword and read in part. Pages 2–9 were seen only through Engel's excerpts. The live forum
  refuses access, and nothing after May 2024 was seen. Images in posts, including Streeter's plot of the bounds, were not available.
- A forum post of February 2022 says that a 1996 work by A. Goetz treats the two-disk system for orders 3, 4 and 6 in its Proposition 1.1. The two
  Goetz papers linked nearby do not contain it. The 1996 thesis (University of Illinois at Chicago) was not
  accessed. It should be checked for the finite direction of the dichotomy.
- Semantic Scholar refused the citation query. Google Scholar and MathSciNet were not searched. OpenAlex lists no citing work.
- The videos of Hearn's 2023 talks were not watched.
- Mathematical proofs in the draft were not checked here.
