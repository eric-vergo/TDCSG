# Point codes for a finite family of disk permutations

Authors: Eric Vergo, OpenAI GPT-6.2 Sol

Fix a finite set `E` of actual disk permutations and a nonempty open ball `U` in the plane. There is a nonempty open ball `V ⊆ U` on which every pair `g,h ∈ E` either agrees everywhere or has disjoint images `g(V)` and `h(V)`. The statement holds for two disks of arbitrary radii and rotation orders.

Each generator and its inverse agrees locally with a plane isometry off the boundary circle of its disk. Any nonempty open ball contains a smaller open ball on one side of that circle. For a product `g h`, first choose a ball on which `h` agrees with an isometry. Its image is an open ball, so refine the image until `g` agrees with an isometry there and pull that refinement back through the isometry for `h`. This gives a local isometry for every disk permutation. For a pair of errors, refine the ball so both act by isometries. If the two errors differ at a site, choose a ball about that site whose radius is at most half the distance between the two images. The two image balls are disjoint. If there is no such site, the errors already agree throughout the ball. Both conclusions persist on smaller subballs, so finitely many pairwise refinements give `V`.

Let `q` be the centre of `V`. For any sites `x,y ∈ V` and errors `g,h ∈ E`, the equation `g(x) = h(y)` holds exactly when `x = y` and `g(q) = h(q)`. In the agreement case this follows from injectivity. In the disjoint case neither pair of images collides. Thus the overlaps of errored point states satisfy the Knill–Laflamme equations with scalar `α(g,h) = δ(g(q),h(q))`, where `δ` is 1 on equal sites and 0 otherwise. The same equations hold for any injectively indexed subset of `V`. The ball has cardinality continuum since it contains a real interval and lies in the complex plane.

The word ball of budget `B` is the finite set of group elements represented by words of length at most `B` in the two generators and their inverses, with duplicate permutations identified. Every group element is represented by a word. For any fixed finite family, the maximum length of chosen representatives gives one budget covering that family. The empty word supplies the identity at every budget. In particular, if the word ball satisfies the equations on a point code, each word in the budget fixes either every code site or none, by comparing it to the identity on the diagonal.

For every positive radius, every finite budget and every alphabet size, the code can be placed inside any specified nonempty open ball in the disk union. The same is true for a continuum of sites for each fixed finite family. The permitted subball can depend on the family. In the pentagonal case the threshold `necklaceRadius 5` governs the whole group at once. At and above that radius, the full-group conditions imply equality of any two sites having the same stabilizer in the closed disk union, so an alphabet of two distinct sites cannot satisfy those conditions there.

- [Local isometries and simultaneous separation](../../TDCSG/Walls/FiniteErrorsGeometry.lean)
- [Knill–Laflamme equations, continuum codes and word budgets](../../TDCSG/Walls/FiniteErrors.lean)
- [Full-group point codes](../../TDCSG/Walls/FoldKnillLaflamme.lean)
- [Full-group radius threshold](../../TDCSG/Walls/FoldCodeThreshold.lean)
