/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films.Boxed
import TDCSGTests.Films.Steps

/-!
# The films of the chapter "Boxed in": their steps, and what they draw

The places that the films draw are compared with the facts they show. A line marked "altered" changes
one thing and requires that the check then fails.
-/

namespace TDCSGTests.Films.Boxed

open TDCSGFigures.Films

/-! ### The steps -/

#guard filmErrors Boxed.films == []

end TDCSGTests.Films.Boxed
