/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.6
-/
import TDCSGFigures.Films
import TDCSGTests.Films.Boxed
import TDCSGTests.Films.Centers
import TDCSGTests.Films.Chord
import TDCSGTests.Films.FrontAndTwoDisks
import TDCSGTests.Films.OtherChords
import TDCSGTests.Films.OtherWalls
import TDCSGTests.Films.Samples
import TDCSGTests.Films.SurveyAndProof
import TDCSGTests.Films.WallsFirst
import TDCSGTests.Films.WallsLast
import TDCSGTests.Films.WallsMiddle

/-!
# The films

Each part of the films has a test module of its own, `TDCSGTests.Films.<Part>`, which checks the steps
of its films and compares what they draw with the facts. This module joins them.
-/

namespace TDCSGTests.Films

open TDCSGFigures.Films

-- No two films have the same name, since the name is that of the files.
#guard (films.map (·.name)).Nodup

end TDCSGTests.Films
