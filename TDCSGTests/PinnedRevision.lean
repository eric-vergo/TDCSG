/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import TDCSGBlueprint.PinnedRevision

/-!
# The pinned revision of a dependency, from crafted manifests

`TDCSGBlueprint.PinnedSource.treeUrl` on small manifests: it takes the named package (not the
first), its pinned `rev` (not `inputRev`), drops `.git` and adds `subDir`; it refuses a short
hash, a repository off GitHub, a URL that names no repository `owner/name`, a path dependency, a
package without URL and a missing package, each with an error that says so. The `#guard` lines
are checked when the module is built, which `lake test` does.
-/

namespace TDCSGTests.PinnedRevision

open TDCSGBlueprint.PinnedSource

/-- A commit hash. -/
def hashA : String := "11afe5e30105914a412551f4e0c042710345c459"

/-- Another commit hash. -/
def hashB : String := "02159cd8cb5b69babf94817cdeabb93064d6f0e1"

/-- A manifest entry of a Git dependency. -/
def git (name url rev : String) (inputRev : String := rev) (subDir : String := "null") : String :=
  s!"\{\"type\": \"git\", \"name\": \"{name}\", \"url\": \"{url}\", \"rev\": \"{rev}\", " ++
    s!"\"inputRev\": \"{inputRev}\", \"subDir\": {subDir}}"

/-- A manifest with the given package entries. -/
def manifest (entries : List String) : String :=
  "{\"version\": \"1.1.0\", \"packages\": [" ++ ", ".intercalate entries ++ "]}"

/-- The error of a result, if it is one. -/
def errorOf : Except String String → Option String
  | .error e => some e
  | .ok _ => none

/-- Two packages, the named one second; `inputRev` differs from `rev`. -/
def two : String := manifest [
  git "mathlib" "https://github.com/leanprover-community/mathlib4" hashB (inputRev := "v4.36.0"),
  git "VersoBlueprint" "https://github.com/eric-vergo/verso-blueprint.git" hashA
    (inputRev := hashB)]

#guard (treeUrl two "VersoBlueprint").toOption ==
  some s!"https://github.com/eric-vergo/verso-blueprint/tree/{hashA}"
#guard (treeUrl two "mathlib").toOption ==
  some s!"https://github.com/leanprover-community/mathlib4/tree/{hashB}"
#guard errorOf (treeUrl two "verso") == some "lake-manifest.json has no package verso"

-- a package in a folder of its repository
#guard (treeUrl (manifest [git "p" "https://github.com/o/r" hashA (subDir := "\"verso\"")])
  "p").toOption == some s!"https://github.com/o/r/tree/{hashA}/verso"

-- a short hash, or a branch, is not a pin
#guard errorOf (treeUrl (manifest [git "p" "https://github.com/o/r" "11afe5e"]) "p") ==
  some "the package p is not pinned to a full commit hash: 11afe5e"
#guard errorOf (treeUrl (manifest [git "p" "https://github.com/o/r" "main"]) "p") ==
  some "the package p is not pinned to a full commit hash: main"
#guard (errorOf (treeUrl (manifest [git "p" "https://github.com/o/r" hashA.toUpper]) "p")).isSome

-- off GitHub, or no repository `owner/name`
#guard errorOf (treeUrl (manifest [git "p" "https://gitlab.com/o/r" hashA]) "p") ==
  some "the package p is not a Git dependency on GitHub: https://gitlab.com/o/r"
#guard errorOf (treeUrl (manifest [git "p" "http://github.com/o/r" hashA]) "p") ==
  some "the package p is not a Git dependency on GitHub: http://github.com/o/r"
#guard errorOf (treeUrl (manifest [git "p" "https://github.com//r" hashA]) "p") ==
  some "the URL of the package p does not name a GitHub repository: https://github.com//r"
#guard errorOf (treeUrl (manifest [git "p" "https://github.com/o" hashA]) "p") ==
  some "the URL of the package p does not name a GitHub repository: https://github.com/o"
#guard errorOf (treeUrl (manifest [git "p" "https://github.com/o/r/s" hashA]) "p") ==
  some "the URL of the package p does not name a GitHub repository: https://github.com/o/r/s"
#guard (errorOf (treeUrl (manifest [git "p" "https://github.com/" hashA]) "p")).isSome

-- a path dependency, and a Git entry without its URL
#guard errorOf (treeUrl (manifest
    ["{\"type\": \"path\", \"name\": \"p\", \"dir\": \"./sub\", \"scope\": \"\"}"]) "p") ==
  some "the package p is a path dependency, not a Git one"
#guard errorOf (treeUrl
    (manifest [s!"\{\"type\": \"git\", \"name\": \"p\", \"rev\": \"{hashA}\"}"]) "p") ==
  some "the package p has no URL in lake-manifest.json"

end TDCSGTests.PinnedRevision
