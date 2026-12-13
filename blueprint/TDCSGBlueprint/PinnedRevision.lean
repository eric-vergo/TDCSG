/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import Lean.Data.Json

/-!
# The pinned revision of a dependency

`TDCSGBlueprint.PinnedSource.treeUrl` reads a `lake-manifest.json` and gives the address of a
package's source tree on GitHub at the commit the manifest pins for it (`rev`, not the requested
`inputRev`): `https://github.com/<owner>/<name>/tree/<commit>`, followed by the package's folder
when it is not the repository's root. The role `pinnedSource` of the blueprint links with it.
-/

namespace TDCSGBlueprint.PinnedSource

open Lean

/-- The address of the source tree of `package` at the revision that `manifest`, the text of a
`lake-manifest.json`, pins for it. It is an error if the manifest has no such package, or if the
package is not a Git dependency on a GitHub repository `owner/name` pinned to a full commit hash. -/
def treeUrl (manifest package : String) : Except String String := do
  let json ← Json.parse manifest
  let packages ← json.getObjValAs? (Array Json) "packages"
  let some entry := packages.find? fun p ↦ (p.getObjValAs? String "name").toOption == some package
    | throw s!"lake-manifest.json has no package {package}"
  match entry.getObjValAs? String "type" with
  | .ok "git" => pure ()
  | .ok kind => throw s!"the package {package} is a {kind} dependency, not a Git one"
  | .error _ => throw s!"the package {package} has no type in lake-manifest.json"
  let .ok url := entry.getObjValAs? String "url"
    | throw s!"the package {package} has no URL in lake-manifest.json"
  let .ok rev := entry.getObjValAs? String "rev"
    | throw s!"the package {package} has no revision in lake-manifest.json"
  let url := if url.endsWith ".git" then (url.dropEnd 4).toString else url
  let github := "https://github.com/"
  unless url.startsWith github do
    throw s!"the package {package} is not a Git dependency on GitHub: {url}"
  match ((url.drop github.length).toString.splitOn "/") with
  | [owner, name] =>
    if owner.isEmpty || name.isEmpty then
      throw s!"the URL of the package {package} does not name a GitHub repository: {url}"
  | _ => throw s!"the URL of the package {package} does not name a GitHub repository: {url}"
  unless rev.length == 40 && rev.all fun c ↦ c.isDigit || ('a' ≤ c && c ≤ 'f') do
    throw s!"the package {package} is not pinned to a full commit hash: {rev}"
  let dir := match entry.getObjValAs? String "subDir" with
    | .ok d => if d.isEmpty then "" else "/" ++ d
    | .error _ => ""
  return s!"{url}/tree/{rev}{dir}"

end TDCSGBlueprint.PinnedSource
