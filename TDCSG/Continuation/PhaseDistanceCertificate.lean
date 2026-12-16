/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.PhaseDistancePowers
public import TDCSG.Continuation.PhaseDistancePairs
import Mathlib.Data.List.Sublists

/-!
# A determinant certificate for within-row differences
-/

@[expose] public section

open Complex Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

/-- Difference matrix written over the Gaussian integers at scale one billion. -/
def integerMatrix (edges : Fin 4 → Fin 36) : Matrix (Fin 4) (Fin 4) GaussianInt :=
  fun i j ↦ powerNumerator j (pairTimes (edges i)).2 - powerNumerator j (pairTimes (edges i)).1

-- Cached pair differences. The kernel checks every entry against the power table.
private def differenceTable : Array (Array GaussianInt) := #[
  #[⟨-378287183, 1891724784⟩, ⟨-826354221, 1480053183⟩,
    ⟨926192458, 1692303573⟩, ⟨1111406522, 243990880⟩],
  #[⟨-1015216728, 70723809⟩, ⟨865982168, 1577090528⟩,
    ⟨-732240747, 706746310⟩, ⟨1274994569, 1370043696⟩],
  #[⟨459687252, 1314259896⟩, ⟨214218052, 12283126⟩,
    ⟨1196930846, 711300223⟩, ⟨278957544, 1920194787⟩],
  #[⟨-636929545, -1821000975⟩, ⟨1692336389, 97037345⟩,
    ⟨-1658433205, -985557263⟩, ⟨163588047, 1126052816⟩],
  #[⟨837974435, -577464888⟩, ⟨1040572273, -1467770057⟩,
    ⟨270738388, -981003350⟩, ⟨-832448978, 1676203907⟩],
  #[⟨1474903980, 1243536087⟩, ⟨-651764116, -1564807402⟩,
    ⟨1929171593, 4553913⟩, ⟨-996037025, 550151091⟩],
  #[⟨1522081174, 1185323898⟩, ⟨1519665716, 751022524⟩,
    ⟨1431622787, -1293128007⟩, ⟨-195873790, -1120887801⟩],
  #[⟨-391359117, 939417320⟩, ⟨1531635302, -944051346⟩,
    ⟨857186660, 548541601⟩, ⟨783945327, -1699429492⟩],
  #[⟨1380975552, 177476661⟩, ⟨1515143, -214564566⟩,
    ⟨414584282, -1329176936⟩, ⟨1670830649, -986554747⟩],
  #[⟨-1913440291, -245906578⟩, ⟨11969586, -1695073870⟩,
    ⟨-574436127, 1841669608⟩, ⟨979819117, -578541691⟩],
  #[⟨-141105622, -1007847237⟩, ⟨-1518150573, -965587090⟩,
    ⟨-1017038505, -36048929⟩, ⟨1866704439, 134333054⟩],
  #[⟨1772334669, -761940659⟩, ⟨-1530120159, 729486780⟩,
    ⟨-442602378, -1877718537⟩, ⟨886885322, 712874745⟩],
  #[⟨37464478, -1928813171⟩, ⟨-1587307140, -594873734⟩,
    ⟨-694898051, 1799677898⟩, ⟨926368203, 660755595⟩],
  #[⟨986667319, -249307962⟩, ⟨-1429265216, 1092858899⟩,
    ⟨-1012432342, -103187251⟩, ⟨634713485, 1760616273⟩],
  #[⟨-685062349, -1212139025⟩, ⟨20005125, 213635303⟩,
    ⟨229172070, 1373343224⟩, ⟨-497342443, 1875530808⟩],
  #[⟨949202841, 1679505209⟩, ⟨158041924, 1687732633⟩,
    ⟨-317534291, -1902865149⟩, ⟨-291654718, 1099860678⟩],
  #[⟨-722526827, 716674146⟩, ⟨1607312265, 808509037⟩,
    ⟨924070121, -426334674⟩, ⟨-1423710646, 1214775213⟩],
  #[⟨-1671729668, -962831063⟩, ⟨1449270341, -879223596⟩,
    ⟨1241604412, 1476530475⟩, ⟨-1132055928, 114914535⟩],
  #[⟨-1707857920, -897187357⟩, ⟨-514450299, 1615165504⟩,
    ⟨1911717635, 258958530⟩, ⟨259933579, -1107786323⟩],
  #[⟨218895507, -993856938⟩, ⟨1163222123, 1372608436⟩,
    ⟨134224595, 1008786703⟩, ⟨1388220480, -1255179176⟩],
  #[⟨-1390583963, 69768733⟩, ⟨212361870, -30703157⟩,
    ⟨1282859181, -541168890⟩, ⟨1924004449, -251340788⟩],
  #[⟨1926753427, -96669581⟩, ⟨1677672422, -242557068⟩,
    ⟨-1777493040, 749828173⟩, ⟨1128286901, -147392853⟩],
  #[⟨317273957, 966956090⟩, ⟨726812169, -1645868661⟩,
    ⟨-628858454, -800127420⟩, ⟨1664070870, 856445535⟩],
  #[⟨-1609479470, 1063625671⟩, ⟨-950860253, -1403311593⟩,
    ⟨1148634586, -1549955593⟩, ⟨535783969, 1003838388⟩],
  #[⟨304541392, 1904987758⟩, ⟨349918592, -1658606550⟩,
    ⟨-1823163660, 630712375⟩, ⟨592559308, 971405922⟩],
  #[⟨-926957995, 420018726⟩, ⟨-1294980970, -1249065211⟩,
    ⟨-574602261, -839939935⟩, ⟨-107499735, 1868441774⟩],
  #[⟨888802507, 1071737622⟩, ⟨-208213443, 51840234⟩,
    ⟨-901116588, 1061404888⟩, ⟨-1193771461, 1529664995⟩],
  #[⟨-1231499387, -1484969032⟩, ⟨-1644899562, 409541339⟩,
    ⟨1248561399, -1470652310⟩, ⟨-700059043, 897035852⟩],
  #[⟨584261115, -833250136⟩, ⟨-558132035, 1710446784⟩,
    ⟨922047072, 430692513⟩, ⟨-1786330769, 558259073⟩],
  #[⟨1815760502, 651718896⟩, ⟨1086767527, 1300905445⟩,
    ⟨-326514327, 1901344823⟩, ⟨-1086271726, -338776779⟩],
  #[⟨1839698847, 580716766⟩, ⟨-1674079716, -266225113⟩,
    ⟨1036013536, 1627390482⟩, ⟨673996778, -916779331⟩],
  #[⟨-39518965, 1016909585⟩, ⟨-1182490225, 1356044423⟩,
    ⟨-683930167, 753595633⟩, ⟨1769553649, -609352716⟩],
  #[⟨1356276376, -314810761⟩, ⟨62225991, 205348907⟩,
    ⟨1241324442, 630638620⟩, ⟨1868191765, 524237372⟩],
  #[⟨-1879217812, 436192819⟩, ⟨491589491, 1622269536⟩,
    ⟨-1719943703, -873794849⟩, ⟨1095556871, 307426615⟩],
  #[⟨-483422471, -895527527⟩, ⟨1736305707, 471574020⟩,
    ⟨205310906, -996751862⟩, ⟨1194194987, 1441016703⟩],
  #[⟨1395795341, -1331720346⟩, ⟨1244716216, -1150695516⟩,
    ⟨1925254609, -122957013⟩, ⟨98638116, 1133590088⟩]]

private def fastEntry (e : Fin 36) (j : Fin 4) : GaussianInt :=
  (differenceTable[e.val]!)[j.val]!

private theorem fastEntry_eq (e : Fin 36) (j : Fin 4) :
    fastEntry e j = powerNumerator j (pairTimes e).2 - powerNumerator j (pairTimes e).1 := by
  fin_cases e <;> fin_cases j <;> decide +kernel

private def fastMatrix (edges : Fin 4 → Fin 36) : Matrix (Fin 4) (Fin 4) GaussianInt :=
  fun i j ↦ fastEntry (edges i) j

private theorem fastMatrix_eq (edges : Fin 4 → Fin 36) :
    fastMatrix edges = integerMatrix edges := by
  funext i j
  exact fastEntry_eq (edges i) j

private def minor₂ {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (i j k l : Fin 4) : R :=
  A i k * A j l - A i l * A j k

-- Laplace expansion along the first two rows avoids constructing permutations.
private def detFour {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  minor₂ A 0 1 0 1 * minor₂ A 2 3 2 3 - minor₂ A 0 1 0 2 * minor₂ A 2 3 1 3 +
  minor₂ A 0 1 0 3 * minor₂ A 2 3 1 2 + minor₂ A 0 1 1 2 * minor₂ A 2 3 0 3 -
  minor₂ A 0 1 1 3 * minor₂ A 2 3 0 2 + minor₂ A 0 1 2 3 * minor₂ A 2 3 0 1

private theorem detFour_eq_det {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    detFour A = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [detFour, minor₂, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove]
  ring

private def coordinateCheck (a b c d : Fin 36) : Bool :=
  if GoodEdges a b c d then
    let n := detFour (fastMatrix ![a, b, c, d])
    decide ((1000000000 : ℤ) ^ 4 / 1000 < |n.re| ∨ (1000000000 : ℤ) ^ 4 / 1000 < |n.im|)
  else true

private def laterEdges (a : Fin 36) : List (Fin 36) :=
  (List.finRange 36).filter fun e ↦ a < e

private def checkTail (a b : Fin 36) (tail : List (Fin 36)) : Bool :=
  match tail with
  | [c, d] => coordinateCheck a b c d
  | _ => true

set_option maxHeartbeats 0 in
-- The census kernel-checks every chunk of the 36-edge menu.
set_option maxRecDepth 16384 in
private theorem chunkCheck (a b : Fin 36) :
    a < b → ((laterEdges b).sublistsLen 2).all (checkTail a b) = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem determinant_coordinate_bound {a b c d : Fin 36} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h : GoodEdges a b c d) :
    (1000000000 : ℤ) ^ 4 / 1000 < |(integerMatrix ![a, b, c, d]).det.re| ∨
      (1000000000 : ℤ) ^ 4 / 1000 < |(integerMatrix ![a, b, c, d]).det.im| := by
  have hs : [c, d] ∈ (laterEdges b).sublistsLen 2 := by
    apply List.mem_sublistsLen.mpr
    refine ⟨?_, rfl⟩
    apply List.sublist_of_subperm_of_sortedLE _
    · simp [List.sortedLE_iff_pairwise, hcd.le]
    · rw [List.sortedLE_iff_pairwise]
      exact (List.sortedLE_iff_pairwise.mp (List.sortedLT_finRange 36).sortedLE).filter _
    · apply List.subperm_of_subset
      · simp [hcd.ne]
      · intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp [laterEdges, hbc, hbc.trans hcd]
  have hc := List.all_eq_true.mp (chunkCheck a b hab) _ hs
  simpa only [checkTail, coordinateCheck, ite_eq_left h, decide_eq_true_eq, fastMatrix_eq,
    detFour_eq_det] using hc

end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
