# What each proof uses

Each row counts a transitive dependency closure. The rows overlap. A check mark means the indicated declaration occurs somewhere in the closure. The full names and edges are stored in [the graph](audit.json.gz).

| Scope | Declarations | Theorem proofs | Nat | Bool | Constructed field |
|---|---:|---:|:---:|:---:|:---:|
| Formal datum | 30 | 0 | – | – | – |
| Reflection of equal readings | 399 | 279 | – | – | – |
| Equivalence of input tests | 404 | 281 | – | – | – |
| Chart and exact meaning of the cycle | 1,508 | 1,187 | – | – | – |
| Scalar recovery | 1,518 | 1,196 | – | – | – |
| Signed Gram measurements | 1,556 | 1,206 | – | ✓ | – |
| Full recovery from the datum | 7,449 | 5,815 | ✓ | ✓ | – |
| Existence of a solution | 10,360 | 8,009 | ✓ | ✓ | ✓ |
| Skew planes and the commutativity criterion | 1,650 | 1,285 | – | – | – |
| History and new positive contacts | 1,271 | 928 | ✓ | – | – |
| Finite induced subtables | 1,330 | 958 | ✓ | – | – |
| Construction of the quaternion algebra | 1,062 | 602 | ✓ | ✓ | ✓ |
| Two explicit skew-adjoint turns | 1,180 | 690 | ✓ | ✓ | ✓ |
| Growth and failure of the cyclic condition | 8,279 | 6,340 | ✓ | ✓ | ✓ |
| All 233 new named roots | 10,645 | 8,241 | ✓ | ✓ | ✓ |
| Abstract roots and conditional models | 7,638 | 5,963 | ✓ | ✓ | – |
| Combined replay | 11,186 | 8,623 | ✓ | ✓ | ✓ |

The arithmetic and geometry groups contain neither Nat nor Bool. The signed Gram formulas use a Boolean for the choice of sign. The full recovery uses natural numbers for paths and recording depths. The Skew interface belongs to the model comparison and is absent from full recovery.

## What enters the datum

The project definitions below are all the project constants in the type and body of pmx_datum, including their transitive dependencies. The last column lists the project names used directly.

| Definition | Module | Direct project dependencies |
|---|---|---|
| Aligned | NativePencilOrbitBase | Radial, SameRow |
| Chain | NativeStateSymmetryGroup | – |
| co_overlap | ReturnCoTest | Chain |
| pmv_keep | ReturnPositiveLabDatum | Chain, Radial, co_overlap, pmv_pair |
| pmv_pair | ReturnPositiveLabMotion | LineMotion |
| pmv_turn | ReturnPositiveLabDatum | Chain, LineMotion |
| pmx_base | ReturnParallelLabRead | Aligned, pmv_keep, pmv_turn, pmx_step, sx_quiet |
| pmx_datum | ReturnParallelLabDatum | Chain, pmv_pair, pmx_base, rg_recur |
| pmx_map | ReturnParallelLabShift | Origin, Same |
| pmx_step | ReturnParallelLabShift | Radial, pmx_map |
| rg_recur | ReturnReadingCentre | – |
| sx_quiet | SymmetryTrackHidden | Radial |
| LineMotion | NativeTotalPairs | Aligned |
| SameRow | NativePolarNames | – |
| Origin | NativeRadial | – |
| Radial | NativeRadial | – |
| Same | NativeIncidenceGrid | Radial |

The remaining 13 names are And, And.intro, Eq, Eq.refl, Exists, Exists.intro, False, Iff, Iff.intro, Not, Or, Or.inl, Or.inr.

The exact proof type of every new theorem, including every hypothesis, is in the [inventory](inventory.md).
