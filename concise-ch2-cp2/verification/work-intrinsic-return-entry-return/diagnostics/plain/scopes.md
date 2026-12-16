# What each proof uses

Each row counts a transitive dependency closure. The rows overlap. A check mark means the indicated declaration occurs somewhere in the closure. The full names and edges are stored in [the graph](audit.json.gz).

| Scope | Declarations | Theorem proofs | Nat | Bool | Constructed field |
|---|---:|---:|:---:|:---:|:---:|
| Standalone input | 14 | 0 | – | – | – |
| Equivalent modular input | 28 | 0 | – | – | – |
| Equivalence of marked hypotheses | 1,407 | 1,097 | – | – | – |
| Existence and uniqueness of each table entry | 351 | 238 | – | – | – |
| Projective identification and polarity | 1,330 | 1,028 | – | – | – |
| From shared readings to full agreement | 1,507 | 1,188 | – | – | – |
| Equivalence to the previous datum | 1,525 | 1,201 | – | – | – |
| Arithmetic from the comparison and one displacement | 1,592 | 1,256 | – | – | – |
| Product on the original axis | 1,550 | 1,221 | – | – | – |
| Distinguishing motions and the exceptional case | 1,420 | 1,109 | – | – | – |
| Algebraic criterion and translation | 1,528 | 1,206 | – | – | – |
| Tests in the skew plane models | 1,685 | 1,316 | – | – | – |
| Shared comparison and its two levels | 7,468 | 5,829 | ✓ | ✓ | – |
| Reconstruction of the full cubic formulas | 7,470 | 5,831 | ✓ | ✓ | – |
| Two faces and return from the standalone input | 7,478 | 5,836 | ✓ | ✓ | – |
| Full recovery from the standalone input | 7,479 | 5,837 | ✓ | ✓ | – |
| Return and exact meaning of membership | 7,468 | 5,830 | ✓ | ✓ | – |
| Unconditional example | 10,394 | 8,035 | ✓ | ✓ | ✓ |
| Growing quaternion counterexample | 8,297 | 6,351 | ✓ | ✓ | ✓ |
| All 150 local declarations | 10,763 | 8,339 | ✓ | ✓ | ✓ |
| Abstract results and conditional model comparisons | 7,762 | 6,068 | ✓ | ✓ | – |
| Combined replay | 11,353 | 8,765 | ✓ | ✓ | ✓ |

The arithmetic proof avoids both Nat and Bool. Full recovery uses natural numbers for paths and recording depths, and a Boolean to label the signs. The skew plane interface occurs only in the model comparisons.

## What enters the datum

The project definitions below are all the project constants in the type and body of ent_datum, including their transitive dependencies. The last column lists the project names used directly.

| Definition | Module | Direct project dependencies |
|---|---|---|
| Aligned | NativePencilOrbitBase | Radial, SameRow |
| Chain | NativeStateSymmetryGroup | – |
| ent_datum | ReturnEntryDatum | ent_frame, ent_same, pmv_pair |
| ent_frame | ReturnEntryFrame | Aligned, Chain, Radial, ent_same, pmv_pair, pmv_turn, pmx_step, sx_quiet |
| ent_same | ReturnEntryValue | Chain, pmv_pair |
| pmv_pair | ReturnPositiveLabMotion | LineMotion |
| pmv_turn | ReturnPositiveLabDatum | Chain, LineMotion |
| pmx_map | ReturnParallelLabShift | Origin, Same |
| pmx_step | ReturnParallelLabShift | Radial, pmx_map |
| sx_quiet | SymmetryTrackHidden | Radial |
| LineMotion | NativeTotalPairs | Aligned |
| SameRow | NativePolarNames | – |
| Origin | NativeRadial | – |
| Radial | NativeRadial | – |
| Same | NativeIncidenceGrid | Radial |

The remaining 13 names are And, And.intro, Eq, Eq.refl, Exists, Exists.intro, False, Iff, Iff.intro, Not, Or, Or.inl, Or.inr.

The exact proof type of every new theorem, including every hypothesis, is in the [inventory](inventory.md).

The [proof index](proof-index.tsv) gives the full printed theorem types and scope membership. A 1 means the proof occurs in that dependency closure. A 0 says nothing about whether the theorem can be derived by another proof.
