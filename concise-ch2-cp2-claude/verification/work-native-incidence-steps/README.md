# Joint recovery of the marked plane

The [main theorem](NativeStepSolution.lean#L67) constructs a relation and three marks satisfying two proof recovery conditions. Every other marked solution admits exactly one incidence bijection from this one that preserves the marks. For each choice of the two signs the bijection intertwines both observed operations. The theorem gives existence and uniqueness up to this specified isomorphism. An unmarked plane retains symmetries, including two choices of the imaginary mark at each ordered frame.

## Why the empty interpretation fails here

Use the same relation Q and marks e, f, i for the [earlier 35 meanings](../work-native-joint-replay/NativeReplayMeaning.lean) and the [18 meanings](NativeStepMeaning.lean) in this directory. Write U and V for their truth assignments. Each satisfies its own equation if and only if each statement holds exactly when all premises of some rule for it hold. The [deletion condition](NativeStepDeletion.lean) asks for a checked derivation of each true statement from other true statements of that book. Both rule tables have proofs of validity on arbitrary relations and marks. Thus the two deletion conditions are equivalent to the two equations together. There is no additional premise that either book contains a true statement.

Each **isolated** equation admits the all-false assignment. The meanings connect the equations in three places.

* V(16) means U satisfies its equation with at least one true address.
* U(29) means every complex model realizing Q by relabeling has dimension two.
* V(17) says incidence with a point on the first radial can be reversed. Every such complex realization has this symmetry in every dimension. This was already a clause of the grid test. It now has its own address and proof obligation.

To prove U(29), consider any candidate realizing Q. Its symmetry gives V(17), so the second equation forces V(16). The first book is then full and verifies the candidate's dimension. This proves the universal U(29) without needing any candidate in advance. U(29) is itself a true address. The first equation therefore fills its book and the connection at V(16) fills the second. U(19) now gives an actual realization in dimension two. This argument uses the universal meaning of U(29), including its truth if there had been no candidates.

The [abstract proof](NativeStepCoupling.lean#L30) uses no Lean axioms under the three stated connections. The [geometric proof](NativeStepJoint.lean#L36) establishes them for the chosen meanings using conjugate symmetry of the completed complex pairing. The [equivalence with a marked chart](NativeStepDeletion.lean#L43) and [explicit model](NativeStepRigidity.lean#L17) make the geometrical content precise. A [singleton control](NativeStepSolution.lean#L56) satisfies every implication but fails the joint deletion requirement. The condition on proofs is substantive. Writability, a nonempty carrier or an arbitrary unconnected choice of propositions does not establish it.

## Geometric inputs and outputs

The [alternative point criterion](NativeStepGround.lean) is equivalent to the previous point criterion. It asks for rectangle exclusion, grid coverage, strip, swap and chord conditions, radial reversal, diagonal transversality and flip, a common vertical motion preserving diagonal parallels, a forward shear preserving rays, a polarity-compatible incidence reflection, a projection to columns, and sparse sequence tests. Some of these are global constraints on all points. Equivalence is proved in both directions. No independence of the geometric conditions is asserted.

* [Diagonal transfer](NativeStepTransfer.lean) determines addition and solving for a summand. The vertical motion is forced to be successor. [Forward shear and projection](NativeStepUnits.lean) also force the reverse product step. This gives signed readings without input unit-step laws.
* [Reflection](NativeStepReflection.lean) transports incidence constructions. Comparing heights at the zero column [recovers the second mark](NativeStepMark.lean) and [the projection and cancellation laws](NativeStepRay.lean). The earlier finite drawing and conjugation laws follow.
* The [sparse tests](NativeStepSparse.lean) ask for late adjacent samples sharing a limit, preservation of sum and product graphs, and one reached endpoint on each radial incidence. A positive numeral cycle would identify zero and one. [Full convergence](NativeStepLimit.lean) and conjugation closure follow. The [integer and code language](NativeStepGround.lean#L30) is proved without Lean axioms under the geometric tests, before using the complex chart. Natural and signed integer syntax, indexed sequences and quantifiers remain.
* [Restricted moves](NativeStepPoleSlides.lean) end on a marked radial. Triangles are tested [away from the pole](NativeStepPoleRecovery.lean). The second operation need only exhibit some incidence. The common edge and both full readouts follow. The [control](NativeStepPoleControl.lean#L26) changes the missing value and loses all incidences of that operation. Incidence is itself a global predicate on the operation. These observations still use the whole algebraic chart, including the negative branch.
* [Family selection](NativeStepGround.lean#L79) again selects complex dimension two within the earlier four-family search. [Rigidity](NativeStepRigidity.lean#L25) compares arbitrary solutions of these interpreted equations. Neither claim classifies every possible choice of primitives or rules.

## What the solution carries

The [ledger](ledger.json) has nine starting tests, a nine-step forward proof and 18 one-step repairs. [Minimality](NativeStepLedger.lean#L179) is for proofs of the chart by this table. All 512 subsets were checked independently. The two earlier books and the new one cover 30, 35 and 18 addresses in separate namespaces with overlapping mathematical content. The 39 additional proof registers bring the total to 183. Each time step [reads the records](NativeStepReadback.lean) in the moving frame. The records encode rules, queries and rule-index proofs. Lean still supplies the meanings and proves the implications externally.

For two complete accepted observations and given original cells, the [history theorem](NativeStepSolution.lean#L21) selects the two signs and the unique four-step history with the prescribed proof generator. Projecting away the new registers recovers the earlier history. Future signs remain free. Other generators can choose different proof encodings. The earlier laws include point translations and symmetries, arithmetic and Boolean operations, two-sided inverses off zero, anisotropy, quadrance and spread on their specified domains.

## Verification and limits

Run from this directory with the recorded Lean 4.29.1 installation.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
python3 -B check_theorems.py
python3 -B check_ledger.py
```

The rebuild uses pinned predecessor artifacts and compiles the 24 new modules in an empty directory. It repeats [Lean's audit](StepAxioms.lean) and compares the resulting inventory. The [named theorem index](theorems.json) counts 182 theorems, 88 with empty axiom lists. The [full inventory](core-owners.json) includes 440 declarations, 296 of them theorem entries including generated declarations. No owned axiom or admission is permitted. The audited chain imports no Mathlib or Drk. The older integrated project is outside this audit.

The full proof uses the Gaussian Cauchy construction, Lean type theory, `propext`, `Classical.choice` and `Quot.sound`. Twenty-two checked paths exclude the older numerical profile and kernel. The five combined storage and history proofs reuse both through the first archive. The chosen interpretations include the comparison models, the chart statement and dimension rigidity. The work establishes closure and uniqueness for this specified problem. Deriving the interpretations and proof language from a more primitive datum and removing the remaining foundational dependencies are open.
