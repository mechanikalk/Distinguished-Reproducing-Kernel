# A closed source with the two complex orientations

[FieldSelection.lean](FieldSelection.lean#L59) proves `Concise.FieldModel.selected_source`. It has no field, incidence, source, or other hypothesis. One explicitly constructed table has the intrinsic chart, point logic, exact comparison, both height properties, a signed partner, and a phase solution for each of quadrance and spread. Both measurements recover precisely the points \(i e\) and \(-i e\). The pair carries no preferred sign.

[FieldWitness.lean](FieldWitness.lean#L60) proves `unconditional`, an existential statement with no reference to particular fields or plane coordinates in its conclusion. [The incidence witness](FieldWitness.lean#L42) uses only the terminal row reading to specify its table. Its proof still uses the previously established identification with the compact cubic.

## Which selection is proved?

| Question | Lean result | Scope |
| --- | --- | --- |
| Which candidate survives the original four-family comparison? | [NativeIncidence.history](../work-native-family-selection/NativeIncidenceSolution.lean#L48) and [unique_solution](../work-native-family-selection/NativeIncidenceSolution.lean#L71) | The signed family equations and the specified [candidate tests](../work-native-family-selection/NativeFourFamilySearch.lean#L27) select `.complex 2`. These older theorems use the three standard Lean axioms. |
| What determines the power? | [power_return_iff](../work-native-incidence-height/NativeIncidenceHeightPower.lean#L134) and [bounds_iff](../work-native-incidence-height/NativeIncidenceHeightSelection.lean#L45) | Among the generated positive powers, joint return selects the third mark. The new proof uses the identification of the height table with the compact cubic. |
| What determines the unit and number of coordinates? | [unit_and_axes](../work-native-incidence-height/NativeIncidenceHeightDimension.lean#L32) and [coordinates](FieldSelection.lean#L18) | Exact return fixes the unit on a given table. Two coordinates classify incidence rows. On the field planes, equality of the coordinates implies equality of the points. |
| Do the two fields have the same geometry? | [distinct_returns](FieldSelection.lean#L86) and [no_incidence_bridge](FieldBridge.lean#L16) | Both satisfy `WholeComparison`. No correspondence covering both planes preserves incidence in both directions, even with no fixed marks. |
| Which of the two realizes the phase condition? | [phase_test_iff](FieldPhase.lean#L80), [selected_phase](FieldPhase.lean#L103) and [orientation_reading](FieldSelection.lean#L34) | On these field planes the existing phase condition is equivalent to a scalar \(c\) with \(c^2=-1\) and \(\bar c=-c\). The extension satisfies it. The ground plane fails it. |

The earlier four-family search is still imported. [The axiom probe](checks/Selection.lean) and [its output](checks/Selection.log) distinguish the previously proved comparison from the proof dependencies of the new results. The old real candidate has its own homogeneous profile and sampling test. Instantiating the Hermitian incidence formula over the ground field does not exhibit an accepted real candidate in that search.

The new proof applies the original [phase_bootstrap](../work-native-axial-selection/NativeAxialSelectionBootstrap.lean#L38). Its premise is proved on the constructed plane. In one direction a ray-preserving comparison symmetry fixing the origin is a dilation. Its square at the unit gives minus one, and preserving incidence gives norm one. In the other direction multiplication by the scalar realizes the required symmetry. The two axes and the phase result alone do not give the analytic identification of the full complex hyperbolic and projective spaces. Both fields have [explicit natural-number listings](ConstructedField.lean#L55).

## How the source is built

The four `Claude*.lean` files retain the hashes of the independently supplied model in the [earlier replay](../work-field-model-replay/verified.json). The new construction discharges its field premise.

1. [RationalBase](RationalBase.lean) represents \((a-b)/d\), with positive denominator, by the least equivalent code found in a bounded search. Arithmetic respects cross multiplication. [SquareBase](SquareBase.lean) decides rational squares by reducing the nonnegative case to a natural square test.
2. [QuadraticField](QuadraticField.lean) adjoins a root of \(1+x^2\) when required. [QuadraticRoots](QuadraticRoots.lean) decides squares in the extension by testing the discriminant and the possible coefficients. The nonzero inverse uses the conjugate and norm.
3. [Tower](Tower.lean) schedules every stage and element code. [TowerCodes](TowerCodes.lean) compares the readings in a common stage and proves independence of that stage. A second bounded normalization gives ordinary equality on the union. [TowerField](TowerField.lean#L77) proves that every \(1+x^2\) has a square root and then that every sum of two squares is a square.
4. [ConstructedField](ConstructedField.lean) instantiates the tower over the rational field. [Complexify](Complexify.lean) builds pairs with conjugation, verifies the field laws, and exhibits \(i\). [ClaudeStart](ClaudeStart.lean) and [ClaudeSource](ClaudeSource.lean) now apply to both concrete fields without any field hypothesis.

The proof constructs a model using Lean inductive types, including `Nat` and `Bool`. This construction does not show that primitive invariance alone generates these types, the inference rules, or analytic completeness. The remaining connection to the larger four-family comparison requires deriving its actual admission and reproduction tests and discharging its remaining axiom dependencies.

## Verification

From this directory, use the pinned Lean 4.29.1 toolchain and predecessor artifacts.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
```

The second command compiles all local mathematics in a fresh directory with warnings treated as errors, runs the collector and comparison probe, and checks the complete report against the saved one. Both commands check the predecessor evidence, including the old native selection artifacts. The working tree and build path belong to the separate concise copy. This package imports neither Mathlib nor Drk.

[The theorem inventory](theorems.json) lists 527 theorems in 28 modules, including the 126 original field-model theorems. [The full report](field-audit.json) includes 889 mathematical declarations, each with an empty axiom list. It also lists 176 ring tactic auxiliaries, 15 notation declarations and 5 compiler recursion helpers separately. Some tactic code uses standard axioms. None of the excluded names occurs in the checked mathematical dependencies.

[FieldReplay](FieldReplay.lean) constructs a new kernel environment with zero constants, zero imports and trust level zero for each row below. It rejects axiom declarations, quotient primitives, partial and unsafe dependencies. The kernel regenerates constructors and recursors. The check compares the types and bodies with the collected declarations and records extra recursors separately.

| Replay | Submitted declarations | Extra recursors | Theorems in the dependency closure |
| --- | ---: | ---: | ---: |
| `unconditional` | 4,199 | 77 | 3,002 |
| `selected_source` | 5,061 | 100 | 3,638 |
| All retained mathematics | 5,725 | 97 | 4,065 |

After the last replay, Lean checked 4,065 additional proofs of the form `VerifiedBit constructedTable P`, one for every theorem in that closure. [The recording rule](FieldWitness.lean#L25) takes an existing proof of \(P\). For a conditional theorem, \(P\) is its entire quantified statement with the hypotheses intact. The same unit witnesses each truth. This does not distinguish propositions by a separate code, prove an unproved premise, or decide all propositions. [The original logic](../work-native-intrinsic-bits/NativeIntrinsicBitsLogic.lean#L18) makes this distinction explicit.

The replay checks proof terms with the Lean kernel. It still relies on that kernel, the runtime and the auditing code. The scope is the listed declarations and their dependencies. The surrounding imported tree also contains older results with axioms.


Two independent clean builds produced byte-identical reports. Their receipts and the report digest are listed in [foundation-progress.json](foundation-progress.json).
