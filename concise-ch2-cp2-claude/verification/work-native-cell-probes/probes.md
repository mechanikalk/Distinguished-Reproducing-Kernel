# From matching the probes to matching the whole table

Consider a table \(K(x,y,z)\) with points and labels on the same carrier. A cell \((x,y)\) can initially have several labels or none. Derive its incidence relation by

\[
Q(x,y)\quad\Longleftrightarrow\quad
\exists z,w,\ K(x,y,z)\ \land\ \forall t,\ K(z,t,w).
\]

Thus a cell is incident when one of its labels indexes a row with a constant label. For fixed \(e,f,o\), generate the comparison \(R\) from \(Q\) using the [column rules](../work-native-shear/shear.md). The starting geometry still requires the [motion conditions](../work-native-polar-return/NativePolarReturnMotion.lean) and a slide along \(f\) taking \(o\) to \(e\).

## Test a table

The pencil at \(e\) consists of \(e\) and the points sharing no incident neighbour with \(e\). For each \(R(x,y,z)\) require that the corresponding cell of \(K\) has at least one label. For every label \(w\) there, test

\[
Q(z,t)\ \longleftrightarrow\ Q(w,t)
\qquad\text{for all }t\text{ in the pencil at }e\text{ or at }f.
\]

[TestsItself.outputs](NativeCellProfiles.lean) proves \(K(x,y,z)\) and \(w=z\) for every label in that cell. The proof first rules out a silent pivot. Silence would collapse the carrier under the resolution condition, and the recording would then create an edge in the empty row. This recovers the intermediate geometry. The generated label lies on the pivot axis. Agreement on the transverse pencil puts the observed label on that same axis. Pivot probes distinguish the points there. The [totality of the generated comparison](../work-native-shear/NativeShearOrigin.lean) then supplies a unique value at every cell.

For an ordinary function \(k(x,y)\), [function_state](NativeCellProfiles.lean) uses its graph directly. With the motion and slide conditions in place, the requirement is just that every generated label is its value. The proof never chooses a function from a relation by a choice principle.

## Why two pencils?

[one_insufficient](NativeCellOne.lean) starts with any admitted generated plane. At cell \((o,o)\) retain the original unit label and add the point with grid coordinates \((1,1)\). The original label has coordinates \((1,0)\). The pivot probes see the same first coordinate. The transverse probes see the discrepancy. The extra point introduces no new constant row, and all incidences remain the same. This rules out using the pivot probes alone to exclude all enlargements.

For the **least generated comparison**, a smaller test suffices. Require its extracted incidences to imply \(Q\) and any two constant labels of its origin row to agree on pivot probes. [origin_test](NativeCellOrigin.lean) derives the feedback condition. Here the generation rules already put the labels on the required axis. The implication on incidence becomes an equivalence.

## Recover the measurements and repeat

[CellState](NativeCellReturn.lean) contains the full quadrance and spread graphs and the results of reading either of them. Each complete compact graph on the same carrier recovers \(+,-,\times\), powers along the generated exponents, conjunction and disjunction on idempotents, and the multiplicative inverse relation. It also recovers the compact table, its partner and both signed measurements on their domains. The zero convention at a pole of the partner table does not give a multiplicative inverse at zero. No recovery from a partial noncompact graph is asserted.

The decoded table passes the original probe test again. Repeated decoding preserves incidence pointwise and keeps the original marked table admissible. [TestsItself.unique](NativeCellReturn.lean) requires a shared pivot and equivalent incidences on the same carrier. The transverse marks may differ.

## Scope

The motion assumptions, slide, choice of recording rule and comparison of the profiles still need to follow jointly from a more primitive principle of reproduction. The proof concerns the full table, which contains more information than the collection of its symmetries. The equivalence to the project's marked datum leaves open selection across carriers and the complete complex realization. The supported route retains the earlier inputs of Three, the lifted drawing retains Cover and Settled, and the closed drawing characterization retains Sweep and signed-table agreement.

Lean verifies the deductions with no axiom dependencies in the audited declarations. The propositions retain their hypotheses. Their membership at each supported level does not itself supply those hypotheses or justify the kernel's rules of formation and inference.
