# Joint selection and recovery from two observations

**One complete observation can leave the motion ambiguous. Two consecutive compatible observations determine it.** The operations may have different signs. Each observation is the entire function `X → X → X`, with inputs and outputs in the same point space.

The [main theorem](NativeOutputSolution.lean#L94) gives a necessary and sufficient condition for one description and one prepared point history for any specified initial register contents. The description consists of the dimension, relation, report, two frame points and two signs. The resulting history repeats after exactly four steps. Later signs remain free. A four-cycle of states and a fixed assignment of truth values are different mathematical objects.

## What the joint result requires

* [Realizable](NativeJointRecovery.lean) asks that the recovered incidence be isomorphic to a compact chart in **some** finite dimension over the previously constructed complex scalar field. The dimension and the labeling need not be supplied.
* [Consistent](NativeJointRecovery.lean) asks whether the recovered relation admits a fixed assignment agreeing with three shape observations, and whether a frame and its turn give the two entire outputs through the signed area graphs. It quantifies over both signs and the frame. It uses no scalar, chosen dimension, initial registers or numerical exponent as input.

[Joint recovery](NativeJointRecovery.lean#L96) proves both directions before any archive is added. Initial registers can even have different index types when comparing descriptions. [One observation](NativeSingleAmbiguity.lean#L48) admits the two transverse axes `(0,1)` and `(0,−1)` with the same first axis, contents, sign and values at every input pair, but different first images. [Two observations](NativeBlindRecovery.lean#L79) resolve that ambiguity. The data still permit different chart labels. Raw presenting vectors have the additional freedom [characterized here](NativeFrameRecovery.lean) of adding a conjugation-fixed multiple of the first axis.

## How the constraints interact

The [previous inventory](../work-native-incidence-calculus/claims.json) fixes 40 rules and the meanings of 30 slots. Seven Boolean assignments solve the unseeded equations before geometry is imposed. The following tests compare a slot to a proposition by equivalence. No slot is seeded as true.

| Slot | Proposition read from the relation | Counterexample after deleting this test |
| --- | --- | --- |
| 11 | Some pair is incident | Dimension 1, code 101 |
| 12 | If an incident pair exists, two distinct points have a common neighbor | Dimension 0, code 101 |
| 15 | No two distinct points have two distinct common neighbors | Dimension 1, code 110 |
| 3 | Some incidence-defined frame has the contact property | Dimension 2, code 011 |

The codes give the values at addresses 0, 6 and 9. [For any relation](NativeUnmarkedReport.lean#L91), the simultaneous equations and first three tests admit an assignment exactly when two distinct points have a common neighbor and no two have two distinct common neighbors. [The chart proof](NativeDiagramRanks.lean) puts the first incident pair, fork and rectangle at dimensions 1, 2 and 3 respectively. Thus only dimension two survives, with codes 011 and 111. The fourth test checks that two turns carry the first point to one incident with it, while no point on the radial through its first image is incident with it. This leaves 111, the full report. [Deleting any one test](NativeReportControls.lean#L75) breaks sufficiency among these four. The previous seven-reading theorem allows different inputs including arbitrary candidate pairs and relations.

[Selection across the four comparison families](NativeUnmarkedSelection.lean#L73) still uses the stored probes excluding the other families. Within that search the survivor is complex dimension two. An [explicit two-point relation](NativeDiagramReport.lean#L79) satisfies the shape conditions yet has no such frame. This shows why the chart class matters.

## From incidence to observations and back

[Parallelism and reflection](NativePlaneLanguage.lean) define units and perpendicular partners. In their grid the turn sends `(a,b)` to `(b,−a)`. A [marked incidence bijection](NativeScalarSymmetry.lean) acts by a unique scalar automorphism preserving conjugation on the two coordinates, and conversely. The [point equations](NativePointState.lean) move both arguments and values of every register by the same turn.

For the projective map sending x to x/r with r = 1 + ⟨x,y⟩, an [exact finite-difference identity](NativeShearTangent.lean) determines a tangent compatible with doubling. At regular points the inverse sends w to r(w + x⟨w,y⟩). Both compositions give the identity. [Oriented area](NativeProjectiveArea.lean) of the two transformed axes yields [the cube](NativeIncidenceVolume.lean#L29) r³. The negative branch reflects x and takes the reciprocal, giving 1/(1 − ⟨x,y⟩)³ away from poles. The model extends reciprocal by zero at zero. The area rule is specified, and the exponent follows from it.

For a point operation K, let a row be constant when K(o,z) is independent of z. This identifies the origin o. The first axis is e = K(o,o). Now test whether K(K(x,y),z) is constant in z. For the [compact output](NativeKernelRecovery.lean) this detects incidence. For the [negative output](NativeNegativeRecovery.lean) it detects incidence after reflection. Applying this test at (e,e) distinguishes the signs. The second operation identifies the moved axis, whose reflection gives the original second axis. The negative argument uses the full algebraic chart including the pole. Recovery from the open ball alone remains open.

## Proofs as contents and the remaining foundation

[Preparation](NativePointBook.lean) adds 67 point functions for one table, 33 questions and 33 proofs. The tasks comprise three closures and 30 single-claim deletions. [Replay](NativeBookHistory.lean) checks the stored proofs and recovers each deleted claim from the others at every time. Interpretation uses proved rule validity, the recovered frame's admission and the compact incidence relation. The table, coding and tasks are specified by the construction. The 30 propositions are a finite internal language. They do not include every proposition of Lean.

[Bootstrap](NativeUnmarkedBootstrap.lean#L44) starts instead from a realizable relation and a shape-compatible fixed assignment. It gives existence of a frame. The pair of observations is what gives uniqueness of the recovered frame. [The earlier signed family](NativeIntrinsicSolution.lean#L68) obeys equivalent equations on admitted inputs, whose admission already specifies the canonical input kernel. That comparison is separate from the proof of joint recovery.

[Foundation inventory](foundation-progress.json) records the surviving hypotheses. The chart realization, choice of projective rule and the interpretation of the table remain open targets for a derivation from weaker data. The results do not establish existence and uniqueness of an unconditional primitive datum.

## Verification in the independent Lean copy

Run in this directory with the recorded Lean 4.29.1 toolchain.

```sh
python3 -B check_entrypoint.py
python3 -B check_entrypoint.py --rebuild
python3 -B check_theorems.py
python3 -B check_diagrams.py
```

The rebuild uses an empty local artifact directory, checks direct imports against the receipts, reuses pinned predecessor artifacts and repeats the Lean inventory. The [five source reviews](reviews) cover all 42 local mathematical modules. The [finite check](check_diagrams.py) compares the actual rule table with its inventory, exhausts the fixed assignments, checks the four omissions and samples 625 exact rational pairs per sign. The general rank and contact statements are proved in Lean.

* The [theorem index](theorems.json) gives source locations, Lean-printed types and axiom lists for 264 explicit theorems including 50 private ones. Of these, 79 have empty axiom lists.
* The [declaration inventory](core-owners.json) includes generated declarations. It records 670 entries, 522 classified by Lean as theorems, and 215 entries with empty axiom lists. No Mathlib or Drk module occurs in the audited imports. The full geometric results use `propext`, `Classical.choice` and `Quot.sound`. The [collector](IntrinsicAxioms.lean) rejects owned axioms, admissions and unexpected axiom dependencies.
* The collector checks 26 proof paths against 23 named earlier conclusions. For 17 paths, including joint recovery, it also excludes eight dependencies including the earlier numerical profile and kernel, selected signed family and rule validity. The archive uses the earlier verified interpretation, which includes the profile and kernel. The full comparison with the prior signed solution deliberately reuses that solution.

This addendum has its own entrypoint and [checkpoint](checkpoint.json). The earlier checkpoints and original development are unchanged.
