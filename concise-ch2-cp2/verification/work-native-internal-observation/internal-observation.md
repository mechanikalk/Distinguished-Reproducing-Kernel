# From a comparison table to two projective measurements

The input is a type X and a relation K(x,y,z) saying that the pair (x,y) has reading z. The third coordinate stays fixed during a label-preserving motion. This distinguishes the data of all comparisons from the family of motions that preserve them.

## What forces a reading?

A test W is any set of cells. It can ask whether K meets W and whether K is contained in W. For each test separately, [Reflects K](NativeSightResponse.lean#L52) requires its answer on K to hold exactly when the same answer holds on every permitted reply. The relation of permitted replies depends on K.

1. Propose incidence between x and y when some reading in either direction is itself a point with a constant row. This is `Links K`. The forward proof recovers the directed incidence as well.
2. A candidate window supplies positions e, f and o inside the quantification over replies. Its tests include a constant row at o with label e, an incidence origin, a transverse direction, a total unit column, dilation reach, unit scaling, an exchange preserving probes and motion on one pencil. [ColumnAccess](NativeSightColumn.lean) and [SwapAccess](NativeSightExchange.lean) spell out the geometric requirements.
3. The first possible reply consists of all entries common to every table closed under [SightRule](NativeSightScan.lean). This uses shifted readings, tracking of paired columns, and either a return by a projection scan or an available diagonal entry. A finished scan leaves only motions preserving rows and moving no provably distinct points. The second reply allows substitutions in the two input positions using label roles or agreement on both pencils.

These choices specify a substantive rule. Bare invariance of K under its symmetries does not provide a derivation of the rule here.

## Why an empty family cannot work

A singleton test carries any K cell to every reply. Containment in K gives the reverse inclusion. Each reply requires a candidate window, hence a constant row and an occupied cell of K. Therefore **every reply meets the full test**. The reverse direction of the hit condition supplies an occupied cell in K itself. Now test containment in the union of replies. That occupied cell belongs to some actual reply, yielding its marks. The argument uses neither a chosen witness in advance nor double-negation elimination. It proves occupancy conditional on reflection. It does not construct a reflective table from an arbitrary type.

The substituted reply forces agreement on the two pencils to imply agreement of whole incidence rows. Equal rows survive every scan step, so the termination test gives weak separation, meaning equal rows cannot have provably distinct points. Together with column and exchange access these facts recover the previous geometric conditions. Conversely, every solution of the earlier datum realizes both replies at every admissible window. Thus [reflects_iff](NativeSightReverse.lean#L82) gives

```lean
Reflects K ↔ ∃ e f o, Datum K e f o
```

Every reply is itself reflective. Repeating the experiment recovers K entrywise. [reflects_propositions](NativeSightClose.lean) gives a precise sense of closure. For every table predicate P that respects entrywise agreement, P(K) holds exactly when P holds on all replies. This quantifies over invariant predicates on the same type. It does not turn arbitrary propositions into theorems or establish Lean's own formation rules.

## Reading a pair and reconstructing arithmetic

Fix input points x and y. In each recovered window, project the unit from the x row to the y row, then project the result back. The returned value s is the project's **complementary spread**. The radial point q whose shift by s reaches the unit is **quadrance**. The construction uses the incidence drawings [BackProjection](../work-native-complete-sweep/NativeCompleteProjection.lean) and [PencilResidual](../work-native-pencil-measure/NativePencilMeasure.lean). Only afterwards does [pencil_values](../work-native-pencil-measure/NativePencilMeasure.lean) identify the graphs with the compact sign of [Projective.metric](../work-native-frame-recovery/NativeFrameCalculus.lean#L58). In that convention s is the normalized squared overlap. In particular q and s are complementary. No independent three-point angle or noncompact totality result is claimed.

The origin and unit agree across all windows. The transverse mark need not be unique. The two projective graphs depend only on the incidence and the unit, so [Reflects.graphs](NativeSightReadout.lean) eliminates that remaining choice. Both values exist uniquely at every input pair and the recovered addition gives q + s = 1.

Either full ternary measurement table lets the decoder find incidence, zero and one. It reads scalars on the resulting radial axis. [The operation graphs](../work-native-pencil-measure/NativePencilAxis.lean) use point shifts for addition, reverse shifts for subtraction and scaling for multiplication. Exponentiation iterates multiplication at exponent marks generated from zero by unit steps. Every nonzero scalar has a unique two-sided reciprocal. The two multiplicative idempotents represent truth values. Their product implements conjunction and their sum less the product implements disjunction.

The complete graph also reconstructs the original K. Consequently [whole_unique](NativeSightReadout.lean#L82) compares any two reflective tables on the same point type sharing a complete measurement, even if they use different windows. This leaves selection across different measurements or carriers open.

## What remains for full support

[The new report](NativeSightReport.lean) occurs at every accepted inherited proof level. For full membership with sweep at some orientation, [sight_exists](NativeSightBook.lean#L99) gives a joint criterion. At some origin the reflected table must match the specified incidence and marks. In addition the returned table must admit a nonidentity bijection fixing e and f and preserving each reading. Coverage and intersection for every source are required, with uniqueness of intersection for one source. Fixing the orientation also requires its phase image.

Under the dual tests, a suitable symmetry of any measurement gives one motion working for every admissible measurement. With coverage, existence of the motion is equivalent to the earlier twin representative condition. Under the resulting mobility, uniqueness at one source excludes nonzero infinitesimal displacements because such a displacement would preserve intersection there. This reduces the uniqueness obligation while retaining the separate existence tests.

The remaining selection question is why the primitive datum forces this specific observation rule together with the required symmetry and continuity conditions. The [scope record](foundation-progress.json) tracks these open claims separately from the kernel audit.
