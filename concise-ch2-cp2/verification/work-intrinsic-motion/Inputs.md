# Inputs to the joint criterion

This index follows the **type and body of the test**, before using any proof. The premises are LocalReturn and Reproduces on the same data. Each name below is a declaration used to formulate them. The two columns show which conjunct refers to it, directly or indirectly. Open a name for its Lean definition.

The [complete trace](probes/Inputs.json) has 123 entries. The return side uses 79, the reproduction side uses 67, and they share 24. The final entry is Test itself. This count concerns the formulation only. The proof has its own [dependency graph](probes/declarations.jsonl).

| Name | Return | Reproduction | Direct project references |
| --- | --- | --- | --- |
| [Test](MotionSelection.lean#L39) | – | – | Entries, LocalReturn, Reproduces |
| [LocalReturn](../work-intrinsic-reflection/ReflectCell.lean#L85) | yes | – | Entries, JointEntry, JointRead, OrbitSeparated, PathEquation, ProbeFrame |
| [Reproduces](MotionLaw.lean#L49) | – | yes | Links, Rebase, Regular, Trace |
| [Regular](MotionCharts.lean#L41) | – | yes | Links, Radial, Returns |
| [Rebase](MotionLaw.lean#L42) | – | yes | Chain, Included, Left, LinkedPair, Links, Radial, Returns, Right, Trace |
| [Address](../work-native-total-comparison/NativeTotalCompare.lean#L31) | yes | – | SymmetryPairing |
| [Agree](../work-native-projective-closure/NativeSeedReturn.lean#L23) | yes | – | – |
| [Aligned](../work-native-pencil-orbits/NativePencilOrbitBase.lean#L47) | yes | yes | Radial, SameRow |
| [AlongPencil](../work-native-translation/NativeTranslationCancel.lean#L28) | yes | – | – |
| [AxisCover](../work-native-orbit-return/NativeOrbitReturnActions.lean#L19) | yes | – | Aligned, Links, Partner |
| [Ball](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L21) | – | yes | SquareNorm, minus, plus |
| [Chain](../work-native-state-symmetry/NativeStateSymmetryGroup.lean#L18) | – | yes | – |
| [ChainAt](../work-native-total-comparison/NativeTotalOrbit.lean#L25) | yes | – | Variation |
| [CoLabel](../work-native-role-return/NativeRoleProfile.lean#L31) | yes | – | – |
| [ConstantRow](../work-native-code-recovery/NativeCodeKernel.lean#L20) | yes | yes | – |
| [Contrast](../work-native-orbit-return/NativeOrbitReturnLift.lean#L22) | yes | – | Links, Varies |
| [Corner](../work-native-incidence-calculus/NativeIncidenceGrid.lean#L16) | yes | – | Same |
| [Coupled](../work-native-orbit-return/NativeOrbitReturnProbe.lean#L15) | yes | – | LinkedPair, Links, ProbeHit |
| [Dilation](../work-native-frame-recovery/NativeFrameDilation.lean#L15) | – | yes | – |
| [Entries](../work-intrinsic-probes/ProbeTable.lean#L36) | yes | – | – |
| [Expr](../work-native-projective-closure/NativeSeedTraceExpr.lean#L13) | – | yes | – |
| [FastGraph](../work-native-intrinsic-limits/NativeFlowApproach.lean#L17) | – | yes | Later, Mark, Near, plus |
| [Finished](../work-native-internal-observation/NativeSightScan.lean#L29) | yes | – | SameRow |
| [Fits](MotionPrefix.lean#L41) | – | yes | Ball, Radius |
| [Grid](../work-native-incidence-calculus/NativeIncidenceGrid.lean#L19) | yes | – | Corner, Radial, Same |
| [HalfTurn](../work-native-state-symmetry/NativeStateSymmetryTurn.lean#L29) | yes | – | Turn |
| [Included](MotionRange.lean#L42) | – | yes | Left, Right |
| [IntrinsicSum](../work-native-frame-recovery/NativeFrameTranslateProbe.lean#L146) | – | yes | ProbeSum |
| [inverse](../work-native-frame-recovery/NativeFrameCalculus.lean#L35) | – | yes | times |
| [JointColumn](../work-native-total-comparison/NativeTotalTrack.lean#L14) | yes | – | Links, Partner, PointShift |
| [JointEntry](../work-native-total-comparison/NativeTotalTrip.lean#L29) | yes | – | Links, Slide, SymmetryPairing |
| [JointPanel](../work-native-total-comparison/NativeTotalTrack.lean#L24) | yes | – | Grid, JointPath, Links |
| [JointPath](../work-native-total-comparison/NativeTotalTrack.lean#L21) | yes | – | JointStable |
| [JointProjection](../work-native-total-comparison/NativeTotalTrip.lean#L32) | yes | – | JointEntry, SymmetryProduct |
| [JointRead](../work-native-total-comparison/NativeTotalCompare.lean#L33) | yes | – | Address, JointEntry, JointStop, JointTrack |
| [JointStable](../work-native-total-comparison/NativeTotalTrack.lean#L17) | yes | – | JointColumn |
| [JointStop](../work-native-total-comparison/NativeTotalTrip.lean#L39) | yes | – | Finished, Links, RoundTrip, SameRow, Scan |
| [JointTrack](../work-native-total-comparison/NativeTotalTrack.lean#L29) | yes | – | JointPanel |
| [KeepsLabels](../work-native-frame-recovery/NativeFrameTable.lean#L24) | yes | – | – |
| [KernelEdges](../work-native-code-recovery/NativeCodeKernel.lean#L22) | yes | yes | ConstantRow |
| [LabelOrbit](../work-native-complete-sweep/NativeCompleteOrbit.lean#L27) | yes | – | Transport |
| [LabelUse](../work-native-role-return/NativeRoleProfile.lean#L29) | yes | – | – |
| [Later](../work-native-intrinsic-limits/NativeFlowIndex.lean#L15) | – | yes | Mark, plus |
| [Left](MotionChart.lean#L50) | – | yes | Links, Mark, Pass |
| [LineMotion](../work-native-total-comparison/NativeTotalPairs.lean#L29) | yes | yes | Aligned |
| [LinkedPair](../work-native-total-comparison/NativeTotalPairs.lean#L33) | yes | yes | LineMotion, Links |
| [Links](../work-native-internal-observation/NativeSightResponse.lean#L31) | yes | yes | KernelEdges |
| [Mark](../work-native-projective-closure/NativeSeedPower.lean#L16) | – | yes | Origin, plus |
| [Mate](../work-native-projective-closure/NativeSeedOrbitShift.lean#L14) | – | yes | Origin, Radial |
| [minus](../work-native-frame-recovery/NativeFrameCalculus.lean#L26) | – | yes | plus |
| [Near](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L25) | – | yes | Positive, SquareNorm, minus, plus, times |
| [opposite](../work-native-frame-recovery/NativeFrameCalculus.lean#L28) | – | yes | Origin, plus |
| [OrbitSeparated](../work-native-orbit-return/NativeOrbitReturnAxis.lean#L18) | yes | – | Partner |
| [Origin](../work-native-incidence-calculus/NativeRadial.lean#L14) | yes | yes | – |
| [Parallel](../work-native-symmetry-generation/NativeGenerationShiftCore.lean#L15) | yes | – | – |
| [Partner](../work-native-total-comparison/NativeTotalBasis.lean#L29) | yes | – | LinkedPair |
| [Pass](MotionChart.lean#L43) | – | yes | Fits, Later, LinkedPair, Links, Mark, plus |
| [PathEquation](../work-native-orbit-return/NativeOrbitReturnPath.lean#L23) | yes | – | Agree, RawPath, SaturatedRead |
| [plus](../work-native-frame-recovery/NativeFrameCalculus.lean#L22) | – | yes | ProjectivePlus |
| [PointShift](../work-native-rechart/NativeRechartMoves.lean#L27) | yes | – | AlongPencil, Origin |
| [Positive](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L15) | – | yes | Mark, Origin, times |
| [Printed](../work-native-intrinsic-limits/NativeFlowIndex.lean#L18) | – | yes | Expr, RecGraph, Value |
| [ProbeFrame](../work-native-orbit-return/NativeOrbitReturnFrame.lean#L18) | yes | – | AxisCover, Contrast, RawOrient, RawSwap |
| [ProbeHit](../work-native-symmetry-generation/NativeGenerationProbesCore.lean#L16) | yes | – | – |
| [ProbeSum](../work-native-frame-recovery/NativeFrameTranslateProbe.lean#L15) | – | yes | – |
| [ProjectivePlus](../work-native-frame-recovery/NativeFrameProjective.lean#L21) | – | yes | IntrinsicSum, Radial |
| [ProjectiveTimes](../work-native-frame-recovery/NativeFrameDilation.lean#L20) | – | yes | Dilation, Radial |
| [QuietAt](../work-native-whole-return/NativeWholePencil.lean#L27) | yes | – | Same |
| [Radial](../work-native-incidence-calculus/NativeRadial.lean#L11) | yes | yes | – |
| [Radius](../work-native-projective-continuity/NativeContinuityRadius.lean#L18) | – | yes | inverse, plus |
| [RawOrient](../work-native-orbit-return/NativeOrbitReturnLift.lean#L19) | yes | – | Aligned, Coupled, Links |
| [RawPath](../work-native-orbit-return/NativeOrbitReturnPath.lean#L18) | yes | – | Address, JointEntry, JointTrack |
| [RawSwap](../work-native-orbit-return/NativeOrbitReturnProbe.lean#L20) | yes | – | Coupled |
| [RecGraph](../work-native-projective-closure/NativeSeedPower.lean#L20) | – | yes | Origin, plus |
| [Remain](../work-native-whole-return/NativeWholeScan.lean#L29) | yes | – | QuietAt |
| [RespectsPencils](../work-native-translation/NativeTranslationTest.lean#L27) | yes | – | – |
| [Returns](MotionChart.lean#L56) | – | yes | Left, LinkedPair, Right |
| [Reversible](../work-native-whole-return/NativeWholeTrace.lean#L32) | yes | – | HalfTurn |
| [Right](MotionChart.lean#L53) | – | yes | Links, Mark, Pass |
| [Role](../work-native-role-return/NativeRoleProfile.lean#L34) | yes | – | CoLabel, LabelUse |
| [RoundTrip](../work-native-total-comparison/NativeTotalTrip.lean#L36) | yes | – | JointProjection |
| [Same](../work-native-incidence-calculus/NativeIncidenceGrid.lean#L13) | yes | yes | Radial |
| [SameRow](../work-native-polar-laws/NativePolarNames.lean#L15) | yes | yes | – |
| [SaturatedRead](../work-native-total-comparison/NativeTotalOrbit.lean#L28) | yes | – | ChainAt |
| [Scan](../work-native-whole-return/NativeWholeScan.lean#L32) | yes | – | LabelOrbit, Remain, Reversible, Transport |
| [Shift](../work-native-projective-closure/NativeSeedOrbitShift.lean#L17) | – | yes | Mate, plus |
| [Slide](../work-native-symmetry-generation/NativeGenerationShiftCore.lean#L21) | yes | – | – |
| [SquareNorm](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L18) | – | yes | star, times |
| [star](../work-native-frame-recovery/NativeFrameCalculus.lean#L31) | – | yes | Radial, opposite, times |
| [SymmetryPairing](../work-native-total-comparison/NativeTotalProduct.lean#L33) | yes | – | LinkedPair, Links, Radial |
| [SymmetryProduct](../work-native-total-comparison/NativeTotalProduct.lean#L29) | yes | – | LinkedPair, Links, Radial |
| [times](../work-native-frame-recovery/NativeFrameCalculus.lean#L23) | – | yes | ProjectiveTimes |
| [Trace](MotionTrace.lean#L42) | – | yes | FastGraph, Mark, Printed, RecGraph, star |
| [Transport](../work-native-pencil-orbits/NativePencilOrbitData.lean#L27) | yes | – | KeepsLabels |
| [Turn](../work-native-state-symmetry/NativeStateSymmetryInversion.lean#L27) | yes | – | Origin, Parallel, SameRow |
| [Value](../work-native-projective-closure/NativeSeedTraceExpr.lean#L19) | – | yes | Expr, Origin, Shift |
| [Variation](../work-native-internal-observation/NativeSightResponse.lean#L41) | yes | – | Links, Role, Same |
| [Varies](../work-native-orbit-return/NativeOrbitReturnSeparation.lean#L16) | yes | – | Links |

The 98 named inputs above omit the following kernel-level references.

* Core logic uses And, And.intro, Eq, Eq.refl, Exists, Exists.intro, False, Iff, Iff.intro, Ne, Not, Or, Or.inl, Or.inr.
* Project constructors and recursors use AlongPencil.mk, Dilation.mk, Expr.imag, Expr.rec, Expr.shift, Expr.unit, Expr.zero, Parallel.mk, ProbeSum.mk, RespectsPencils.mk, Slide.mk.
