# Inputs to the joint criterion

This index follows the **type and body of the test**, before using any proof. The premises are LocalReturn, the existence of one t satisfying Copies, and FiniteCentres. Each name below is a declaration used to formulate them. The three columns show which conjunct refers to it, directly or indirectly. Open a name for its Lean definition.

The [complete trace](probes/Inputs.json) has 122 entries. LocalReturn uses 79, Copies uses 63, and FiniteCentres uses 48. Of those 48, all 45 dependencies below Compatible, Through and FiniteCentres already occur in Copies. The final entry is FiniteTest itself. This count concerns the formulation only. The proof has its own [dependency graph](probes/declarations.jsonl).

| Name | Return | Copies | FiniteCentres | Direct project references |
| --- | --- | --- | --- | --- |
| [FiniteTest](FiniteSelection.lean#L43) | – | – | – | Copies, Entries, FiniteCentres, Links, LocalReturn |
| [LocalReturn](../work-intrinsic-reflection/ReflectCell.lean#L85) | yes | – | – | Entries, JointEntry, JointRead, OrbitSeparated, PathEquation, ProbeFrame |
| [Copies](../work-intrinsic-extensions/ExtendInput.lean#L47) | – | yes | – | Entries, Links, PairAt, Radial, Readout |
| [FiniteCentres](FiniteRule.lean#L48) | – | – | yes | Mark, Printed, Through |
| [Through](FiniteRule.lean#L45) | – | – | yes | Compatible, Later, Radial |
| [Compatible](../work-intrinsic-real-axis/AxisBalls.lean#L46) | – | – | yes | Ball, Mark, Radius |
| [PairAt](../work-intrinsic-extensions/ExtendInput.lean#L43) | – | yes | – | Left, Right |
| [Left](../work-intrinsic-motion/MotionChart.lean#L50) | – | yes | – | Links, Mark, Pass |
| [Right](../work-intrinsic-motion/MotionChart.lean#L53) | – | yes | – | Links, Mark, Pass |
| [Pass](../work-intrinsic-motion/MotionChart.lean#L43) | – | yes | – | Fits, Later, LinkedPair, Links, Mark, plus |
| [Readout](../work-intrinsic-rank/RankInput.lean#L43) | – | yes | – | Entries, FastGraph, Links, Mark, Printed, RecGraph, star |
| [Address](../work-native-total-comparison/NativeTotalCompare.lean#L31) | yes | – | – | SymmetryPairing |
| [Agree](../work-native-projective-closure/NativeSeedReturn.lean#L23) | yes | – | – | – |
| [Aligned](../work-native-pencil-orbits/NativePencilOrbitBase.lean#L47) | yes | yes | – | Radial, SameRow |
| [AlongPencil](../work-native-translation/NativeTranslationCancel.lean#L28) | yes | – | – | – |
| [AxisCover](../work-native-orbit-return/NativeOrbitReturnActions.lean#L19) | yes | – | – | Aligned, Links, Partner |
| [Ball](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L21) | – | yes | yes | SquareNorm, minus, plus |
| [ChainAt](../work-native-total-comparison/NativeTotalOrbit.lean#L25) | yes | – | – | Variation |
| [CoLabel](../work-native-role-return/NativeRoleProfile.lean#L31) | yes | – | – | – |
| [ConstantRow](../work-native-code-recovery/NativeCodeKernel.lean#L20) | yes | yes | – | – |
| [Contrast](../work-native-orbit-return/NativeOrbitReturnLift.lean#L22) | yes | – | – | Links, Varies |
| [Corner](../work-native-incidence-calculus/NativeIncidenceGrid.lean#L16) | yes | – | – | Same |
| [Coupled](../work-native-orbit-return/NativeOrbitReturnProbe.lean#L15) | yes | – | – | LinkedPair, Links, ProbeHit |
| [Dilation](../work-native-frame-recovery/NativeFrameDilation.lean#L15) | – | yes | yes | – |
| [Entries](../work-intrinsic-probes/ProbeTable.lean#L36) | yes | yes | – | – |
| [Expr](../work-native-projective-closure/NativeSeedTraceExpr.lean#L13) | – | yes | yes | – |
| [FastGraph](../work-native-intrinsic-limits/NativeFlowApproach.lean#L17) | – | yes | – | Later, Mark, Near, plus |
| [Finished](../work-native-internal-observation/NativeSightScan.lean#L29) | yes | – | – | SameRow |
| [Fits](../work-intrinsic-motion/MotionPrefix.lean#L41) | – | yes | – | Ball, Radius |
| [Grid](../work-native-incidence-calculus/NativeIncidenceGrid.lean#L19) | yes | – | – | Corner, Radial, Same |
| [HalfTurn](../work-native-state-symmetry/NativeStateSymmetryTurn.lean#L29) | yes | – | – | Turn |
| [IntrinsicSum](../work-native-frame-recovery/NativeFrameTranslateProbe.lean#L146) | – | yes | yes | ProbeSum |
| [inverse](../work-native-frame-recovery/NativeFrameCalculus.lean#L35) | – | yes | yes | times |
| [JointColumn](../work-native-total-comparison/NativeTotalTrack.lean#L14) | yes | – | – | Links, Partner, PointShift |
| [JointEntry](../work-native-total-comparison/NativeTotalTrip.lean#L29) | yes | – | – | Links, Slide, SymmetryPairing |
| [JointPanel](../work-native-total-comparison/NativeTotalTrack.lean#L24) | yes | – | – | Grid, JointPath, Links |
| [JointPath](../work-native-total-comparison/NativeTotalTrack.lean#L21) | yes | – | – | JointStable |
| [JointProjection](../work-native-total-comparison/NativeTotalTrip.lean#L32) | yes | – | – | JointEntry, SymmetryProduct |
| [JointRead](../work-native-total-comparison/NativeTotalCompare.lean#L33) | yes | – | – | Address, JointEntry, JointStop, JointTrack |
| [JointStable](../work-native-total-comparison/NativeTotalTrack.lean#L17) | yes | – | – | JointColumn |
| [JointStop](../work-native-total-comparison/NativeTotalTrip.lean#L39) | yes | – | – | Finished, Links, RoundTrip, SameRow, Scan |
| [JointTrack](../work-native-total-comparison/NativeTotalTrack.lean#L29) | yes | – | – | JointPanel |
| [KeepsLabels](../work-native-frame-recovery/NativeFrameTable.lean#L24) | yes | – | – | – |
| [KernelEdges](../work-native-code-recovery/NativeCodeKernel.lean#L22) | yes | yes | – | ConstantRow |
| [LabelOrbit](../work-native-complete-sweep/NativeCompleteOrbit.lean#L27) | yes | – | – | Transport |
| [LabelUse](../work-native-role-return/NativeRoleProfile.lean#L29) | yes | – | – | – |
| [Later](../work-native-intrinsic-limits/NativeFlowIndex.lean#L15) | – | yes | yes | Mark, plus |
| [LineMotion](../work-native-total-comparison/NativeTotalPairs.lean#L29) | yes | yes | – | Aligned |
| [LinkedPair](../work-native-total-comparison/NativeTotalPairs.lean#L33) | yes | yes | – | LineMotion, Links |
| [Links](../work-native-internal-observation/NativeSightResponse.lean#L31) | yes | yes | – | KernelEdges |
| [Mark](../work-native-projective-closure/NativeSeedPower.lean#L16) | – | yes | yes | Origin, plus |
| [Mate](../work-native-projective-closure/NativeSeedOrbitShift.lean#L14) | – | yes | yes | Origin, Radial |
| [minus](../work-native-frame-recovery/NativeFrameCalculus.lean#L26) | – | yes | yes | plus |
| [Near](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L25) | – | yes | – | Positive, SquareNorm, minus, plus, times |
| [opposite](../work-native-frame-recovery/NativeFrameCalculus.lean#L28) | – | yes | yes | Origin, plus |
| [OrbitSeparated](../work-native-orbit-return/NativeOrbitReturnAxis.lean#L18) | yes | – | – | Partner |
| [Origin](../work-native-incidence-calculus/NativeRadial.lean#L14) | yes | yes | yes | – |
| [Parallel](../work-native-symmetry-generation/NativeGenerationShiftCore.lean#L15) | yes | – | – | – |
| [Partner](../work-native-total-comparison/NativeTotalBasis.lean#L29) | yes | – | – | LinkedPair |
| [PathEquation](../work-native-orbit-return/NativeOrbitReturnPath.lean#L23) | yes | – | – | Agree, RawPath, SaturatedRead |
| [plus](../work-native-frame-recovery/NativeFrameCalculus.lean#L22) | – | yes | yes | ProjectivePlus |
| [PointShift](../work-native-rechart/NativeRechartMoves.lean#L27) | yes | – | – | AlongPencil, Origin |
| [Positive](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L15) | – | yes | – | Mark, Origin, times |
| [Printed](../work-native-intrinsic-limits/NativeFlowIndex.lean#L18) | – | yes | yes | Expr, RecGraph, Value |
| [ProbeFrame](../work-native-orbit-return/NativeOrbitReturnFrame.lean#L18) | yes | – | – | AxisCover, Contrast, RawOrient, RawSwap |
| [ProbeHit](../work-native-symmetry-generation/NativeGenerationProbesCore.lean#L16) | yes | – | – | – |
| [ProbeSum](../work-native-frame-recovery/NativeFrameTranslateProbe.lean#L15) | – | yes | yes | – |
| [ProjectivePlus](../work-native-frame-recovery/NativeFrameProjective.lean#L21) | – | yes | yes | IntrinsicSum, Radial |
| [ProjectiveTimes](../work-native-frame-recovery/NativeFrameDilation.lean#L20) | – | yes | yes | Dilation, Radial |
| [QuietAt](../work-native-whole-return/NativeWholePencil.lean#L27) | yes | – | – | Same |
| [Radial](../work-native-incidence-calculus/NativeRadial.lean#L11) | yes | yes | yes | – |
| [Radius](../work-native-projective-continuity/NativeContinuityRadius.lean#L18) | – | yes | yes | inverse, plus |
| [RawOrient](../work-native-orbit-return/NativeOrbitReturnLift.lean#L19) | yes | – | – | Aligned, Coupled, Links |
| [RawPath](../work-native-orbit-return/NativeOrbitReturnPath.lean#L18) | yes | – | – | Address, JointEntry, JointTrack |
| [RawSwap](../work-native-orbit-return/NativeOrbitReturnProbe.lean#L20) | yes | – | – | Coupled |
| [RecGraph](../work-native-projective-closure/NativeSeedPower.lean#L20) | – | yes | yes | Origin, plus |
| [Remain](../work-native-whole-return/NativeWholeScan.lean#L29) | yes | – | – | QuietAt |
| [RespectsPencils](../work-native-translation/NativeTranslationTest.lean#L27) | yes | – | – | – |
| [Reversible](../work-native-whole-return/NativeWholeTrace.lean#L32) | yes | – | – | HalfTurn |
| [Role](../work-native-role-return/NativeRoleProfile.lean#L34) | yes | – | – | CoLabel, LabelUse |
| [RoundTrip](../work-native-total-comparison/NativeTotalTrip.lean#L36) | yes | – | – | JointProjection |
| [Same](../work-native-incidence-calculus/NativeIncidenceGrid.lean#L13) | yes | yes | yes | Radial |
| [SameRow](../work-native-polar-laws/NativePolarNames.lean#L15) | yes | yes | – | – |
| [SaturatedRead](../work-native-total-comparison/NativeTotalOrbit.lean#L28) | yes | – | – | ChainAt |
| [Scan](../work-native-whole-return/NativeWholeScan.lean#L32) | yes | – | – | LabelOrbit, Remain, Reversible, Transport |
| [Shift](../work-native-projective-closure/NativeSeedOrbitShift.lean#L17) | – | yes | yes | Mate, plus |
| [Slide](../work-native-symmetry-generation/NativeGenerationShiftCore.lean#L21) | yes | – | – | – |
| [SquareNorm](../work-native-intrinsic-limits/NativeFlowTolerance.lean#L18) | – | yes | yes | star, times |
| [star](../work-native-frame-recovery/NativeFrameCalculus.lean#L31) | – | yes | yes | Radial, opposite, times |
| [SymmetryPairing](../work-native-total-comparison/NativeTotalProduct.lean#L33) | yes | – | – | LinkedPair, Links, Radial |
| [SymmetryProduct](../work-native-total-comparison/NativeTotalProduct.lean#L29) | yes | – | – | LinkedPair, Links, Radial |
| [times](../work-native-frame-recovery/NativeFrameCalculus.lean#L23) | – | yes | yes | ProjectiveTimes |
| [Transport](../work-native-pencil-orbits/NativePencilOrbitData.lean#L27) | yes | – | – | KeepsLabels |
| [Turn](../work-native-state-symmetry/NativeStateSymmetryInversion.lean#L27) | yes | – | – | Origin, Parallel, SameRow |
| [Value](../work-native-projective-closure/NativeSeedTraceExpr.lean#L19) | – | yes | yes | Expr, Origin, Shift |
| [Variation](../work-native-internal-observation/NativeSightResponse.lean#L41) | yes | – | – | Links, Role, Same |
| [Varies](../work-native-orbit-return/NativeOrbitReturnSeparation.lean#L16) | yes | – | – | Links |

The 97 named inputs above omit the following kernel-level references.

* Core logic uses And, And.intro, Eq, Eq.refl, Exists, Exists.intro, False, Iff, Iff.intro, Ne, Not, Or, Or.inl, Or.inr.
* Project constructors and recursors use AlongPencil.mk, Dilation.mk, Expr.imag, Expr.rec, Expr.shift, Expr.unit, Expr.zero, Parallel.mk, ProbeSum.mk, RespectsPencils.mk, Slide.mk.
