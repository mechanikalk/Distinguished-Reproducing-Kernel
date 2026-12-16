namespace Concise.Front.Lifted

/-- Each conjunct is the full type of one archived theorem. -/
def allTargets : Prop :=
  (oldType% Concise.AffineStabilizerMoment.affineLift_nonzero) ∧
  (oldType% Concise.AffineStabilizerMoment.realSign.eq_1) ∧
  (oldType% Concise.AffineStabilizerMoment.sign_ne_zero) ∧
  (oldType% Concise.AffineStabilizerMoment.sign_ofReal) ∧
  (oldType% Concise.BisectorReadouts.sign.eq_1) ∧
  (oldType% Concise.CrossPole.alternatingProduct.eq_1) ∧
  (oldType% Concise.DiagonalPackets.PhaseDomain.eq_1) ∧
  (oldType% Concise.DiagonalPackets.cyclicProduct.eq_1) ∧
  (oldType% Concise.DiagonalPackets.phaseDomain_iff_entries) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame.eq_1) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame.eq_2) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame.eq_3) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame.eq_4) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame.eq_5) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame.eq_6) ∧
  (oldType% Concise.FrameCompletionExtension.auxiliaryFrame_standard) ∧
  (oldType% Concise.HamiltonianNormalization.sign.eq_1) ∧
  (oldType% Concise.KernelFromCore.complexInterpretation._proof_8) ∧
  (oldType% Concise.LogarithmDomain.right.eq_1) ∧
  (oldType% Concise.NativeExpansionMeaning.matrixOf.eq_1) ∧
  (oldType% Concise.NativeFiniteSumSemantics.allParameters_self) ∧
  (oldType% Concise.NativeFrameKernelMeaning.allParameters_self) ∧
  (oldType% Concise.NativeKernelReturnProblemMeaning.allParameters_self) ∧
  (oldType% Concise.NativeKernelReturnProblemMeaning.matrixOf.eq_1) ∧
  (oldType% Concise.ProductSolution.denominator_factorization) ∧
  (oldType% Concise.ProductSolution.numerator_factorization) ∧
  (oldType% Concise.ProjectionCoefficientSemantics.scalar_reductions_of_formula) ∧
  (oldType% Concise.ProjectiveArithmetic.numberPoint_ne_zero) ∧
  (oldType% Concise.ProjectiveFrameCalibration.unitPoint.eq_1) ∧
  (oldType% Concise.ProjectiveInterpretation.ofComplex._proof_1) ∧
  (oldType% Concise.ProjectorCertificateSemantics.factor_of_formula) ∧
  (oldType% Concise.RadialMoment.radialLift.eq_1) ∧
  (oldType% Concise.SignedMetricReadout.affineLift_nonzero) ∧
  (oldType% Concise.TrianglePhase.affineTail_lift) ∧
  (oldType% Concise.TrianglePhase.zeroProductTriangle.eq_1)

theorem jointProof : moves ↔ allTargets := by
  constructor
  · intro h
    have distinct := movement.mp h
    exact ⟨(fun _ h => distinct (congrFun h 0)),
      @Concise.AffineStabilizerMoment.realSign.eq_1,
      signBoundary.mpr distinct,
      @Concise.AffineStabilizerMoment.sign_ofReal,
      @Concise.BisectorReadouts.sign.eq_1,
      @Concise.CrossPole.alternatingProduct.eq_1,
      @Concise.DiagonalPackets.PhaseDomain.eq_1,
      @Concise.DiagonalPackets.cyclicProduct.eq_1,
      @Concise.DiagonalPackets.phaseDomain_iff_entries,
      @Concise.FrameCompletionExtension.auxiliaryFrame.eq_1,
      @Concise.FrameCompletionExtension.auxiliaryFrame.eq_2,
      @Concise.FrameCompletionExtension.auxiliaryFrame.eq_3,
      @Concise.FrameCompletionExtension.auxiliaryFrame.eq_4,
      @Concise.FrameCompletionExtension.auxiliaryFrame.eq_5,
      @Concise.FrameCompletionExtension.auxiliaryFrame.eq_6,
      @Concise.FrameCompletionExtension.auxiliaryFrame_standard,
      @Concise.HamiltonianNormalization.sign.eq_1,
      @Concise.KernelFromCore.complexInterpretation._proof_8,
      @Concise.LogarithmDomain.right.eq_1,
      @Concise.NativeExpansionMeaning.matrixOf.eq_1,
      @Concise.NativeFiniteSumSemantics.allParameters_self,
      @Concise.NativeFrameKernelMeaning.allParameters_self,
      @Concise.NativeKernelReturnProblemMeaning.allParameters_self,
      @Concise.NativeKernelReturnProblemMeaning.matrixOf.eq_1,
      @Concise.ProductSolution.denominator_factorization,
      @Concise.ProductSolution.numerator_factorization,
      @Concise.ProjectionCoefficientSemantics.scalar_reductions_of_formula,
      (fun _ h => distinct (congrFun h 0)),
      @Concise.ProjectiveFrameCalibration.unitPoint.eq_1,
      chartBoundary.mpr distinct,
      @Concise.ProjectorCertificateSemantics.factor_of_formula,
      @Concise.RadialMoment.radialLift.eq_1,
      (fun _ h => distinct (congrFun h 0)),
      @Concise.TrianglePhase.affineTail_lift,
      @Concise.TrianglePhase.zeroProductTriangle.eq_1⟩
  exact fun h => movement.mpr (h.2.2.1 true)

theorem eightAll : residual ↔ allTargets :=
  eqEight.symm.trans jointProof

theorem chartAll : chartConclusion ↔ allTargets :=
  chartBoundary.trans (movement.symm.trans jointProof)

theorem pointAll : pointConclusion ↔ allTargets :=
  (pointBoundary tail).trans (movement.symm.trans jointProof)

theorem momentAll : momentConclusion ↔ allTargets :=
  (momentBoundary tail).trans (movement.symm.trans jointProof)

theorem metricAll : metricConclusion ↔ allTargets :=
  (metricBoundary tail).trans (movement.symm.trans jointProof)

theorem signAll : (oldType% Concise.AffineStabilizerMoment.sign_ne_zero) ↔ allTargets :=
  signBoundary.trans (movement.symm.trans jointProof)

/-- On the historical carrier, any binary relation with an isolated
    point and an edge suffices. Conversely the asymmetric observations
    give an isolated point and an edge by testing reversal itself. -/
theorem geometricAll :
    (∃ (Q : (Fin 2 → Complex) → (Fin 2 → Complex) → Prop), ∃ o x y,
       (∀ t, ¬Q o t) ∧ Q x y) ↔ allTargets := by
  constructor
  · rintro ⟨Q,o,x,y,no,yes⟩
    apply jointProof.mp
    apply movement.mpr
    intro bad
    have eq : x=o := funext fun i =>
      (collapse bad _).trans (collapse bad _).symm
    exact no y (eq ▸ yes)
  intro all
  obtain ⟨x,y,moved⟩ := jointProof.mpr all
  let o : Fin 2 → Complex := fun _ => 0
  have fixed (y : Fin 2 → Complex) : compactValue o y = compactValue y o := by
    have zeroStar : conjugate 0 = 0 := by
      apply components (a:=conjugate 0) (b:=0) rfl
      change -(0:Real)=0
      rw [zero, neg]
      exact eq (fun _ => neg_zero)
    have z (a : Complex) : 0 * a = 0 := (comm _ _).trans (timesZero _)
    have p (a : Complex) : a * conjugate 0 = 0 :=
      (congrArg (fun u => a*u) zeroStar).trans (timesZero _)
    unfold compactValue o
    dsimp only
    rw [z,z,p,p]
  exact ⟨fun a b => compactValue a b ≠ compactValue b a,o,x,y,
    fun t h => h (fixed t),moved⟩

end Concise.Front.Lifted
