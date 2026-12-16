namespace Concise.Front

/-- The two trace tests use the library-free register scan. At these
    specific closed inputs its answers reduce to the same Booleans as
    the older implementation that uses finite sets. -/
theorem acceptsCubic : ConstructiveScope.traceSupported CubicCertificate.formula = true := rfl

theorem rejectsDiagonal :
    ConstructiveScope.traceSupported Drk.Logicality.NativeArithmetic.godelTraceFormula ≠ true :=
  fun h => Bool.noConfusion h

open Lean Elab Term in
elab "rightSide% " n:ident : term => do
  let t := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type
  let rec replaceLeft : Expr → TermElabM Expr
    | .forallE n a b k => do return .forallE n a (← replaceLeft b) k
    | .app (.app f _) b => do
      unless f.getAppFn.isConstOf `Eq || f.isConstOf `Iff do throwError "Expected equality"
      return mkApp2 f b b
    | _ => throwError "Unexpected equation"
  replaceLeft t

/- The replay separately checks every proof term against the exact
   unreduced historical type. These computed equations retain the
   original binders and right side. -/
theorem compute_CompatibleLogic_mem_coordinateSubspace : rightSide% Concise.CompatibleLogic.mem_coordinateSubspace := by
  intros; rfl

theorem compute_CompatibleLogic_mem_coordinateSubspace__simp_1 : rightSide% Concise.CompatibleLogic.mem_coordinateSubspace._simp_1 := by
  intros; rfl

theorem compute_FrameCompletionExtension_auxiliaryFrame_eq_1 : rightSide% Concise.FrameCompletionExtension.auxiliaryFrame.eq_1 := by
  intros; rfl

theorem compute_FrameCompletionExtension_auxiliaryFrame_eq_2 : rightSide% Concise.FrameCompletionExtension.auxiliaryFrame.eq_2 := by
  intros; rfl

theorem compute_FrameCompletionExtension_auxiliaryFrame_eq_3 : rightSide% Concise.FrameCompletionExtension.auxiliaryFrame.eq_3 := by
  intros; rfl

theorem compute_FrameCompletionExtension_auxiliaryFrame_eq_5 : rightSide% Concise.FrameCompletionExtension.auxiliaryFrame.eq_5 := by
  intros; rfl

theorem compute_FrameCompletionExtension_auxiliaryFrame_eq_6 : rightSide% Concise.FrameCompletionExtension.auxiliaryFrame.eq_6 := by
  intros; rfl

theorem compute_NativeFiniteSumSemantics_evalSum_eq_1 : rightSide% Concise.NativeFiniteSumSemantics.evalSum.eq_1 := by
  intros; rfl

theorem compute_NativeGeometrySemantics_evalMonomial_eq_1 : rightSide% Concise.NativeGeometrySemantics.evalMonomial.eq_1 := by
  intros; rfl

theorem compute_NativeGeometrySemantics_evalPolynomial_eq_1 : rightSide% Concise.NativeGeometrySemantics.evalPolynomial.eq_1 := by
  intros; rfl

theorem compute_NativeGeometrySemantics_evalTerm_eq_1 : rightSide% Concise.NativeGeometrySemantics.evalTerm.eq_1 := by
  intros; rfl

theorem compute_NativeGeometrySemantics_evalTerm_eq_2 : rightSide% Concise.NativeGeometrySemantics.evalTerm.eq_2 := by
  intros; rfl

theorem compute_NativeGeometrySemantics_evalTerm_eq_3 : rightSide% Concise.NativeGeometrySemantics.evalTerm.eq_3 := by
  intros; rfl

theorem compute_ProjectiveArithmetic_Construction_Valid_eq_1 : rightSide% Concise.ProjectiveArithmetic.Construction.Valid.eq_1 := by
  intros; rfl

theorem compute_ProjectiveArithmetic_Construction_eval_eq_1 : rightSide% Concise.ProjectiveArithmetic.Construction.eval.eq_1 := by
  intros; rfl

end Concise.Front
