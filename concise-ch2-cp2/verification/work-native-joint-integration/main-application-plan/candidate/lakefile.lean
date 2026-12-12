import Lake
open Lake DSL

-- Keep the snapshot's package identity so unchanged proof artifacts can be
-- validated and reused. Sources and caches remain in this independent copy.
package «drk_v2» where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

lean_lib Drk where

@[default_target]
lean_lib Concise where

-- Built explicitly by scripts/check_lean_axioms.py, not by the default target.
-- Lake tracks each check's complete import graph and replays its axiom reports.
lean_lib CheckSuite where
  roots := #[`checks]
  globs := #[.submodules `checks]
  moreLeanArgs := #["-j1"]

-- Completed native joint specification and operator development.
lean_lib NativeJoint where
  srcDir := "Joint"
  roots := #[`NativeJoint]
  globs := #[
    .one `NativeJointAdjointCertificate,
    .one `NativeJointAdjointCertificateMeaning,
    .one `NativeJointBooleanChecker,
    .one `NativeJointBooleanCheckerEquivalence,
    .one `NativeJointBooleanCheckerSoundness,
    .one `NativeJointBooleanProofCodecs,
    .one `NativeJointCertificateBuilders,
    .one `NativeJointCheckedMeaning,
    .one `NativeJointCodecs,
    .one `NativeJointCombinedCore,
    .one `NativeJointCompanionCertificate,
    .one `NativeJointComplexRules,
    .one `NativeJointCompositionalAccepted,
    .one `NativeJointCompositionalChunk000,
    .one `NativeJointCompositionalChunk001,
    .one `NativeJointCompositionalChunk002,
    .one `NativeJointCompositionalChunk003,
    .one `NativeJointCompositionalChunk004,
    .one `NativeJointCompositionalChunk005,
    .one `NativeJointCompositionalChunk006,
    .one `NativeJointCompositionalChunk007,
    .one `NativeJointCompositionalChunk008,
    .one `NativeJointCompositionalChunk009,
    .one `NativeJointCompositionalChunk010,
    .one `NativeJointCompositionalChunk011,
    .one `NativeJointCompositionalChunk012,
    .one `NativeJointCompositionalChunk013,
    .one `NativeJointCompositionalChunk014,
    .one `NativeJointCompositionalChunk015,
    .one `NativeJointCompositionalChunk016,
    .one `NativeJointCompositionalChunk017,
    .one `NativeJointCompositionalChunk018,
    .one `NativeJointCompositionalChunk019,
    .one `NativeJointCompositionalChunk020,
    .one `NativeJointCompositionalChunk021,
    .one `NativeJointCompositionalChunk022,
    .one `NativeJointCompositionalChunk023,
    .one `NativeJointCompositionalChunk024,
    .one `NativeJointCompositionalChunk025,
    .one `NativeJointCompositionalChunk026,
    .one `NativeJointCompositionalChunk027,
    .one `NativeJointCompositionalChunk028,
    .one `NativeJointCompositionalChunk029,
    .one `NativeJointCompositionalChunk030,
    .one `NativeJointCompositionalChunk031,
    .one `NativeJointCompositionalChunk032,
    .one `NativeJointCompositionalChunk033,
    .one `NativeJointCompositionalChunk034,
    .one `NativeJointCompositionalChunk035,
    .one `NativeJointCompositionalIdentity,
    .one `NativeJointComputationInference,
    .one `NativeJointComputationRules,
    .one `NativeJointDecidable,
    .one `NativeJointDerivation,
    .one `NativeJointElaboration,
    .one `NativeJointElaborationCorrect,
    .one `NativeJointExtendedCodecs,
    .one `NativeJointExtensible,
    .one `NativeJointExtensibleChecker,
    .one `NativeJointFiniteAdjointCertificate,
    .one `NativeJointFiniteAdjointCertificateMeaning,
    .one `NativeJointFiniteInference,
    .one `NativeJointFiniteRules,
    .one `NativeJointGenericSentence,
    .one `NativeJointMembership,
    .one `NativeJointNormalization,
    .one `NativeJointNormalizationInference,
    .one `NativeJointOperatorCertificate,
    .one `NativeJointOperatorCode,
    .one `NativeJointOperatorCubic,
    .one `NativeJointOperatorFieldBoundary,
    .one `NativeJointOperatorMeaning,
    .one `NativeJointOperatorMembership,
    .one `NativeJointOperatorReflectionCore,
    .one `NativeJointOperatorReflectionMeaning,
    .one `NativeJointOperatorReflectionQuotient,
    .one `NativeJointOperatorScalarsCore,
    .one `NativeJointOperatorScalarsCounterexample,
    .one `NativeJointOperatorScalarsMeaning,
    .one `NativeJointOperatorScalarsQuotient,
    .one `NativeJointQuarterTurnCertificate,
    .one `NativeJointQuarterTurnMeaning,
    .one `NativeJointRealScalarDiagnostic,
    .one `NativeJointReduction,
    .one `NativeJointReflectionCertificate,
    .one `NativeJointReflectionCode,
    .one `NativeJointReflectionMeaning,
    .one `NativeJointReflectionMembership,
    .one `NativeJointRelationModel,
    .one `NativeJointRuleCodecs,
    .one `NativeJointRuleUnion,
    .one `NativeJointScalarReflectionCore,
    .one `NativeJointScalarReflectionSemantics,
    .one `NativeJointSectionInterpretation,
    .one `NativeJointSentence,
    .one `NativeJointSentenceEquivalence,
    .one `NativeJointSentenceMeaning,
    .one `NativeJointSentenceReduction,
    .one `NativeJointSentenceSpecification,
    .one `NativeJointSentenceStaged,
    .one `NativeJointSourceModel,
    .one `NativeJointSpecificationCertificate,
    .one `NativeJointSpecificationCode,
    .one `NativeJointSpecificationLiteral,
    .one `NativeJointSpecificationMeaning,
    .one `NativeJointSpecificationMembership,
    .one `NativeJointSpecificationSolutionMembership,
    .one `NativeJointSpecificationSoundness,
    .one `NativeJointSpecificationStructuralAccepted,
    .one `NativeJointStructuralChecker,
    .one `NativeJointStructuralCheckerCorrect,
    .one `NativeJointStructuralComposition,
    .one `NativeJointStructuralCompositionMore,
    .one `NativeJointStructuralEquality,
    .one `NativeJointStructuralEqualityCorrect,
    .one `NativeJointSubstitution,
    .one `NativeJointSyntax,
    .one `NativeJointTypedMeaning,
    .one `NativeSectionRows,
    .one `NativeJointRaw,
    .one `NativeJoint]
