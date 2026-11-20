#!/usr/bin/env python3
"""Compile the meaningful examples and reject unexpected proof dependencies."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os
import re
import subprocess

root = Path(__file__).resolve().parents[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
checks = [("checks/ClosureChecks.lean", 14), ("checks/SelectionChecks.lean", 17),
                       ("checks/ExhaustionChecks.lean", 10),
                       ("checks/DerivationChecks.lean", 23),
                       ("checks/KernelRepresentationChecks.lean", 7),
                       ("checks/KernelRealizationChecks.lean", 18),
                       ("checks/JointResponseChecks.lean", 35),
                       ("checks/WholeStateResponseChecks.lean", 21),
                       ("checks/ReturnBalanceChecks.lean", 9),
                       ("checks/QuadraticReturnChecks.lean", 29),
                       ("checks/MetricReturnChecks.lean", 8),
                       ("checks/RecursiveResponseChecks.lean", 21),
                       ("checks/SectionRecursionChecks.lean", 14),
                       ("checks/ResponseGapChecks.lean", 24),
                       ("checks/ProducedResponseChecks.lean", 6),
                       ("checks/ReturnInvariantChecks.lean", 25),
                       ("checks/ConjunctiveReturnChecks.lean", 18),
                       ("checks/C7EulerChecks.lean", 13),
                       ("checks/KernelBoundaryResponseChecks.lean", 26),
                       ("checks/GeometricReturnChecks.lean", 15),
                       ("checks/KernelGeometryCoverChecks.lean", 19),
                       ("checks/KernelGeometryBridgeChecks.lean", 28),
                       ("checks/KernelGeometryMeasureChecks.lean", 10),
                       ("checks/CH2LieCommutatorsChecks.lean", 30),
                       ("checks/CH2BalancedReturnChecks.lean", 11),
                       ("checks/TraceReturnChecks.lean", 12),
                       ("checks/ClosureConnectionsChecks.lean", 14),
                       ("checks/DeterminantConnectionsChecks.lean", 7),
                       ("checks/BoundaryConnectionsChecks.lean", 10),
                       ("checks/CommutatorSelectionChecks.lean", 14),
                       ("checks/DenseCouplingChecks.lean", 6),
                       ("checks/SpectralMultiplicityChecks.lean", 4),
                       ("checks/ReturnConstructionConnectionsChecks.lean", 6),
                       ("checks/IntrinsicDeterminantLineChecks.lean", 12),
                       ("checks/DeterminantLineFlowChecks.lean", 19),
                       ("checks/DeterminantEulerReturnChecks.lean", 11),
                       ("checks/IntrinsicReturnConnectionsChecks.lean", 4),
                       ("checks/HermitianVolumeConnectionsChecks.lean", 8),
                       ("checks/CarrierIntertwiningConnectionsChecks.lean", 4),
                       ("checks/QuadraticCommutatorSelectionChecks.lean", 5),
                       ("checks/KernelJetTransportChecks.lean", 8),
                       ("checks/KernelJetCarrierChecks.lean", 4),
                       ("checks/KernelSectionTransportChecks.lean", 8),
                       ("checks/KernelJetGeneratorChecks.lean", 16),
                       ("checks/KernelReturnRigidityChecks.lean", 5),
                       ("checks/BackwardReturnSelectionChecks.lean", 13),
                       ("checks/BackwardReturnDiagnosticChecks.lean", 6),
                       ("checks/ReturnReconstructionChecks.lean", 11),
                       ("checks/IntrinsicGeneratorRecoveryChecks.lean", 15),
                       ("checks/CentralBracketObstructionChecks.lean", 5),
                       ("checks/CommonPhaseReturnChecks.lean", 7),
                       ("checks/IntrinsicTraceBalanceChecks.lean", 7),
                       ("checks/IntrinsicGeneratorRecursionChecks.lean", 15),
                       ("checks/IntrinsicRecursionDiagnosticChecks.lean", 5),
                       ("checks/ReturnObstructionUnionChecks.lean", 5),
                       ("checks/RecursiveConstraintLoopChecks.lean", 3),
                       ("checks/KernelMixedResponseChecks.lean", 11),
                       ("checks/RecursiveDefectSelectionChecks.lean", 11),
                       ("checks/RecursiveReadoutChecks.lean", 5),
                       ("checks/DirectJetObstructionChecks.lean", 7),
                       ("checks/ProjectiveKernelTransportChecks.lean", 14),
                       ("checks/CarriedAnchorFrameChecks.lean", 9),
                       ("checks/KernelReturnAccelerationChecks.lean", 4),
                       ("checks/KernelSectionExtensionChecks.lean", 12),
                       ("checks/GlobalReturnSuccessorChecks.lean", 18),
                       ("checks/GlobalReturnRealizationChecks.lean", 17),
                       ("checks/GlobalReturnSelectionChecks.lean", 13),
                       ("checks/ActualSuccessorJetsChecks.lean", 10),
                       ("checks/GeneratedOperatorCoherenceChecks.lean", 4),
                       ("checks/GeneratedPresentationSelectionChecks.lean", 8),
                       ("checks/GeneratedContentConnectionsChecks.lean", 5),
                       ("checks/SuccessiveReturnEvaluationChecks.lean", 7),
                       ("checks/HamiltonianReturnChecks.lean", 10),
                       ("checks/FiniteReturnSelectionChecks.lean", 6),
                       ("checks/ProducedSectionResidualChecks.lean", 7),
                       ("checks/IntrinsicCompanionSelectionChecks.lean", 5),
                       ("checks/SymmetricCandidateStatesChecks.lean", 16),
                       ("checks/IntrinsicPhaseSuccessorChecks.lean", 20),
                       ("checks/PhaseResponseSelectionChecks.lean", 7),
                       ("checks/PhasePresentationSelectionChecks.lean", 4),
                       ("checks/PhaseSectionCalculationChecks.lean", 8),
                       ("checks/FinitePhaseObstructionChecks.lean", 5),
                       ("checks/FinitePhasePresentationsChecks.lean", 7),
                       ("checks/RecursivePhaseWitnessChecks.lean", 13),
                       ("checks/PhaseWitnessSupplierAuditChecks.lean", 7),
                       ("checks/PhaseWitnessVariationChecks.lean", 6),
                       ("checks/ActualSuccessorCovarianceChecks.lean", 10),
                       ("checks/GeneratedSectionPresentationsChecks.lean", 10),
                       ("checks/ActualSectionPresentationChecks.lean", 10),
                       ("checks/ProducedPhaseReconstructionChecks.lean", 16),
                       ("checks/RecursivePhaseReconstructionChecks.lean", 14),
                       ("checks/SectionFrameReconstructionChecks.lean", 7),
                       ("checks/ProducedSectionFrameSelectionChecks.lean", 5),
                       ("checks/SectionPresentationTransportChecks.lean", 18),
                       ("checks/IntrinsicPresentationTransportChecks.lean", 12),
                       ("checks/SectionActionIdentificationChecks.lean", 5),
                       ("checks/PresentationSectionExtensionChecks.lean", 8),
                       ("checks/SectionExtensionCovarianceChecks.lean", 6),
                       ("checks/ActualPresentationOperatorChecks.lean", 10),
                       ("checks/ProducedFrameNondegeneracyChecks.lean", 9),
                       ("checks/PresentationDecodedRankChecks.lean", 9),
                       ("checks/PairReturnTransversalityChecks.lean", 7),
                       ("checks/SymmetricGeneratorSelectionChecks.lean", 14),
                       ("checks/SymmetricGeneratorConnectionsChecks.lean", 4),
                       ("checks/KernelEvaluationNaturalityChecks.lean", 17),
                       ("checks/ConstructedSelectionChecks.lean", 4),
                       ("checks/SpecificationSymmetryChecks.lean", 8),
                       ("checks/ReproductiveSpecificationSymmetryChecks.lean", 12),
                       ("checks/CarriedFrameEquivalenceChecks.lean", 10),
                       ("checks/ConstructedUniquenessChecks.lean", 9),
                       ("checks/ActualStateTopologyChecks.lean", 7),
                       ("checks/ActualPresentationNaturalityChecks.lean", 12),
                       ("checks/ActualRelativeReturnChecks.lean", 13),
                       ("checks/ActualReproductiveSuppliersChecks.lean", 3),
                       ("checks/ActualPresentationTransportChecks.lean", 7)]


def check_one(check):
    path, expected = check
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", path],
        cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise SystemExit(result.stdout)
    free = result.stdout.count("does not depend on any axioms")
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S)
    dependencies = {x.strip() for report in reports for x in report.split(",") if x.strip()}
    if free + len(reports) != expected or not dependencies <= allowed or "sorryAx" in result.stdout:
        raise SystemExit("Unexpected axiom report:\n" + result.stdout)
    return (f"{path}: examples passed; {expected} theorem reports checked; "
            f"axioms: {', '.join(sorted(dependencies)) or 'none'}.")


# Checks have independent read-only compiler invocations. Preserve serial
# execution by default; larger audits may explicitly request bounded workers.
jobs = max(1, min(4, int(os.environ.get("DRK_LEAN_CHECK_JOBS", "1"))))
with ThreadPoolExecutor(max_workers=jobs) as executor:
    for report in executor.map(check_one, checks):
        print(report, flush=True)
