"""Elaborate the compact prime-window proofs with the v2 project's Lean and mathlib."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

directory = Path(__file__).resolve().parent
project = directory.parents[2]
sys.path.insert(0, str(project / "scripts"))
from lean_check_runner import audit_output


def main():
    parser = ArgumentParser(description=__doc__)
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--primality-only", action="store_true",
                        help="Check the page-20 and AKS primality modules")
    subset.add_argument("--aks-only", action="store_true",
                        help="Check only the general AKS decision and its page-20 connection")
    parser.add_argument("--test-aks", action="store_true", help="Run executable AKS checks")
    parser.add_argument("--numbers", type=int, nargs="+", help="Decide signed decimal integers")
    parser.add_argument("--paired-numbers", type=int, nargs="+",
                        help="Use reduced polynomial batches for signed decimal integers")
    parser.add_argument("--gaussian-numbers", type=int, nargs="+",
                        help="Use the verified Gaussian period decision for signed decimal integers")
    parser.add_argument("--mode-numbers", type=int, nargs="+",
                        help="Use the cubic screen, one-shift Kummer test and general fallback")
    parser.add_argument("--trace-numbers", type=int, nargs="+",
                        help="Run the bounded harmonic tests and report unresolved inputs")
    parser.add_argument("--fourier-numbers", type=int, nargs="+",
                        help="Use the third-index filter and recursive higher-mode search")
    args = parser.parse_args()
    modules = [
        "CompactPrimeJacobian", "GaussianPrimePowerTail", "RamifiedGaussianWindow",
        "RamificationMultiplier", "GaussianParityLSeries", "PrimeWindowMellin",
        "GaussianPrimeWindowMellin", "CompactFilteredCovariance",
        "CompactPrimeTorus", "CompactPrimeAlmostEvery", "DirichletBetaPositive",
        "RealZeroExclusion", "GaussianZeroOrdinateFloor", "TiltedPacketHeight", "ResonanceDecay",
        "FinitePrimeWindowTail", "FloorIteration", "FloorLocalExtension",
        "FloorQuartet", "FloorFrequencyShift", "FloorSplitPrimes",
        "FloorPoleDetection", "FloorArithmeticDetection", "FloorSplitDetection",
        "GaussianEvenPrimePowers", "RamifiedPrimeRecursion", "GaussianOddWindow",
        "SriramRamanujanModes", "GaussianEulerRecursion", "GaussianEulerCutoff",
        "GaussianEulerScale", "GaussianEulerSignedSum",
        "CompletedModeCancellation", "SplitModeOrthogonality", "SplitPrimeVariation",
        "CompletedPrimePowerError", "CompletedCutoffDetection",
        "CompletedDetectingPacket", "ContinuousWindowCounterexample", "SignedSplitScaleAverage",
        "ManuscriptRawBox", "ManuscriptPacketHead", "ManuscriptPacketLaw", "ManuscriptPacketDensity",
        "ManuscriptSmoothWindow", "ManuscriptPacketSmoothness", "ManuscriptSplitWeights",
        "ManuscriptPrimeIntervals", "ManuscriptLocalCancellation", "ManuscriptFrequencyOne",
        "SplitWindowApproximation", "ManuscriptPacketTruncation", "ManuscriptSquareScales",
        "ManuscriptAbelCancellation", "SchwartzCompact", "WIAnalysisAux", "WIFourierAux",
        "WIWeights", "WISmooth", "ManuscriptSplitCancellation", "DyadicSignedRecursion",
        "ManuscriptSplitDensity", "ManuscriptDyadicRate",
        "ManuscriptPrimeSquareBias", "GaussianPrimeSquareTransfer", "GaussianWindowContinuation",
        "LandauPositiveJet", "LandauMellinMoments", "LandauSqrtBarrier", "LandauSmallScales",
        "ManuscriptRecurrentScales", "ManuscriptCompactModes", "ManuscriptTorusRecursion",
        "ManuscriptCompactOrbit", "ManuscriptCompactCutoff", "ManuscriptCompactReconstruction",
        "ManuscriptCompactTailRate", "ManuscriptCompactCancellation", "ManuscriptCompactRecurrent",
        "ManuscriptCompactMainTerm", "ManuscriptSharpShell", "ManuscriptOrbitZeroAsymptotic",
        "ManuscriptCompactUniformity", "ManuscriptThetaDiscrepancy", "ManuscriptCompactThetaBounds",
        "ManuscriptAutocorrelationVariation", "ManuscriptDyadicVariation",
        "ManuscriptSquareInterpolation", "ManuscriptCompactSquarePair",
        "ManuscriptSquareDyadicRecursion", "ManuscriptSquarePairCriterion",
        "ManuscriptConsecutiveSquares", "ManuscriptSquarePairRecurrence",
        "ManuscriptSquareZeroExcursions", "ManuscriptDyadicEndpointMellin",
        "SquareDyadicCounterexample",
    ]
    primality = [
        "PrimeCyclotomicSample", "PrimePolynomialCompression",
        "PrimeAlternatingMoment", "PrimeMomentBound", "PrimeMomentCriterion",
        "PrimeFactorialMode", "PrimeModeObstruction", "PrimeSingleMode",
        "PrimeMersenneFactors", "PrimeMersenneRecurrence",
        "PrimeProth", "PrimeSolinasWitness", "PrimeSolinas",
    ]
    aks = [
        "PrimeOrderBound", "PrimeUniversalOrder", "PrimeOrderSearch", "PrimeFrequencyOrder",
        "PrimeOrbitCollision", "PrimeOrbitProducts", "PrimeOrbitContradiction",
        "PrimeCyclicCharacters", "PrimeCyclicSoundness", "PrimeCyclicCompute",
        "PrimeDeterministic", "PrimeFastReject", "PrimeAKS", "PrimePageTwentyAKS",
        "PrimeCompactKernel", "PrimeReducedCollision", "PrimeInverseShifts",
        "PrimeReciprocalSet", "PrimeDigitCount", "PrimeDigitProducts", "PrimeQuarterOrbit",
        "PrimePublishedCount", "PrimeShiftCost", "PrimeVariableCost", "PrimeSearchCost",
        "PrimeWeightSearch", "PrimePairedStage", "PrimePaired", "PrimeAKSComparison",
        "PrimePairedCost", "PrimeCurveModes",
        "PrimePeriodCollision", "PrimePeriodBudget", "PrimePeriodReference", "PrimePeriodScan",
        "PrimePeriodResidue", "PrimePeriodBasis", "PrimePeriodSeparation", "PrimePeriodRotation",
        "PrimePeriodOrbit", "PrimePeriodCriterion", "PrimePeriodReplacement", "PrimePeriodAlgorithm",
        "PrimePeriodFourier", "PrimePeriodCompute", "PrimeGaussianKernel", "PrimeGaussianDecision",
        "PrimeKummerDegree", "PrimeKummerEuler", "PrimeKummerOrbit", "PrimeKummerPack",
        "PrimeKummerCompute", "PrimeKummerDecision", "PrimeKummerPowers", "PrimeKummerKaratsuba",
        "PrimeKummerGrowth", "PrimeKummerLimits", "PrimeCubicModes", "PrimeCubicCertificate",
        "PrimeCubicSeeds", "PrimeCubicSeedCount", "PrimeCubicHarmonic", "PrimeCubicExtra",
        "PrimeCubicScreen", "PrimeCubicLimits",
        "PrimeModeDecision", "PrimeModeWork", "PrimeModeLimits", "PrimeMinusThreeTangent",
        "PrimeMinusThreeP256", "PrimeMinusThreeLimits",
        "PrimeMinusThreePreimage", "PrimeMinusThreeExample", "PrimeHarmonicGrid",
        "PrimeHarmonicP256", "PrimeGeneratorHarmonics",
        "PrimeTraceLadder", "PrimeTraceKernel", "PrimeTraceSigns", "PrimeTraceOrder",
        "PrimeTraceP256", "PrimeTraceEscape", "PrimeTraceRelations", "PrimeTraceGuard",
        "PrimeTraceEcho", "PrimeTraceProgression", "PrimeTraceJoint", "PrimeTraceJointCheck",
        "PrimeTraceSmooth", "PrimeTraceBranch", "PrimeTraceBranchWork", "PrimeTraceDescent",
        "PrimeTraceDescentWork", "PrimeTraceMiss", "PrimeTraceCases", "PrimeTraceSearch",
        "PrimeTraceVerify", "PrimeTraceRecursion", "PrimeTraceTight", "PrimeTraceDecision",
        "PrimeTraceBoundary", "PrimeTraceCubicAvoid", "PrimeTraceProgressionGuard",
        "PrimeTraceWorst",
        "PrimeTraceThirdEcho", "PrimeTraceThirdCollision", "PrimeTraceRadix",
        "PrimeTraceStrip", "PrimeTraceGrow", "PrimeTraceSeedSize", "PrimeTraceSeedCount",
        "PrimeTraceWitness", "PrimeTraceShort", "PrimeTraceSeedBudget", "PrimeTraceFresh",
        "PrimeTraceDiscovery",
        "PrimeTraceDiscoveryWork", "PrimeTraceCascade", "PrimeTraceCascadeBudget",
        "PrimeTraceLarge", "PrimeTraceAdaptive", "PrimeTraceThirdGuard",
        "PrimeTraceTreeBudget", "PrimeTraceSplitModes", "PrimeTraceTreeNode",
        "PrimeTraceTree", "PrimeTraceCoverage", "PrimeTraceTreeExamples", "PrimeTraceFreshP256",
    ]
    if args.aks_only:
        modules = [
            "CompactPrimeJacobian", "PrimeCyclotomicSample", "PrimePolynomialCompression",
            "PrimeFactorialMode", "PrimeModeObstruction", "PrimeSingleMode",
        ] + aks
    else:
        modules = (["CompactPrimeJacobian"] if args.primality_only else modules) + primality + aks
    imports = {
        line.split()[1]
        for module in modules
        for line in (directory / f"{module}.lean").read_text().splitlines()
        if line.startswith("import Mathlib.")
    }
    subprocess.run(["lake", "build", *sorted(imports)], cwd=project, check=True)
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True
    ).strip()
    with TemporaryDirectory(prefix="compact-prime-") as compiled:
        for module in modules:
            command = [
                "lake", "env", "env", f"LEAN_PATH={compiled}{os.pathsep}{lean_path}",
                "lean", "-DwarningAsError=true", "-R", str(directory),
                "-o", str(Path(compiled) / f"{module}.olean"), str(directory / f"{module}.lean"),
            ]
            result = subprocess.run(command, cwd=project, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                print(result.stdout, flush=True)
                result.check_returncode()
            expected = (directory / f"{module}.lean").read_text().count("#print axioms ")
            audit_output(result.stdout, expected, {"propext", "Classical.choice", "Quot.sound"})
            print(f"{module} passed {expected} axiom checks", flush=True)
        run = ["lake", "env", "env", f"LEAN_PATH={compiled}{os.pathsep}{lean_path}",
               "lean", "-DwarningAsError=true", "--run"]
        if args.test_aks:
            subprocess.run([*run, str(directory / "PrimeAKSTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimePairedTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimePeriodComputeTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimeGaussianTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimeKummerTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimeModeTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimeTraceTests.lean")], cwd=project, check=True)
            subprocess.run([*run, str(directory / "PrimeFourierTests.lean")], cwd=project, check=True)
        if args.fourier_numbers:
            subprocess.run([*run, str(directory / "PrimeFourierRun.lean"), *map(str, args.fourier_numbers)],
                           cwd=project, check=True)
        if args.trace_numbers:
            subprocess.run([*run, str(directory / "PrimeTraceRun.lean"), *map(str, args.trace_numbers)],
                           cwd=project, check=True)
        if args.mode_numbers:
            subprocess.run([*run, str(directory / "PrimeModeRun.lean"), *map(str, args.mode_numbers)],
                           cwd=project, check=True)
        if args.gaussian_numbers:
            subprocess.run([*run, str(directory / "PrimeGaussianRun.lean"), *map(str, args.gaussian_numbers)],
                           cwd=project, check=True)
        if args.paired_numbers:
            subprocess.run([*run, str(directory / "PrimePairedRun.lean"), *map(str, args.paired_numbers)],
                           cwd=project, check=True)
        if args.numbers:
            subprocess.run([*run, str(directory / "PrimeAKSRun.lean"), *map(str, args.numbers)],
                           cwd=project, check=True)


if __name__ == "__main__":
    main()
