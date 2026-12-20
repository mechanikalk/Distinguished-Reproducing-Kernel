"""Check the divisor and square comparisons over the pinned count development.

Use --build for guarded elaboration, --replay for a fresh kernel run,
and --inventory for the recorded ledger. Use --record only when replacing
a reviewed ledger after a proof change.
"""
import argparse
from contextlib import contextmanager
import gzip
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "number-theory"))
import check_counts as counts
from check_counts import (JOINT, NS, require, sha, imports, fingerprints, setup,
                          lock, prior, foundation, extra_recursors, FIELD, WRITE, FORBIDDEN)

SAVED = ROOT / "verification/odd-perfect-landau"
CACHE = ROOT / ".build/odd-perfect-landau"
ENTRY, MODEL = NS + "op_return", NS + "op_model"
LEDGER = "30788211beca541c272f0d977570ec9ec55215a79742bb7db76eba4357c0e6b8"
ORDER = ["OPParity", "OPLandau", "OPFactors", "OPSieve", "OPDivisors", "OPWindow",
         "OPPartition", "OPExcess", "OPPrimeOrder", "OPTransport", "OPChains",
         "OPReverse", "OPStrip", "OPPowerCancel", "OPSweep", "OPChainProduct", "OPShort",
         "OPNested", "OPProduct", "OPDichotomy", "OPPowerResidue", "OPMinusPower", "OPAllPairs",
         "OPSource", "OPSquareRead", "OPHalf", "OPClasses", "OPSpecial", "OPExchange",
         "OPCharacter", "OPMirror", "OPLarge", "OPRootOrder", "OPNonprimeSum", "OPPrimeLimit", "OPHistory",
         "OPDonor", "OPGeometric", "OPPowerHit", "OPIncoming", "OPFold", "OPFoldSplit", "OPFoldBounds",
         "OPAvoidAll", "OPFirst", "OPFirstGCD", "OPFirstFar", "OPFiltered", "OPMatch", "OPRepeatPattern",
         "OPFullHits", "OPNegate", "OPDoubleOrder", "OPTurnHit", "OPBothRemoved",
         "OPCoprimeProduct", "OPNext", "OPMinusHit",
         "OPReflectionGap", "OPBalance", "OPFive", "OPHistoryWindow",
         "OPLength", "OPLengthStep", "OPFiveCofactor", "OPMissingThree", "OPFiveSource",
         "OPFourthFive", "OPThreePasses", "OPSmallSpecial", "OPSeven", "OPTwoBounds", "OPDeficit",
         "OPThreshold", "OPFourPrimes", "OPRemoveGroup", "OPPrescribe",
         "OPGapProduct", "OPTripleResidue", "OPTripleMirror", "OPTripleClass",
         "OPTripleEdge", "OPTriplePower", "OPNineOrFourth", "OPMirrorPair", "OPMirrorPairParity",
         "OPMirrorPairGap", "OPFiveResidue", "OPFiveDescentStep", "OPFiveDescent", "OPFiveClass", "OPFiveIdentity",
         "OPFiveFactor", "OPFiveOutside", "OPFiveGap", "OPFiveFar", "OPPartial",
         "OPThreePieces", "OPSmallReturn", "OPThreeReturns",
         "OPRowSteps", "OPRowValues", "OPLowBound", "OPSupply",
         "OPPowerSearch", "OPLowPrime", "OPLowValues", "OPLargeThird", "OPTwoFactors",
         "OPShortPowers",
         "OPLimits", "OPContributes", "OPSecondContributor",
         "OPExactlyTwo", "OPThirdOutput", "OPThirdBounds", "OPForcedSource",
         "OPExtraSeven", "OPShortFinal", "OPFourth",
         "OPDoubleSquare", "OPGapTen", "OPGapSquare", "OPGapBefore", "OPTenWindow",
         "OPRatioGCD", "OPRatioGap", "OPRatioTest", "OPCompletion",
         "OPReduced", "OPSingleBase", "OPMissingDouble", "OPReducedGap",
         "OPRebuild", "OPReduceOdd", "OPOddTest",
         "OPNoTurn", "OPGapBlock", "OPGapRun",
         "OPFactorGap", "OPGapLimit",
         "OPGapWitness", "OPGapSplit", "OPGapEven", "OPGapSieve",
         "OPGapCounter",
         "OPHalfCut",
         "OPGapExponent",
         "OPAssemble",
         "OPPowerGrowth", "OPReturnTriangle", "OPReturnStep", "OPReturnOrder", "OPLocalReturn", "OPThirdGap",
         "OPThirdSieve",
         "OPSquareLength", "OPPureScan", "OPPowerLimit", "OPPowerHistory", "OPSquareRootLift",
         "OPLowerRoot", "OPLowerBound", "OPLooseRoot", "OPLiftGap", "OPLiftEqual",
         "OPLowerTest", "OPLowerFar", "OPLooseCount",
         "OPLowerMiss",
         "OPReturnExact",
         "OPDoubleTurn", "OPDoubleSpecialProduct", "OPDoubleSpecial", "OPDoubleSplit", "OPDoublePeriod",
         "OPDoubleGrowth", "OPDoubleScan", "OPNotDoublePower", "OPThreeFull",
         "OPThreePowers", "OPPeriodThree", "OPTwelveBound", "OPThirdRepeat",
         "OPGrowthThreeBase", "OPGrowthThreeFour", "OPGrowthThree",
         "OPDonorThreeBound", "OPDonorThreeLength", "OPDonorThree",
         "OPThreeSplit", "OPThreeSize", "OPThreeScan",
         "OPNotThreePower", "OPMultiplierFive", "OPFivePowers",
         "OPLiftFactor", "OPLiftRange", "OPLiftLarge", "OPLiftWindow", "OPWindowFar",
         "OPLiftStep", "OPLiftIndex", "OPIndexFar",
         "OPLiftExact", "OPLiftProduct", "OPLiftFace",
         "OPDonorFive", "OPPeriodFive",
         "OPPeriodFiveRows", "OPPeriodFiveAction",
         "OPPeriodFiveBand", "OPPeriodFiveReturn", "OPPeriodFiveClass",
         "OPForty", "OPFiveLengthRoot", "OPFiveLength",
         "OPGrowthFivePower", "OPGrowthFiveBase", "OPGrowthFiveDouble",
         "OPGrowthFiveFloor", "OPGrowthFive",
         "OPFiveSplit", "OPPrimeRepeat",
         "OPFiveScan", "OPNotFivePower", "OPTripleFull", "OPTripleLimit",
         "OPCubeLimit", "OPPowerClass",
         "OPCubeNorm", "OPCubeNormFar", "OPCubeTest",
         "OPCubeFar", "OPCubeObstruction",
         "OPPrimeCubeHit", "OPPrimeCubeOrders",
         "OPNameAxis", "OPNameViews", "OPNameLink", "OPNameRepeat",
         "OPRowPacket", "OPRowDiamond", "OPRowCube", "OPRowScan",
         "OPDiamondScan", "OPCubeScan", "OPReadPaths", "OPScansFar",
         "OPViaFactors", "OPViaTest",
         "OPDonorRatio", "OPDonorGap",
         "OPDonorWeight", "OPDonorLimit", "OPPrimeCubic",
         "OPClassPair", "OPClassSides", "OPClassSkip", "OPClassTest",
         "OPClassChain", "OPClassEdge", "OPClassFamily", "OPClassFar",
         "OPClassMultiple", "OPClassDoubling", "OPClassForced", "OPClassConflict",
         "OPShiftFactor", "OPShiftResidues", "OPRelative", "OPLeastImage", "OPImageTransfer", "OPImageFar",
         "OPImageModulus", "OPImageCongruence", "OPImageChoice", "OPImagePrescribe", "OPImageCost",
         "OPScanCeiling", "OPCycleSize", "OPDonorSharp", "OPDonorSmall",
         "OPCycleSource", "OPCycleSeven", "OPCycleCases", "OPCycleBack",
         "OPCycleScale", "OPCycleExact", "OPCycleBound", "OPShiftDiagonal",
         "OPOrderedLegs", "OPComposeLegs", "OPLegBounds",
         "OPColumnSplit", "OPColumnSecond", "OPGapIdentity", "OPGapCorners",
         "OPGapReflection", "OPGapState", "OPGapTransport", "OPGapReduce",
         "OPGapGeneration", "OPGapColumn", "OPGapUnbounded", "OPGapBalance",
         "OPGapSquarePart", "OPGapLocal", "OPGapSix", "OPGapExcluded",
         "OPGapMultiple", "OPGapEscape",
         "OPGapBand", "OPGapSpread",
         "OPGapPick", "OPGapInterval",
         "OPGapTile", "OPGapTransfer",
         "OPFreePeriod", "OPPureDivisor", "OPDonorLength", "OPReturnOnce",
         "OPDonorPeriod", "OPPurePeriod", "OPCycleOnce", "OPCycleDonor",
         "OPFaceSeparate", "OPFacePair", "OPFaceRead", "OPFaceProduct",
         "OPFaceRealize", "OPFaceClass",
         "OPFaceOnly", "OPFaceSplit", "OPFaceFar",
         "OPWeightBound", "OPSquareLinear",
         "OPCycleCoefficient",
         "OPFreeEqual", "OPLinearCompare",
         "OPWeightMiss", "OPCycleTwo", "OPCubeTwo",
         "OPFaceCopies", "OPFaceTransfer",
         "OPCorrection", "OPCorrectionDonor", "OPCorrectionCompare",
         "OPCorrectionScale", "OPWeightScan", "OPWeightCorrection", "OPWeightOrder",
         "OPCycleWeight", "OPCubeWeight",
         "OPOffImage", "OPOffRead", "OPOffBound",
         "OPOffTransfer", "OPOffPair", "OPOffQuadratic",
         "OPExactLength", "OPExactOrder", "OPExactBase", "OPWeightSupport", "OPWeightLengths",
         "OPSquarePred", "OPSquareCollision", "OPHalfBound", "OPExactHalf", "OPSquareExcluded", "OPExactFour",
         "OPScanLonger", "OPLengthSix", "OPScaleWitness", "OPLongExact",
         "OPPrimeNarrow", "OPOffSingle",
         "OPBandAll", "OPBandBack", "OPBandForward", "OPBandSmall",
         "OPBandPrime", "OPBandReading", "OPBandTransfer", "OPBandUnbounded",
         "OPPureLength", "OPPureOrder", "OPLengthRest", "OPLengthPair", "OPLengthRepeat",
         "OPIdempotentPower", "OPIdempotentSum", "OPIdempotentDouble", "OPCycleIndex", "OPCycleBase", "OPCubeIndex",
         "OPBandAbsorb", "OPBandHigh", "OPBandProjector", "OPProjectorPieces", "OPProjectorGCD",
         "OPProjectorSplit", "OPProjectorUnit", "OPProjectorTransfer", "OPProjectorSmall", "OPProjectorStable",
         "OPProjectorGap", "OPProjectorWindow", "OPProjectorEnd", "OPProjectorUnbounded",
         "OPProjectorFifth",
         "OPRepeatedPower", "OPRepeatedSize", "OPRootBand", "OPOrbitSum", "OPOrbitScale",
         "OPRootLine", "OPRootTrace", "OPRootAdvance", "OPRootTraceStep", "OPRootTraceSeed", "OPRootTotal",
         "OPBox", "OPQuarter", "OPQuarterLift", "OPPeak",
         "OPRootRemainder", "OPRootExhaust", "OPRepeatedReturn",
         "OPOrbitRow", "OPOrbitPeriod", "OPOrbitDigit", "OPOrbitAverage",
         "OPWord", "OPBalanceGrid", "OPOrbitCancel", "OPOrbitMatch", "OPOrbitOffset", "OPOrbitEqual", "OPOrbitBound",
         "OPOrbitDonor", "OPOrbitRepeat", "OPCycleImpossible", "OPPrimeStrict",
         "OPBatch", "OPBatchInclude", "OPBatchHit",
         "OPBatchDisjoint", "OPBatchOnce", "OPBatchExtract", "OPBatchUnit",
         "OPDoubleBand", "OPDoubleBandBound", "OPDoubleBandHit", "OPDoubleBandKeep", "OPDoubleBandUnbounded",
         "OPDoubleBandLow", "OPDoubleBandWindow", "OPDoubleBandSeparate",
         "OPColumnReturn", "OPFirstRow", "OPFirstRowUnique", "OPFirstRowWhole", "OPFirstRowFar", "OPFirstRowReturn", "OPReturn"]
CLAIMS = "1a007f9a60e8237ef491799547f17c7b249fa042dec545cce6576e12e4fd74b4"


def public_claims(source):
    """Pin the laws and both theorem statements even during a ledger replacement."""
    statements = re.findall(r'^def OPLaws .*?(?=^theorem op_laws)|'
                            r'^theorem op_(?:return|model)\b.*?(?=:= by)', source, re.M | re.S)
    normalized = " ".join(" ".join(statements).split())
    require(len(statements) == 3 and sha(normalized.encode()) == CLAIMS, "Changed public claim")


PATH_READINGS = {
    "RHDoublePass.lean": "1ed928df8f9ad2727a25ffceb4215f977867c3715a2fccef640898a1ae6c5011",
    "RHDiamond.lean": "a732ae50d10d85f47fe72de8f02098674d88b7a18c9db154a3ef49d78e26f7fb",
    "RHTripleReading.lean": "0843f98b80e8868ce9a6fe8277dd9922f9939e224de846340e089337fa27e73d",
    "residual/RHResidualEdge.lean": "42e4ab04fd3351d18612070a801f0acbeda9f99557ef4ad5e5abf55d81cf862f",
    "residual/RHResidualCover.lean": "8c5b8bb815bc9aaca7868dd8c43742442e5d779f470b58b4c1b4c13f10d7485b",
}


def row_sources():
    """Replay the two residual proofs needed to recover paths on rows."""
    for name, digest in PATH_READINGS.items():
        require(sha((ROOT / name).read_bytes()) == digest, "Changed " + name)
    previous = "RHDoublePass"
    for module in ("RHResidualEdge", "RHResidualCover"):
        source = ROOT / "residual" / (module + ".lean")
        lock.local_header(source.read_text(), {previous})
        require(imports(source) == [previous], "Changed residual imports")
        yield source
        previous = module


def files(target=None):
    saved = (counts.SAVED / "summary.json").read_bytes()
    require(sha(saved) == LEDGER, "Changed count ledger")
    sources = counts.files()
    require(fingerprints(sources) == json.loads(saved)["sources"], "Changed count supplier")
    local = [HERE / (stem + ".lean") for stem in ORDER]
    require(set(HERE.glob("*.lean")) == set(local), "Unexpected module list")
    previous = "CountReturn"
    for path in local:
        if path.stem == "OPReturn":
            public_claims(path.read_text())
        expected = [previous]
        if path.stem == "OPRowPacket":
            sources.extend(row_sources())
            expected.extend(["RHResidualCover", "RHDiamond", "RHTripleReading"])
        lock.local_header(path.read_text(), set(expected))
        require(imports(path) == expected, "Changed import for " + path.stem)
        sources.append(path)
        if target and path.stem == Path(target).stem:
            return sources
        previous = path.stem
    require(not target, "Unknown comparison module")
    return sources


def suppliers(data, records):
    """The number-theory kernel is an inherited input, never a free lemma."""
    old = gzip.decompress((counts.SAVED / "kernel.json.gz").read_bytes())
    saved = (counts.SAVED / "summary.json").read_bytes()
    require(sha(saved) == LEDGER and sha(old) == json.loads(saved)["kernel_sha256"], "Count ledger")
    previous, proofs, *_ = json.loads(old)
    for row in previous:
        if row[0] in data:
            require(data[row[0]] == row, "Changed predecessor " + row[0])
    for proof in proofs:
        if proof[0] in records:
            require(records[proof[0]] == proof, "Changed recording " + proof[0])


ROUTES = {
    "op_odd": ("residue_exists", "residue_add_multiple"),
    "op_scan": ("op_odd", "residue_add", "cd_trans"),
    "op_perfect": ("op_scan", "residue_dvd_transport", "divisor_prime"),
    "op_square_odd": ("op_odd", "residue_mul", "count_prime_even"),
    "op_line": ("count_prime_norm", "count_prime_factor_norms", "root_column", "count_prime_factor"),
    "op_unbounded": ("op_line",),
    "op_other": ("count_prime_factor", "residue_add_multiple", "residue_dvd_transport"),
    "op_avoid": ("count_common_multiple", "cd_diff", "count_prime_factor"),
    "op_small": ("op_bound",),
    "op_sieve": ("op_small", "count_split", "divisor_within", "count_prime_factor"),
    "op_coordinates": ("op_signed", "gaussian_trace", "ri_half_unique"),
    "op_pull": ("linear_pull", "multiples_linear"),
    "op_lift": ("op_pull", "op_scalar", "op_coordinates", "divides_star", "cd_antisymm"),
    "op_reflect": ("op_lift", "common_greatest", "reverse_factor", "op_norm_dvd"),
    "op_divisors": ("op_lift", "op_reflect", "row_euclidean_generator", "op_line"),
    "op_scalar": ("op_coordinates", "divides_star"),
    "op_repeat": ("op_scalar", "linear_remainder"),
    "op_window": ("op_repeat", "op_divisors", "count_prime_factor"),
    "op_windows": ("op_window", "op_sieve", "op_avoid"),
    "op_partition": ("count_read_start", "count_read_next"),
    "op_scaled": ("op_before", "op_shift", "odd_upper"),
    "op_prime_order": ("op_odd_prime_gap", "op_odd", "count_class_quotient"),
    "op_excess": ("op_shift", "op_target_bound", "count_bound_antisymm"),
    "op_square": ("cd_trans",),
    "op_cofactor": ("count_prime_factor",),
    "op_two_passes": ("op_partition", "op_scaled", "op_square", "op_excess", "op_interior",
                      "op_edge_decide", "op_cofactor", "op_endpoint"),
    "op_third": ("op_prime_order", "op_two_passes"),
    "op_strip": ("multiplicity_greatest", "read_no_back"),
    "op_power_cancel": ("multiplicity_power_test", "tally_product", "multiplicity_support"),
    "op_reverse": ("op_before", "op_shift", "op_bound"),
    "op_multiples": ("op_unscale", "op_scaled", "op_reverse"),
    "op_bottom": ("op_base_hits", "op_peel", "count_euclid", "op_scaled"),
    "op_recurrence": ("op_partition", "op_bottom", "op_multiples"),
    "op_chain_product": ("op_recurrence", "divisor_read_exists", "readings_unit"),
    "op_force": ("op_strip", "op_chain_product", "op_power_cancel"),
    "op_return_bound": ("op_twice", "op_divisors", "op_repeat", "op_norm_dvd", "op_square_odd"),
    "op_short_gap": ("op_target_bound", "op_shift", "read_no_back"),
    "op_short_window": ("op_short_gap", "op_return_bound", "op_window", "op_sieve"),
    "op_multiple_gap": ("cd_diff", "factor_one", "op_target_bound", "divisor_within"),
    "op_nested": ("op_adjoint_step", "op_factor_step", "op_repeat", "op_unscale", "norm_mul"),
    "op_product": ("op_reflect", "op_factor_step", "norm_mul", "op_unscale"),
    "op_pair": ("op_product", "op_divisors", "cd_trans"),
    "op_repeated": ("op_pair", "op_product", "op_divisors"),
    "op_dichotomy": ("count_split", "op_small", "op_sieve", "op_divisors", "count_prime_factor", "norm_mul"),
    "op_power_residue": ("op_recurrence", "residue_mul", "residue_add_right"),
    "op_power_parity": ("op_power_residue", "op_odd", "residue_dvd_transport"),
    "op_minus_power": ("op_recurrence", "crt_restrict", "residue_dvd_transport"),
    "op_all_pairs": ("even_multiplicities_pair", "even_multiplicities_repeat", "norm_pair_drop"),
    "op_split_read": ("op_strip", "op_chain_product", "divisor_read_exists"),
    "op_even_source": ("op_split_read", "op_power_parity", "count_euclid", "cd_drop", "tally_product"),
    "op_supplies": ("op_split_read", "op_power_parity", "tally_unique"),
    "op_square_read": ("op_all_pairs", "op_supplies", "op_even_source", "tally_product"),
    "op_successor_class": ("op_odd", "op_four", "count_class_quotient"),
    "op_both_classes": ("op_power_residue", "op_minus_power", "op_successor_class",
                        "count_prime_classes", "count_prime_root_classes"),
    "op_only": ("op_supplies", "multiplicity_power", "tally_product", "tally_unique"),
    "op_shape": ("op_even_source", "op_split_read", "op_half", "op_both_classes", "op_only",
                 "op_square_read", "multiplicity_move"),
    "op_shape_return": ("op_power_residue", "op_square_read", "op_chain_product", "crt_restrict"),
    "op_special": ("op_shape", "op_exchange", "op_unscale"),
    "op_exchange": ("op_chain_product", "op_power_cancel", "op_balance"),
    "op_reduce_root": ("residue_exists", "residue_mul", "residue_dvd_transport"),
    "op_even_root": ("op_reduce_root", "op_mirror", "op_odd"),
    "op_ordered_roots": ("op_twice", "count_euclid", "op_shift", "read_no_back"),
    "op_single_root": ("op_even_root", "op_ordered_roots"),
    "op_large": ("op_small", "count_euclid", "divisor_within"),
    "op_far": ("op_avoid", "op_even_root", "op_large", "op_target_bound"),
    "op_unit_read": ("op_before",),
    "op_nonprime_sum": ("op_split_read", "op_unit_read", "multiplicity_power", "multiplicity_support"),
    "op_complement": ("op_other", "op_third", "op_nonprime_sum", "count_euclid"),
    "op_prime_limit": ("op_complement", "op_exchange", "divisor_prime", "op_twice"),
    "op_outside": ("op_prime_limit", "op_large", "read_no_back"),
    "op_earlier": ("op_single_root", "op_bound", "cd_diff", "within_trans"),
    "op_history": ("op_earlier", "op_sieve", "count_prime_factor"),
    "op_previous_factors": ("op_earlier", "op_large", "count_euclid"),
    "op_perfect_history": ("op_earlier", "op_outside"),
    "op_donor": ("op_split_read", "row_count_descent", "count_euclid", "tally_product"),
    "op_donor_return": ("op_split_read", "divisor_read_unique", "tally_unique"),
    "op_geometric": ("op_recurrence", "bezout_translate", "readings_unit"),
    "op_power_hit": ("op_geometric", "residue_gap_dvd", "op_power_residue", "count_euclid"),
    "op_even_hit": ("op_power_hit", "residue_mul_right", "multiplicity_power"),
    "op_incoming": ("op_donor", "op_donor_return", "count_euclid"),
    "op_exceptional": ("op_special", "op_incoming", "op_even_hit"),
    "op_fold": ("count_mul", "cd_mul"),
    "op_fold_split": ("bezout_translate", "cd_mul"),
    "op_fold_bounds": ("op_shift", "count_square_bound", "within_trans"),
    "op_folded": ("op_fold", "op_fold_split", "op_fold_bounds", "count_euclid", "divisor_within"),
    "op_avoid_all": ("op_folded", "count_common_multiple", "op_sieve", "count_prime_factor"),
    "op_first": ("count_gcd", "count_greatest", "count_prime_factor", "odd_upper"),
    "op_cofactor_gcd": ("count_gcd", "count_greatest", "op_unscale"),
    "op_first_gcd": ("op_previous_factors", "op_earlier", "op_cofactor_gcd"),
    "op_first_full": ("count_greatest", "cd_antisymm"),
    "op_first_far": ("op_first", "op_first_gcd", "op_first_full", "op_avoid_all", "op_large"),
    "op_filtered": ("count_gcd", "count_greatest", "count_euclid", "count_prime_factor"),
    "op_match": ("op_filtered", "crt_term", "residue_add_multiple"),
    "op_repeat_pattern": ("op_match", "op_folded", "op_earlier", "op_sieve", "residue_mul"),
    "op_full_hits": ("op_repeat_pattern", "op_history", "op_square_odd", "op_earlier"),
    "op_negate_mul": ("residue_add_multiple", "residue_trans"),
    "op_negate_power": ("op_negate_mul", "residue_dvd_transport", "residue_mul_right"),
    "op_double_order": ("op_negate_power", "residue_mul"),
    "op_unit_power": ("residue_mul", "residue_of_row"),
    "op_turn_hit": ("op_double_order", "op_unit_power", "op_power_hit", "op_negate_mul"),
    "op_turn_four": ("op_turn_hit", "op_power_parity", "op_both_classes"),
    "op_both_removed": ("op_turn_four", "op_donor_return", "op_split_read", "op_power_cancel",
                        "multiplicity_power_test", "tally_product"),
    "op_coprime_product": ("op_split_read", "count_euclid", "op_chain_product"),
    "op_power_balance": ("op_coprime_product", "op_power_cancel", "multiplicity_power_test", "tally_product"),
    "op_minus_hit": ("op_power_hit", "op_negate_power", "op_unit_power"),
    "op_minus_special": ("op_minus_hit", "op_power_parity", "op_special"),
    "op_remove_group": ("op_power_balance", "op_donor", "op_turn_four", "op_minus_hit", "op_power_hit"),
    "op_length_dvd": ("op_multiple_return", "op_geometric", "op_unscale"),
    "op_length_step": ("op_recurrence", "op_power_residue"),
    "op_length_cofactor": ("op_length_step", "count_euclid", "residue_gap_dvd"),
    "op_five_hit": ("op_turn_hit", "op_minus_hit", "op_power_hit", "op_mirror"),
    "op_five_prime": ("root_examples", "op_four"),
    "op_five_source": ("op_incoming", "op_special", "op_five_prime", "op_five_hit", "op_minus_hit"),
    "op_fourth_five": ("op_five_source", "op_length_dvd", "op_five_cofactor", "op_length_cofactor",
                       "op_missing_three", "op_not_five", "op_power_parity", "count_prime_factor"),
    "op_three_passes": ("op_new_edge", "op_partition", "op_interior", "op_scaled", "op_square"),
    "op_thirteen": ("op_seven_prime", "op_minus_hit", "op_split_read", "op_incoming"),
    "op_two_bounds": ("op_pass_bound", "op_within_mul", "op_reassociate"),
    "op_deficit": ("op_target_bound", "op_shift", "op_within_mul", "count_bound_antisymm"),
    "op_thresholds": ("op_threshold", "op_two_bounds", "op_deficit", "op_three_passes"),
    "op_four_primes": ("op_special", "op_small_special", "op_fourth_five", "op_thirteen",
                       "op_thresholds", "op_prime_order", "op_other", "op_third"),
    "op_next": ("op_root_sum_bound", "op_mirror", "op_twice", "residue_add_multiple"),
    "op_reflection_gap": ("op_square_odd", "op_mirror", "op_twice"),
    "op_root_cutoff": ("op_reflection_gap", "op_next", "op_target_bound"),
    "op_history_window": ("op_history", "op_sieve", "op_root_cutoff", "op_even_root"),
    "op_repeat_divisor": ("op_match", "op_folded", "op_earlier", "op_sieve"),
    "op_prescribe": ("op_repeat_divisor", "op_first_gcd", "op_earlier", "op_target_bound"),
    "op_gap_product": ("op_peel", "cd_diff"),
    "op_third_residue": ("op_triple_cases", "residue_mul"),
    "op_triple_descent": ("op_triple_reduce", "op_triple_mirror", "op_triple_drop", "op_within_mul"),
    "op_triple_class": ("op_triple_descent", "count_prime_three"),
    "op_two_squares": ("op_square_terms", "op_triple_class", "op_power_hit", "op_donor_return"),
    "op_nine": ("op_special", "op_even_power", "multiplicity_power_test"),
    "op_square_common": ("op_complement", "count_prime_factor"),
    "op_nine_or_fourth": ("op_nine", "op_two_squares", "op_square_common", "op_donor",
                          "op_high_power", "op_even_power", "tally_product"),
    "op_mirror_pair_gap": ("op_mirror_pair_once", "count_prime_root_iff", "count_prime_factor"),
    "op_mirror_pair_bound": ("op_within_mul", "op_shift"),
    "op_five_class": ("op_five_mirror", "op_five_reduce", "op_five_before", "op_five_value",
                      "op_reassociate", "op_negate_mul", "op_within_mul"),
    "op_five_factor": ("op_five_class", "count_prime_induction"),
    "op_five_outside": ("op_match", "op_five_identity", "op_five_factor", "residue_mul"),
    "op_five_gap": ("op_mirror_pair", "op_mirror_pair_parity", "op_mirror_pair_gap",
                    "op_five_nonunit", "op_five_no_square"),
    "op_five_far": ("op_five_outside", "op_even_root", "op_large", "op_target_bound"),
    "op_partial": ("op_five_far", "op_five_gap", "op_prescribe", "op_first_gcd", "op_first_full"),
    "op_even_divisor_root": ("op_reduce_root", "op_mirror", "op_odd"),
    "op_three_pieces": ("count_prime_induction", "op_small"),
    "op_smaller_return": ("op_even_divisor_root", "cd_diff"),
    "op_whole_cofactor": ("op_smaller_return", "op_earlier", "op_large", "op_cofactor_gcd"),
    "op_three_returns": ("op_three_pieces", "op_pair_dvd", "op_smaller_return", "op_earlier", "count_euclid"),
    "op_supply_pair": ("op_supply_split", "op_supply_leave", "op_donor_return"),
    "op_supply_triple": ("op_supply_split", "op_supply_leave", "op_supply_pair"),
    "op_short_powers": ("op_nine_or_fourth", "op_special", "op_donor", "op_high_power"),
    "op_second_contributor": ("op_length_cofactor", "op_donor", "op_supply_lift"),
    "op_only_two": ("op_supply_triple", "op_two_limit", "op_double_tally"),
    "op_forced_source": ("op_third_output", "op_third_choices", "op_third_bounds",
                         "op_two_factors", "op_large_third", "op_only_two", "op_supply_pair"),
    "op_fourth": ("op_power_search", "op_short_powers", "op_low_values", "op_row_values",
                  "op_second_contributor", "op_forced_source", "op_one_source", "op_short_thirteen",
                  "op_short_last", "op_short_sixty_one", "op_extra_contributor"),
    "op_double_square": ("op_fold", "op_within_mul"),
    "op_gap_ten": ("op_mirror_pair_gap", "op_square_odd"),
    "op_gap_square": ("op_within_mul", "op_shift", "op_bound"),
    "op_gap_before": ("op_mirror", "op_odd", "op_shift"),
    "op_ten_window": ("op_double_square", "op_gap_ten", "op_gap_square", "op_gap_before", "op_history",
                      "op_even_root", "op_sieve"),
    "op_ratio_gcd": ("op_cofactor_gcd", "multiplicity_power", "count_prime_factor"),
    "op_reduced": ("count_gcd", "count_gcd_unique", "divisor_prefix_live"),
    "op_completion": ("op_ratio_gcd", "op_ratio_gap", "op_ratio_test", "op_chain_product",
                      "op_power_cancel", "op_geometric"),
    "op_reduce_odd": ("op_fourth", "op_completion", "op_missing_double", "op_collect_gaps",
                      "op_reduced_gap", "multiplicity_power_test"),
    "op_rebuild": ("op_completion", "op_single_base", "op_reduced_gap", "op_strip",
                   "op_missing_double", "divisor_read_exists"),
    "op_odd_test": ("op_reduce_odd", "op_rebuild"),
    "op_no_turn": ("op_odd_divisor_class", "count_prime_induction", "count_prime_root_iff"),
    "op_gap_block": ("op_no_turn", "count_crt"),
    "op_gap_far": ("op_gap_run", "op_gap_block", "op_match"),
    "op_factor_gap": ("op_factor_residual", "op_factor_root"),
    "op_gap_sieve": ("op_sieve", "op_factor_gap", "op_gap_even", "op_gap_limit",
                     "op_gap_split", "op_gap_witness"),
    "op_half_column": ("op_gap_sieve", "op_half_cut", "op_window", "op_repeat", "op_gap_split"),
    "op_gap_counter": ("op_avoid", "op_gap_far", "op_sieve", "crt_restrict", "op_square_odd"),
    "op_gap_exponent": ("op_completion", "op_ratio_test", "tally_unique", "divisor_prime"),
    "op_assemble": ("multiplicity_order", "multiplicity_greatest", "multiplicity_power_test"),
    "op_assemble_square": ("op_assemble", "op_square_power_pair", "op_pair_square"),
    "op_power_growth": ("op_growth_base", "op_growth_step"),
    "op_return_triangle": ("op_triangle_step", "residue_add"),
    "op_return_prime": ("op_return_triangle", "count_euclid", "residue_dvd_transport"),
    "op_return_step": ("op_return_prime", "op_unscale", "residue_gap_dvd"),
    "op_return_order": ("op_return_step", "op_return_triangle", "multiplicity_power"),
    "op_return_lift": ("op_return_triangle", "op_iterated_power", "op_pair_dvd"),
    "op_return_converse": ("op_return_lift", "op_multiple_return"),
    "op_return_exact": ("op_return_order", "op_return_converse"),
    "op_local_factor": ("op_strip", "count_prime_factor", "multiplicity_support"),
    "op_local_return": ("op_donor_return", "op_local_factor", "op_geometric", "op_local_iterate",
                        "op_recurrence", "op_chain_product"),
    "op_square_length": ("op_assemble_square", "op_local_return", "op_return_order"),
    "op_pure_scan": ("op_square_length", "op_square_read", "op_power_growth",
                     "op_turn_size", "op_both_classes", "op_sum_bound"),
    "op_not_equal_power": ("op_pure_scan", "op_complement", "op_chain_product"),
    "op_common_prime": ("op_not_equal_power", "count_prime_factor"),
    "op_power_limit": ("op_not_equal_power", "op_completion", "op_reduced_gap", "op_twice"),
    "op_power_square_limit": ("op_power_limit", "op_strip", "multiplicity_power_test"),
    "op_power_history": ("op_power_square_limit", "op_smaller_return"),
    "op_third_gap": ("op_even_root", "op_mirror", "residue_gap_dvd"),
    "op_third_sieve": ("op_third_gap", "op_history", "op_gap_sieve"),
    "op_square_root_lift": ("op_square_root_step", "op_even_root", "op_mirror", "op_square_odd"),
    "op_lower_exists": ("op_reduce_root", "op_mirror"),
    "op_lower_ordered": ("op_power_cancel", "op_peel", "count_euclid"),
    "op_lower_root": ("op_square_root_lift", "op_lower_exists", "op_lower_ordered"),
    "op_lift_gap": ("op_lift_expand", "op_pair_dvd", "cd_diff"),
    "op_lift_equal": ("op_lift_gap", "op_small", "op_unscale"),
    "op_lower_test": ("op_lower_root", "op_lower_back", "op_lower_forward", "op_lift_equal"),
    "op_lower_far": ("op_lower_test", "op_square_odd", "op_target_bound"),
    "op_lower_miss": ("op_five_outside", "op_five_nonunit", "op_lower_test"),
    "op_loose_root": ("op_match", "op_square_root_lift", "crt_term"),
    "op_loose_count": ("op_loose_root", "op_lift_gap", "op_sieve"),
    "op_local_cycle": ("op_donor_return", "op_local_factor", "op_geometric", "op_local_iterate",
                       "op_recurrence", "op_chain_product"),
    "op_square_cycle": ("op_local_cycle", "op_assemble_square", "op_return_order"),
    "op_double_turn": ("op_recurrence", "cd_diff"),
    "op_double_special_product": ("op_geometric", "op_reassociate"),
    "op_double_special": ("op_double_special_product", "op_double_special_hit", "op_geometric"),
    "op_double_split": ("op_shape", "op_double_special", "op_local_factor", "op_chain_product"),
    "op_double_period_return": ("op_power_hit", "op_local_iterate", "op_unit_power"),
    "op_double_period": ("op_double_period_return", "op_double_period_gap", "op_four"),
    "op_double_growth": ("op_double_growth_base", "op_double_growth_square", "op_double_growth_step"),
    "op_double_scan": ("op_double_split", "op_double_turn", "op_odd_divisor_class", "op_square_cycle",
                       "op_double_period", "op_double_growth"),
    "op_not_double_power": ("op_double_scan", "op_chain_product", "op_power_parity", "ri_half_unique"),
    "op_multiplier_three": ("op_not_equal_power", "op_not_double_power", "op_twice"),
    "op_three_full": ("op_multiplier_three", "op_completion", "op_reduced_gap"),
    "op_three_powers": ("op_three_full", "op_strip", "multiplicity_power_test"),
    "op_period_three": ("op_period_three_return", "op_period_three_half", "op_local_iterate"),
    "op_third_repeat": ("op_geometric", "op_iterated_power", "op_return_triangle"),
    "op_growth_three": ("op_growth_three_floor", "op_growth_three_base", "op_growth_three_step"),
    "op_donor_three_dvd": ("op_donor_three_class", "op_donor_three_length", "op_local_factor",
                           "op_donor_three_return", "op_return_order", "op_donor_three_bound"),
    "op_three_split": ("op_donor_three_dvd", "op_donor", "op_split_read", "op_square_read"),
    "op_three_size": ("op_both_classes", "op_twelve_bound", "op_power_parity"),
    "op_three_scan": ("op_three_split", "op_three_size", "op_period_three", "op_square_cycle",
                      "op_third_repeat", "op_growth_three"),
    "op_not_three_power": ("op_chain_product", "op_three_scan", "count_euclid"),
    "op_multiplier_five": ("op_not_three_power", "op_multiplier_three", "op_unscale"),
    "op_five_full": ("op_multiplier_five", "op_completion", "op_reduced_gap"),
    "op_five_powers": ("op_five_full", "op_strip", "multiplicity_power_test"),
    "op_lift_complete": ("op_lift_factor", "op_lift_expand", "op_lift_coprime",
                         "op_no_turn", "op_lift_tally", "tally_product"),
    "op_lift_large": ("op_lift_complete", "op_lift_half", "op_twice"),
    "op_lift_range": ("op_lift_gap", "op_lift_range_factor", "op_odd_divisor_class"),
    "op_lift_range_below": ("op_lift_range", "op_lift_gap"),
    "op_lift_window": ("op_lift_window_back", "op_lift_range_below", "op_lower_forward"),
    "op_window_far": ("op_lift_window_back", "op_lower_far", "op_lower_forward"),
    "op_lift_step": ("op_lift_expand", "op_pair_dvd", "op_unscale", "residue_add_multiple",
                     "residue_dvd_transport"),
    "op_lift_index": ("op_large", "op_lift_step", "residue_small_eq", "OPLiftHit"),
    "op_index_far": ("op_lift_complete", "op_lift_index", "op_five_far", "op_five_nonunit"),
    "op_lift_exact": ("op_lift_expand", "op_lift_factor"),
    "op_lift_product": ("op_divisors", "op_scalar", "op_product", "op_lift_step"),
    "op_lift_face_exists": ("op_lift_face", "op_lift_face_cross", "op_line"),
    "op_donor_prime_length": ("op_length_dvd", "op_donor_three_bound", "op_donor_three_length"),
    "op_donor_five_dvd": ("op_donor_prime_length", "op_five_hit"),
    "op_period_five": ("op_period_five_half", "op_period_three_return", "op_recurrence"),
    "op_row_action": ("OPRowProduct", "op_row_induct", "op_row_strip", "op_residue_cancel"),
    "op_prime_return": ("op_band_product", "OPResidueBand", "op_residue_action", "op_row_action"),
    "op_period_prime_class": ("op_period_consecutive", "op_power_hit", "op_prime_return"),
    "op_five_length_cube": ("op_five_length_root", "op_power_length_order", "op_both_classes"),
    "op_growth_five": ("op_forty", "op_growth_five_double", "op_growth_five_floor"),
    "op_prime_repeat": ("op_return_triangle", "op_iterated_power", "op_geometric"),
    "op_five_split": ("op_donor_five_dvd", "op_split_read", "op_supplies", "op_square_read"),
    "op_five_scan": ("op_five_split", "op_period_five_class", "op_period_five", "op_prime_repeat",
                     "op_five_length_cube", "op_growth_five", "op_square_cycle"),
    "op_not_five_power": ("op_prime_multiplier", "op_five_scan"),
    "op_multiplier_six": ("op_multiplier_five", "op_not_five_power"),
    "op_triple_full": ("op_multiplier_six", "op_completion", "op_reduced_gap"),
    "op_triple_limit": ("op_triple_full", "op_strip", "multiplicity_power_test"),
    "op_cube_limit": ("op_cube_limit_product", "op_pair_dvd", "op_unscale", "residue_gap_dvd"),
    "op_power_negative_order": ("op_local_iterate", "op_negate_power", "op_iterated_power"),
    "op_power_class": ("op_prime_return", "op_power_negative_order"),
    "op_cube_norm_far": ("op_cube_norm", "op_cube_norm_index", "op_period_power_count"),
    "op_cube_test": ("op_cube_limit", "residue_add_multiple"),
    "op_cube_equal": ("op_cube_norm",),
    "op_cube_far": ("op_cube_test", "op_growth_three_scale"),
    "op_cube_obstruction": ("op_cube_norm_far", "op_cube_test", "op_power_class", "count_prime_factor"),
    "op_prime_cube_hit": ("count_common_multiple", "op_lift_complete", "op_pair_dvd", "count_prime_factor"),
    "op_prime_cube_orders": ("op_product", "op_repeated", "op_divisors", "count_prime_norm", "op_norm_dvd"),
    "op_prime_cube_far": ("op_prime_cube_hit", "op_prime_cube_orders"),
    "op_step_exists": ("residual_prime_iff", "mixed_ratio", "mixed_inverse", "ac_total"),
    "op_step_ratios": ("residual_ratio", "mixed_ratio", "mixed_inverse", "inverse_mixed"),
    "op_step_scale": ("op_step_ratios", "packet_scale"),
    "op_row_via": ("op_step_exists", "op_step_scale", "two_formula", "trace_offset"),
    "op_row_diamond": ("op_row_via", "trace_swap"),
    "op_row_cube_reading": ("op_step_exists", "op_step_scale", "continuant_three", "triple_offset"),
    "op_row_cube": ("op_row_cube_reading", "all_traces"),
    "op_prefix_square": ("op_step_zero", "op_square_terms", "continuant_first"),
    "op_append_scan": ("op_recurrence",),
    "op_diamond_scan": ("op_row_diamond", "op_append_scan", "divisor_prime", "diamond_zero"),
    "op_outer_path": ("op_step_scale", "op_step_zero", "op_prefix_square"),
    "op_outer_sum": ("op_outer_path", "op_append_scan", "op_distinct_free", "count_euclid"),
    "op_cube_scan": ("op_outer_sum", "op_row_cube"),
    "op_scans_far": ("op_prime_cube_far", "op_diamond_scan", "op_cube_scan", "divisor_read_exists"),
    "op_via_factors": ("residual_prime_iff", "atom_associate"),
    "op_via_obstruction": ("op_via_factors", "op_reassociate"),
    "op_via_split": ("op_dichotomy", "op_pair", "count_prime_factor", "op_row_diamond"),
    "op_via_test": ("op_line", "op_via_split", "op_via_obstruction"),
    "op_via_far": ("op_via_test",),
    "op_donor_ratio": ("op_geometric", "op_sum_bound", "op_odd_prime_gap"),
    "op_donor_weight": ("op_donor_back", "op_donor_gap", "op_geometric", "op_power_cancel"),
    "op_donor_compare": ("op_donor", "op_donor_return", "op_unscale", "op_donor_weight", "op_donor_ratio"),
    "op_donor_limit": ("op_completion", "op_missing_double", "op_ratio_test", "op_donor_compare"),
    "op_prime_cubic": ("op_triple_limit", "op_donor_limit"),
    "op_class_pair": ("residue_add_multiple", "residue_mul_right", "residue_gap_dvd"),
    "op_class_whole": ("op_class_pair", "op_class_sides", "op_class_skip"),
    "op_class_test": ("op_class_whole", "residue_add_multiple"),
    "op_class_chain": ("op_reassociate", "residue_mul_right", "residue_trans"),
    "op_class_family": ("op_class_edge", "op_class_whole", "op_class_chain", "op_class_test"),
    "op_class_far": ("op_class_family", "count_common_multiple", "count_prime_factor"),
    "op_class_doubling": ("op_pair_dvd", "op_period_power_count"),
    "op_class_forced": ("op_class_doubling", "op_pair_dvd", "op_unscale"),
    "op_class_conflict": ("op_class_forced", "op_class_multiple", "op_power_class", "count_prime_factor"),
    "op_relative": ("op_unscale", "count_image_top", "count_image_order", "OPImmediate"),
    "op_least_image": ("cd_decide", "odd_upper", "op_bound"),
    "op_first_image": ("op_least_image", "count_image_order", "count_bound_antisymm"),
    "op_fresh_image": ("op_first_image", "count_action_cover", "residue_dvd_transport"),
    "op_scaled_image": ("op_relative", "count_image_order"),
    "op_image_far": ("op_scaled_image", "op_fresh_image", "op_shift_factor", "op_shift_residues",
                     "count_common_multiple", "ImmediateRowImage"),
    "op_image_cancel": ("op_image_coprime", "crt_product_dvd", "op_unscale"),
    "op_image_modulus": ("op_image_cancel", "divisor_within"),
    "op_image_congruence": ("crt_exists", "crt_restrict", "residue_gap_dvd"),
    "op_image_choice": ("op_image_modulus", "op_image_congruence", "op_image_coprime"),
    "op_image_prescribe": ("op_image_choice", "op_image_cancel", "op_shift_factor",
                           "op_shift_residues", "count_image_order"),
    "op_image_cost": ("residue_gap_dvd", "count_image_order", "cd_drop"),
    "op_cycle_source": ("op_donor_sharp", "op_donor_light", "op_donor", "op_split_read"),
    "op_donor_small": ("op_donor_unit_miss", "op_donor_outside", "op_five_hit", "op_donor_three_class"),
    "op_cycle_cases": ("op_cycle_source", "op_cycle_cubes", "OPDivisorCycle"),
    "op_cycle_back": ("op_donor_back", "op_geometric"),
    "op_cycle_close": ("op_cycle_back", "op_cycle_high", "OPDivisorCycle"),
    "op_cycle_exact": ("op_cycle_close", "op_cycle_cases"),
    "op_cycle_bound": ("op_cycle_seven", "op_cycle_scale", "op_scan_ceiling", "op_donor_small"),
    "op_prime_sevenths": ("op_cycle_cases", "op_cycle_bound"),
    "op_diagonal": ("op_diagonal_leg", "op_diagonal_product", "CountCover"),
    "op_shift_diagonal": ("op_shift_coordinates", "op_diagonal"),
    "op_column_unique": ("op_column_choice", "op_column_split", "op_column_second", "op_first_image",
                         "op_lift", "op_ordered_legs", "op_compose_legs", "op_cross_bounds", "op_diagonal"),
    "op_gap_transport": ("op_gap_delta", "op_gap_read", "OPGapStep"),
    "op_gap_reduce": ("op_gap_reflection", "op_gap_room", "op_gap_transport"),
    "op_gap_generation": ("op_gap_seed", "op_gap_swap", "op_gap_reduce", "row_count_descent", "OPGapGenerated"),
    "op_gap_choice": ("op_column_choice", "op_gap_corners", "op_gap_identity"),
    "op_gap_column": ("op_gap_generation", "op_gap_choice", "op_gap_blocked", "op_diagonal", "OPGapHit"),
    "op_gap_unbounded": ("op_gap_column", "op_square_odd", "count_image_prime"),
    "op_gap_excluded": ("op_gap_six", "op_gap_balance", "op_gap_local", "op_gap_square_part", "op_gap_nonsquare"),
    "op_gap_escape": ("op_gap_choice", "op_gap_generation", "op_gap_above", "op_gap_excluded",
                      "op_gap_multiple", "count_common_multiple"),
    "op_gap_interval": ("OPGapClear", "op_gap_pick", "op_gap_halves", "op_gap_band", "op_gap_spread",
                        "cd_scan", "op_gap_balance", "odd_upper"),
    "op_gap_transfer": ("op_gap_interval", "op_gap_tile", "crt_restrict", "residue_dvd_transport",
                        "residue_mul", "residue_add_right", "count_common_multiple"),
    "op_donor_length_free": ("op_donor_power_hit", "op_length_dvd", "op_prime_return", "op_donor_unit_miss"),
    "op_pure_period": ("op_donor_period", "op_donor_length_free", "op_pure_twice", "op_period_pair",
                       "op_split_read", "row_count_descent"),
    "op_cycle_once": ("op_recurrence", "op_unscale", "op_chain_product"),
    "op_cycle_donor": ("op_cycle_once", "op_pure_period", "op_return_once"),
    "op_cube_donor": ("op_cycle_exact", "op_cycle_donor"),
    "op_weight_miss": ("op_free_equal", "op_free_lift", "op_period_swap", "op_weight_bound",
                       "op_linear_compare", "op_square_linear", "op_square_cancel", "op_geometric"),
    "op_cycle_two": ("op_cycle_coefficient", "op_cycle_donor", "op_weight_miss", "op_pure_period",
                     "op_supplies", "tally_product", "OPTwoDonors"),
    "op_cube_two": ("op_cycle_exact", "op_cycle_two"),
    "op_face_product": ("op_face_separate", "op_face_pull", "op_face_pair", "op_pull", "op_scalar"),
    "op_face_realize": ("op_lift", "op_face_match", "op_face_product", "op_face_norm_star"),
    "op_face_class": ("op_face_follow", "op_reflect", "op_face_order", "op_face_product"),
    "op_face_only": ("op_face_class", "op_face_ends", "op_face_realize", "OPTwoFaces", "CountCover"),
    "op_face_far": ("op_face_split", "op_face_deep", "op_face_product", "op_gap_escape"),
    "op_face_unbounded": ("op_face_only", "op_gap_unbounded", "op_gap_column"),
    "op_face_copies": ("op_face_realize", "op_face_class", "OPFaceCopies"),
    "op_face_transfer": ("op_face_copies", "op_gap_transfer", "residue_dvd_transport", "count_image_order"),
    "op_weight_scan": ("OPFullBlock", "OPWeightScan", "op_split_read", "row_count_descent"),
    "op_correction_raise": ("op_square_linear", "op_correction_powers", "op_iterated_power"),
    "op_correction_pair": ("op_pair_dvd", "residue_mul", "residue_add_multiple"),
    "op_weight_correction": ("op_block_power", "op_correction_skip", "op_correction_add",
                             "op_correction_donor", "op_correction_period", "op_donor_period",
                             "op_correction_pair", "op_correction_raise", "OPScaledCorrection"),
    "op_cycle_weight": ("op_weight_correction", "op_correction_compare", "op_weight_order",
                        "op_weight_gap", "op_cycle_coefficient", "op_residue_cancel"),
    "op_cube_weight": ("op_cube_two", "op_weight_scan", "op_cycle_weight"),
    "op_exact_length": ("op_length_dvd", "op_donor_power_hit", "op_geometric", "tally_unique"),
    "op_exact_order": ("op_exact_length", "op_power_hit", "op_prime_return", "op_period_consecutive"),
    "op_weight_lengths": ("op_weight_fresh", "op_weight_support", "op_exact_base",
                          "op_exact_order", "crt_product_dvd"),
    "op_square_excluded": ("op_square_pred", "op_half_bound", "op_square_collision", "op_exact_half"),
    "op_exact_four": ("op_square_excluded", "op_exact_no_two", "op_exact_length", "op_exact_other"),
    "op_cycle_floor": ("op_exact_monotone", "op_scan_longer", "op_long_exact", "op_exact_range",
                       "op_length_six", "op_square_excluded", "op_exact_base"),
    "op_prime_narrow": ("op_scale_witness", "op_cycle_floor", "op_cube_two", "op_scan_ceiling",
                        "op_cycle_scale", "op_growth_three_scale"),
    "op_off_choice": ("op_off_modulus", "op_image_congruence", "op_image_cancel", "crt_exists"),
    "op_off_exact": ("op_off_choice", "op_off_back", "OPOffAgreement", "CountCover"),
    "op_off_transfer": ("op_off_exact", "op_off_read", "op_off_bound", "op_face_transfer", "op_face_split"),
    "op_off_quadratic": ("op_off_three", "op_off_pair", "op_off_product", "crt_product_dvd",
                         "residue_gap_dvd"),
    "op_off_single": ("op_off_choice", "op_small", "residue_gap_dvd", "count_image_order", "cd_diff"),
    "op_band_all": ("op_row_strip", "op_row_induct", "count_euclid", "OPResidueBand"),
    "op_band_value": ("OPBandValue", "op_row_push", "op_band_remove", "rpow_total"),
    "op_band_prime": ("op_band_small", "op_small", "op_band_all", "count_image_prime", "op_image_coprime"),
    "op_band_back": ("op_small", "cd_diff", "count_image_order", "count_image_top"),
    "op_band_forward": ("op_band_all", "op_pair_dvd", "op_prime_return", "op_multiple_return"),
    "op_band_test": ("OPBandValue", "op_band_back", "op_band_forward", "op_band_all"),
    "op_band_transfer": ("op_band_test",),
    "op_band_unbounded": ("op_band_test", "op_band_value", "op_within_mul", "count_image_prime"),
    "op_pure_length": ("op_donor_three_length", "op_length_dvd", "op_pure_base", "op_local_factor"),
    "op_pure_order": ("op_pure_length", "op_period_consecutive", "op_donor_power_hit"),
    "op_length_rest": ("op_pure_order", "op_split_read", "op_period_pair"),
    "op_length_pair": ("op_length_rest", "op_length_complement", "multiplicity_support"),
    "op_length_repeat": ("op_length_pair", "op_exact_monotone", "op_pure_twice"),
    "op_idempotent_power": ("op_local_factor", "op_geometric", "op_period_raise"),
    "op_idempotent_sum": ("op_idempotent_power", "op_split_read", "residue_mul"),
    "op_cycle_index": ("op_exact_length", "op_idempotent_sum", "op_idempotent_double", "op_power_residue"),
    "op_cycle_class": ("op_power_residue", "residue_dvd_transport"),
    "op_cycle_base": ("op_sum_predecessor", "op_cycle_class", "OPExactAt"),
    "op_cube_index": ("op_cube_two", "op_cycle_once", "op_length_repeat", "op_cycle_index", "op_cycle_base"),
    "op_band_absorb": ("op_band_all", "op_three_pieces", "op_large", "count_prime_induction"),
    "op_band_high": ("op_band_all", "op_prime_return", "op_multiple_return", "op_within_mul"),
    "op_projector_exists": ("OPBandProjector", "op_band_value", "count_common_multiple", "rpow_total"),
    "op_projector_live": ("op_row_induct", "op_period_power_count"),
    "op_projector_pieces": ("op_band_absorb", "op_band_high"),
    "op_projector_nonzero": ("op_projector_pieces", "op_projector_high", "residue_dvd_transport"),
    "op_projector_split": ("op_projector_pieces", "op_projector_gcd", "op_cofactor_gcd", "op_pair_dvd"),
    "op_projector_unit": ("op_band_back", "count_image_prime", "op_projector_high"),
    "op_projector_transfer": ("op_projector_nonzero", "op_large"),
    "op_projector_small": ("op_projector_nonzero", "crt_restrict", "residue_small_eq"),
    "op_projector_stable": ("op_projector_low", "op_projector_high", "crt_congruence", "crt_zero_one_iff"),
    "op_projector_gap": ("op_mirror", "op_within_mul", "op_shift"),
    "op_projector_window": ("op_partial", "op_projector_exists", "op_projector_gap",
                            "op_projector_transfer", "op_projector_stable", "op_projector_unit"),
    "op_projector_end": ("op_projector_nonzero", "count_bound_antisymm", "count_image_prime"),
    "op_projector_unbounded": ("op_projector_end", "op_projector_exists", "op_projector_nonzero"),
    "op_projector_fifth": ("op_projector_nonzero", "op_projector_cofactor", "op_odd_divisor_class",
                           "op_turn_size", "op_growth_three_scale", "op_projector_unit"),
    "op_repeated_size": ("op_repeated_scan", "op_repeated_grow", "op_iterated_power"),
    "op_root_remainder": ("op_root_seed", "op_root_trace_step", "op_root_vanish", "count_euclid"),
    "op_root_exhaust": ("op_root_remainder", "op_root_finish", "op_root_line"),
    "op_repeated_return": ("op_root_exhaust", "op_root_band", "op_root_band_unit", "op_exact_order"),
    "op_orbit_match": ("op_word_match", "op_box_collision", "op_orbit_digit", "op_orbit_extend"),
    "op_orbit_equal": ("op_orbit_average", "op_quarter_lift", "op_balance_grid_lift",
                       "op_orbit_period", "op_peak_constant"),
    "op_orbit_bound": ("op_orbit_match", "op_orbit_equal", "op_orbit_close", "op_orbit_cancel"),
    "op_orbit_donor": ("op_repeated_size", "op_repeated_return", "op_orbit_bound", "op_sum_predecessor"),
    "op_orbit_repeat": ("op_length_repeat", "op_repeated_power", "op_orbit_sum", "op_orbit_donor"),
    "op_cycle_impossible": ("op_orbit_repeat", "op_cycle_two", "op_odd_prime_gap"),
    "op_no_cycle": ("op_cycle_impossible", "OPDivisorCycle", "multiplicity_support"),
    "op_prime_strict": ("op_no_cycle", "op_cycle_cases", "op_cycle_impossible"),
    "op_batch_exists": ("OPBatch", "op_batch_step", "op_batch_live", "cd_mul"),
    "op_batch_include": ("op_batch_induct", "op_band_remove", "cd_trans"),
    "op_batch_hit": ("op_batch_induct", "op_band_remove", "count_euclid"),
    "op_batch_disjoint": ("op_batch_hit", "op_ordered_roots", "op_within_mul"),
    "op_batch_once": ("op_batch_disjoint", "op_power_cancel", "op_large", "op_unscale"),
    "op_batch_gcd": ("op_batch_live", "op_projector_live", "count_gcd"),
    "op_batch_extract": ("op_batch_hit", "op_projector_low", "op_projector_high", "count_greatest"),
    "op_batch_unit": ("op_batch_include", "op_projector_unit", "residue_gap_dvd", "count_greatest"),
    "op_double_band_exists": ("OPDoubleBand", "op_batch_exists", "op_projector_exists", "op_batch_gcd"),
    "op_double_band_hit": ("op_batch_extract", "op_batch_hit", "op_double_band_bound",
                           "op_projector_fifth", "op_double_band_order", "op_batch_unit", "count_prime_factor"),
    "op_double_band_keep": ("op_batch_unit", "op_double_band_order", "op_double_band_range"),
    "op_double_band_unbounded": ("op_double_band_exists", "op_double_band_hit", "op_double_band_keep",
                                 "op_square_odd"),
    "op_double_band_window": ("op_double_band_low", "op_batch_high", "op_double_band_keep"),
    "op_double_band_separate": ("op_double_band_low", "op_batch_high", "op_batch_hit", "count_prime_factor"),
    "op_column_return": ("OPColumnReturn", "norm_squares", "norm_unique"),
    "op_column_exists": ("op_column_return", "cd_mul"),
    "op_first_row_test": ("OPFirstRow", "op_column_return", "count_prime_motion",
                          "count_image_action", "op_earlier"),
    "op_first_row_unique": ("op_first_row_test", "op_large"),
    "op_first_row_whole": ("op_column_return", "count_action_cover", "count_image_order", "cd_antisymm"),
    "op_first_row_faces": ("op_first_row_whole", "op_face_only"),
    "op_first_row_far": ("op_first_row_test", "op_far"),
    "op_first_row_split": ("op_first_row_test", "op_five_far", "op_five_gap", "op_first_row_whole"),
    "op_first_row_return": ("op_first_row_test", "op_first_row_whole", "op_square_odd", "count_image_prime"),
    "op_laws": ("op_square_cycle", "op_double_special", "op_double_scan", "op_not_double_power",
                "op_lift_exact", "op_lift_product", "op_lift_face_exists",
                "op_period_three", "op_third_repeat", "op_three_scan", "op_not_three_power",
                "op_multiplier_five", "op_five_powers", "op_lift_complete", "op_lift_large",
                "op_lift_range_below", "op_lift_window", "op_window_far", "op_lift_step",
                "op_lift_index", "op_index_far",
                "op_prime_cube_orders", "op_prime_cube_far",
                "op_row_diamond", "op_row_cube", "op_diamond_scan", "op_cube_scan", "op_scans_far",
                "op_via_split", "op_via_test", "op_via_far",
                "op_donor_compare", "op_prime_cubic", "op_class_whole", "op_class_test",
                "op_class_family", "op_class_far", "op_class_conflict",
                "op_relative", "op_image_far", "op_image_prescribe", "op_image_cost",
                "op_cycle_exact", "op_cycle_close", "op_prime_sevenths",
                "op_diagonal", "op_shift_diagonal", "op_column_unique", "op_gap_transport",
                "op_gap_reduce", "op_gap_generation", "op_gap_choice", "op_gap_column",
                "op_gap_unbounded", "op_gap_excluded", "op_gap_escape", "op_gap_interval", "op_gap_transfer",
                "op_donor_length_free", "op_pure_period", "op_cycle_once", "op_cube_donor",
                "op_cycle_two", "op_cube_two", "op_face_product", "op_face_realize", "op_face_class",
                "op_face_only", "op_face_far", "op_face_unbounded", "op_face_transfer",
                "op_weight_scan", "op_weight_correction", "op_cycle_weight", "op_cube_weight",
                "op_weight_lengths", "op_exact_four", "op_cycle_floor", "op_prime_narrow",
                "op_off_exact", "op_off_quadratic", "op_off_transfer", "op_off_single",
                "op_band_prime", "op_band_value", "op_band_test", "op_band_transfer", "op_band_unbounded",
                "op_pure_length", "op_length_pair", "op_length_repeat", "op_idempotent_sum",
                "op_cycle_index", "op_cycle_class", "op_cycle_base", "op_cube_index",
                "op_projector_exists", "op_projector_live", "op_projector_split", "op_projector_nonzero",
                "op_projector_unit", "op_projector_transfer", "op_projector_small", "op_projector_stable",
                "op_projector_window", "op_projector_end", "op_projector_fifth", "op_projector_unbounded",
                "op_repeated_size", "op_repeated_return", "op_orbit_bound", "op_orbit_donor",
                "op_orbit_repeat", "op_cycle_impossible", "op_no_cycle", "op_prime_strict",
                "op_batch_exists", "op_batch_live", "op_batch_include", "op_batch_hit",
                "op_batch_once", "op_batch_gcd", "op_batch_extract", "op_batch_unit",
                "op_double_band_exists", "op_double_band_hit", "op_double_band_keep", "op_double_band_unbounded",
                "op_double_band_window", "op_double_band_separate",
                "op_column_return", "op_column_exists", "op_first_row_test", "op_first_row_unique",
                "op_first_row_whole", "op_first_row_faces", "op_first_row_far", "op_first_row_split",
                "op_first_row_return",
                "op_prime_return", "op_period_prime_class", "op_donor_prime_length", "op_donor_five_dvd",
                "op_period_five", "op_prime_repeat", "op_five_length_cube", "op_five_split", "op_five_scan",
                "op_not_five_power", "op_multiplier_six", "op_triple_limit", "op_cube_limit", "op_cube_test",
                "op_cube_equal", "op_cube_far", "op_power_class", "op_cube_obstruction",
                "op_multiplier_three", "op_three_full", "op_three_powers",
                "op_return_exact", "op_square_length", "op_pure_scan", "op_not_equal_power",
                "op_common_prime", "op_power_limit", "op_power_square_limit", "op_power_history",
                "op_third_sieve", "op_square_root_lift", "op_lower_test", "op_lower_far",
                "op_lower_miss", "op_loose_count",
                "op_gap_exponent", "op_reduced", "op_completion", "op_reduce_odd", "op_rebuild", "op_odd_test",
                "op_factor_gap", "op_gap_sieve", "op_half_column", "op_gap_far", "op_gap_counter",
                "op_fourth", "op_supply_pair", "op_supply_triple", "op_ten_window",
                "op_three_returns", "op_whole_cofactor",
                "op_nine_or_fourth", "op_partial", "op_gap_product", "op_mirror_pair_bound",
                "op_third_residue", "op_coprime_product", "op_minus_special", "op_remove_group", "op_four_primes",
                "op_history_window", "op_prescribe", "op_exceptional", "op_incoming", "op_both_removed", "op_first_far", "op_full_hits",
                "op_history", "op_previous_factors", "op_perfect_history",
                "op_shape_return", "op_outside", "op_prime_limit", "op_special", "op_exchange", "op_single_root", "op_far", "op_pair", "op_repeated",
                "op_dichotomy", "op_nested", "op_multiple_gap", "op_short_window", "op_force", "op_third",
                "op_windows", "op_divisors", "op_sieve", "op_avoid", "op_unbounded", "op_other", "op_perfect",
                "op_square_odd", "root_examples", "count_readings"),
    "op_name_views_up": ("op_name_axis",),
    "op_name_views_down": ("op_name_axis",),
    "op_name_link_up": ("op_name_axis", "op_name_agree", "op_name_quiet"),
    "op_name_entries": ("op_name_link_up", "op_name_link_down", "bare_symmetric"),
    "op_name_local": ("op_name_views_up", "op_name_views_down", "op_name_read"),
    "op_name_repeat": ("op_name_entries", "op_name_local", "polar_select"),
    "op_return": ("polar_select", "op_laws", "op_name_repeat"),
    "op_model": ("op_return", "polar_recover", "polar_closed"),
}


def supplier_name(helper):
    # The underlying power, multiplication and paired comparisons predate the RH namespace.
    return (JOINT if helper in {"ri_half_unique", "ac_total", "rpow_total", "rpow_at", "am_mul"} else NS) + helper


def paths(scopes):
    for theorem, required in ROUTES.items():
        for helper in required:
            require(supplier_name(helper) in scopes[NS + theorem], "Missing proof path " + helper)
    for theorem, forbidden in {
        "op_avoid": ("op_sieve", "op_unbounded", "op_line"),
        "op_sieve": ("op_avoid", "op_line", "op_unbounded"),
        "op_line": ("op_avoid", "op_sieve", "op_square_odd"),
        "op_other": ("op_perfect", "op_line"),
        "op_scan": ("op_perfect", "op_other", "op_line"),
        "op_third": ("op_other", "op_window", "op_perfect"),
        "op_scaled": ("op_excess", "op_prime_order", "op_third"),
        "op_window": ("op_third", "op_two_passes"),
        "op_product": ("op_nested", "op_pair", "op_repeated", "op_dichotomy"),
        "op_dichotomy": ("op_pair", "op_repeated", "op_nested", "op_avoid"),
        "op_nested": ("op_avoid", "op_windows", "op_short_window", "op_force"),
        "op_multiple_gap": ("op_short_window", "op_avoid", "op_nested"),
        "op_short_window": ("op_avoid", "op_windows", "op_third", "op_force"),
        "op_force": ("op_third", "op_window", "op_sieve"),
        "op_chain_product": ("op_force", "op_strip", "op_power_cancel"),
        "op_even_source": ("op_supplies", "op_special", "op_force"),
        "op_supplies": ("op_even_source", "op_special"),
        "op_shape": ("op_shape_return", "op_exchange", "op_special", "op_force"),
        "op_shape_return": ("op_shape", "op_special", "op_exchange"),
        "op_special": ("op_avoid", "op_far", "op_third"),
        "op_exchange": ("op_special", "op_force", "op_even_source"),
        "op_single_root": ("op_special", "op_far", "op_avoid"),
        "op_far": ("op_special", "op_exchange", "op_single_root", "op_unbounded", "op_sieve"),
        "op_prime_limit": ("op_outside", "op_special", "op_large", "op_far"),
        "op_outside": ("op_special", "op_far", "op_avoid"),
        "op_earlier": ("op_history", "op_sieve", "op_avoid", "op_far"),
        "op_history": ("op_previous_factors", "op_far", "op_perfect_history", "op_windows"),
        "op_previous_factors": ("op_history", "op_far", "op_sieve"),
        "op_perfect_history": ("op_history", "op_far", "op_sieve"),
        "op_donor": ("op_donor_return", "op_even_source", "op_special", "op_incoming"),
        "op_donor_return": ("op_donor", "op_special"),
        "op_power_hit": ("op_even_hit", "op_incoming", "op_special", "op_turn_hit"),
        "op_incoming": ("op_special", "op_power_hit", "op_exceptional"),
        "op_exceptional": ("op_turn_hit", "op_avoid_all"),
        "op_folded": ("op_sieve", "op_first", "op_avoid", "op_far", "op_match"),
        "op_avoid_all": ("op_far", "op_first", "op_repeat_pattern", "op_full_hits"),
        "op_first": ("op_first_gcd", "op_avoid_all", "op_history", "op_far"),
        "op_first_gcd": ("op_first", "op_avoid_all", "op_far", "op_first_full"),
        "op_first_far": ("op_repeat_pattern", "op_full_hits", "op_far", "op_unbounded"),
        "op_repeat_pattern": ("op_first_far", "op_full_hits", "op_unbounded", "op_far"),
        "op_full_hits": ("op_first_far", "op_far", "op_unbounded", "op_avoid_all"),
        "op_double_order": ("op_turn_hit", "op_power_hit", "op_special"),
        "op_turn_hit": ("op_both_classes", "op_special", "op_both_removed"),
        "op_both_removed": ("op_special", "op_exceptional", "op_force", "op_prime_limit"),
        "op_coprime_product": ("op_special", "op_odd", "op_power_balance"),
        "op_length_dvd": ("op_five_hit", "op_special", "op_incoming"),
        "op_length_cofactor": ("op_five_source", "op_special", "op_length_dvd"),
        "op_remove_group": ("op_both_removed", "op_exceptional"),
        "op_fourth_five": ("op_thresholds", "op_third", "op_three_passes"),
        "op_three_passes": ("op_special", "op_third", "op_two_passes"),
        "op_thresholds": ("op_fourth_five", "op_thirteen", "op_special"),
        "op_four_primes": ("op_remove_group", "op_window", "op_avoid", "op_prescribe"),
        "op_next": ("op_history", "op_sieve", "op_far"),
        "op_history_window": ("op_short_window", "op_first_far", "op_avoid", "op_prescribe"),
        "op_prescribe": ("op_first_far", "op_repeat_pattern", "op_full_hits", "op_history_window"),
        "op_gap_product": ("op_first", "op_sieve", "op_match"),
        "op_triple_class": ("op_special", "op_incoming", "op_five_class"),
        "op_nine_or_fourth": ("op_four_primes", "op_five_source", "op_partial", "op_prescribe"),
        "op_mirror_pair_gap": ("op_five_class", "op_avoid", "op_far"),
        "op_five_class": ("op_special", "op_triple_class", "op_match"),
        "op_five_outside": ("op_avoid_all", "op_prescribe", "op_first_far", "op_far"),
        "op_five_gap": ("op_five_outside", "op_match", "op_prescribe"),
        "op_partial": ("op_first_far", "op_far", "op_unbounded", "op_nine_or_fourth"),
        "op_even_divisor_root": ("op_single_root", "op_earlier"),
        "op_three_pieces": ("op_history", "op_even_root", "op_avoid_all"),
        "op_smaller_return": ("op_even_root", "op_first_far", "op_earlier"),
        "op_whole_cofactor": ("op_partial", "op_first_gcd", "op_three_returns"),
        "op_three_returns": ("op_whole_cofactor", "op_partial", "op_avoid_all"),
        "op_supply_pair": ("op_special", "op_double_tally", "op_fourth"),
        "op_supply_triple": ("op_special", "op_fourth"),
        "op_fourth": ("op_four_primes", "op_ten_window", "op_five_gap", "op_partial"),
        "op_ten_window": ("op_history_window", "op_fourth", "op_avoid_all", "op_partial"),
        "op_reduced": ("op_completion", "op_fourth", "op_special", "op_ratio_gcd"),
        "op_completion": ("op_fourth", "op_special", "op_exchange", "op_rebuild"),
        "op_reduce_odd": ("op_rebuild", "op_single_base"),
        "op_rebuild": ("op_reduce_odd", "op_special", "op_fourth"),
        "op_odd_test": ("op_half_column", "op_gap_counter"),
        "op_gap_exponent": ("op_special", "op_fourth", "op_odd_test"),
        "op_return_order": ("op_square_length", "op_power_limit", "op_return_converse"),
        "op_square_cycle": ("op_double_split", "op_special"),
        "op_double_special": ("op_double_turn", "op_return_order"),
        "op_double_period": ("op_double_split", "op_double_turn"),
        "op_double_growth": ("op_square_cycle", "op_double_period"),
        "op_double_scan": ("op_pure_scan", "op_power_limit"),
        "op_not_double_power": ("op_not_equal_power", "op_power_limit"),
        "op_multiplier_three": ("op_three_powers", "op_power_limit"),
        "op_three_powers": ("op_power_square_limit", "op_lower_test"),
        "op_period_three": ("op_square_cycle", "op_growth_three"),
        "op_third_repeat": ("op_period_three", "op_square_cycle"),
        "op_donor_three_dvd": ("op_three_split", "op_period_three", "op_three_size"),
        "op_three_size": ("op_donor_three_dvd", "op_growth_three"),
        "op_three_scan": ("op_double_scan", "op_multiplier_three", "op_five_powers"),
        "op_not_three_power": ("op_not_equal_power", "op_not_double_power"),
        "op_five_powers": ("op_three_powers", "op_power_square_limit", "op_lift_step"),
        "op_lift_complete": ("op_lower_root", "op_lift_gap", "op_lift_range"),
        "op_lift_large": ("op_lift_window", "op_five_far"),
        "op_lift_range": ("op_lower_root", "op_lift_equal", "op_lift_complete"),
        "op_lift_window": ("op_lower_test", "op_lower_root", "op_loose_count"),
        "op_window_far": ("op_lower_miss", "op_index_far"),
        "op_lift_step": ("op_lift_equal", "op_lower_root", "op_lift_complete", "op_large"),
        "op_lift_index": ("op_lift_window", "op_lower_test", "op_five_far"),
        "op_index_far": ("op_lower_miss", "op_loose_count", "op_window_far"),
        "op_lift_exact": ("op_lift_range", "op_lift_step", "op_lift_face"),
        "op_lift_product": ("op_lift_face", "op_lift_exact", "op_lower_root"),
        "op_lift_face_exists": ("op_lift_product", "op_lift_expand", "op_lift_factor"),
        "op_prime_return": ("op_power_class", "op_period_prime_class", "op_growth_five"),
        "op_period_prime_class": ("op_five_scan", "op_period_five", "op_power_class"),
        "op_five_length_cube": ("op_period_prime_class", "op_growth_five"),
        "op_prime_repeat": ("op_third_repeat", "op_five_scan", "op_prime_return"),
        "op_five_split": ("op_three_split", "op_period_five_class", "op_five_length_cube"),
        "op_five_scan": ("op_three_scan", "op_multiplier_five", "op_triple_limit"),
        "op_triple_limit": ("op_five_powers", "op_three_powers", "op_power_square_limit"),
        "op_cube_limit": ("op_cube_norm", "op_power_class", "op_large", "op_sieve"),
        "op_cube_test": ("op_cube_far", "op_cube_equal", "op_power_class", "op_unbounded"),
        "op_cube_equal": ("op_cube_limit", "op_power_class", "op_cube_far"),
        "op_cube_far": ("op_window_far", "op_lower_far", "op_power_class", "op_cube_obstruction"),
        "op_power_class": ("op_cube_test", "op_cube_limit", "op_five_scan"),
        "op_cube_norm_far": ("op_cube_test", "op_power_class", "op_prime_return", "op_avoid"),
        "op_cube_obstruction": ("op_cube_far", "op_index_far", "op_avoid", "op_lower_miss"),
        "op_prime_cube_hit": ("op_prime_cube_orders", "op_cube_obstruction", "op_avoid", "op_far"),
        "op_prime_cube_orders": ("op_prime_cube_hit", "op_lift_complete", "op_cube_limit"),
        "op_prime_cube_far": ("op_cube_obstruction", "op_far", "op_dichotomy"),
        "op_step_exists": ("op_step_ratios", "op_step_scale", "op_prime_cube_far"),
        "op_step_ratios": ("op_step_exists", "op_step_scale", "op_prime_cube_far"),
        "op_row_diamond": ("op_row_cube", "diamond_orders", "diamond_equal", "op_name_repeat"),
        "op_row_cube": ("op_row_diamond", "cube_readings", "cube_formula", "op_name_repeat"),
        "op_diamond_scan": ("op_cube_scan", "op_prime_cube_far"),
        "op_outer_sum": ("op_row_cube", "op_diamond_scan", "op_prime_cube_far"),
        "op_cube_scan": ("op_diamond_scan", "op_prime_cube_far"),
        "op_scans_far": ("op_name_repeat", "op_cube_test", "op_cube_obstruction"),
        "op_via_obstruction": ("op_via_split", "op_dichotomy", "op_step_exists", "via_factors"),
        "op_via_split": ("op_via_obstruction", "op_scans_far", "op_far"),
        "op_via_far": ("op_scans_far", "op_cube_test", "op_unbounded", "op_far"),
        "op_donor_ratio": ("op_donor_weight", "op_donor", "op_completion"),
        "op_donor_weight": ("op_donor_ratio", "op_prime_limit", "op_donor"),
        "op_donor_compare": ("op_completion", "op_triple_limit", "op_prime_limit"),
        "op_donor_limit": ("op_triple_limit", "op_multiplier_six", "op_complement"),
        "op_prime_cubic": ("op_class_test", "op_far", "op_power_history"),
        "op_class_pair": ("op_cube_limit", "op_cube_test", "op_class_skip"),
        "op_class_whole": ("op_cube_limit", "op_class_chain", "op_power_class"),
        "op_class_test": ("op_cube_test", "op_sieve", "op_via_test"),
        "op_class_chain": ("op_class_whole", "op_class_test", "op_cube_limit"),
        "op_class_family": ("op_avoid", "op_cube_far", "op_cube_obstruction"),
        "op_class_far": ("op_cube_far", "op_avoid", "op_far", "op_unbounded"),
        "op_class_multiple": ("op_class_pair", "op_class_test", "op_power_class"),
        "op_class_forced": ("op_power_class", "op_class_multiple", "op_cube_limit"),
        "op_class_conflict": ("op_class_far", "op_class_test", "op_cube_obstruction"),
        "op_relative": ("CountPrime", "op_first_image", "op_least_image"),
        "op_least_image": ("CountPrime", "count_prime_factor", "CountCover"),
        "op_image_far": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_image_prescribe",
                         "op_avoid", "op_sieve", "op_far", "op_unbounded"),
        "op_image_prescribe": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_image_far",
                               "op_least_image", "op_avoid", "op_sieve", "op_far", "op_unbounded"),
        "op_image_cost": ("CountPrime", "op_image_far", "op_image_prescribe", "op_least_image"),
        "op_cycle_back": ("op_cycle_source", "op_cycle_cases", "op_prime_cubic"),
        "op_cycle_cases": ("op_cycle_back", "op_prime_cubic"),
        "op_cycle_bound": ("op_cycle_cases", "op_cycle_back"),
        "op_column_unique": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve", "op_line"),
        "op_gap_column": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve", "op_line",
                          "op_via_test", "op_dichotomy", "op_gap_unbounded", "op_gap_escape"),
        "op_gap_generation": ("CountPrime", "CountCover", "op_gap_column", "op_gap_choice"),
        "op_gap_unbounded": ("op_gap_escape", "op_via_far"),
        "op_gap_excluded": ("CountPrime", "count_prime_factor", "op_sieve", "op_gap_choice"),
        "op_gap_escape": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve", "op_line",
                          "op_via_test", "op_dichotomy", "op_gap_unbounded"),
        "op_gap_interval": ("CountPrime", "PrimeEquation", "count_prime_factor", "CountCover",
                            "op_gap_column", "op_gap_escape", "op_gap_unbounded", "op_sieve", "op_gap_run"),
        "op_gap_transfer": ("CountPrime", "PrimeEquation", "count_prime_factor", "CountCover",
                            "op_gap_escape", "op_gap_unbounded", "op_sieve", "op_gap_run", "op_image_far"),
        "op_donor_length_free": ("op_cycle_cases", "op_prime_sevenths", "op_donor_period"),
        "op_pure_period": ("op_cycle_exact", "op_cycle_once", "op_cycle_cases", "op_prime_sevenths"),
        "op_cycle_once": ("op_pure_period", "op_prime_sevenths", "op_cycle_exact"),
        "op_cycle_donor": ("op_cycle_cases", "op_cycle_two", "op_prime_sevenths"),
        "op_cube_donor": ("op_cube_two", "op_prime_sevenths"),
        "op_weight_miss": ("op_pure_period", "op_cycle_cases", "op_cycle_coefficient", "op_cycle_donor"),
        "op_cycle_two": ("op_cycle_exact", "op_cube_donor", "op_cycle_cases", "op_prime_sevenths"),
        "op_cube_two": ("op_prime_sevenths", "op_prime_cubic"),
        "op_face_product": ("CountPrime", "PrimeEquation", "CountCover", "op_face_realize", "op_face_class"),
        "op_face_realize": ("CountPrime", "PrimeEquation", "CountCover", "op_face_class", "op_face_only"),
        "op_face_class": ("CountPrime", "PrimeEquation", "CountCover", "op_face_realize", "op_face_only"),
        "op_face_only": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_gap_column", "op_line"),
        "op_face_far": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_face_unbounded", "op_line"),
        "op_face_unbounded": ("op_face_far", "op_gap_escape", "op_via_far"),
        "op_face_copies": ("CountPrime", "CountCover", "op_gap_transfer", "op_face_far"),
        "op_face_transfer": ("CountPrime", "PrimeEquation", "count_prime_factor", "op_face_unbounded",
                             "op_face_far", "op_gap_escape", "op_line"),
        "op_weight_scan": ("OPCorrection", "OPScaledCorrection", "op_weight_order", "op_cycle_cases"),
        "op_weight_correction": ("op_weight_scan", "op_cycle_cases", "op_cycle_weight", "op_weight_lengths"),
        "op_cycle_weight": ("op_cube_two", "op_cycle_two", "op_exact_length", "op_weight_scan"),
        "op_cube_weight": ("op_prime_narrow", "op_prime_sevenths"),
        "op_exact_length": ("op_weight_scan", "op_exact_order", "op_cycle_cases"),
        "op_exact_order": ("op_weight_lengths", "op_cycle_weight"),
        "op_weight_lengths": ("op_cycle_weight", "op_weight_correction", "op_square_excluded"),
        "op_square_excluded": ("op_cycle_two", "op_prime_sevenths", "op_cycle_weight"),
        "op_exact_four": ("op_prime_narrow", "op_cycle_floor", "op_cycle_weight"),
        "op_cycle_floor": ("op_prime_narrow", "op_cycle_seven", "op_cube_two"),
        "op_prime_narrow": ("op_prime_sevenths", "op_cycle_bound", "op_cube_weight", "op_prime_cubic"),
        "op_off_choice": ("CountPrime", "PrimeEquation", "op_off_back", "op_image_prescribe"),
        "op_off_back": ("CountPrime", "PrimeEquation", "op_off_choice", "op_off_modulus"),
        "op_off_exact": ("CountPrime", "PrimeEquation", "op_face_transfer", "op_gap_transfer"),
        "op_off_read": ("CountPrime", "CountCover", "op_off_choice", "op_off_transfer"),
        "op_off_transfer": ("CountPrime", "PrimeEquation", "op_face_far", "op_off_quadratic", "op_gap_escape"),
        "op_off_quadratic": ("CountPrime", "CountCover", "op_off_transfer", "op_off_bound", "op_off_exact"),
        "op_off_single": ("CountPrime", "PrimeEquation", "op_off_transfer", "op_off_back", "op_sieve"),
        "op_band_all": ("op_band_product", "op_prime_return", "op_band_test"),
        "op_band_prime": ("op_band_forward", "op_band_back", "op_prime_return", "OPBandValue"),
        "op_band_value": ("CountPrime", "CountCover", "op_band_product", "op_band_all", "op_prime_return"),
        "op_band_back": ("CountPrime", "op_band_forward", "op_sieve", "op_prime_return"),
        "op_band_forward": ("op_band_back", "op_small", "op_band_prime"),
        "op_band_test": ("op_band_value", "op_band_prime", "op_off_exact"),
        "op_band_transfer": ("op_band_unbounded", "op_off_transfer", "op_image_far"),
        "op_band_unbounded": ("op_band_transfer", "op_gap_unbounded", "op_face_unbounded", "op_sieve"),
        "op_pure_length": ("op_exact_length", "op_cube_two"),
        "op_pure_order": ("op_exact_order", "op_cube_two"),
        "op_length_rest": ("op_length_pair", "op_cube_two"),
        "op_length_pair": ("op_exact_base", "op_cube_two"),
        "op_length_repeat": ("op_cube_two", "op_cycle_once"),
        "op_idempotent_power": ("op_cube_two", "op_cycle_once", "op_pure_length"),
        "op_idempotent_sum": ("op_cube_two", "op_cycle_index", "op_length_pair"),
        "op_cycle_index": ("op_cycle_once", "op_cube_two", "op_cycle_base"),
        "op_cycle_class": ("op_cycle_index", "op_idempotent_sum", "op_cube_two"),
        "op_cycle_base": ("op_cycle_index", "op_cube_two"),
        "op_cube_index": ("op_projector_split", "op_projector_window"),
        "op_band_absorb": ("op_band_high", "op_prime_return"),
        "op_band_high": ("op_band_absorb", "op_three_pieces"),
        "op_projector_exists": ("CountPrime", "CountCover", "op_projector_live", "op_band_all"),
        "op_projector_live": ("op_projector_exists", "op_band_high", "op_band_all", "CountPrime"),
        "op_projector_pieces": ("op_projector_unit", "op_projector_exists"),
        "op_projector_nonzero": ("op_projector_unit", "op_projector_split"),
        "op_projector_split": ("op_projector_unit", "op_projector_nonzero"),
        "op_projector_unit": ("op_projector_nonzero", "op_band_absorb", "op_band_test"),
        "op_projector_transfer": ("op_projector_unit", "op_projector_window"),
        "op_projector_small": ("op_projector_unit", "op_projector_window"),
        "op_projector_stable": ("op_projector_nonzero", "op_band_absorb", "op_projector_window"),
        "op_projector_gap": ("op_partial", "op_projector_transfer", "op_projector_end"),
        "op_projector_window": ("op_projector_end", "op_projector_unbounded", "op_band_unbounded"),
        "op_projector_end": ("op_projector_window", "op_projector_unit"),
        "op_projector_unbounded": ("op_band_unbounded", "op_projector_window", "op_partial", "op_far"),
        "op_projector_fifth": ("op_projector_end", "op_projector_unbounded", "op_projector_window"),
        "op_repeated_size": ("op_root_exhaust", "op_orbit_bound", "op_length_repeat"),
        "op_root_remainder": ("op_root_finish", "op_cycle_cases"),
        "op_root_exhaust": ("op_root_band", "op_orbit_bound", "op_cycle_once"),
        "op_repeated_return": ("op_orbit_match", "op_repeated_size", "op_cycle_once"),
        "op_orbit_match": ("op_root_exhaust", "op_peak_constant"),
        "op_orbit_equal": ("op_word_match", "op_orbit_cancel"),
        "op_orbit_bound": ("op_repeated_return", "op_cycle_cases", "op_length_repeat", "OPExactAt"),
        "op_orbit_donor": ("op_cycle_two", "op_length_repeat"),
        "op_orbit_repeat": ("op_cycle_two", "op_cube_two", "op_prime_narrow"),
        "op_cycle_impossible": ("op_cycle_cases", "op_cycle_weight", "op_prime_narrow"),
        "op_no_cycle": ("op_cycle_cases", "op_prime_narrow"),
        "op_prime_strict": ("op_prime_narrow", "op_cube_weight", "op_projector_unit"),
        "op_batch_exists": ("CountPrime", "CountCover", "CountGCD", "OPBandProjector", "op_batch_hit"),
        "op_batch_include": ("op_batch_hit", "op_projector_high"),
        "op_batch_hit": ("op_batch_include", "op_batch_exists"),
        "op_batch_disjoint": ("op_projector_high", "op_batch_unit"),
        "op_batch_once": ("op_batch_extract", "op_projector_high", "op_prime_strict"),
        "op_batch_gcd": ("op_batch_extract", "op_batch_hit", "op_projector_high"),
        "op_batch_extract": ("op_batch_unit", "op_batch_once", "op_projector_unit"),
        "op_batch_unit": ("op_batch_extract", "op_batch_hit", "op_batch_once"),
        "op_double_band_exists": ("CountPrime", "CountCover", "op_batch_hit", "op_projector_high"),
        "op_double_band_hit": ("op_double_band_keep", "op_double_band_exists", "op_projector_unbounded"),
        "op_double_band_keep": ("op_double_band_hit", "op_projector_fifth", "op_batch_extract"),
        "op_double_band_unbounded": ("op_projector_unbounded", "op_gap_unbounded", "op_band_unbounded"),
        "op_double_band_window": ("op_double_band_hit", "op_projector_fifth", "op_double_band_unbounded"),
        "op_double_band_separate": ("op_double_band_hit", "op_projector_fifth", "op_double_band_window",
                                    "op_double_band_keep", "op_projector_high", "op_projector_unit"),
        "op_column_return": ("CountPrime", "CountCover", "op_first_row_test", "op_line"),
        "op_column_exists": ("CountPrime", "CountCover", "op_first_row_far"),
        "op_first_row_test": ("op_large", "op_first_row_far", "op_first_row_return"),
        "op_first_row_unique": ("op_first_row_far", "op_first_row_split", "op_first_row_whole"),
        "op_first_row_whole": ("CountPrime", "op_first_row_test", "op_face_only", "op_earlier"),
        "op_first_row_faces": ("op_first_row_test", "op_first_row_far", "op_face_unbounded"),
        "op_first_row_far": ("op_first_row_split", "op_first_row_whole", "op_first_row_return"),
        "op_first_row_split": ("op_first_row_far", "op_first_row_return", "op_double_band_hit"),
        "op_first_row_return": ("op_first_row_far", "op_first_row_split", "op_double_band_unbounded",
                                "op_projector_unbounded", "op_face_unbounded"),
        "op_name_views_down": ("op_name_views_up", "op_name_entries"),
        "op_name_entries": ("op_name_local", "op_laws"),
        "op_name_local": ("op_name_entries", "op_laws"),
        "op_name_repeat": ("op_laws", "op_prime_cube_far"),
        "op_laws": ("op_name_repeat", "OPNames"),
        "op_return_converse": ("op_return_prime", "op_return_order"),
        "op_square_length": ("op_power_growth", "op_completion"),
        "op_pure_scan": ("op_fourth", "op_complement"),
        "op_power_limit": ("op_power_history", "op_lower_test"),
        "op_power_history": ("op_perfect_history", "op_third_sieve"),
        "op_third_sieve": ("op_half_column", "op_lower_test"),
        "op_lower_root": ("op_lift_equal", "op_loose_root"),
        "op_lift_equal": ("op_lower_root", "op_five_outside"),
        "op_lower_test": ("op_loose_root", "op_five_outside", "op_lower_far"),
        "op_lower_far": ("op_lower_miss", "op_loose_count", "op_third_sieve"),
        "op_lower_miss": ("op_lower_far", "op_loose_count"),
        "op_loose_count": ("op_lower_root", "op_lift_equal", "op_lower_far"),
        "op_gap_sieve": ("op_gap_counter", "op_gap_run", "op_ten_window", "op_history_window"),
        "op_half_column": ("op_short_window", "op_history_window", "op_odd_test"),
        "op_gap_far": ("op_avoid", "op_gap_sieve", "op_gap_counter"),
        "op_gap_counter": ("op_avoid_all", "op_gap_sieve", "op_gap_limit", "op_half_column"),
    }.items():
        for helper in forbidden:
            require(NS + helper not in scopes[NS + theorem], "Dependent comparison " + helper)


def declarations(sources):
    """Require every new theorem and definition to be audited, including auxiliaries."""
    kinds = {}
    for p in sources:
        if p.parent != HERE:
            continue
        src = p.read_text()
        require(re.findall(r"^namespace (.+)$", src, re.M) == [NS[:-1]], "Namespace in " + p.name)
        require(not re.search(r"\b(sorry|admit|axiom|opaque|unsafe|partial|Classical|classical|sorryAx)\b", src),
                "Unexpected foundation in " + p.name)
        decls = re.findall(r"^(theorem|def|abbrev|inductive|structure) (\w+)", src, re.M)
        require(decls and [n for _, n in decls] == re.findall(r"^#print axioms (\w+)$", src, re.M),
                "Check axiom reports in " + p.name)
        for kind, short in decls:
            name = NS + short
            require(name not in kinds, "Duplicate declaration " + name)
            kinds[name] = {"abbrev": "definition", "def": "definition",
                           "structure": "inductive"}.get(kind, kind)
            if name == ENTRY or name == MODEL:
                require(p.stem == "OPReturn",
                        "Unexpected module for " + name)
    require(kinds.get(ENTRY) == kinds.get(MODEL) == "theorem", "Missing op_return or op_model")
    return kinds


def general_roots(kinds):
    return [n for n in kinds if n != MODEL] + [WRITE]


def general_replay(kinds):
    names = ", ".join("`" + n for n in general_roots(kinds))
    return f"""
  let general ← collect src [{names}]
  let (standalone, _) ← replay general
  let reference ← collect src [`{lock.ANCHOR}]
  let (baseline, _) ← replay reference
  for (n, c) in standalone.constants.toList do
    if (baseline.checked.get.find? n).isNone then
      unless [`Concise, `Contact].any (fun p => p.isPrefixOf n) &&
          ["theorem", "definition"].contains (kindOf c) do
        throwError s!"New host declaration or primitive: {{n}}"
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul, `Concise.FieldModel].any (fun p => p.isPrefixOf n) ||
       n == `{MODEL} || n == `{FIELD} then
      throwError s!"External arithmetic or model in datum proof: {{n}}"
  let recorded ← record general standalone
  IO.println s!"Independent kernel without Nat or the field model: {{general.size}} declarations, {{recorded}} theorems"
"""


def driver(stage, sources, kinds):
    modules = "\n".join("import " + p.stem for p in sources if p.parent == HERE)
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", modules)
    script = script.replace(".hs_response_exists]?", ".RH.op_return]?").replace(
        "Corrupted existence proof", "Corrupted op_return proof").replace(
        "Missing constructed solution", "Missing op_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "CheckOP.lean"
    target.write_text(script.replace(marker, general_replay(kinds) + marker + lock.kernel_probe([ENTRY])))
    (stage / "roots").write_text("\n".join([*general_roots(kinds), MODEL]))
    (stage / "groups").write_text("\n".join(n[len(NS):] + " " + n for n in kinds))
    return target


def peak_mib():
    # Darwin reports bytes, Linux reports KiB.
    units = {"darwin": 1024 ** 2, "linux": 1024}.get(sys.platform)
    if not units:
        return 0
    return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / units


def compile_source(base, fd, source, cmd):
    """Discard every stopped object. Allow at most three fresh source retries."""
    for attempt in range(4):
        try:
            return base.guard.supervise(cmd, fd)
        except base.guard.Stopped as err:
            # A child can exit between the RSS snapshot and the next poll.
            # Require the independent peak to exclude a budget breach and
            # require an object write. Never accept this attempt's output.
            peak = peak_mib()
            if (attempt == 3 or source.stem == "CheckOP" or
                    str(err) != "Resident memory is unavailable or above the guard threshold." or
                    not 0 < peak < base.guard.RSS_MB or not source.with_suffix(".olean").is_file()):
                raise
            print("Guard stopped", source.name, "after object write. Peak child RSS",
                  round(peak, 1), "MiB. Discarding output and repeating under the guard.", flush=True)
            with TemporaryDirectory(dir=source.parent) as rejected:
                for out in source.parent.glob(source.stem + ".*"):
                    if out != source and out.is_file():
                        out.rename(Path(rejected) / out.name)


@contextmanager
def guarded(base, stage):
    while True:
        try:
            fd = base.guard.exclusive(base.guard.LOCK)
            break
        except base.guard.Stopped as err:
            if "Another guarded process is active" not in str(err):
                raise
            time.sleep(0.25)
    cwd, old = Path.cwd(), os.environ.get("LEAN_PATH")
    try:
        os.chdir(stage)
        os.environ["LEAN_PATH"] = os.pathsep.join([str(stage), str(base.BUILD)])
        yield fd
    finally:
        os.chdir(cwd)
        if old is None:
            os.environ.pop("LEAN_PATH", None)
        else:
            os.environ["LEAN_PATH"] = old
        os.close(fd)


def run(sources, audit):
    base, signatures = setup(sources)
    before = fingerprints(sources)
    kinds = declarations(sources) if audit else None
    CACHE.mkdir(exist_ok=True)
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "sources", flush=True)
    with TemporaryDirectory(dir=CACHE) as tmp, guarded(base, Path(tmp)) as fd:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        if (stage / prior.SHEAR[0]).exists():
            subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], check=True, cwd=stage)

        def compile_one(p):
            print("Checking", p.name, flush=True)
            args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
            cmd = base.guard.command(str(base.LEAN), args)
            require(compile_source(base, fd, p, cmd) == 0, "Failed " + p.name)

        for p in sources:
            local = stage / p.name
            key = [base.COMPILER, base.FLAGS, base.digest(prior.PATCH),
                   base.digest(local), [signatures[d] for d in imports(local)]]
            sig = sha(json.dumps(key).encode())
            out = local.with_suffix(".olean")
            folder = CACHE if p.parent in {HERE, ROOT / "residual"} else counts.CACHE
            cached = folder / out.name
            tag = cached.with_suffix(".json")
            if not audit and tag.exists() and cached.exists() and (
                    json.loads(tag.read_text()) == [sig, base.digest(cached)]):
                shutil.copyfile(cached, out)
            else:
                compile_one(local)
                if p.parent != HERE:
                    cached = CACHE / out.name
                    tag = cached.with_suffix(".json")
                shutil.copyfile(out, cached)
                tag.write_text(json.dumps([sig, base.digest(out)]))
            signatures[p.stem] = sig
        if audit:
            compile_one(driver(stage, sources, kinds))
            print("Peak child RSS", round(peak_mib(), 1), "MiB", flush=True)
        require(before == fingerprints(sources), "Sources changed while checking")
        return (stage / "audit.json").read_bytes() if audit else None


def inventory(raw):
    sources = files()
    kinds = declarations(sources)
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, [ENTRY])
    require(all(set(r[4]) <= set(r[3]) for r in rows), "Untraced dependency in a declaration type")
    require(args[MODEL] == [], "Model must be closed")
    require([n[len(NS):] for n in kinds] == [g[0] for g in groups], "Different declaration list")
    scopes = {n: lock.closure(data, n) for n in [*kinds, WRITE]}
    roots = general_roots(kinds)
    inherited = foundation(data, roots, scopes)
    for label, size, proofs, recursors in groups:
        n = NS + label
        scope = scopes[n]
        require(data[n][1] == kinds[n] and len(scope) == size and len(scope & args.keys()) == proofs,
                "Wrong group " + label)
        require(len(extra_recursors(data, scope)) == recursors, "Wrong recursor count for " + label)
    require(len(extra_recursors(data, data.keys())) == generated, "Wrong kernel recursor count")
    general = set.union(*(scopes[n] for n in roots))
    model = scopes[MODEL]
    require(general | model == data.keys(), "Wrong closure")
    require({ENTRY, FIELD, NS + "polar_recover"} <= model, "Model must instantiate the general proof")
    require(not general & {FIELD, MODEL}, "Model used in the general derivation")
    # No arithmetic path may enter through the closed example except via polar_closed.
    todo, outside = [MODEL], set()
    while todo:
        n = todo.pop()
        if n != FIELD and n not in outside:
            outside.add(n)
            todo.extend(data[n][3])
    require(all(n.split(".")[0] not in FORBIDDEN and not n.startswith("Concise.FieldModel.")
                and not n.endswith(".DistinctAxis") for n in general | outside),
            "External arithmetic or distinct-axis premise outside polar_closed")
    entry = scopes[ENTRY]
    require(kinds.keys() - {MODEL} <= entry, "Unreachable comparison")
    require(counts.MODEL not in general, "Closed count model used")
    require({ENTRY, FIELD, NS + "polar_recover"} <= set(data[MODEL][3]), "Closed recovery route")
    paths(scopes)
    suppliers(data, {r[0]: r for r in records})
    return {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "foundation": inherited,
            "recorded_theorems": count, "groups": groups, "sources": fingerprints(sources),
            "general_declarations": len(general), "general_theorems": len(general & args.keys()),
            "entry_declarations": len(entry), "entry_theorems": len(entry & args.keys()),
            "other_helpers": sorted(n[len(NS):] for n in kinds if n != MODEL and n not in entry),
            "model_nat_declarations": sum(n.split(".")[0] == "Nat" for n in model)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", nargs="?", const="", metavar="OPModule.lean")
    mode.add_argument("--inventory", action="store_true")
    mode.add_argument("--replay", action="store_true")
    mode.add_argument("--record", action="store_true")
    args = parser.parse_args()
    if args.build is not None:
        run(files(args.build), False)
        print("Guarded build complete. Kernel replay is separate.")
        return
    ledger, summary = SAVED / "kernel.json.gz", SAVED / "summary.json"
    if args.replay or args.record:
        raw = run(files(), True)
        result = inventory(raw)
        if args.record or not (ledger.exists() or summary.exists()):
            SAVED.mkdir(parents=True, exist_ok=True)
            ledger.write_bytes(gzip.compress(raw, mtime=0))
            summary.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        require(gzip.decompress(ledger.read_bytes()) == raw, "Fresh replay differs from the ledger")
    else:
        require(ledger.is_file() and summary.is_file(), "No saved inventory. Run --replay first.")
        result = inventory(gzip.decompress(ledger.read_bytes()))
    require(result == json.loads(summary.read_text()), "Changed inventory or source")
    print("Checked", result["recorded_theorems"], "theorem statements,",
          result["general_theorems"], "in the general proof without Nat.")
    inherited = result["foundation"]
    print("Inherited from polar_select:", inherited["host_declarations"], "host declarations,",
          inherited["project_primitives"], "project primitives and",
          len(inherited["generated_recursors"]), "extra recursors. Elimination remains open.")
    if result["other_helpers"]:
        print("Additional checked helpers outside op_return:", ", ".join(result["other_helpers"]))


if __name__ == "__main__":
    main()
