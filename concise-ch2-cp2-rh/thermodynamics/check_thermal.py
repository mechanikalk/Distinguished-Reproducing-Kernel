"""Replay the shell proof with the original selection source and a locked premise."""
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "audit"))
import check_exact_line as prior
import datum_lock as lock
from check_exact_line import JOINT, NS, require, sha

SAVED = ROOT / "verification/thermodynamics"
NEW = [HERE / (name + ".lean") for name in (
    "ThermalShell", "ThermalGrowth", "ThermalCurvature", "ThermalReading", "ThermalPowers",
    "ThermalTail", "ThermalAmplitude", "ThermalThreshold", "ThermalCooling", "ThermalCold",
    "ThermalUniform", "ThermalScale", "ThermalJoin", "ThermalIteration", "ThermalFactors",
    "ThermalBalance", "ThermalSum", "ThermalRemainder", "ThermalSeries",
    "ThermalMatch", "ThermalLocal", "ThermalExact", "ThermalDouble", "ThermalAccuracy",
    "ThermalEstimates", "ThermalExponent", "ThermalConvergence", "ThermalShift",
    "ThermalSumCut", "ThermalCofinal", "ThermalComposite", "ThermalComparison",
    "ThermalWidthUnits", "ThermalCoordinate", "ThermalProfile", "ThermalWidthTest",
    "ThermalRates", "ThermalTotals", "ThermalLossProduct", "ThermalMixedStep",
    "ThermalAccumulation", "ThermalUnitModel",
    "ThermalDifference", "ThermalMeanOrder", "ThermalPositiveLoss", "ThermalWeightSign",
    "ThermalUnweighted", "ThermalRawPolynomial", "ThermalRawShell", "ThermalInterval",
    "ThermalWidthExchange", "ThermalWeightPair", "ThermalSubdivision", "ThermalWeights",
    "ThermalWeightModel",
    "ThermalModes", "ThermalShiftFit", "ThermalShiftReading", "ThermalMultiplier",
    "ThermalChannelEnergy", "ThermalCalibration", "ThermalChannelSecant", "ThermalSecant",
    "ThermalPrediction", "ThermalResponse", "ThermalResponseExample", "ThermalRepetition",
    "ThermalRepetitionModel",
    "ThermalExcessLink", "ThermalExcessPair", "ThermalHalfShift", "ThermalModeShell",
    "ThermalGainCut", "ThermalTransport", "ThermalModeGeometry", "ThermalNormalShift",
    "ThermalNormalFit", "ThermalJointGain", "ThermalModeRecord", "ThermalNormalOrder",
    "ThermalVariation", "ThermalColdPair", "ThermalHalfExample", "ThermalGeometry",
    "ThermalModeModel",
    "ThermalRadialOrder", "ThermalRadialCell", "ThermalCellProduct", "ThermalBand", "ThermalCutPosition",
    "ThermalBandCut", "ThermalBisection", "ThermalGapDouble", "ThermalRefine", "ThermalPrecision",
    "ThermalScalarTest", "ThermalModePrecision", "ThermalEntropyCold", "ThermalLogExample",
    "ThermalLogarithm", "ThermalLogModel",
    "ThermalEndpointTrial",
    "ThermalModeQuotient",
    "ThermalModeCut",
    "ThermalEntropyCut",
    "ThermalChangeParts",
    "ThermalRestoreUnit",
    "ThermalRestorePair",
    "ThermalRawEndpoints",
    "ThermalCountStep",
    "ThermalEntropyOrder",
    "ThermalJointEndpoints",
    "ThermalFiniteLaws",
    "ThermalLawSample",
    "ThermalLawExample",
    "ThermalEnergyLaws",
    "ThermalEnergyModel",
    "ThermalFactor",
    "ThermalFactorStep",
    "ThermalFactorSurplus",
    "ThermalFactorPair",
    "ThermalFactorCount",
    "ThermalFactorRecover",
    "ThermalFactorTest",
    "ThermalFactorProbe",
    "ThermalFactorReadings",
    "ThermalFactorSelection",
    "ThermalFactorModel",
    "ThermalCountMean",
    "ThermalMeanRecurrence",
    "ThermalSlopeTurn",
    "ThermalSlopeGap",
    "ThermalMeanBlock",
    "ThermalMeanSpan",
    "ThermalMeanOrderPair",
    "ThermalInverseSlopes",
    "ThermalCompareBlocks",
    "ThermalLastSecants",
    "ThermalChordLoss",
    "ThermalOuterIncrements",
    "ThermalInnerIncrements",
    "ThermalIntervalChannels",
    "ThermalShellIncrements",
    "ThermalTransportOrder",
    "ThermalTransportLimits",
    "ThermalIntervalJoin",
    "ThermalMeasuredInterval",
    "ThermalFullStep",
    "ThermalIntervalFamily",
    "ThermalIntervalReweighting",
    "ThermalIntervalModel",
    "ThermalRatioGap",
    "ThermalResidualOrder",
    "ThermalTestResidual",
    "ThermalSquareLosses",
    "ThermalRawFour",
    "ThermalDoubleRaw",
    "ThermalNearPower",
    "ThermalNearStep",
    "ThermalUpperTest",
    "ThermalSquareStep",
    "ThermalPairedTrial",
    "ThermalTrialRatio",
    "ThermalTrialUnique",
    "ThermalUpperSelection",
    "ThermalChannelReports",
    "ThermalChannelRecover",
    "ThermalCompositionTotals",
    "ThermalReportWindow",
    "ThermalReportsIff",
    "ThermalFreeLower",
    "ThermalReportFamily",
    "ThermalIntervalSelection",
    "ThermalSelectionModel",
    "ThermalFarTransfer",
    "ThermalReportGap",
    "ThermalLeastUpper",
    "ThermalEmittedCut",
    "ThermalTotalFamily",
    "ThermalOutputTotal",
    "ThermalOutputModel",
    "ThermalCellPeak",
    "ThermalPairedCells",
    "ThermalRetainedPeak",
    "ThermalRetention",
    "ThermalRetentionGrowth",
    "ThermalRetentionExample",
    "ThermalRetainedEvaluation",
    "ThermalRetainedModel",
    "ThermalModeRadius",
    "ThermalModeMaximum",
    "ThermalModeRange",
    "ThermalPeakModes",
    "ThermalPeakLaws",
    "ThermalWeightQuotient",
    "ThermalWeightGrowth",
    "ThermalRetentionAdd",
    "ThermalPeakWeight",
    "ThermalPeakSpread",
    "ThermalPeakCofinal",
    "ThermalPeakThreshold",
    "ThermalLaterPeak",
    "ThermalCountModes",
    "ThermalRetainedModes",
    "ThermalRetainedModesModel",
    "ThermalContactCell",
    "ThermalContactFloor",
    "ThermalNearestContact",
    "ThermalContactStep",
    "ThermalReciprocalCell",
    "ThermalContactFit",
    "ThermalRetainedContact",
    "ThermalRatioExchange",
    "ThermalContactLaws",
    "ThermalContactResponse",
    "ThermalContactLater",
    "ThermalContactCofinal",
    "ThermalContactPrecision",
    "ThermalContactCooling",
    "ThermalContactCoolingModel",
    "ThermalPairSpreads",
    "ThermalPairTransfer",
    "ThermalPairChannels",
    "ThermalCoupledModes",
    "ThermalCoupledEnergy",
    "ThermalCoupledBand",
    "ThermalCoupledProducts",
    "ThermalPairOrder",
    "ThermalCoupledOrder",
    "ThermalCoupledJump",
    "ThermalBandJump",
    "ThermalCoupledEntropy",
    "ThermalCoupledAt",
    "ThermalCoupledRatios",
    "ThermalCoupledGrowth",
    "ThermalCoupledStages",
    "ThermalCoupledComplement",
    "ThermalCoupledUnique",
    "ThermalCoupledCut",
    "ThermalCoupledReturn",
    "ThermalCoupledModel",
    "ThermalMassRadii",
    "ThermalMassExchange",
    "ThermalMassScale",
    "ThermalMassIdentity",
    "ThermalMassPoint",
    "ThermalMassThreshold",
    "ThermalMassGap",
    "ThermalMassSup",
    "ThermalMassReport",
    "ThermalMassFamily",
    "ThermalMassAt",
    "ThermalMassRatio",
    "ThermalMassOrder",
    "ThermalMassCounts",
    "ThermalMassDivides",
    "ThermalMassSize",
    "ThermalMassState",
    "ThermalMassStages",
    "ThermalMassReturn",
    "ThermalMassModel",
    "ThermalDensityFacts",
    "ThermalDensityOrder",
    "ThermalDensityBetween",
    "ThermalIncrementOrder",
    "ThermalIncrementCell",
    "ThermalIncrementBracket",
    "ThermalSecantWidth",
    "ThermalSecantExists",
    "ThermalSecantInterval",
    "ThermalSecantSides",
    "ThermalDensitySharp",
    "ThermalDensityGeometry",
    "ThermalDensityOrders",
    "ThermalDensityTest",
    "ThermalDensityReturn",
    "ThermalDensityModel",
    "ThermalCutFactors",
    "ThermalCutNear",
    "ThermalCutIncrement",
    "ThermalCutResidual",
    "ThermalCutReference",
    "ThermalCutTransfer",
    "ThermalCutOther",
    "ThermalCutPositive",
    "ThermalCutRise",
    "ThermalCutInside",
    "ThermalCutJump",
    "ThermalCutDescent",
    "ThermalCutTotal",
    "ThermalCutFinite",
    "ThermalCutExampleStep",
    "ThermalCutExampleLoss",
    "ThermalCutExampleOrder",
    "ThermalCutExampleWindow",
    "ThermalCutPower",
    "ThermalCutRaw",
    "ThermalCutUnbounded",
    "ThermalCutFamily",
    "ThermalCutExample",
    "ThermalCutReturn",
    "ThermalCutModel",
    "ThermalContactSplit",
    "ThermalBlankShell",
    "ThermalBlankClass",
    "ThermalBlankStage",
    "ThermalBlankRatios",
    "ThermalBlankCut",
    "ThermalBlankLater",
    "ThermalBlankReturn",
    "ThermalBlankModel",
    "ThermalReachedRows",
    "ThermalRepeatedBand",
    "ThermalColdCount",
    "ThermalBlankCount",
    "ThermalColdReached",
    "ThermalColdCofinal",
    "ThermalLabelsFixed",
    "ThermalNoLabelCopy",
    "ThermalBlankAdvance",
    "ThermalRetentionPeriod",
    "ThermalSaturationReturn",
    "ThermalSaturationModel",
    "ThermalPooledMasses",
    "ThermalAdjacentWeights",
    "ThermalPoolReports",
    "ThermalPoolTie",
    "ThermalPoolRefine",
    "ThermalPoolProducts",
    "ThermalPoolGain",
    "ThermalPoolComparison",
    "ThermalMeasuredPool",
    "ThermalPoolReturn",
    "ThermalPoolModel",
    "ThermalStepAtDiagonal",
    "ThermalCutFactor",
    "ThermalCutAt",
    "ThermalCutMoment",
    "ThermalMomentChange",
    "ThermalMixedReciprocals",
    "ThermalMixedReadings",
    "ThermalEndpointMoments",
    "ThermalObservedCut",
    "ThermalRetentionAdjacent",
    "ThermalPeakWindow",
    "ThermalSpreadSkipped",
    "ThermalBlankCounts",
    "ThermalSpreadMean",
    "ThermalBlankPassage",
    "ThermalContactCut",
    "ThermalPassageReturn",
    "ThermalPassageModel",
    "ThermalSharedLabel",
    "ThermalSharedEntry",
    "ThermalLabelReadback",
    "ThermalDirectionReturn",
    "ThermalLabelCycle",
    "ThermalFeedbackInverse",
    "ThermalFeedbackSkew",
    "ThermalFeedbackStages",
    "ThermalDirectionSelect",
    "ThermalFeedbackReturn",
    "ThermalFeedbackModel",
    "ThermalDirectionBoundary",
    "ThermalCrossScale",
    "ThermalCrossSign",
    "ThermalCrossOrder",
    "ThermalObservedExtrema",
    "ThermalObservation",
    "ThermalRawPrecedence",
    "ThermalObservationGrowth",
    "ThermalObservationTie",
    "ThermalObservationOrder",
    "ThermalOrderComparison",
    "ThermalOrderReturn",
    "ThermalOrderModel",
    "ThermalFrameSplit",
    "ThermalSinglePeak",
    "ThermalSingleCriterion",
    "ThermalSingleRestrict",
    "ThermalBlankMinimum",
    "ThermalBlankSuccessor",
    "ThermalSingleEquation",
    "ThermalPredecessorTest",
    "ThermalSingleAdjacent",
    "ThermalObservationSingle",
    "ThermalRatioAdjacent",
    "ThermalSingleFirst",
    "ThermalEntropyAdjacent",
    "ThermalSuccessorReturn",
    "ThermalSuccessorModel",
    "ThermalCellOutputs",
    "ThermalOutputFrame",
    "ThermalMateTest",
    "ThermalMatePair",
    "ThermalMateUnique",
    "ThermalMateRecovery",
    "ThermalPartitionProduct",
    "ThermalPartitionSecant",
    "ThermalPartitionCapacity",
    "ThermalPartitionSample",
    "ThermalOutputGrowth",
    "ThermalPartitionJoint",
    "ThermalPartitionReturn",
    "ThermalPartitionModel",
    "ThermalRemoveEmpty",
    "ThermalOutputHistory",
    "ThermalOutputReadback",
    "ThermalOutputNewTest",
    "ThermalOutputObserved",
    "ThermalCellReturn",
    "ThermalCellModel",
    "ThermalObservationTotals",
    "ThermalChannelGain",
    "ThermalMeasuredExchange",
    "ThermalExchangeReturn",
    "ThermalExchangeModel",
    "ThermalPairInterpolate",
    "ThermalPairWindow",
    "ThermalPairShells",
    "ThermalPairShift",
    "ThermalEnergyDeficit",
    "ThermalObservationEnergy",
    "ThermalEnergyPrecision",
    "ThermalEnergyPrecisionModel",
    "ThermalPairInputs",
    "ThermalPairBlank",
    "ThermalPairLeast",
    "ThermalPairHistory",
    "ThermalPairObserved",
    "ThermalPairFresh",
    "ThermalPairUnion",
    "ThermalPairedReturn",
    "ThermalPairedModel",
    "ThermalPairPass",
    "ThermalPartnerLarger",
    "ThermalPartnerTransport",
    "ThermalTurnTrace",
    "ThermalTurnRoot",
    "ThermalContactEnergyAt",
    "ThermalEnergyStage",
    "ThermalEnergyThreshold",
    "ThermalEnergyGain",
    "ThermalGainsReturn",
    "ThermalGainsModel",
    "ThermalPassGrowth",
    "ThermalTraceShift",
    "ThermalTraceWindow",
    "ThermalTraceOutput",
    "ThermalTurnLarge",
    "ThermalInsideRadii",
    "ThermalInsideProduct",
    "ThermalInsideEmit",
    "ThermalTurnNorm",
    "ThermalTurnWindow",
    "ThermalTurnSmall",
    "ThermalInsideRoot",
    "ThermalCompactAgain",
    "ThermalPassPeriod",
    "ThermalLargeSupply",
    "ThermalPassGreatest",
    "ThermalPassPast",
    "ThermalPeriodReturn",
    "ThermalPeriodModel",
    "ThermalMovingLabel",
    "ThermalLocalSplit",
    "ThermalShellProjection",
    "ThermalProjectionIndex",
    "ThermalProjectionGrid",
    "ThermalCurveStep",
    "ThermalCurveOrder",
    "ThermalCountShift",
    "ThermalShellStepCounts",
    "ThermalProjectionCensus",
    "ThermalProjectionTotals",
    "ThermalCensusComparison",
    "ThermalCensusEndpoint",
    "ThermalCensusCooling",
    "ThermalCensusGap",
    "ThermalPartnerProjection",
    "ThermalCensusCollision",
    "ThermalCensusReturn",
    "ThermalCensusModel",
    "ThermalCensusUnit",
    "ThermalCensusEntropy",
    "ThermalCensusWeight",
    "ThermalCensusWeightModel",
    "ThermalUnitFloor",
    "ThermalProjectionTags",
    "ThermalOrthogonalRead",
    "ThermalProjectionSpan",
    "ThermalSpanReach",
    "ThermalSpanGrid",
    "ThermalSpanCover",
    "ThermalSpanForcing",
    "ThermalSpanBound",
    "ThermalSpanFit",
    "ThermalSpanPeak",
    "ThermalSpanReturn",
    "ThermalSpanModel",
    "ThermalSpanNext",
    "ThermalSpanReports",
    "ThermalSpanReportsModel",
    "ThermalSpanDual",
    "ThermalSpanContact",
    "ThermalDualPartition",
    "ThermalDualPartitionModel",
    "ThermalLiftGrid",
    "ThermalLiftReach",
    "ThermalLiftCoprime",
    "ThermalLiftMerge",
    "ThermalLiftIntersection",
    "ThermalScaleAnchor",
    "ThermalScaleCommute",
    "ThermalPartitionTally",
    "ThermalScaleRead",
    "ThermalScaleUnit",
    "ThermalTallyInterval",
    "ThermalTallyReturn",
    "ThermalTallyModel",
    "ThermalRefinement",
    "ThermalRefinedReading",
    "ThermalResolution",
    "ThermalResolvedWeight",
    "ThermalResolutionReturn",
    "ThermalResolutionModel",
    "ThermalMergedCounts",
    "ThermalMergeReturn",
    "ThermalMergeModel",
    "ThermalSpanDifference",
    "ThermalModeCuts",
    "ThermalFourRanks",
    "ThermalFourGrid",
    "ThermalFourReturn",
    "ThermalFourModel",
    "ThermalRectangle",
    "ThermalWindow",
    "ThermalWindowCell",
    "ThermalWindowPair",
    "ThermalWindowScale",
    "ThermalWindowJoin",
    "ThermalWindowFit",
    "ThermalWindowBox",
    "ThermalWindowJoint",
    "ThermalWindowFactor",
    "ThermalWindowMinimum",
    "ThermalWindowAt",
    "ThermalWindowRealize",
    "ThermalWindowReturn",
    "ThermalWindowModel",
    "ThermalColdEndpoint",
    "ThermalColdScale",
    "ThermalColdInterval",
    "ThermalScalarModes",
    "ThermalColdControl",
    "ThermalColdReading",
    "ThermalColdTail",
    "ThermalColdEntropyTest",
    "ThermalColdLaw",
    "ThermalColdLawModel",
    "ThermalRawChord",
    "ThermalChordRead",
    "ThermalRatioRange",
    "ThermalEntropyTangent",
    "ThermalTangentSupport",
    "ThermalTangentSelect",
    "ThermalChordSecant",
    "ThermalTangentReturn",
    "ThermalTangentModel",
    "ThermalSpreadTrial",
    "ThermalSpreadForms",
    "ThermalSpreadBalance",
    "ThermalSpreadReport",
    "ThermalSpreadFixed",
    "ThermalSpreadRead",
    "ThermalSpreadTransfer",
    "ThermalSpreadOrder",
    "ThermalSpreadChange",
    "ThermalSpreadCensus",
    "ThermalSpreadReturn",
    "ThermalSpreadModel",
    "ThermalExcessCount",
    "ThermalExcessRange",
    "ThermalExcessIdentity",
    "ThermalExcessReading",
    "ThermalExcessCore",
    "ThermalExcessTemperature",
    "ThermalExcessEndpoint",
    "ThermalExcessOrientation",
    "ThermalExcessGain",
    "ThermalExcessGrid",
    "ThermalExcessContract",
    "ThermalExcessTail",
    "ThermalExcessPrecision",
    "ThermalExcessLower",
    "ThermalExcessAt",
    "ThermalExcessReturn",
    "ThermalExcessModel",
    "ThermalReturnGap",
    "ThermalReturnScale",
    "ThermalReturnContact",
    "ThermalReturnReading",
    "ThermalReturnBalance",
    "ThermalReturnLocal",
    "ThermalReturnRange",
    "ThermalReturnTest",
    "ThermalReturnAdvance",
    "ThermalReturnDrop",
    "ThermalReturnMove",
    "ThermalReturnOrder",
    "ThermalReturnStage",
    "ThermalReturnFinite",
    "ThermalReturnGreatest",
    "ThermalReturnSelection",
    "ThermalReturnModel",
    "ThermalReturn", "ThermalModel")]
ENTRY, WITNESS, MODEL = NS + "thermal_return", NS + "thermal_witness", NS + "thermal_model"
GROUPS = ["thermal_balance", "thermal_partner", "thermal_output", "thermal_excess",
          "thermal_radius_step", "thermal_peak", "thermal_escape",
          "ResponseShell", "thermal_normal", "thermal_transverse", "thermal_radial",
          "thermal_section", "thermal_curvature", "thermal_reading", "thermal_power_lt",
          "thermal_power_cool", "thermal_power_hot", "ShellDecay", "thermal_bounds",
          "thermal_far", "thermal_sharp", "AmplitudeDecay", "thermal_amplitude",
          "thermal_square_lt", "thermal_square_test", "thermal_live", "thermal_double",
          "thermal_samples", "thermal_temperature", "thermal_iterate", "thermal_dominate",
          "thermal_floor", "thermal_cooling", "ColdVanishes", "thermal_finite", "thermal_cold_iff",
          "thermal_survival", "thermal_uniform", "thermal_countergain", "thermal_shell_cold",
          "ShellRow", "thermal_probe", "thermal_coefficients", "thermal_realize", "thermal_cross",
          "ShellOrders", "thermal_join", "thermal_order_iff", "thermal_calibrate",
          "thermal_amp_mul", "thermal_width", "thermal_step", "thermal_identity", "thermal_repeat",
          "WeightedStep", "thermal_step_exists", "thermal_cleared", "thermal_above", "thermal_ratio",
          "thermal_factors", "StepBalance", "thermal_difference", "thermal_contracts", "thermal_divide",
          "thermal_resolvent", "thermal_mesh", "thermal_exchange", "thermal_summand", "ShellSum",
          "thermal_sum_exists", "ShellGap", "thermal_gap_unique", "thermal_gap_step",
          "thermal_telescopes", "thermal_term_sign", "thermal_sum_sign", "thermal_gap_sign",
          "thermal_series", "thermal_power_reverse", "thermal_metric_compare",
          "thermal_curvature_compare", "thermal_null_power", "thermal_local",
          "thermal_ratio_unit", "thermal_exact", "thermal_gap_double", "thermal_gap_bound",
          "ShellAccuracy", "thermal_accuracy_after", "thermal_restore", "thermal_accuracy_requires",
          "thermal_accuracy_suffices", "thermal_factor_power", "thermal_inverse_power",
          "thermal_power_cover", "thermal_convergence", "thermal_nofall", "thermal_shift_term",
          "thermal_shift_sum", "thermal_scaled_cut", "thermal_half_forces", "thermal_sum_cut",
          "thermal_first_powers", "thermal_no_larger", "thermal_limit_unique", "thermal_composite",
          "thermal_composite_defect", "thermal_comparison",
          "WidthUnits", "thermal_width_units", "thermal_width_factor", "thermal_width_at_unit", "thermal_width_single",
          "thermal_root", "thermal_channels", "thermal_null_step", "thermal_live_step",
          "WidthLoss", "thermal_loss", "thermal_loss_unit", "thermal_profile",
          "WidthMatch", "thermal_width_match", "thermal_two_tests", "thermal_all_tests",
          "thermal_width_count", "thermal_rates",
          "thermal_totals",
          "StepLoss", "thermal_step_loss", "thermal_transport_loss", "thermal_loss_product",
          "thermal_mixed_step", "thermal_mixed_loss",
          "thermal_three_one", "thermal_accumulation",
          "thermal_unit_model",
          "thermal_translate", "thermal_strict_difference", "thermal_last_difference",
          "thermal_regroup", "thermal_mean_order",
          "thermal_average", "thermal_positive_loss",
          "thermal_step_order", "thermal_cancel_power", "thermal_weight_sign",
          "thermal_unweighted", "thermal_signed_rate", "thermal_raw_pair", "thermal_raw_mode",
          "thermal_raw_equations", "thermal_raw_polynomial",
          "thermal_sign_factor", "thermal_raw_shell", "thermal_raw_join",
          "thermal_same_shell", "thermal_interval",
          "WidthExchange", "thermal_exchange_loss", "thermal_exchange_unique", "thermal_exchange_test",
          "thermal_same_transfer", "thermal_weight_pair",
          "ShellWeight", "thermal_weight_end", "thermal_weight_iff", "thermal_subdivision", "thermal_first_cut",
          "thermal_weight_example", "thermal_weights",
          "thermal_weight_model",
          "ModeReading", "thermal_unit_loss_iff", "thermal_modes_iff", "thermal_modes",
          "ShiftFit", "thermal_fit_sum", "thermal_fit_unique", "thermal_fit_product",
          "thermal_shift_factor", "thermal_shift_reading", "thermal_reassociate",
          "thermal_multiplier", "thermal_mode_energy", "thermal_product_identity",
          "thermal_channels_energy", "thermal_twice", "thermal_fit_double",
          "thermal_fit_calibrated", "thermal_fit_scale", "thermal_mixed_calibration",
          "thermal_channel_secant", "ChannelPair", "thermal_secant", "thermal_predict",
          "thermal_response", "thermal_response_example", "thermal_repetition",
          "thermal_repetition_model",
          "thermal_excess_product", "thermal_excess_link", "thermal_excess_pair",
          "thermal_half_shift", "thermal_excess_shell", "thermal_channel_quadrances",
          "thermal_gain_exact", "thermal_gain_counts", "thermal_transport_quadrance",
          "thermal_transport_spread", "ModeGeometry", "thermal_origin_pair",
          "thermal_geometry_read", "thermal_normal_shift", "thermal_normal_endpoint",
          "thermal_normal_unique", "thermal_scaled_change", "thermal_count_half",
          "thermal_joint_gain", "thermal_mode_record", "thermal_normal_order",
          "thermal_capacity_link", "thermal_variation", "thermal_cold_pair",
          "thermal_half_example", "thermal_mode_geometry", "thermal_mode_model",
          "RadialLe", "thermal_le_same", "thermal_le_trans", "thermal_le_add", "thermal_le_cancel",
          "thermal_le_scale", "thermal_le_lt", "RadialCell", "thermal_cell_iff", "thermal_cell_read",
          "thermal_cell_exists", "thermal_cell_same", "thermal_cell_product", "RadialBand",
          "thermal_band_base", "thermal_band_point", "thermal_band_join", "thermal_band_induct",
          "thermal_band_edges", "thermal_cell_cut", "thermal_form_quotient", "thermal_cut_position",
          "thermal_band_cut", "thermal_band_add", "thermal_band_overlap", "thermal_square_change",
          "thermal_bisect_shell", "thermal_gap_squares", "thermal_radial_gap_double", "thermal_refine",
          "thermal_precision", "EntropyBand", "thermal_entropy_overlap", "thermal_entropy_precision",
          "thermal_scalar_test", "thermal_close", "thermal_count_ceiling", "thermal_log_modes",
          "thermal_entropy_cold", "thermal_entropy_origin", "thermal_log_example", "thermal_logarithm",
          "thermal_log_model",
          "EndpointTrial", "thermal_trial_family", "thermal_trial_fixed",
          "thermal_mode_quotient",
          "thermal_mode_cut",
          "thermal_entropy_cut", "thermal_cut_precision",
          "thermal_change_parts", "thermal_change_errors",
          "thermal_restore_unit",
          "thermal_restore_pair", "thermal_raw_change",
          "thermal_raw_endpoints",
          "thermal_count_step", "thermal_step_visible",
          "thermal_entropy_order", "thermal_entropy_apart",
          "thermal_joint_endpoints",
          "thermal_finite_laws",
          "thermal_law_sample", "thermal_origin_calibration",
          "thermal_law_example",
          "thermal_energy_laws",
          "thermal_energy_model",
          "ShellFactor", "ShellProduct", "FactorDifferences", "thermal_factor_axis", "thermal_factor_expand", "thermal_factor_differences", "thermal_factor_identify",
          "thermal_factor_step",
          "FactorSurplus", "thermal_factor_correction", "thermal_factor_enter", "thermal_factor_stays",
          "FactorPair", "thermal_factor_pair", "thermal_factor_third", "thermal_factor_exclude",
          "thermal_factor_cases", "thermal_factor_short", "thermal_factor_count",
          "thermal_factor_recover", "thermal_factor_same", "thermal_factor_lift",
          "thermal_factor_build", "thermal_factor_iff",
          "thermal_factor_apart", "thermal_factor_probe",
          "thermal_factor_readings",
          "thermal_factor_selection",
          "thermal_factor_model",
          "CountMean", "MeanStep", "thermal_count_mean", "thermal_mean_same", "thermal_mean_step", "thermal_mean_step_same",
          "thermal_mean_increment", "thermal_mean_first", "thermal_mean_recurrence",
          "thermal_slope_between", "thermal_slope_turn",
          "thermal_slope_gap", "thermal_slope_adjacent",
          "thermal_mean_block",
          "thermal_mean_span", "thermal_count_before", "thermal_slope_unit",
          "thermal_mean_increase", "thermal_mean_floor", "thermal_strict_weak", "thermal_mean_chord",
          "thermal_mean_first_inverse", "thermal_inverse_slopes",
          "thermal_compare_blocks", "thermal_compare_starts",
          "thermal_last_secants",
          "thermal_chord_loss", "thermal_chord_restore",
          "thermal_outer_increments",
          "thermal_opposite_mean", "thermal_inner_increments",
          "thermal_raw_mean", "thermal_interval_channels",
          "thermal_shell_increments",
          "thermal_transport_order", "thermal_transport_scale", "thermal_transport_signs",
          "thermal_transport_limits",
          "thermal_interval_join",
          "thermal_measured_interval",
          "thermal_full_step",
          "thermal_interval_family",
          "thermal_interval_reweighting",
          "thermal_interval_model",
          "thermal_weak", "thermal_add_lt", "thermal_ratio_gap",
          "thermal_residual_order",
          "thermal_test_residual",
          "thermal_square_losses",
          "thermal_positive_product_lt", "thermal_raw_four",
          "thermal_double_raw",
          "thermal_near_power", "thermal_near_point",
          "thermal_near_step",
          "UpperTest", "thermal_upper_transfer",
          "thermal_square_step",
          "thermal_paired_trial",
          "thermal_trial_ratio",
          "thermal_ratio_excludes", "thermal_ratio_identity", "thermal_trial_unique",
          "thermal_trial_move", "thermal_upper_selection",
          "MeasuredChannels", "ChannelCoverage", "ChannelComposition", "ChannelWindow", "ChannelLoss", "TotalReport", "ReportsFrom",
          "thermal_channel_recover", "thermal_channel_compose", "thermal_channel_axis",
          "thermal_reports_from", "thermal_composition_totals",
          "thermal_report_cover", "thermal_report_composes", "thermal_report_window", "thermal_report_move",
          "thermal_reports_iff", "thermal_zero_report",
          "thermal_free_lower",
          "thermal_report_family",
          "thermal_interval_selection",
          "thermal_selection_model",
          "thermal_power_base_le", "thermal_far_transfer",
          "thermal_report_gap",
          "EmittedLoss", "thermal_least_upper",
          "thermal_emitted_cut",
          "thermal_total_family",
          "thermal_output_total",
          "thermal_output_model",
          "thermal_gap_vanishes", "thermal_diagonal_le", "thermal_cell_peak",
          "MatchedRows", "RetainedRows", "RadiusPeak", "thermal_matched_row", "thermal_paired_cells",
          "thermal_finite_peak", "thermal_retained_peak",
          "RetentionAfter", "thermal_retention_count", "thermal_retention_exists", "thermal_retention_cases", "thermal_retention_map", "thermal_retention_unique",
          "thermal_retention_growth", "thermal_retention_cofinal",
          "thermal_beyond_action", "thermal_retention_example",
          "thermal_retained_evaluation",
          "thermal_retained_model",
          "thermal_cell_increase", "thermal_cell_order", "thermal_outer_mode",
          "ModesWithin", "thermal_mode_radius_order", "thermal_mode_maximum",
          "thermal_mode_range", "thermal_mode_reach",
          "PeakRatio", "thermal_peak_ratio_unique", "thermal_peak_modes",
          "thermal_peak_laws",
          "thermal_weight_quotient",
          "thermal_weight_growth",
          "thermal_retention_move", "thermal_retention_add", "thermal_retention_radius",
          "thermal_peak_weight",
          "thermal_retained_count", "thermal_peak_spread",
          "thermal_peak_cofinal",
          "thermal_peak_threshold",
          "thermal_later_peak",
          "thermal_count_modes",
          "thermal_retained_modes",
          "thermal_retained_modes_model",
          "thermal_contact_one", "thermal_contact_cell",
          "thermal_contact_tie", "thermal_contact_floor",
          "NearestContact", "thermal_nearest_contact",
          "thermal_contact_step",
          "thermal_reciprocal_cell",
          "thermal_contact_fit",
          "thermal_retained_contact",
          "thermal_ratio_exchange", "thermal_contact_order",
          "thermal_contact_laws",
          "thermal_contact_response",
          "thermal_contact_later",
          "thermal_contact_cofinal",
          "thermal_contact_precision",
          "thermal_contact_cooling",
          "thermal_contact_cooling_model",
          "thermal_pair_spread", "thermal_pair_expand", "thermal_pair_spreads",
          "thermal_inverse_sum", "thermal_pair_first", "thermal_pair_transfer",
          "thermal_pair_channels",
          "CoupledModes", "thermal_coupled_exists",
          "thermal_mode_raw_identity", "thermal_coupled_energy",
          "thermal_mode_band", "thermal_coupled_band",
          "thermal_coupled_products",
          "thermal_reciprocal_sum", "thermal_pair_order_transfer",
          "thermal_coupled_order", "thermal_coupled_change",
          "thermal_coupled_size", "thermal_coupled_jump",
          "thermal_next_inside", "thermal_band_jump",
          "thermal_coupled_entropy",
          "thermal_coupled_at",
          "thermal_coupled_ratios",
          "thermal_coupled_growth",
          "thermal_coupled_stages",
          "thermal_coupled_complement",
          "thermal_coupled_unique",
          "thermal_coupled_cut",
          "thermal_coupled_return",
          "thermal_coupled_model",
          "thermal_second_same", "thermal_mass_radii",
          "thermal_second_exchange", "thermal_exchange_scale",
          "thermal_mass_product", "thermal_mass_scale",
          "thermal_mass_identity",
          "ShellLossAt", "EmittedProduct", "thermal_mass_point",
          "thermal_mass_threshold",
          "thermal_mass_gap",
          "thermal_mass_sup",
          "thermal_mass_report",
          "thermal_mass_family",
          "thermal_mass_at",
          "thermal_mass_ratio",
          "thermal_mass_order",
          "thermal_count_square_step", "thermal_count_multiple", "thermal_subunit_noncount",
          "thermal_mass_clear", "thermal_mass_divides",
          "thermal_mass_small", "thermal_mass_later_peak", "thermal_no_large_divisor",
          "thermal_mass_state",
          "thermal_mass_stages",
          "thermal_mass_return",
          "thermal_mass_model",
          "ShellSecant", "thermal_density_row", "thermal_density_facts",
          "thermal_density_same", "thermal_fourth_order", "thermal_density_unit",
          "thermal_density_between",
          "thermal_increment_order",
          "thermal_increment_cell",
          "thermal_increment_bracket",
          "thermal_secant_rise", "thermal_secant_width",
          "thermal_secant_exists", "thermal_secant_scale",
          "thermal_secant_interval",
          "thermal_secant_sides",
          "thermal_density_sharp",
          "thermal_density_geometry",
          "thermal_density_orders", "thermal_density_gap",
          "thermal_density_test",
          "thermal_density_return",
          "thermal_density_model",
          "thermal_cut_factors", "thermal_cut_above",
          "thermal_cut_near",
          "thermal_cut_increment",
          "thermal_cut_residual",
          "thermal_cut_reference",
          "thermal_cut_transfer",
          "thermal_cut_other",
          "thermal_cut_positive",
          "thermal_cut_rise",
          "thermal_cut_diagonal", "thermal_cut_inside",
          "thermal_cut_jump",
          "thermal_cut_read", "thermal_cut_descent",
          "ShellTotal", "thermal_cut_window", "thermal_cut_equal",
          "thermal_cut_finite", "thermal_cut_exclude",
          "thermal_cut_example_step",
          "thermal_cut_example_loss",
          "thermal_cut_example_order",
          "thermal_cut_example_window",
          "thermal_cut_power",
          "thermal_cut_raw",
          "thermal_cut_unbounded",
          "thermal_cut_family",
          "thermal_cut_example",
          "thermal_cut_return",
          "thermal_cut_model",
          "thermal_contact_offset", "thermal_contact_split",
          "BlankOn", "SingleBlank", "SplitBlank", "thermal_blank_disjoint", "thermal_blank_shell", "thermal_blank_read", "thermal_blank_point",
          "thermal_blank_cases", "thermal_blank_class",
          "thermal_blank_stage",
          "thermal_blank_ratios",
          "thermal_blank_cut",
          "thermal_blank_later",
          "thermal_blank_return",
          "thermal_blank_model",
          "ReachedRows", "thermal_retention_keep", "thermal_retention_step", "thermal_reached_together", "thermal_reached_fixed", "thermal_reached_least",
          "thermal_repeated_band", "thermal_quadrance_step",
          "thermal_power_to_count", "thermal_count_to_power", "thermal_cold_count",
          "thermal_blank_count", "thermal_count_split",
          "thermal_reached_count", "thermal_split_reached", "thermal_cold_reached",
          "thermal_cold_cofinal",
          "TableLabels", "thermal_labels_fixed",
          "thermal_contact_pattern", "thermal_no_label_copy",
          "thermal_blank_advance",
          "thermal_retention_period", "thermal_diagonal_closed", "thermal_single_growth",
          "thermal_saturation_return",
          "thermal_saturation_model",
          "thermal_pooled_masses",
          "thermal_adjacent_rise", "thermal_adjacent_positive", "CutReadings", "MeasuredCut", "thermal_adjacent_weights",
          "PoolReports", "thermal_pool_total", "thermal_pool_fixed", "thermal_pool_forced",
          "thermal_pool_fractions", "thermal_pool_ratio", "thermal_pool_tie",
          "thermal_pool_endpoints", "thermal_pool_half", "thermal_pool_refine",
          "thermal_pool_products",
          "PoolGain", "thermal_pool_gain",
          "PoolComparison", "thermal_pool_comparison",
          "thermal_measured_pool",
          "thermal_pool_return",
          "thermal_pool_model",
          "thermal_amplitude_at_diagonal", "thermal_step_at_diagonal",
          "thermal_cut_factor", "thermal_factor_label",
          "CutAt", "thermal_cut_at",
          "CutMoment", "thermal_moment_reduce", "thermal_moment_identifies",
          "MomentChange", "thermal_moment_change",
          "thermal_moment_exists", "thermal_mixed_reciprocals",
          "MixedReadings", "thermal_mixed_readings",
          "EndpointMoments", "thermal_endpoint_moments",
          "ObservedCut", "thermal_observed_family",
          "thermal_retention_adjacent", "thermal_skipped_blank",
          "thermal_peak_window",
          "thermal_spread_between", "thermal_spread_skipped",
          "thermal_blank_counts",
          "SpreadMean", "thermal_spread_mean",
          "thermal_blank_passage",
          "ContactCut", "thermal_contact_cut",
          "thermal_passage_return",
          "thermal_passage_model",
          "CommonLabelReturn", "thermal_shared_symmetry", "thermal_link_at_common", "thermal_shared_collapse", "thermal_shared_origin", "thermal_common_iff",
          "thermal_shared_entries", "thermal_shared_at", "thermal_shared_iff",
          "thermal_label_test", "thermal_label_readback",
          "DirectionalEntryReturn", "thermal_direction_cancel", "thermal_common_contact", "thermal_direction_origin", "thermal_direction_iff",
          "thermal_label_cycle",
          "thermal_feedback_inverse", "thermal_skew_center",
          "thermal_feedback_skew",
          "thermal_contact_memory", "thermal_feedback_stages",
          "thermal_direction_select",
          "thermal_feedback_return",
          "thermal_feedback_model",
          "thermal_direction_boundary",
          "thermal_cross_recip", "thermal_cross_cube", "thermal_cross_scale",
          "thermal_cross_positive", "thermal_cross_smaller",
          "thermal_cross_order",
          "thermal_peak_agreement", "thermal_observed_extrema",
          "RetainedObservation", "thermal_observation_exists", "thermal_observation_read",
          "thermal_stage_extension", "thermal_contact_precedence",
          "thermal_observation_growth",
          "thermal_observation_tie",
          "thermal_observation_order",
          "thermal_order_comparison",
          "thermal_order_return",
          "thermal_order_model",
          "thermal_frame_offset", "thermal_frame_split",
          "thermal_inverse_contact", "thermal_no_lower_contact", "thermal_single_peak",
          "thermal_peak_single", "thermal_single_peak_iff", "thermal_single_read",
          "thermal_single_unique", "thermal_single_restrict",
          "thermal_inverse_cube", "thermal_blank_minimum",
          "thermal_blank_successor",
          "thermal_single_domain", "thermal_single_equation",
          "thermal_sixth_increase", "thermal_previous_unique", "thermal_below_unit_cell", "thermal_predecessor_test",
          "thermal_single_count", "thermal_single_move", "thermal_single_adjacent",
          "thermal_observation_single",
          "thermal_ratio_adjacent",
          "thermal_single_first",
          "thermal_count_room", "thermal_entropy_adjacent",
          "thermal_successor_return",
          "thermal_successor_model",
          "CellOutputs", "OutputAfter", "thermal_output_after", "thermal_output_map",
          "thermal_output_frame", "thermal_output_seed",
          "LabelMate", "thermal_mate_pole", "thermal_mate_read", "thermal_mate_symm", "thermal_mate_move",
          "thermal_mate_contact", "thermal_mate_total", "thermal_mate_single", "thermal_mate_twice",
          "thermal_mate_forced", "thermal_mate_unique",
          "thermal_mate_raw", "thermal_mate_recover", "thermal_mate_preserve",
          "thermal_partition_product", "thermal_partition_quotient",
          "thermal_partition_secant", "thermal_partition_width",
          "thermal_partition_capacity",
          "thermal_partition_sample",
          "thermal_output_keep", "thermal_output_peak", "thermal_output_maximum",
          "thermal_partition_joint",
          "thermal_partition_return",
          "thermal_partition_model",
          "PairedOutputs", "thermal_output_contact", "thermal_empty_matched", "thermal_empty_print", "thermal_remove_empty",
          "thermal_initial_sheet", "thermal_output_sheet", "thermal_output_history",
          "thermal_output_independent", "thermal_output_readback",
          "thermal_output_labels", "thermal_output_new_test",
          "thermal_single_without_empty", "thermal_output_observed",
          "thermal_cell_return",
          "thermal_cell_model",
          "thermal_observation_totals",
          "thermal_channel_gain", "thermal_channel_balance",
          "thermal_measured_exchange",
          "thermal_exchange_return",
          "thermal_exchange_model",
          "thermal_pair_interpolate",
          "thermal_pair_window",
          "thermal_pair_sphere", "thermal_pair_shells",
          "thermal_pair_shift",
          "thermal_energy_deficit",
          "thermal_observation_energy",
          "thermal_energy_precision",
          "thermal_energy_precision_model",
          "thermal_pair_third", "thermal_pair_inputs",
          "thermal_pair_map", "thermal_pair_unit", "thermal_pair_blank",
          "thermal_pair_least", "thermal_pair_agree",
          "PairedAfter", "thermal_pair_after", "thermal_pair_keep", "thermal_pair_history",
          "thermal_pair_observed",
          "thermal_pair_maximum", "thermal_pair_labels", "thermal_pair_new_test",
          "thermal_pair_union",
          "thermal_paired_return",
          "thermal_paired_model",
          "PairPass", "thermal_pass_step", "thermal_pass_join", "thermal_pass_predecessor", "thermal_pass_fixed",
          "thermal_partner_larger", "thermal_partner_cover",
          "thermal_partner_repeat", "thermal_partner_transport",
          "thermal_turn_sign", "thermal_turn_reverse", "thermal_turn_orientation",
          "thermal_turn_square", "thermal_turn_root",
          "ContactEnergyAt", "thermal_contact_energy_exists", "thermal_contact_energy_same",
          "thermal_energy_stage",
          "thermal_energy_threshold",
          "thermal_energy_gain",
          "thermal_gains_return",
          "thermal_gains_model",
          "thermal_pass_radii", "thermal_pass_split",
          "thermal_trace_shift",
          "thermal_trace_window",
          "thermal_trace_output",
          "thermal_turn_le_mul", "thermal_turn_fourth", "thermal_turn_factor", "thermal_turn_large",
          "InsideRadii", "thermal_inside_le", "thermal_inside_pass", "thermal_inside_count",
          "thermal_inside_together", "thermal_inside_diagonal", "thermal_inside_product",
          "thermal_inside_emit",
          "thermal_turn_cube_le", "thermal_turn_norm",
          "thermal_turn_lower", "thermal_turn_upper",
          "thermal_turn_small",
          "thermal_inside_root", "thermal_pass_cube",
          "thermal_compact_again",
          "thermal_pass_compare", "thermal_pass_period", "thermal_pass_order",
          "thermal_large_supply",
          "thermal_pass_greatest", "thermal_pass_unique",
          "thermal_pass_past", "thermal_pass_cold",
          "thermal_period_return",
          "thermal_period_model",
          "thermal_common_static", "thermal_moving_iff", "thermal_moving_split",
          "thermal_split_generator", "thermal_local_split", "thermal_outside_entry",
          "ShellProjection", "thermal_projection_iff", "thermal_projection_count",
          "ProjectionIndex", "thermal_index_below", "thermal_index_same",
          "ShellReports", "thermal_projection_grid",
          "thermal_curve_step", "thermal_side_rise", "thermal_curve_only",
          "thermal_curve_at", "thermal_curve_radius", "thermal_curve_strict", "thermal_curve_same",
          "thermal_side_shift", "thermal_report_shift",
          "thermal_shell_step_counts", "thermal_curve_unit",
          "ProjectionCensus", "thermal_index_cut", "thermal_index_move", "thermal_census_shape",
          "ProjectionTotals", "thermal_projection_totals", "thermal_totals_count", "thermal_totals_move",
          "thermal_census_prefix",
          "thermal_census_endpoint",
          "thermal_census_peak",
          "thermal_census_gap", "thermal_census_shifts",
          "PartnerProjection", "thermal_projection_transfer", "thermal_census_cells",
          "thermal_projection_diagonal", "thermal_census_collision",
          "thermal_census_return",
          "thermal_census_model",
          "thermal_census_separate", "thermal_census_unit",
          "thermal_entropy_displacement", "thermal_entropy_corrects",
          "thermal_census_weight",
          "thermal_census_weight_model",
          "thermal_floor_unique", "thermal_unit_floor",
          "thermal_projection_tags",
          "OrthogonalRead", "thermal_orthogonal_iff", "thermal_orthogonal_first",
          "ProjectionSpan", "thermal_span_iff", "thermal_span_order", "thermal_span_scale",
          "SpanReach", "SpanGrid", "thermal_span_next", "thermal_span_rank", "thermal_span_return_iff",
          "thermal_span_grid", "thermal_span_move", "thermal_grid_move",
          "UnitPartition", "thermal_span_cover",
          "thermal_span_forced", "thermal_cover_unique",
          "thermal_cover_advance", "thermal_cover_iff",
          "thermal_span_fit",
          "PeakReport", "thermal_peak_report", "ReportCode", "thermal_peak_no_tags", "thermal_peak_grid_code",
          "thermal_span_return",
          "thermal_span_model",
          "thermal_span_sphere", "thermal_span_next_cover",
          "thermal_span_reports",
          "thermal_span_reports_model",
          "thermal_span_room", "thermal_mixed_cut", "thermal_equal_cover", "thermal_dual_cover",
          "thermal_span_contact", "thermal_span_first",
          "thermal_dual_partition",
          "thermal_dual_partition_model",
          "thermal_lift_count", "thermal_lift_clear", "thermal_lift_grid",
          "thermal_lift_reach",
          "thermal_lift_coprime", "thermal_lift_product",
          "thermal_lift_merge",
          "thermal_lift_intersection",
          "ScaleAnchor", "thermal_scale_anchor_cancel", "thermal_scale_anchor_unique",
          "ScaleCommute", "thermal_scale_commute", "thermal_scale_commute_cancel", "thermal_scale_commute_unique", "thermal_scale_totals_unique",
          "PartitionTally", "thermal_tally_iff",
          "ScaleRead", "thermal_scale_read_unique", "thermal_scaled_tally",
          "thermal_scale_unit", "thermal_scale_anchor_at", "TallyReading", "thermal_tally_reading",
          "thermal_tally_interval", "thermal_tally_totals",
          "thermal_tally_return",
          "thermal_tally_model",
          "PartitionRefinement", "thermal_refinement_iff", "thermal_refinement_exists",
          "RefinedReading", "thermal_refined_sound", "thermal_refined_iff",
          "thermal_resolution", "thermal_resolution_half",
          "thermal_resolved_weight",
          "thermal_resolution_return",
          "thermal_resolution_model",
          "thermal_merged_counts",
          "thermal_merge_return",
          "thermal_merge_model",
          "thermal_span_gap", "thermal_span_adjacent",
          "thermal_mode_cuts", "thermal_channel_gap",
          "thermal_four_ranks", "thermal_four_cells",
          "thermal_four_test", "thermal_four_grid",
          "thermal_four_return",
          "thermal_four_model",
          "thermal_rectangle",
          "WindowRank", "thermal_window_rank",
          "thermal_window_cell",
          "RankRange", "RankPair", "thermal_range_unique", "thermal_range_pair",
          "thermal_window_scale", "thermal_window_channel",
          "thermal_window_join", "thermal_window_mode",
          "thermal_window_fit",
          "WindowBox", "thermal_window_unique", "thermal_window_square",
          "thermal_window_joint",
          "thermal_window_factor", "thermal_window_transfer", "thermal_window_size",
          "thermal_window_minimum", "thermal_window_increase",
          "thermal_window_at",
          "thermal_window_realize",
          "thermal_window_return",
          "thermal_window_model",
          "thermal_cold_endpoint",
          "thermal_cold_temperature", "thermal_cold_scale",
          "thermal_cold_interval",
          "thermal_scalar_modes",
          "thermal_cold_control",
          "ContactModes", "thermal_cold_reading", "thermal_cold_read",
          "thermal_cold_tail",
          "thermal_cold_entropy_iff",
          "thermal_cold_law",
          "thermal_cold_law_model",
          "RawChord", "thermal_entropy_move", "thermal_chord_overlap",
          "thermal_chord_energy", "thermal_chord_read",
          "thermal_ratio_range", "thermal_ratio_interior",
          "EntropyTangent",
          "thermal_tangent_support", "thermal_tangent_live",
          "thermal_tangent_iff",
          "thermal_chord_reverse", "thermal_chord_secant",
          "thermal_tangent_return",
          "thermal_tangent_model",
          "thermal_spread_equal", "thermal_spread_rows", "thermal_spread_trial",
          "thermal_spread_forms", "thermal_spread_factor", "thermal_spread_sum",
          "thermal_spread_balance",
          "SpreadReport", "SpreadMix", "thermal_spread_report",
          "thermal_spread_energy_same", "thermal_spread_fixed",
          "thermal_spread_read",
          "thermal_spread_transfer",
          "thermal_spread_order",
          "thermal_spread_change",
          "thermal_spread_census",
          "thermal_spread_return",
          "thermal_spread_model",
          "thermal_excess_count",
          "thermal_excess_range",
          "thermal_excess_identity",
          "WeightedEnergy", "thermal_excess_reading", "thermal_excess_balance",
          "thermal_excess_core",
          "thermal_excess_temperature",
          "thermal_excess_endpoint",
          "thermal_excess_order", "thermal_excess_oriented",
          "thermal_excess_gain", "thermal_excess_units",
          "thermal_excess_grid",
          "thermal_excess_scale", "thermal_excess_contract",
          "thermal_excess_tail",
          "thermal_excess_witness", "thermal_excess_precision",
          "EnergyLower", "thermal_excess_lower",
          "thermal_excess_at",
          "thermal_excess_return",
          "thermal_excess_model",
          "thermal_return_gap",
          "thermal_return_scale",
          "thermal_return_contact_at", "thermal_return_contact", "thermal_return_inverse",
          "DiagonalEnergy", "thermal_return_reading", "thermal_return_positive",
          "thermal_return_balance",
          "thermal_return_local",
          "thermal_return_range", "ResolvesEnergy",
          "thermal_return_detect", "thermal_return_joint", "thermal_return_test",
          "thermal_return_advance",
          "thermal_return_drop",
          "thermal_return_move",
          "thermal_return_preserve", "thermal_return_order", "thermal_return_no_nearest",
          "thermal_return_radius", "thermal_return_stage",
          "thermal_return_finite",
          "thermal_return_greatest", "thermal_return_no_restart",
          "thermal_return_selection",
          "thermal_return_model",
          "thermal_return", "thermal_witness", "thermal_model"]
EXACT, COMPARISON = NS + "thermal_exact", NS + "thermal_comparison"
ACCUM, UNIT_MODEL = NS + "thermal_accumulation", NS + "thermal_unit_model"
WEIGHTS, WEIGHT_MODEL = NS + "thermal_weights", NS + "thermal_weight_model"
REPETITION, REPETITION_MODEL = NS + "thermal_repetition", NS + "thermal_repetition_model"
GEOMETRY, GEOMETRY_MODEL = NS + "thermal_mode_geometry", NS + "thermal_mode_model"
LOGARITHM, LOG_MODEL = NS + "thermal_logarithm", NS + "thermal_log_model"
ENERGY, ENERGY_MODEL = NS + "thermal_energy_laws", NS + "thermal_energy_model"
FACTOR, FACTOR_MODEL = NS + "thermal_factor_selection", NS + "thermal_factor_model"
INTERVAL, INTERVAL_MODEL = NS + "thermal_interval_reweighting", NS + "thermal_interval_model"
SELECTION, SELECTION_MODEL = NS + "thermal_interval_selection", NS + "thermal_selection_model"
OUTPUT, OUTPUT_MODEL = NS + "thermal_output_total", NS + "thermal_output_model"
RETAINED, RETAINED_MODEL = NS + "thermal_retained_evaluation", NS + "thermal_retained_model"
PEAK, PEAK_MODEL = NS + "thermal_retained_modes", NS + "thermal_retained_modes_model"
CONTACT, CONTACT_MODEL = NS + "thermal_contact_cooling", NS + "thermal_contact_cooling_model"
COUPLED, COUPLED_MODEL = NS + "thermal_coupled_return", NS + "thermal_coupled_model"
MASS, MASS_MODEL = NS + "thermal_mass_return", NS + "thermal_mass_model"
DENSITY, DENSITY_MODEL = NS + "thermal_density_return", NS + "thermal_density_model"
CUT, CUT_MODEL = NS + "thermal_cut_return", NS + "thermal_cut_model"
BLANK, BLANK_MODEL = NS + "thermal_blank_return", NS + "thermal_blank_model"
SATURATION, SATURATION_MODEL = NS + "thermal_saturation_return", NS + "thermal_saturation_model"
POOL, POOL_MODEL = NS + "thermal_pool_return", NS + "thermal_pool_model"
PASSAGE, PASSAGE_MODEL = NS + "thermal_passage_return", NS + "thermal_passage_model"
FEEDBACK, FEEDBACK_MODEL = NS + "thermal_feedback_return", NS + "thermal_feedback_model"
DIRECTION_BOUNDARY = NS + "thermal_direction_boundary"
ORDER, ORDER_MODEL = NS + "thermal_order_return", NS + "thermal_order_model"
SUCCESSOR, SUCCESSOR_MODEL = NS + "thermal_successor_return", NS + "thermal_successor_model"
PARTITION, PARTITION_MODEL = NS + "thermal_partition_return", NS + "thermal_partition_model"
CELL, CELL_MODEL = NS + "thermal_cell_return", NS + "thermal_cell_model"
EXCHANGE, EXCHANGE_MODEL = NS + "thermal_exchange_return", NS + "thermal_exchange_model"
PRECISION, PRECISION_MODEL = NS + "thermal_energy_precision", NS + "thermal_energy_precision_model"
PAIRED, PAIRED_MODEL = NS + "thermal_paired_return", NS + "thermal_paired_model"
GAINS, GAINS_MODEL = NS + "thermal_gains_return", NS + "thermal_gains_model"
PERIOD, PERIOD_MODEL = NS + "thermal_period_return", NS + "thermal_period_model"
CENSUS, CENSUS_MODEL = NS + "thermal_census_return", NS + "thermal_census_model"
CENSUS_WEIGHT, CENSUS_WEIGHT_MODEL = NS + "thermal_census_weight", NS + "thermal_census_weight_model"
SPAN, SPAN_MODEL = NS + "thermal_span_return", NS + "thermal_span_model"
REPORTS, REPORTS_MODEL = NS + "thermal_span_reports", NS + "thermal_span_reports_model"
DUAL_PARTITION, DUAL_PARTITION_MODEL = NS + "thermal_dual_partition", NS + "thermal_dual_partition_model"
TALLY, TALLY_MODEL = NS + "thermal_tally_return", NS + "thermal_tally_model"
RESOLUTION, RESOLUTION_MODEL = NS + "thermal_resolution_return", NS + "thermal_resolution_model"
MERGE, MERGE_MODEL = NS + "thermal_merge_return", NS + "thermal_merge_model"
FOUR, FOUR_MODEL = NS + "thermal_four_return", NS + "thermal_four_model"
WINDOW, WINDOW_MODEL = NS + "thermal_window_return", NS + "thermal_window_model"
COLD_LAW, COLD_LAW_MODEL = NS + "thermal_cold_law", NS + "thermal_cold_law_model"
TANGENT, TANGENT_MODEL = NS + "thermal_tangent_return", NS + "thermal_tangent_model"
SPREAD, SPREAD_MODEL = NS + "thermal_spread_return", NS + "thermal_spread_model"
EXCESS, EXCESS_MODEL = NS + "thermal_excess_return", NS + "thermal_excess_model"
RETURN_SELECTION, RETURN_SELECTION_MODEL = NS + "thermal_return_selection", NS + "thermal_return_model"
CLOSED = [MODEL, UNIT_MODEL, WEIGHT_MODEL, REPETITION_MODEL, GEOMETRY_MODEL, LOG_MODEL,
          ENERGY_MODEL, FACTOR_MODEL, INTERVAL_MODEL, SELECTION_MODEL, OUTPUT_MODEL, RETAINED_MODEL, PEAK_MODEL,
          CONTACT_MODEL, COUPLED_MODEL, MASS_MODEL, DENSITY_MODEL, CUT_MODEL, BLANK_MODEL, SATURATION_MODEL, POOL_MODEL, PASSAGE_MODEL, FEEDBACK_MODEL, ORDER_MODEL, SUCCESSOR_MODEL, PARTITION_MODEL, CELL_MODEL, EXCHANGE_MODEL,
          PRECISION_MODEL, PAIRED_MODEL, GAINS_MODEL, PERIOD_MODEL, CENSUS_MODEL, CENSUS_WEIGHT_MODEL,
          SPAN_MODEL, REPORTS_MODEL, DUAL_PARTITION_MODEL, TALLY_MODEL, RESOLUTION_MODEL, MERGE_MODEL, FOUR_MODEL,
          WINDOW_MODEL, COLD_LAW_MODEL, TANGENT_MODEL, SPREAD_MODEL, EXCESS_MODEL, RETURN_SELECTION_MODEL]
PUBLIC = [ENTRY, WITNESS, EXACT, COMPARISON, ACCUM, WEIGHTS, REPETITION, GEOMETRY, LOGARITHM, ENERGY, FACTOR, INTERVAL, SELECTION, OUTPUT, RETAINED, PEAK, CONTACT, COUPLED, MASS, DENSITY, CUT, BLANK, SATURATION, POOL, PASSAGE, FEEDBACK, ORDER, SUCCESSOR, PARTITION, CELL, EXCHANGE, PRECISION, PAIRED, GAINS, PERIOD, CENSUS, CENSUS_WEIGHT, SPAN, REPORTS, DUAL_PARTITION, TALLY, RESOLUTION, MERGE, FOUR, WINDOW, COLD_LAW, TANGENT, SPREAD, EXCESS, RETURN_SELECTION]
GENERAL = [*PUBLIC, DIRECTION_BOUNDARY, NS + "thermal_moving_split",
           NS + "thermal_outside_entry", JOINT + "hs_member_write"]
ROOTS = [*GENERAL, *CLOSED]


def files():
    return prior.inputs()[:-1] + NEW


def proof_imports():
    # Only these direct dependencies come from the prepared local geometry.
    geometry = {"RHKernelBound", "RHKernelDiagonal", "RHShellLimit", "RHMetricDomain", "RHCurvatureTensor",
                "RHZonalDensity", "RHWhole", "RHRound", "RHBandGrid", "RHShellRadius", "RHCycleNormalize", "RHRepeatUnordered"}
    require(all((ROOT / (m + ".lean")).is_file() for m in geometry), "Missing local geometry")
    approved = {p.stem for p in files()} | geometry
    require(set(NEW) == set(HERE.glob("*.lean")), "Check source coverage")
    names = []
    for p in NEW:
        text = p.read_text()
        lock.local_header(text, approved)
        decls = re.findall(r"^(?:theorem|def) (\w+)", text, re.M)
        require(decls == re.findall(r"^#print axioms (\w+)$", text, re.M),
                "Check axiom reports in " + p.name)
        names.extend(decls)
    require(len(names) == len(set(names)), "Duplicate declaration in thermodynamics sources")
    require(names == GROUPS, "Different theorem list")


def external_sources():
    """Use the same direct local imports for replay and saved fingerprints."""
    sources = files()
    imported = {m for p in sources for m in re.findall(r"^import (\w+)$", p.read_text(), re.M)}
    names = imported - {p.stem for p in sources}
    result = {}
    for p in [*ROOT.glob("*.lean"), *ROOT.glob("*/*.lean")]:
        if p.stem in names and not p.relative_to(ROOT).parts[0].startswith("."):
            require(p.stem not in result, "Ambiguous module " + p.stem)
            result[p.stem] = p
    require(result.keys() == names, "Unknown direct local imports " + str(sorted(names - result.keys())))
    return result


def setup():
    lock.sources()
    proof_imports()
    sys.path.insert(0, str(prior.BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Changed audit driver")
    require(base.digest(base.BUILD / "proofs") ==
            "74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490",
            "Changed predecessor proof data")
    for name, source in external_sources().items():
        built = base.BUILD / source.name
        tag = json.loads(built.with_suffix(".json").read_text())
        require(source.read_bytes() == built.read_bytes()
                and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + name)
    return base


def general_replay():
    """Replay the general results without importing the field witness into their kernel."""
    roots = ", ".join("`" + n for n in GENERAL)
    return f"""
  let general ← collect src [{roots}]
  let (standalone, _) ← replay general
  for (n, _) in standalone.constants.toList do
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul].any (fun p => p.isPrefixOf n) ||
       n == `{MODEL} || n == `{UNIT_MODEL} || n == `{WEIGHT_MODEL} ||
       n == `{REPETITION_MODEL} || n == `{GEOMETRY_MODEL} ||
       n == `{LOG_MODEL} || n == `{ENERGY_MODEL} || n == `{FACTOR_MODEL} ||
       n == `{INTERVAL_MODEL} || n == `{SELECTION_MODEL} ||
       n == `{OUTPUT_MODEL} || n == `{RETAINED_MODEL} || n == `{PEAK_MODEL} ||
       n == `{CONTACT_MODEL} || n == `{COUPLED_MODEL} || n == `{MASS_MODEL} || n == `{DENSITY_MODEL} ||
       n == `{CUT_MODEL} || n == `{BLANK_MODEL} ||
       n == `{SATURATION_MODEL} || n == `{POOL_MODEL} || n == `{PASSAGE_MODEL} ||
       n == `{FEEDBACK_MODEL} || n == `{ORDER_MODEL} || n == `{SUCCESSOR_MODEL} ||
       n == `{PARTITION_MODEL} || n == `{CELL_MODEL} || n == `{EXCHANGE_MODEL} ||
       n == `{PRECISION_MODEL} || n == `{PAIRED_MODEL} ||
       n == `{GAINS_MODEL} || n == `{PERIOD_MODEL} || n == `{CENSUS_MODEL} ||
       n == `{CENSUS_WEIGHT_MODEL} || n == `{SPAN_MODEL} || n == `{REPORTS_MODEL} ||
       n == `{DUAL_PARTITION_MODEL} || n == `{TALLY_MODEL} || n == `{RESOLUTION_MODEL} ||
       n == `{MERGE_MODEL} || n == `{FOUR_MODEL} || n == `{WINDOW_MODEL} ||
       n == `{COLD_LAW_MODEL} || n == `{TANGENT_MODEL} || n == `{SPREAD_MODEL} || n == `{EXCESS_MODEL} || n == `{RETURN_SELECTION_MODEL} ||
       n == `{NS}polar_closed then
      throwError s!"External construction in datum proof: {{n}}"
  let recorded ← record general standalone
  IO.println s!"Independent kernel without Nat or the field model: {{general.size}} declarations, {{recorded}} theorems"
"""


def arithmetic_boundary(data):
    """Every path to Nat in a closed example must pass through polar_closed."""
    general = set.union(*(lock.closure(data, n) for n in GENERAL))
    unrestricted = set.union(*(lock.closure(data, n) for n in CLOSED))
    anchor = NS + "polar_closed"
    todo, outside = list(CLOSED), set()
    while todo:
        n = todo.pop()
        if n == anchor or n in outside:
            continue
        outside.add(n)
        todo.extend(data[n][3])
    require(not ({*CLOSED, anchor} & general) and
            not any(n.split(".")[0] == "Nat" for n in general | outside),
            "Nat bypassed the isolated field model")
    require(all(not n.startswith("Concise.FieldModel.") for n in general),
            "Field witness used by a general theorem")
    return {"general_declarations": len(general),
            "general_theorems": sum(data[n][1] == "theorem" for n in general),
            "closed_nat_namespace": sum(n.split(".")[0] == "Nat" for n in unrestricted),
            "model_entry": anchor}


def driver(stage):
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import ThermalModel\nimport ThermalExact\nimport ThermalComparison\nimport ThermalUnitModel\nimport ThermalWeightModel\nimport ThermalRepetitionModel\nimport ThermalModeModel\nimport ThermalLogModel\nimport ThermalEnergyModel\nimport ThermalFactorModel\nimport ThermalIntervalModel\nimport ThermalSelectionModel\nimport ThermalOutputModel\nimport ThermalRetainedModel\nimport ThermalRetainedModesModel\nimport ThermalContactCoolingModel\nimport ThermalCoupledModel\nimport ThermalMassModel\nimport ThermalDensityModel\nimport ThermalCutModel\nimport ThermalBlankModel\nimport ThermalSaturationModel\nimport ThermalPoolModel\nimport ThermalPassageModel\nimport ThermalFeedbackModel\nimport ThermalOrderModel\nimport ThermalSuccessorModel\nimport ThermalPartitionModel\nimport ThermalCellModel\nimport ThermalExchangeModel\nimport ThermalEnergyPrecisionModel\nimport ThermalPairedModel\nimport ThermalGainsModel\nimport ThermalPeriodModel\nimport ThermalMovingLabel\nimport ThermalLocalSplit\nimport ThermalCensusModel\nimport ThermalCensusWeightModel\nimport ThermalSpanModel\nimport ThermalSpanReportsModel\nimport ThermalDualPartitionModel\nimport ThermalTallyModel\nimport ThermalResolutionModel\nimport ThermalMergeModel\nimport ThermalFourModel\nimport ThermalWindowModel\nimport ThermalColdLawModel\nimport ThermalTangentModel\nimport ThermalSpreadModel\nimport ThermalExcessModel\nimport ThermalReturnModel\nimport ThermalDirectionBoundary")
    script = script.replace(".hs_response_exists]?", ".RH.thermal_return]?").replace(
        "Corrupted existence proof", "Corrupted thermal_return proof").replace(
        "Missing constructed solution", "Missing thermal_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    target = stage / "ThermalCheck.lean"
    target.write_text(script.replace(marker, general_replay() + marker + lock.kernel_probe(PUBLIC)))
    (stage / "roots").write_text("\n".join(ROOTS))
    (stage / "groups").write_text("\n".join(k + " " + NS + k for k in GROUPS))
    return target


def replay():
    base = setup()
    sources = files()
    print("One guarded worker,", base.BUDGET, "MiB maximum,", len(sources), "source files", flush=True)
    with TemporaryDirectory(dir=ROOT / ".build") as tmp:
        stage = Path(tmp)
        for p in sources:
            shutil.copyfile(p, stage / p.name)
        subprocess.run(["patch", "-s", "-p1", "-i", str(prior.PATCH)], cwd=stage, check=True)
        check = driver(stage)
        cwd = Path.cwd()
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            for p in [*sources, check]:
                print("Checking", p.name, flush=True)
                args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
                while True:
                    try:
                        result = base.guard.main(str(base.LEAN), args)
                        break
                    except base.guard.Stopped as err:
                        if "Another guarded process is active" not in str(err):
                            raise
                        time.sleep(2)
                require(result == 0, "Failed " + p.name)
            return (stage / "audit.json").read_bytes()
        finally:
            os.chdir(cwd)


def exact_boundary(data):
    names = {n.split(".")[-1] for n in lock.closure(data, EXACT)}
    required = {"thermal_local", "thermal_curvature_compare", "thermal_metric_compare",
                "thermal_ratio_unit", "thermal_amplitude", "thermal_curvature",
                "zonal_metric_iff", "zonal_response_iff", "tensor_bisection"}
    excluded = {"ShellDecay", "AmplitudeDecay", "ColdVanishes", "WeightedStep", "StepBalance",
                "ShellSum", "ShellGap", "ShellAccuracy", "thermal_sharp", "thermal_temperature",
                "thermal_samples", "thermal_power_hot", "thermal_power_cool", "thermal_bounds",
                "thermal_cold_iff", "thermal_convergence", "thermal_return", "thermal_comparison"}
    require(required <= names and not excluded & names, "Check the direct metric comparison")
    other = {n.split(".")[-1] for n in lock.closure(data, COMPARISON)}
    require({"thermal_composite_defect", "thermal_convergence", "thermal_first_powers",
             "thermal_sum_cut", "thermal_limit_unique", "thermal_scaled_cut"} <= other and
            "thermal_exact" not in other, "Check the separate finite sum tests")
    require(COMPARISON not in lock.closure(data, ENTRY), "Comparison used as an input")


def accumulation_boundary(data):
    names = {n.split(".")[-1] for n in lock.closure(data, ACCUM)}
    required = {"thermal_root", "thermal_channels", "thermal_profile", "thermal_width_at_unit",
                "thermal_width_factor", "thermal_loss_unit", "thermal_null_step", "thermal_live_step",
                "thermal_rates", "thermal_two_tests", "thermal_all_tests", "thermal_totals",
                "thermal_ratio_unit", "thermal_three_one", "thermal_mixed_step", "thermal_loss_product",
                "thermal_step_loss", "thermal_mixed_loss", "thermal_step_exists", "thermal_step"}
    excluded = {"ShellDecay", "AmplitudeDecay", "ColdVanishes", "StepBalance", "ShellSum",
                "ShellGap", "ShellAccuracy", "thermal_ratio", "thermal_factors", "thermal_temperature",
                "thermal_samples", "thermal_sharp", "thermal_cold_iff", "thermal_convergence",
                "thermal_comparison", "thermal_return", "thermal_bounds", "thermal_exact"}
    require(required <= names and not excluded & names, "Check the unit width argument")
    require({ACCUM, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, UNIT_MODEL),
            "The closed width example must use the original general result")


def weight_boundary(data):
    names = {n.split(".")[-1] for n in lock.closure(data, WEIGHTS)}
    required = {"thermal_width_at_unit", "thermal_all_tests", "thermal_signed_rate",
                "thermal_mean_order", "thermal_strict_difference", "thermal_positive_loss",
                "thermal_weight_sign", "thermal_interval", "thermal_raw_join",
                "thermal_unweighted", "thermal_raw_pair", "thermal_raw_polynomial",
                "thermal_exchange_loss", "thermal_exchange_unique", "thermal_same_transfer",
                "thermal_weight_iff", "thermal_subdivision", "thermal_weight_end",
                "thermal_weight_example", "thermal_first_cut", "thermal_weight_pair"}
    excluded = {"StepBalance", "ShellSum", "ShellGap", "ShellAccuracy", "ShellDecay",
                "AmplitudeDecay", "ColdVanishes", "thermal_temperature", "thermal_bounds",
                "thermal_convergence", "thermal_accumulation", "thermal_return", "thermal_exact",
                "thermal_comparison", "thermal_factors"}
    require(required <= names and not excluded & names, "Check the radial weight derivation")
    require({WEIGHTS, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, WEIGHT_MODEL),
            "Closed weight example did not instantiate the general proof")


def repetition_boundary(data):
    names = {n.split(".")[-1] for n in lock.closure(data, REPETITION)}
    required = {"thermal_width_at_unit", "thermal_all_tests", "thermal_rates", "thermal_totals",
                "thermal_ratio_unit", "thermal_modes_iff", "thermal_modes", "thermal_shift_reading",
                "thermal_fit_calibrated", "thermal_fit_unique", "thermal_fit_product",
                "thermal_channels_energy", "thermal_product_identity", "thermal_fit_scale",
                "thermal_predict", "thermal_response", "thermal_response_example",
                "thermal_mixed_calibration", "thermal_channel_secant", "thermal_secant"}
    excluded = {"StepBalance", "ShellSum", "ShellGap", "ShellAccuracy", "ShellDecay",
                "AmplitudeDecay", "ColdVanishes", "thermal_temperature", "thermal_bounds",
                "thermal_convergence", "thermal_accumulation", "thermal_return", "thermal_exact",
                "thermal_comparison", "thermal_weights", "thermal_factors"}
    require(required <= names and not excluded & names, "Check the repeated count derivation")
    require({REPETITION, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, REPETITION_MODEL), "Closed example must use the repeated count proof")
    shifts = {n.split(".")[-1] for n in lock.closure(data, NS + "thermal_shift_reading")}
    require({"thermal_modes", "thermal_fit_product", "thermal_shift_factor"} <= shifts and
            not {"thermal_fit_calibrated", "thermal_fit_unique", "thermal_predict"} & shifts,
            "The shifts must follow from the modes independently of fitting")
    secant = {n.split(".")[-1] for n in lock.closure(data, NS + "thermal_secant")}
    require(not {"ShiftFit", "ModeReading", "thermal_predict", "thermal_response"} & secant,
            "The signed change must follow from the channel comparisons")


def geometry_boundary(data):
    names = {n.split(".")[-1] for n in lock.closure(data, GEOMETRY)}
    required = {"thermal_mode_record", "thermal_response", "thermal_modes", "thermal_excess_pair",
                "thermal_excess_product", "thermal_excess_link", "thermal_half_shift",
                "thermal_count_half", "thermal_half_example", "thermal_excess_shell",
                "thermal_channel_quadrances", "shell_compact_range", "thermal_realize",
                "thermal_geometry_read", "thermal_origin_pair", "thermal_variation",
                "thermal_capacity_link", "thermal_normal_order", "thermal_scaled_change",
                "thermal_normal_shift", "thermal_normal_endpoint", "thermal_normal_unique",
                "thermal_transport_spread", "thermal_transport_quadrance", "zonal_coordinate",
                "thermal_joint_gain", "thermal_gain_exact", "thermal_gain_counts", "thermal_cold_pair"}
    excluded = {"StepBalance", "ShellSum", "ShellGap", "ShellAccuracy", "ShellDecay",
                "AmplitudeDecay", "ColdVanishes", "thermal_temperature", "thermal_bounds",
                "thermal_convergence", "thermal_accumulation", "thermal_return", "thermal_exact",
                "thermal_comparison", "thermal_weights", "thermal_repetition", "thermal_factors"}
    require(required <= names and not excluded & names, "Check the mode geometry derivation")
    require({GEOMETRY, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, GEOMETRY_MODEL), "Closed example must use the same mode geometry")
    variation = {n.split(".")[-1] for n in lock.closure(data, NS + "thermal_variation")}
    require({"thermal_geometry_read", "thermal_transport_spread", "thermal_normal_shift",
             "thermal_normal_unique", "thermal_scaled_change"} <= variation and
            not {"ChannelPair", "ModeReading", "thermal_response", "thermal_secant",
                 "thermal_predict", "thermal_excess_pair", "thermal_mode_record"} & variation,
            "Compare the measured geometry independently of the count response")
    shift = {n.split(".")[-1] for n in lock.closure(data, NS + "thermal_normal_shift")}
    require(not {"thermal_normal_unique", "thermal_normal_endpoint", "thermal_half_shift"} & shift,
            "The shell transport must precede calibration")


def logarithm_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    names = scope("thermal_logarithm")
    required = {"RadialLe", "RadialCell", "RadialBand", "EntropyBand", "thermal_band_add",
                "thermal_band_overlap", "thermal_scalar_test", "thermal_bisect_shell",
                "thermal_cell_product", "thermal_radial_gap_double", "thermal_refine", "thermal_precision",
                "thermal_count_ceiling", "thermal_mode_record", "thermal_gain_counts",
                "thermal_entropy_origin", "thermal_entropy_overlap", "thermal_entropy_precision",
                "thermal_close", "thermal_log_modes", "thermal_log_example", "thermal_entropy_cold"}
    excluded = {"StepBalance", "ShellSum", "ShellGap", "ShellAccuracy", "ShellDecay",
                "AmplitudeDecay", "ColdVanishes", "thermal_temperature", "thermal_bounds",
                "thermal_convergence", "thermal_accumulation", "thermal_return", "thermal_exact",
                "thermal_comparison", "thermal_weights", "thermal_repetition", "thermal_mode_geometry"}
    require(required <= names and not excluded & names, "Check the logarithmic interval derivation")
    require({LOGARITHM, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, LOG_MODEL), "Closed example must use the same interval theorem")
    cut = scope("thermal_band_add")
    overlap = scope("thermal_band_overlap")
    precision = scope("thermal_precision")
    require({"thermal_band_cut", "thermal_cut_position", "thermal_cell_cut", "thermal_cell_product",
             "thermal_band_join", "thermal_band_induct"} <= cut and "thermal_band_cut" in overlap and
            not {"thermal_refine", "thermal_precision", "thermal_count_ceiling", "ModeGeometry",
                 "ModeReading", "EntropyBand"} & (cut | overlap),
            "Band composition and overlap must precede precision and mode selection")
    require({"thermal_refine", "thermal_radial_gap_double", "thermal_bisect_shell", "thermal_root",
             "thermal_probe", "rc_induct"} <= precision and
            not {"thermal_mode_record", "thermal_count_ceiling", "EntropyBand"} & precision,
            "Refinement must come from the measured square root")
    require({"thermal_count_ceiling", "thermal_mode_record", "thermal_precision",
             "thermal_entropy_precision", "thermal_close"} <= scope("thermal_log_modes"),
            "Supply the count ceiling on the measured modes")


def energy_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    names = scope("thermal_energy_laws")
    required = {"EndpointTrial", "thermal_trial_fixed", "thermal_trial_family", "thermal_mode_cut",
                "thermal_change_parts", "thermal_change_errors", "thermal_joint_endpoints",
                "thermal_entropy_cut", "thermal_entropy_order", "thermal_cut_precision",
                "thermal_entropy_apart", "thermal_step_visible", "thermal_count_step",
                "thermal_raw_endpoints", "thermal_finite_laws", "thermal_origin_calibration",
                "thermal_law_example", "thermal_law_sample", "thermal_count_ceiling",
                "thermal_mode_record", "thermal_entropy_precision", "thermal_origin_pair"}
    excluded = {"StepBalance", "ShellSum", "ShellGap", "ShellAccuracy", "ShellDecay",
                "AmplitudeDecay", "ColdVanishes", "thermal_temperature", "thermal_bounds",
                "thermal_convergence", "thermal_accumulation", "thermal_return", "thermal_exact",
                "thermal_comparison", "thermal_weights", "thermal_repetition", "thermal_mode_geometry",
                "thermal_logarithm"}
    require(required <= names and not excluded & names, "Check the finite energy derivation")
    require({ENERGY, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, ENERGY_MODEL), "Closed example must use the same energy theorem")
    direct = scope("thermal_joint_endpoints")
    require({"thermal_mode_quotient", "thermal_transport_spread", "thermal_transport_quadrance",
             "thermal_variation", "thermal_scaled_change", "thermal_cell_read",
             "thermal_trial_fixed", "thermal_change_parts"} <= direct and
            not {"thermal_count_step", "thermal_count_ceiling", "thermal_refine",
                 "thermal_mode_record", "thermal_log_modes"} & direct,
            "Derive the two evaluations before count precision")
    require({"thermal_restore_unit", "thermal_restore_pair", "thermal_raw_change",
             "thermal_entropy_cut", "thermal_form_quotient", "thermal_trial_fixed"} <=
            scope("thermal_raw_endpoints"), "Check restoration of both raw factors")
    family = scope("thermal_trial_family")
    require({"EndpointTrial", "am_cancel", "az_difference"} <= family and
            not {"EntropyBand", "RadialCell", "thermal_mode_quotient", "thermal_trial_fixed",
                 "thermal_variation"} & family, "Test the full family before calibration")
    apart = scope("thermal_entropy_apart")
    require({"thermal_cut_precision", "thermal_entropy_cut", "thermal_band_cut"} <= apart and
            not {"thermal_law_sample", "thermal_mode_record", "thermal_temperature"} & apart,
            "Derive separation from the actual product cut")


def factor_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    required = {"thermal_factor_readings", "thermal_factor_iff", "thermal_factor_build",
                "thermal_factor_recover", "thermal_factor_apart", "thermal_factor_probe",
                "thermal_factor_count", "thermal_mode_record", "thermal_geometry_read",
                "thermal_response", "thermal_predict", "thermal_fit_unique", "repeat_split",
                "ModeReading", "ModeGeometry", "polar_select"}
    excluded = {"thermal_energy_laws", "thermal_logarithm", "thermal_temperature",
                "thermal_bounds", "thermal_convergence", "thermal_return", "thermal_weights",
                "thermal_repetition", "thermal_mode_geometry", "polar_closed"}
    names = scope("thermal_factor_selection")
    require(required <= names and not excluded & names, "Derive the rows at the measured counts")
    require({FACTOR, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, FACTOR_MODEL), "Instantiate the same factor theorem")
    count = scope("thermal_factor_count")
    require({"ShellProduct", "ShellFactor", "FactorDifferences", "FactorSurplus",
             "thermal_factor_step", "thermal_factor_cases", "thermal_factor_short",
             "thermal_factor_third", "thermal_factor_stays", "thermal_factor_exclude",
             "thermal_factor_correction", "shell_compact_range", "thermal_fit_product"} <= count
            and not {"thermal_fit_unique", "repeat_split", "ModeReading", "ModeGeometry",
                     "thermal_mode_record", "thermal_predict", "EntropyBand"} & count,
            "Determine the count before splitting the pair")
    require(not {"ShellProduct", "FactorPair", "FactorSurplus", "thermal_factor_recover"}
            & scope("thermal_mode_record"), "Measure both ratios before testing products")
    require(not {"thermal_factor_count", "thermal_factor_recover", "repeat_split"}
            & scope("thermal_factor_build"), "Construct the product independently of uniqueness")
    for key, expected in [
        ("ShellFactor", {"And", "Exists", "hs_pair", "true", "IntrinsicSum"}),
        ("ShellProduct", {"SameRow", "IntrinsicSum", "ShellFactor", "am_mul"}),
        ("FactorDifferences", {"And", "Exists", "IntrinsicSum"}),
    ]:
        direct = {n.split(".")[-1] for n in data[NS + key][3]}
        require(direct == expected, "Check definition of " + key)


def interval_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    needed = {"polar_select", "thermal_interval_family", "thermal_step_exists", "thermal_modes",
              "thermal_raw_pair", "thermal_full_step", "thermal_shell_increments",
              "thermal_interval_channels", "thermal_outer_increments", "thermal_inner_increments",
              "thermal_transport_limits", "thermal_measured_interval", "thermal_mean_recurrence",
              "thermal_transport_order", "thermal_transport_signs", "ModeReading", "ShellWeight"}
    excluded = {"thermal_temperature", "thermal_weights", "thermal_factor_selection",
                "thermal_energy_laws", "thermal_logarithm", "thermal_convergence",
                "thermal_return", "thermal_repetition", "thermal_mode_geometry", "polar_closed"}
    names = scope("thermal_interval_reweighting")
    require(needed <= names and not excluded & names, "Derive both interval comparisons")
    require({INTERVAL, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, INTERVAL_MODEL), "Realize the strict interval")
    measured = {n.split(".")[-1] for n in data[NS + "thermal_measured_interval"][3]}
    require({"thermal_mixed_loss", "thermal_interval_join", "thermal_amp_mul",
             "thermal_weight_end", "rpow_product", "thermal_transport_limits"} <= measured,
            "Use the same two measured endpoints")
    join = scope("thermal_interval_join")
    require({"thermal_coefficients", "am_cancel", "aq_quad", "raq_cross"} <= join and
            not {"CountMean", "MeanStep", "ModeReading", "StepLoss", "ShellWeight"} & join,
            "Recover the two diagonals before comparing losses")
    outer = scope("thermal_outer_increments")
    inner = scope("thermal_inner_increments")
    require({"thermal_mean_recurrence", "thermal_last_secants", "thermal_chord_restore"} <= outer
            and not {"thermal_compare_blocks", "thermal_inner_increments", "ShellWeight"} & outer,
            "Use the two secants at their common endpoint")
    require({"thermal_mean_recurrence", "thermal_compare_blocks", "thermal_compare_starts",
             "thermal_inverse_slopes"} <= inner and
            not {"thermal_outer_increments", "thermal_last_secants", "ShellWeight"} & inner,
            "Compare inverse blocks independently")
    for key in ["thermal_modes", "thermal_raw_pair", "thermal_step_exists"]:
        require(not {"CountMean", "MeanStep", "thermal_transport_limits",
                     "thermal_measured_interval"} & scope(key), "Measure before comparing intervals")
    for key, expected in [
        ("CountMean", {"And", "Exists", "rpow_at", "am_mul", "IntrinsicSum"}),
        ("MeanStep", {"And", "Exists", "CountMean", "IntrinsicSum"}),
    ]:
        direct = {n.split(".")[-1] for n in data[NS + key][3]}
        require(direct == expected, "Check definition of " + key)


def selection_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    for key, expected in [
        ("MeasuredChannels", {"Exists", "WeightedStep"}),
        ("ChannelCoverage", {"Exists", "MeasuredChannels"}),
        ("ChannelComposition", {"MeasuredChannels", "am_mul", "IntrinsicSum", "And", "Exists"}),
        ("ChannelLoss", {"Exists", "And", "am_mul", "IntrinsicSum"}),
        ("TotalReport", {"And", "ChannelLoss"}),
        ("ReportsFrom", {"MeasuredChannels", "TotalReport"}),
        ("UpperTest", {"Not", "SameRow", "WeightedStep", "ShellRow", "am_mul", "StepLoss",
                       "And", "RadialLe"}),
        ("ChannelWindow", {"Not", "SameRow", "WeightedStep", "ShellRow", "am_mul", "StepLoss",
                           "IntrinsicSum", "And", "RadialLe"}),
    ]:
        direct = {n.split(".")[-1] for n in data[NS + key][3]}
        require(direct == expected, "Check definition of " + key)
    required = {"polar_select", "thermal_report_family", "thermal_reports_iff",
                "thermal_upper_selection", "thermal_trial_unique", "thermal_upper_transfer",
                "thermal_shell_increments", "thermal_modes", "thermal_raw_pair",
                "thermal_report_window", "thermal_free_lower", "thermal_zero_report",
                "thermal_report_cover", "thermal_report_composes", "thermal_composition_totals",
                "thermal_ratio_identity", "thermal_ratio_excludes", "thermal_trial_ratio"}
    excluded = {"thermal_temperature", "thermal_energy_laws", "thermal_factor_selection",
                "thermal_weights", "thermal_return", "thermal_interval_reweighting",
                "thermal_convergence", "thermal_logarithm", "polar_closed"}
    names = scope("thermal_interval_selection")
    require(required <= names and not excluded & names, "Select channels from the two tests")
    require({SELECTION, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, SELECTION_MODEL), "Realize joint selection")
    reduce = scope("thermal_reports_from")
    require({"thermal_mixed_step", "thermal_channel_recover", "ChannelComposition",
             "ChannelCoverage", "divide_vector", "am_cancel"} <= reduce and
            not {"UpperTest", "ChannelWindow", "thermal_trial_unique", "ModeReading",
                 "thermal_near_step", "thermal_modes"} & reduce,
            "Derive the two constants from composition alone")
    ratio = scope("thermal_trial_ratio")
    require({"thermal_ratio_gap", "thermal_near_step", "thermal_near_point",
             "thermal_near_power", "thermal_square_step", "thermal_double_raw",
             "thermal_positive_product_lt", "thermal_raw_four", "thermal_square_losses",
             "thermal_residual_order", "thermal_test_residual", "thermal_paired_trial",
             "thermal_mean_floor", "thermal_interval_join", "thermal_raw_shell"} <= ratio and
            not {"thermal_shell_increments", "thermal_transport_limits", "thermal_modes",
                 "ModeReading", "ChannelComposition", "thermal_weights",
                 "thermal_interval_reweighting"} & ratio, "Compare trials before fitting the readings")
    require(not {"thermal_trial_unique", "UpperTest", "ChannelWindow", "ChannelComposition"} &
            scope("thermal_shell_increments"), "Supply the measured window before selection")
    require(not {"thermal_trial_unique", "thermal_trial_ratio", "ModeReading", "UpperTest"} &
            scope("thermal_report_composes"), "Prove composition independently of selection")


def output_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    direct = {n.split(".")[-1] for n in data[NS + "EmittedLoss"][3]}
    require(direct == {"Exists", "And", "WeightedStep", "IntrinsicSum"},
            "Check definition of EmittedLoss")
    names = scope("thermal_output_total")
    require({"polar_select", "thermal_report_family", "thermal_reports_iff",
             "thermal_total_family", "thermal_modes_iff", "thermal_emitted_cut",
             "thermal_report_gap", "thermal_least_upper", "thermal_far_transfer",
             "thermal_far", "thermal_power_base_le", "thermal_factor_power"} <= names and
            not {"thermal_convergence", "thermal_sum_cut", "thermal_limit_unique",
                 "thermal_temperature", "thermal_inverse_power", "polar_closed"} & names,
            "Identify the total on actual diagonal outputs")
    require({OUTPUT, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, OUTPUT_MODEL), "Realize the total")
    cut = scope("thermal_emitted_cut")
    require({"thermal_far", "thermal_far_transfer", "thermal_step_exists",
             "thermal_report_gap", "thermal_least_upper"} <= cut and
            not {"ChannelWindow", "ChannelComposition", "thermal_trial_ratio",
                 "ModeReading", "ShellAccuracy", "ShellSum", "thermal_countergain"} & cut,
            "Recover the cut independently of the report tests")
    require(not {"ModeReading", "WeightedStep", "ShellSum", "EmittedLoss", "thermal_far"} &
            scope("thermal_least_upper"), "Separate order from emitted points")


def retention_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    for name, expected in {
        "MatchedRows": {"And", "Exists", "rball"},
        "RetainedRows": {"And", "Or", "Exists", "MatchedRows"},
        "RadiusPeak": {"And", "ap_value", "RadialLe"},
        "RetentionAfter": {"SameRow", "IntrinsicSum", "RetainedRows"},
    }.items():
        require({n.split(".")[-1] for n in data[NS + name][3]} == expected,
                "Check definition of " + name)
    names = scope("thermal_retained_evaluation")
    require({"polar_select", "views_left_unit", "views_right_unit", "views_product",
             "hs_same_group", "hs_action_linear", "hs_pair_to_action", "thermal_beyond_action",
             "thermal_finite_peak", "thermal_retention_growth", "thermal_retention_example",
             "thermal_retention_exists", "thermal_retention_unique", "thermal_retention_cofinal",
             "thermal_retention_cases", "thermal_retention_map", "thermal_retention_count"} <= names
            and not {"thermal_output_total", "thermal_temperature", "thermal_convergence",
                     "ShellDecay", "WeightedStep", "polar_closed"} & names,
            "Separate repeated evaluation from physical interpretation")
    peak = scope("thermal_retained_peak")
    require({"thermal_radius_step", "thermal_matched_row", "thermal_reading", "thermal_paired_cells",
             "compact_cells", "partner_cells", "thermal_diagonal_le", "thermal_cell_peak",
             "thermal_gap_vanishes"} <= peak and
            not {"thermal_peak", "thermal_escape", "thermal_retention_growth", "RetentionAfter"} & peak,
            "Require both faces at every attained peak")
    require(not {"thermal_retained_peak", "thermal_radius_step", "thermal_retention_growth",
                 "RadiusPeak", "thermal_paired_cells"} & scope("thermal_retention_unique"),
            "Iteration is unique independently of the peak")
    require({RETAINED, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, RETAINED_MODEL), "Realize both full evaluations")


def peak_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    for key, expected in {
        "ModesWithin": {"Exists", "And", "ModeGeometry", "RadialLe"},
        "PeakRatio": {"And", "ModesWithin", "RadialLe"},
    }.items():
        require({n.split(".")[-1] for n in data[NS + key][3]} == expected,
                "Check definition of " + key)
    peak = scope("thermal_peak_modes")
    require({"thermal_law_sample", "thermal_mode_record", "thermal_mode_maximum",
             "thermal_mode_radius_order", "thermal_cell_order", "thermal_outer_mode",
             "thermal_peak_ratio_unique"} <= peak and
            not {"thermal_temperature", "AmplitudeDecay", "RetentionAfter",
                 "thermal_finite_laws", "thermal_peak_threshold"} & peak,
            "Recover the maximum independently of the threshold and iteration")
    order = scope("thermal_weight_growth")
    require({"thermal_weight_quotient", "thermal_weight_pair", "thermal_weight_sign",
             "thermal_amp_mul", "thermal_loss_product", "thermal_modes_iff"} <= order and
            not {"ModeGeometry", "PeakRatio", "RetentionAfter", "thermal_temperature"} & order,
            "Compare weighted endpoints without a ratio or trajectory selection")
    require({"thermal_mode_range", "thermal_mode_reach", "thermal_mode_radius_order",
             "thermal_temperature", "thermal_sharp", "thermal_peak_modes"} <=
            scope("thermal_peak_threshold") and
            not {"AmplitudeDecay", "RetentionAfter", "thermal_peak_modes"} &
            scope("thermal_mode_range"), "Prove the two directions of the threshold")
    later = scope("thermal_later_peak")
    require({"thermal_retention_add", "thermal_retained_count", "thermal_retention_growth",
             "thermal_retention_unique", "thermal_paired_cells", "thermal_peak_weight",
             "thermal_weight_iff", "thermal_peak_laws", "thermal_finite_laws",
             "thermal_entropy_apart", "thermal_entropy_order"} <= later and
            not {"AmplitudeDecay", "thermal_peak_threshold", "thermal_peak_cofinal"} & later,
            "Connect both energy changes and entropy to actual successive observations")
    require({"polar_select", "thermal_weight_growth", "thermal_count_modes",
             "thermal_later_peak", "thermal_peak_cofinal", "thermal_peak_spread",
             "thermal_peak_threshold"} <= scope("thermal_retained_modes") and
            not {"polar_closed", "thermal_sum_cut", "thermal_convergence", "thermal_retained_evaluation"} &
            scope("thermal_retained_modes"), "Check the retained modes proof")
    require({PEAK, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, PEAK_MODEL), "Realize the comparison at two actual counts")


def contact_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    require({n.split(".")[-1] for n in data[NS + "NearestContact"][3]} ==
            {"Exists", "And", "ap_value", "RadialLe"}, "Check definition of NearestContact")
    minimum = scope("thermal_nearest_contact")
    require({"thermal_contact_one", "thermal_contact_floor", "thermal_contact_tie",
             "rm_cauchy", "ge_touch"} <= minimum and not
            {"RetentionAfter", "ModeGeometry", "PeakRatio", "PlaneDet", "Amplitude",
             "thermal_reading", "thermal_peak_modes"} & minimum,
            "Derive the contact minimum before using metric or iteration")
    step = scope("thermal_contact_step")
    require({"thermal_retained_peak", "thermal_nearest_contact", "thermal_reading",
             "thermal_amplitude", "thermal_contact_cell", "rball_pole_iff", "rball_avoid"} <= step and
            not {"PeakRatio", "thermal_contact_fit", "thermal_finite_laws"} & step,
            "Join the original contact, metric and both faces")
    fit = scope("thermal_contact_fit")
    require({"thermal_reciprocal_cell", "thermal_mode_maximum", "thermal_peak_modes",
             "thermal_mode_record", "thermal_excess_link", "thermal_joint_gain"} <= fit and
            not {"NearestContact", "RetentionAfter", "thermal_contact_laws", "thermal_contact_response"} & fit,
            "Recover the complementary fit independently of the iteration")
    response = scope("thermal_contact_response")
    require({"thermal_floor", "thermal_dominate", "thermal_reading", "thermal_amplitude",
             "rpow_product", "rpow_add"} <= response and
            not {"ModeGeometry", "thermal_contact_fit", "thermal_uniform", "thermal_shell_cold"} & response,
            "Check the finite response at the actual count")
    later = scope("thermal_contact_later")
    require({"thermal_retention_add", "thermal_retention_growth", "thermal_retention_cases",
             "thermal_contact_step", "thermal_ratio_exchange", "thermal_contact_order",
             "thermal_contact_laws", "thermal_finite_laws", "thermal_entropy_apart",
             "thermal_entropy_order"} <= later and not
            {"thermal_peak_laws", "thermal_contact_precision", "thermal_contact_cofinal"} & later,
            "Compare contact modes on actual continuations")
    require({"polar_select", "thermal_contact_later", "thermal_contact_response",
             "thermal_contact_precision", "thermal_contact_cofinal", "thermal_peak_ratio_unique"} <=
            scope("thermal_contact_cooling") and not
            {"polar_closed", "thermal_retained_modes", "thermal_retained_evaluation"} &
            scope("thermal_contact_cooling"), "Check the contact cooling proof")
    require({CONTACT, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, CONTACT_MODEL), "Realize both nearest contacts in one model")


def coupled_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    require({n.split(".")[-1] for n in data[NS + "CoupledModes"][3]} ==
            {"Exists", "And", "ModeGeometry", "SameRow", "am_mul", "IntrinsicSum"},
            "Check definition of CoupledModes")
    complement = scope("thermal_coupled_complement")
    require({"thermal_mode_radius_order", "thermal_geometry_read"} <= complement and not
            {"PeakRatio", "NearestContact", "RetentionAfter"} & complement,
            "Derive complementarity from reciprocal radii")
    product = scope("thermal_coupled_products")
    require({"thermal_pair_channels", "thermal_pair_transfer", "thermal_pair_first",
             "thermal_pair_spreads", "thermal_inverse_sum", "thermal_pair_expand"} <= product and
            not {"thermal_coupled_order", "thermal_pair_order_transfer", "RetentionAfter"} & product,
            "Recover products directly from the spreads")
    energy = scope("thermal_coupled_energy")
    require("thermal_mode_raw_identity" in energy and
            not {"thermal_coupled_change", "thermal_coupled_order", "RetentionAfter"} & energy,
            "Check the energy offset before comparing stages")
    band = scope("thermal_coupled_band")
    require({"thermal_mode_band", "thermal_band_join", "thermal_band_point"} <= band and
            not {"RetentionAfter", "thermal_entropy_precision", "thermal_coupled_order"} & band,
            "Assemble the direct interval from four measurements")
    jump = scope("thermal_band_jump")
    require({"thermal_next_inside", "thermal_retained_peak", "thermal_retention_map",
             "thermal_coupled_jump", "thermal_coupled_size"} <= jump and not
            {"thermal_entropy_order", "thermal_coupled_order", "thermal_entropy_apart"} & jump,
            "Separate the direct intervals by the retained diagonal")
    growth = scope("thermal_coupled_growth")
    require({"thermal_coupled_change", "thermal_coupled_entropy", "thermal_coupled_order",
             "thermal_coupled_ratios", "thermal_pair_order_transfer", "thermal_entropy_order",
             "thermal_band_jump"} <= growth and "thermal_entropy_apart" not in growth,
            "Recover joint order and equal energy increments")
    result = scope("thermal_coupled_return")
    require({"polar_select", "thermal_coupled_unique", "thermal_coupled_stages",
             "thermal_coupled_cut", "thermal_entropy_cut", "thermal_coupled_complement",
             "thermal_coupled_at", "thermal_coupled_growth", "thermal_retained_contact",
             "thermal_retention_add"} <= result and
            not {"thermal_contact_cooling", "thermal_retained_modes", "polar_closed"} & result,
            "Check the coupled result from the datum")
    require({COUPLED, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, COUPLED_MODEL), "Realize the coupled result in a closed model")


def mass_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    for key, allowed in [
        ("ShellLossAt", {"Exists", "And", "WeightedStep", "IntrinsicSum"}),
        ("EmittedProduct", {"Exists", "And", "ShellLossAt", "am_mul"}),
    ]:
        require({n.split(".")[-1] for n in data[NS + key][3]} == allowed, "Check definition of " + key)
    identity = scope("thermal_mass_identity")
    require({"thermal_mass_radii", "thermal_second_same", "thermal_mass_product", "thermal_mass_scale",
             "thermal_second_exchange", "thermal_exchange_scale", "thermal_coupled_complement",
             "thermal_coupled_products", "thermal_response", "thermal_mode_record"} <= identity and
            not {"EmittedProduct", "RetentionAfter", "thermal_least_upper", "thermal_mass_order"} & identity,
            "Match the raw and normalized products before taking upper values")
    sup = scope("thermal_mass_sup")
    require({"thermal_mass_threshold", "thermal_mass_point", "thermal_mass_gap", "thermal_far",
             "thermal_far_transfer", "thermal_report_gap", "thermal_weight_sign", "thermal_least_upper"} <= sup and
            not {"thermal_emitted_cut", "CoupledModes", "RetentionAfter", "thermal_mass_identity"} & sup,
            "Use one emitted point for the joint upper value")
    family = scope("thermal_mass_family")
    require({"thermal_report_family", "thermal_mass_report", "thermal_mass_sup", "thermal_emitted_cut",
             "thermal_reports_iff"} <= family and
            not {"CoupledModes", "RetentionAfter", "thermal_mass_order"} & family,
            "Check the simultaneous and individual upper values for the selected reports")
    order = scope("thermal_mass_order")
    require({"thermal_mass_ratio", "thermal_form_quotient", "thermal_band_overlap", "thermal_cell_exists"} <= order and
            not {"thermal_entropy_order", "thermal_entropy_apart", "thermal_mass_identity",
                 "thermal_coupled_order", "RetentionAfter"} & order,
            "Compare the raw quotient independently of normalized entropy")
    counts = scope("thermal_mass_divides")
    require({"thermal_mass_clear", "thermal_count_square_step", "thermal_count_multiple", "roc_gap",
             "count_mul"} <= counts and
            not {"RetentionAfter", "thermal_mass_small", "EmittedProduct", "thermal_mass_order"} & counts,
            "Obtain divisibility before applying the peak comparison")
    stages = scope("thermal_mass_stages")
    require({"thermal_mass_state", "thermal_mass_small", "thermal_subunit_noncount",
             "thermal_mass_later_peak", "thermal_next_inside", "thermal_no_large_divisor", "thermal_mass_divides",
             "thermal_mass_order", "thermal_coupled_stages", "thermal_mass_at", "thermal_mass_family",
             "thermal_mass_identity"} <= stages, "Apply both count tests on actual continuations")
    result = scope("thermal_mass_return")
    require({"polar_select", "thermal_mass_stages"} <= result and not
            {"polar_closed", "thermal_coupled_return", "thermal_output_total", "thermal_contact_cooling"} & result,
            "Check the mass result from the datum")
    require({MASS, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, MASS_MODEL), "Realize a finite product below the joint total")


def density_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    require(set(data[NS + "ShellSecant"][3]) ==
            {"Exists", "And", "Bool.true", NS + "ShellRow", NS + "ShellWeight",
             "Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum",
             JOINT + "hs_read", JOINT + "ro_less", JOINT + "am_mul"},
            "Check definition of ShellSecant")
    width = scope("thermal_secant_width")
    require({"thermal_width", "thermal_cell_order", "radial_inverse"} <= width and not
            {"ShellWeight", "ShellSecant", "thermal_density_facts", "StepLoss"} & width,
            "Recover both width coordinates before applying the weight")
    interval = scope("thermal_secant_interval")
    require({"thermal_secant_width", "thermal_increment_cell", "thermal_increment_order",
             "thermal_increment_bracket", "thermal_raw_shell", "thermal_join",
             "thermal_secant_scale", "thermal_density_same"} <= interval and not
            {"thermal_density_between", "thermal_order_iff", "thermal_density_orders"} & interval,
            "Compare each interval using the quotient shell")
    between = scope("thermal_density_between")
    require({"thermal_bisect_shell", "thermal_fourth_order", "thermal_density_unit",
             "thermal_density_row", "thermal_density_facts"} <= between and not
            {"ShellWeight", "ShellSecant", "StepLoss", "thermal_secant_interval"} & between,
            "Construct a separating shell independently of the interval test")
    sharp = scope("thermal_density_sharp")
    require({"thermal_secant_interval", "thermal_secant_exists", "thermal_weight_iff",
             "thermal_secant_sides", "thermal_density_between", "ro_total"} <= sharp and not
            {"thermal_density_orders", "thermal_density_geometry", "thermal_calibrate"} & sharp,
            "Separate every competing scalar by finite observations")
    geometry = scope("thermal_density_geometry")
    require({"thermal_reading", "thermal_curvature", "thermal_normal", "thermal_density_facts"} <=
            geometry and not {"ShellSecant", "ShellWeight", "StepLoss", "thermal_order_iff"} & geometry,
            "Measure the matched metric independently")
    orders = scope("thermal_density_orders")
    require({"thermal_order_iff", "thermal_density_facts", "am_cancel"} <= orders and not
            {"ShellSecant", "ShellWeight", "StepLoss", "thermal_density_geometry"} & orders,
            "Recover the coefficient by composing in both orders")
    result = scope("thermal_density_return")
    require({"polar_select", "thermal_raw_pair", "thermal_calibrate", "thermal_density_test",
             "thermal_density_geometry", "thermal_density_orders", "thermal_density_gap",
             "thermal_density_sharp"} <= result and not
            {"polar_closed", "thermal_mass_return", "RetentionAfter", "EmittedProduct"} & result,
            "Check the radial density result from the datum")
    require({DENSITY, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, DENSITY_MODEL),
            "Realize both strict witnesses at the unit")


def cut_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    require(set(data[NS + "ShellTotal"][3]) ==
            {"Exists", "And", "Iff", NS + "ChannelCoverage", NS + "ChannelComposition",
             NS + "ChannelWindow", NS + "EmittedLoss", NS + "RadialLe"},
            "Check definition of ShellTotal")
    near = scope("thermal_cut_reference")
    require({"thermal_cut_near", "thermal_near_step", "thermal_cut_factors",
             "thermal_cut_residual", "thermal_cut_increment", "thermal_double_raw",
             "thermal_square_step", "ChannelWindow", "ChannelComposition"} <= near and not
            {"TotalReport", "ModeReading", "thermal_temperature", "ShellTotal", "thermal_far"} & near,
            "Force the positive report from the step and its square")
    rise = scope("thermal_cut_rise")
    require({"thermal_weight_quotient", "thermal_cut_positive", "thermal_cut_transfer",
             "thermal_cut_other", "thermal_cut_increment", "thermal_mixed_step"} <= rise and not
            {"thermal_cut_reference", "thermal_reports_from", "thermal_cut_example", "ShellTotal"} & rise,
            "Order the differences using a measured quotient")
    descent = scope("thermal_cut_descent")
    require({"thermal_cut_reference", "thermal_cut_inside", "thermal_floor", "thermal_cut_rise",
             "thermal_cut_jump", "thermal_cut_read", "thermal_le_cancel"} <= descent and not
            {"ShellTotal", "ModeReading", "thermal_total_family", "AmplitudeDecay", "RetentionAfter",
             "thermal_cut_unbounded", "thermal_least_upper"} & descent,
            "Lower any proposed bound using actual successive emissions")
    large = scope("thermal_cut_unbounded")
    require({"thermal_cut_power", "thermal_cut_raw", "thermal_far", "thermal_power_base_le",
             "ChannelCoverage", "ChannelWindow", "thermal_raw_shell"} <= large and not
            {"ChannelComposition", "ShellTotal", "ModeReading", "thermal_cut_descent", "AmplitudeDecay"} & large,
            "Check unboundedness without composition")
    finite = scope("thermal_cut_finite")
    require({"thermal_total_family", "thermal_emitted_cut", "thermal_cut_window", "thermal_cut_equal",
             "thermal_least_upper", "thermal_reports_iff"} <= finite and not
            {"thermal_cut_exclude", "thermal_cut_descent", "thermal_temperature"} & finite,
            "Prove the finite case and identify the value before using the exclusion")
    trial = scope("thermal_cut_example_window")
    require({"thermal_cut_example_step", "thermal_cut_example_order", "thermal_cut_example_loss",
             "thermal_raw_polynomial", "thermal_raw_mode", "TotalReport"} <= trial and not
            {"thermal_cut_unbounded", "thermal_cut_finite", "thermal_cut_exclude", "thermal_cut_descent",
             "thermal_report_family", "ShellTotal"} & trial,
            "Construct the example above the cutoff independently")
    result = scope("thermal_cut_return")
    require({"polar_select", "thermal_raw_pair", "thermal_cut_example", "thermal_cut_family",
             "thermal_cut_finite", "thermal_cut_exclude", "thermal_cut_descent",
             "thermal_cut_unbounded", "thermal_cut_example_window", "thermal_ratio_unit",
             "thermal_temperature"} <= result and not
            {"polar_closed", "thermal_output_total", "thermal_mass_return", "RetentionAfter"} & result,
            "Check the shell total criterion from the datum")
    require({CUT, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, CUT_MODEL),
            "Realize all three count comparisons in one model")


def blank_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    for key, allowed in [
        ("BlankOn", {"And", "Exists", "hs_read", "true"}),
        ("SingleBlank", {"And", "Exists", "BlankOn", "SameRow"}),
        ("SplitBlank", {"And", "Exists", "BlankOn", "SameRow", "Not"}),
    ]:
        require({n.split(".")[-1] for n in data[NS + key][3]} == allowed,
                "Check the measured inputs of " + key)
    split = scope("thermal_contact_split")
    require({"thermal_contact_offset", "ap_coordinates", "ap_formula", "thermal_contact_one",
             "hs_sign_star", "signed_product_cancel"} <= split and not
            {"NearestContact", "BlankOn", "RetentionAfter", "RadiusPeak", "PeakRatio"} & split,
            "Construct the two perpendicular offsets from geometry")
    stage = scope("thermal_blank_stage")
    require({"thermal_blank_cases", "thermal_blank_class", "thermal_blank_point",
             "thermal_blank_read", "thermal_retained_contact", "thermal_contact_split",
             "thermal_contact_cell", "thermal_cell_order"} <= stage and not
            {"PeakRatio", "ModeGeometry", "ShellTotal", "thermal_contact_fit", "thermal_cut_family"} & stage,
            "Count the blank rows before fitting ratios")
    later = scope("thermal_blank_later")
    require({"thermal_blank_stage", "thermal_retention_add", "thermal_retention_growth",
             "thermal_contact_order"} <= later and not
            {"thermal_contact_later", "PeakRatio", "ShellTotal"} & later,
            "Compare every positive continuation geometrically")
    cut = scope("thermal_blank_cut")
    require({"thermal_blank_shell", "thermal_cut_family", "thermal_ratio_unit",
             "thermal_translate", "raq_medial", "ag_distrib"} <= cut and not
            {"thermal_blank_ratios", "thermal_retained_contact", "thermal_blank_stage"} & cut,
            "Identify the cutoff by adding the two ratios")
    result = scope("thermal_blank_return")
    require({"polar_select", "thermal_blank_stage", "thermal_blank_ratios", "thermal_contact_fit",
             "thermal_blank_later", "thermal_blank_cut", "thermal_retention_exists",
             "thermal_raw_pair", "hs_member_rule"} <= result and "polar_closed" not in result,
            "Join the three observations at one selected unit")
    require({BLANK, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, BLANK_MODEL),
            "Exhibit blank counts in two consecutive collections")


def saturation_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("ReachedRows") == {"Exists", "And", "RetentionAfter", "SameRow"},
            "Define reach by actual observations")
    require(direct("TableLabels") == {"Exists", "Or"}, "Read the two tables without any filter")
    fixed = scope("thermal_reached_fixed")
    require({"thermal_reached_together", "thermal_retention_step", "thermal_retention_unique",
             "thermal_retention_exists", "thermal_retention_add", "MatchedRows"} <= fixed and not
            {"RadiusPeak", "TableLabels", "BlankOn", "thermal_retention_growth"} & fixed,
            "Close the union using common finite stages")
    period = scope("thermal_retention_period")
    require({"thermal_retention_cases", "thermal_retention_map", "thermal_retention_keep"} <= period
            and not {"RadiusPeak", "rc_count", "ReachedRows", "thermal_reached_fixed"} & period,
            "Check recurrence for arbitrary collections")
    analytic = scope("thermal_cold_count")
    require({"thermal_cold_iff", "thermal_iterate", "thermal_repeated_band", "thermal_band_edges",
             "thermal_count_to_power", "thermal_power_to_count", "thermal_quadrance_step"} <= analytic
            and not {"ReachedRows", "RetentionAfter", "NearestContact", "BlankOn"} & analytic,
            "Recover the count test from the response alone")
    contact = scope("thermal_reached_count") | scope("thermal_count_split")
    require({"thermal_blank_count", "thermal_blank_stage", "thermal_retained_count",
             "thermal_retention_step"} <= contact and not
            {"ColdVanishes", "thermal_repeated_band", "thermal_cold_count", "PeakRatio"} & contact,
            "Recover the count test from the contacts alone")
    advance = scope("thermal_diagonal_closed")
    require({"thermal_blank_advance", "thermal_contact_floor", "thermal_contact_split",
             "thermal_radius_step", "thermal_blank_read"} <= advance and not
            {"RetentionAfter", "ReachedRows", "NearestContact", "thermal_retained_peak"} & advance,
            "Test every diagonal closure without assuming a peak")
    labels = scope("thermal_labels_fixed")
    require({"repeat_cubic", "repeat_emit", "repeat_label", "Next", "thermal_reached_least"} <= labels
            and not {"Stage", "ColdVanishes", "thermal_no_label_copy"} & labels,
            "Test both operations on the complete set of labels")
    pattern = scope("thermal_no_label_copy")
    require({"thermal_contact_pattern", "ap_coordinates", "ap_contact", "ac_level"} <= pattern and not
            {"TableLabels", "RetentionAfter", "ColdVanishes", "polar_closed"} & pattern,
            "Derive the obstruction from the contact pattern")
    joint = scope("thermal_saturation_return")
    require({"polar_select", "thermal_reached_fixed", "thermal_retention_period", "thermal_labels_fixed",
             "thermal_no_label_copy", "thermal_diagonal_closed", "thermal_single_growth", "thermal_cold_cofinal",
             "thermal_cold_reached", "thermal_count_split", "thermal_reached_count",
             "thermal_cold_count", "thermal_survival", "hs_member_rule"} <= joint and
            "polar_closed" not in joint, "Recover saturation and cold suppression from the same datum")
    require({SATURATION, NS + "polar_closed", NS + "polar_recover"} <=
            lock.closure(data, SATURATION_MODEL), "Realize both closures in the constructed model")


def pool_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("PoolReports") == {"Exists", "And", "IntrinsicSum", "am_mul"},
            "Pool reports must use just the total and the common density")
    require({"WeightedStep", "ShellRow", "ShellWeight", "Amplitude", "StepLoss", "rpow_at"} <=
            direct("CutReadings") and direct("MeasuredCut") == {"Exists", "CutReadings"} and
            not {"PoolReports", "PoolComparison", "PoolGain"} & scope("MeasuredCut"),
            "Measure the three endpoints before reporting")
    source = scope("thermal_adjacent_weights")
    require({"thermal_interval_family", "thermal_adjacent_rise", "thermal_adjacent_positive",
             "thermal_amp_mul", "thermal_weight_end", "thermal_step_loss"} <= source and
            not {"PoolReports", "PoolGain", "thermal_pooled_masses"} & source,
            "Derive both inequalities from the shared amplitude")
    rule = scope("thermal_pool_forced")
    require({"PoolReports", "thermal_pool_total", "thermal_pool_fixed", "am_cancel"} <= rule and
            not {"PoolGain", "thermal_pool_gain", "MeasuredCut", "thermal_adjacent_weights"} & rule,
            "Prove uniqueness independently of entropy")
    gain = scope("thermal_pool_gain")
    require({"thermal_pool_products", "thermal_pool_refine", "thermal_cell_product",
             "thermal_pool_half", "thermal_bisect_shell", "thermal_band_overlap"} <= gain and
            not {"PoolReports", "MeasuredCut", "thermal_adjacent_weights", "thermal_interval_family"} & gain,
            "Use both product identities and measured bisection")
    report = scope("thermal_pool_comparison")
    require({"thermal_pooled_masses", "thermal_pool_forced", "thermal_pool_fractions",
             "thermal_pool_ratio", "thermal_pool_tie", "thermal_pool_gain"} <= report and
            not {"thermal_measured_pool", "thermal_adjacent_weights"} & report,
            "Normalize both reports by the common total")
    result = scope("thermal_pool_return")
    require({"polar_select", "hs_member_rule", "thermal_measured_pool", "MeasuredCut", "PoolComparison",
             "thermal_adjacent_weights", "thermal_pool_comparison", "count_add"} <= result and
            not {"polar_closed", "RetentionAfter", "TableLabels", "thermal_saturation_return"} & result,
            "Return the measured comparison from the unchanged datum")
    require({POOL, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, POOL_MODEL),
            "Instantiate the strict comparison on a closed solution")


def passage_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("CutMoment") == {"Exists", "And", "am_mul", "IntrinsicSum"} and
            direct("SpreadMean") == {"Exists", "And", "ro_positive", "IntrinsicSum", "CutMoment"},
            "Use the two measured fractions without a blank test")
    fixed = scope("thermal_cut_at")
    require({"thermal_factor_label", "thermal_step_at_diagonal", "thermal_amplitude_at_diagonal",
             "hs_real_cube", "thermal_density_same", "CutReadings"} <= fixed and
            not {"SpreadMean", "PoolComparison", "RadiusPeak"} & fixed,
            "Keep both endpoints on the specified diagonals")
    shifts = scope("thermal_moment_change")
    require({"thermal_moment_identifies", "thermal_moment_reduce", "az_difference"} <= shifts and
            not {"PoolReports", "MixedReadings", "RetentionAfter"} & shifts,
            "Derive the change at fixed total before choosing a report")
    mixed = scope("thermal_mixed_readings")
    require({"thermal_mixed_reciprocals", "thermal_moment_exists", "thermal_moment_reduce",
             "radial_inverse", "az_expand"} <= mixed and
            not {"PoolComparison", "CutAt", "SpreadMean", "SingleBlank", "RadiusPeak"} & mixed,
            "Obtain incompatibility directly from the reciprocal identity")
    family = scope("thermal_observed_family")
    require({"thermal_measured_pool", "thermal_cut_factor", "thermal_cut_at", "thermal_endpoint_moments",
             "thermal_moment_change", "thermal_mixed_readings"} <= family and
            not {"RadiusPeak", "SingleBlank", "RetentionAfter"} & family,
            "Measure all ordered triples independently of retention")
    steps = scope("thermal_retention_adjacent")
    require({"thermal_retention_cases", "thermal_retention_map", "thermal_retention_keep"} <= steps and
            not {"RadiusPeak", "SingleBlank", "SpreadMean", "thermal_retained_peak", "polar_select"} & steps,
            "Compare iterations without assuming an attained peak")
    window = scope("thermal_blank_passage")
    require({"thermal_peak_window", "thermal_blank_stage", "thermal_spread_mean",
             "thermal_spread_skipped", "thermal_skipped_blank", "thermal_retention_adjacent",
             "thermal_blank_shell", "thermal_moment_identifies"} <= window and
            not {"ObservedCut", "EndpointMoments", "PoolComparison", "thermal_blank_counts"} & window,
            "Classify missing single blanks without the interval masses")
    counts = scope("thermal_blank_counts")
    require({"thermal_blank_ratios", "thermal_blank_stage", "thermal_twice", "thermal_add_lt"} <= counts and
            not {"ObservedCut", "EndpointMoments", "SpreadMean", "thermal_blank_passage"} & counts,
            "Determine the count before evaluating the measured cut")
    stage = scope("thermal_contact_cut")
    require({"thermal_blank_counts", "thermal_retained_peak", "thermal_observed_family",
             "thermal_blank_passage", "thermal_retention_keep", "ContactCut"} <= stage and
            not {"thermal_pool_return", "thermal_blank_return", "polar_closed"} & stage,
            "Realize the spread mean on the observed masses")
    require({"polar_select", "hs_member_rule", "thermal_contact_cut", "thermal_observed_family",
             "thermal_retention_exists"} <= scope("thermal_passage_return") and
            "polar_closed" not in scope("thermal_passage_return"),
            "Return the entire passage from the locked datum")
    require({PASSAGE, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, PASSAGE_MODEL),
            "Construct a first-stage witness of the passage")


def feedback_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    for pred in ["CommonLabelReturn", "DirectionalEntryReturn"]:
        require(direct(pred) == {"A", "ActiveLink", "And", "Iff", "Exists"},
                "Only directions and links in the label tests")
    forbidden = {"polar_select", "polar_recover", "rax_solution", "ap_value",
                 "am_mul", "rw_marked", "ac_compact", "ac_partner", "SameViews"}
    common = scope("thermal_shared_origin")
    require({"thermal_shared_symmetry", "thermal_link_at_common", "thermal_shared_collapse"} <= common
            and not forbidden & common, "Derive the blank from a single split before selection")
    flexible = scope("thermal_direction_origin")
    require({"thermal_direction_cancel", "thermal_link_at_common", "thermal_common_contact",
             "projection_flip", "projection_rename"} <= flexible and
            not (forbidden | {"thermal_shared_origin", "bare_symmetric"}) & flexible,
            "Allow a different common label on each return")
    require({"thermal_shared_entries", "thermal_shared_at"} <= direct("thermal_shared_iff") and
            {"thermal_direction_origin", "thermal_common_iff", "thermal_shared_at"} <=
            direct("thermal_direction_iff") and
            not {"polar_select", "am_mul", "rax_solution"} &
            (scope("thermal_shared_iff") | scope("thermal_direction_iff")),
            "Both equivalent presentations must precede geometry")
    require({"thermal_direction_origin", "ActiveLink", "DirectionalEntryReturn"}
            <= direct("thermal_common_static")
            and {"thermal_common_static", "thermal_direction_iff", "thermal_link_at_common"}
            <= direct("thermal_moving_iff")
            and {"thermal_moving_iff", "thermal_direction_iff"} <= direct("thermal_moving_split")
            and not {"polar_select", "rax_solution", "am_mul", "thermal_label_readback",
                     "thermal_direction_boundary", "SameViews", "ReadThrough", "polar_closed"}
            & scope("thermal_moving_split"),
            "Recover the blank from a change of row before the local reading or the tables")
    require({"ActiveLink", "A"} <= direct("thermal_split_generator")
            and not {"Origin", "DirectionalEntryReturn", "thermal_direction_iff"}
            & scope("thermal_split_generator")
            and {"thermal_split_generator", "thermal_direction_iff", "Agree"}
            <= direct("thermal_local_split")
            and {"thermal_local_split", "thermal_direction_iff", "A"} <= direct("thermal_outside_entry")
            and not {"polar_select", "rax_solution", "am_mul", "thermal_label_readback",
                     "thermal_direction_boundary", "SameViews", "ReadThrough", "polar_closed"}
            & scope("thermal_outside_entry"),
            "Recover a directional split before the second equation or any selected tables")
    boundary = scope("thermal_direction_boundary")
    require({"DirectionalEntryReturn", "SameViews", "ReadThrough", "views_row", "Origin"} <= boundary
            and not {"thermal_direction_origin", "polar_select", "am_mul"} & boundary,
            "Test the loss of the proper direction independently")
    require({"thermal_direction_iff", "polar_select", "thermal_label_readback"} <=
            direct("thermal_direction_select"), "Use the recovered first return for selection")
    skew = scope("thermal_feedback_skew")
    require({"thermal_feedback_inverse", "thermal_skew_center", "repeat_center", "repeat_modulus",
             "hs_adjoint", "cube_adjoint", "thermal_contact_one"} <= skew and
            not {"thermal_label_cycle", "thermal_coupled_stages", "RetentionAfter",
                 "CommonLabelReturn", "DirectionalEntryReturn", "polar_select"} & skew,
            "Test skew pairing before choosing a contact or stage")
    cycle = scope("thermal_label_cycle")
    require({"thermal_contact_step", "thermal_retention_example", "thermal_contact_cell",
             "thermal_label_readback", "thermal_common_iff"} <= cycle and
            not {"thermal_feedback_skew", "thermal_coupled_stages", "EntropyBand"} & cycle,
            "The actual peak and nearest contact must realize the split")
    stages = scope("thermal_feedback_stages")
    require({"thermal_coupled_stages", "thermal_contact_memory", "thermal_labels_fixed", "ac_level",
             "thermal_coupled_growth"} <= stages and
            not {"thermal_label_cycle", "thermal_feedback_skew", "polar_closed"} & stages,
            "Distinguish the two stages by the crossed contacts")
    require({"thermal_shared_iff", "thermal_direction_select", "thermal_direction_iff",
             "thermal_feedback_skew", "thermal_feedback_stages", "thermal_label_cycle", "hs_member_rule"}
            <= direct("thermal_feedback_return") and
            "polar_closed" not in scope("thermal_feedback_return"),
            "Record the two-cycle and the separating test on the same tables")
    require({FEEDBACK, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, FEEDBACK_MODEL),
            "Instantiate the paired and crossed observations on the closed solution")


def order_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("RetainedObservation") == {
        "And", "Exists", "SameRow", "RetentionAfter", "RadiusPeak", "NearestContact",
        "CoupledModes", "am_mul", "IntrinsicSum"}, "Record one observation without ordering it")
    raw = scope("thermal_contact_precedence")
    require({"thermal_stage_extension", "thermal_retention_add", "thermal_retention_unique",
             "thermal_observed_extrema", "thermal_contact_order", "thermal_nearest_contact"} <= raw
            and not {"CoupledModes", "EntropyBand", "RetainedObservation", "thermal_cross_order",
                     "thermal_observation_order", "PeakRatio"} & raw,
            "Test the later contact before thermal fitting")
    cross = scope("thermal_cross_order")
    require({"thermal_cross_cube", "thermal_cross_recip", "thermal_cross_scale",
             "thermal_cross_positive", "thermal_cross_smaller", "hs_cube_product", "ac_level"} <= cross
            and not {"RetainedObservation", "RetentionAfter", "thermal_contact_precedence",
                     "EntropyBand", "PeakRatio"} & cross,
            "Read the signed crossing without assuming a sequence of collections")
    require({"thermal_retained_contact", "thermal_coupled_at"} <= direct("thermal_observation_exists")
            and {"thermal_observed_extrema", "thermal_coupled_band", "thermal_coupled_complement"}
            <= direct("thermal_observation_read"), "Realize observations and derive their intervals")
    order = scope("thermal_observation_order")
    require({"thermal_observation_growth", "thermal_observation_tie", "thermal_coupled_unique",
             "thermal_stage_extension", "thermal_coupled_growth", "thermal_entropy_overlap"} <= order
            and not {"thermal_cross_order", "thermal_contact_precedence"} & order,
            "Determine the thermal order independently of the crossing")
    require({"thermal_observation_order", "thermal_contact_precedence", "thermal_cross_order",
             "thermal_contact_cell", "ac_total"} <= direct("thermal_order_comparison"),
            "Compare the independent order tests on actual cells")
    require({"thermal_direction_iff", "thermal_direction_select", "thermal_observation_exists",
             "thermal_order_comparison", "hs_member_rule"} <= direct("thermal_order_return")
            and "polar_closed" not in scope("thermal_order_return"),
            "Derive order and record the conclusion from the locked return")
    require({ORDER, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, ORDER_MODEL),
            "Observe two distinct counts on one solution")


def successor_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("SingleBlank") == {"And", "Exists", "SameRow", "BlankOn"}
            and not {"RadiusPeak", "RetainedRows", "RetentionAfter"} & scope("SingleBlank"),
            "Read the shell before identifying a peak")
    peak = scope("thermal_single_peak_iff")
    require({"thermal_single_peak", "thermal_peak_single", "thermal_no_lower_contact",
             "thermal_inverse_contact", "thermal_frame_split", "thermal_frame_offset",
             "thermal_contact_floor"} <= peak and not {"RetainedRows", "RetentionAfter",
             "RetainedObservation", "CoupledModes", "EntropyBand"} & peak,
            "Recover an arbitrary peak by splitting the shell in the frame")
    step = scope("thermal_blank_successor")
    require({"thermal_single_restrict", "thermal_single_read", "thermal_single_unique",
             "thermal_inverse_cube", "thermal_matched_row", "thermal_blank_minimum",
             "thermal_contact_step", "thermal_retained_peak"} <= step,
            "Test both diagonal reports and every subset of the full output")
    local = step | scope("thermal_predecessor_test") | scope("thermal_single_first")
    require({"thermal_single_domain", "thermal_single_equation", "thermal_below_unit_cell"} <= local
            and not {"RetentionAfter", "RetainedObservation", "CoupledModes", "EntropyBand",
                     "thermal_stage_extension", "thermal_single_count"} & local,
            "Derive the local update and predecessor test before counting observations")
    require({"thermal_sixth_increase"} <= scope("thermal_previous_unique")
            and {"thermal_single_equation", "thermal_single_domain"} <= scope("thermal_predecessor_test"),
            "Test existence and uniqueness of a previous reading separately")
    ratio = scope("thermal_ratio_adjacent")
    require({"thermal_observation_single", "thermal_single_adjacent", "thermal_single_equation",
             "thermal_single_count", "thermal_stage_extension", "thermal_retention_unique"} <= ratio
            and not {"thermal_entropy_adjacent", "thermal_count_room"} & ratio,
            "Read an immediate successor from the ratios independently of interval gaps")
    interval = scope("thermal_entropy_adjacent")
    require({"thermal_count_room", "thermal_observation_exists", "thermal_observation_order"} <= interval
            and not {"thermal_blank_successor", "thermal_ratio_adjacent", "SingleBlank"} & interval,
            "Read adjacency from actual intervening intervals without a shell update")
    require({"thermal_single_peak_iff", "thermal_blank_successor", "thermal_single_equation",
             "thermal_predecessor_test", "thermal_previous_unique", "thermal_single_first",
             "thermal_ratio_adjacent", "thermal_entropy_adjacent", "polar_select", "hs_member_rule"}
            <= direct("thermal_successor_return") and "polar_closed" not in scope("thermal_successor_return"),
            "Return both successor tests from the locked datum")
    require({SUCCESSOR, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, SUCCESSOR_MODEL),
            "Realize both reports and two actual observations in one solution")


def cell_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("LabelMate") == {"And", "Or", "Exists"}
            and direct("CellOutputs") == {"And", "Or", "Exists", "MatchedRows"}
            and direct("PairedOutputs") == {"And", "Or", "Exists", "MatchedRows"}
            and direct("OutputAfter") == {"SameRow", "IntrinsicSum", "CellOutputs"},
            "Define tests and iteration without retaining the inputs")
    mate = scope("thermal_mate_preserve") | scope("thermal_mate_unique") | scope("thermal_mate_raw")
    require({"thermal_mate_twice", "thermal_mate_total", "thermal_mate_forced",
             "thermal_mate_single", "thermal_mate_contact", "thermal_mate_pole",
             "shell_unit", "repeat_label", "repeat_inverse", "repeat_emit", "ac_level"} <= mate
            and not {"OutputAfter", "RetentionAfter", "RetainedRows", "SingleBlank", "RadiusPeak"} & mate,
            "Recover all label rows before observing any history")
    keep = scope("thermal_output_keep")
    require({"thermal_output_seed", "thermal_output_frame", "frame_complete",
             "thermal_matched_row", "thermal_output_map", "OutputAfter"} <= keep
            and not {"RadiusPeak", "LabelMate", "RetainedRows", "RetentionAfter"} & keep,
            "Derive inclusion from the transverse cell and monotonicity alone")
    new = scope("thermal_output_new_test")
    require({"thermal_output_keep", "thermal_output_peak", "thermal_output_maximum",
             "thermal_paired_cells", "thermal_radius_step", "thermal_mate_single",
             "thermal_mate_total"} <= new
            and not {"RetainedRows", "RetentionAfter", "EntropyBand", "RetainedObservation"} & new,
            "Find a new test without using the earlier retention construction")
    replay = scope("thermal_output_readback")
    require({"thermal_output_after", "thermal_output_sheet", "thermal_output_independent",
             "thermal_remove_empty", "thermal_initial_sheet", "thermal_output_contact",
             "thermal_output_history", "thermal_retention_unique"} <= replay
            and not {"thermal_output_peak", "SingleBlank", "EntropyBand"} & replay,
            "Compare the two histories before measuring any thermodynamic quantities")
    require({"thermal_output_history", "thermal_single_without_empty", "thermal_ratio_adjacent",
             "thermal_observation_growth", "thermal_observation_exists"} <= direct("thermal_output_observed"),
            "Recover both observations on the actual output collections")
    require({"thermal_output_frame", "thermal_output_seed", "thermal_output_after",
             "thermal_output_readback", "thermal_output_new_test", "thermal_output_observed",
             "thermal_mate_unique", "thermal_mate_raw", "thermal_mate_recover", "thermal_mate_preserve",
             "polar_select", "hs_member_rule"} <= direct("thermal_cell_return")
            and "polar_closed" not in scope("thermal_cell_return"),
            "Return reproductive growth from the locked input")
    require({CELL, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, CELL_MODEL),
            "Realize the transverse and missing blank cases")


def partition_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    sample = scope("thermal_partition_sample")
    require({"thermal_mode_record", "thermal_mass_radii", "thermal_cut_finite",
             "ShellTotal", "ModeReading", "ModeGeometry"} <= sample
            and not {"thermal_joint_endpoints", "thermal_partition_product", "thermal_partition_secant"} & sample,
            "Obtain both a measured total and the two radii independently of the change law")
    prod = scope("thermal_partition_product")
    require("thermal_geometry_read" in prod and not {"ShellTotal", "ModeReading", "EntropyBand",
            "thermal_joint_endpoints", "thermal_partition_sample", "thermal_variation"} & prod,
            "Recover the raw product from the two geometries before comparing totals")
    require("thermal_change_parts" in direct("thermal_partition_secant")
            and "thermal_variation" in direct("thermal_partition_capacity")
            and not {"thermal_partition_capacity", "thermal_variation"} & scope("thermal_partition_secant")
            and not {"thermal_partition_secant", "thermal_partition_width"} & scope("thermal_partition_capacity"),
            "Read energy endpoints and heat capacity independently")
    require({"thermal_joint_endpoints", "thermal_partition_product", "thermal_partition_quotient",
             "thermal_partition_secant", "thermal_partition_width", "thermal_partition_capacity"}
            <= direct("thermal_partition_joint"), "Use one quotient for both endpoint responses and the width")
    require({"thermal_partition_sample", "thermal_partition_joint", "polar_select", "hs_member_rule"}
            <= direct("thermal_partition_return") and "polar_closed" not in scope("thermal_partition_return"),
            "Return the measured partition law from the locked input")
    require({PARTITION, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, PARTITION_MODEL),
            "Realize the two measured totals at distinct temperatures")


def exchange_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"thermal_observation_read", "thermal_contact_fit", "thermal_coupled_complement",
             "thermal_mass_radii", "thermal_cut_finite", "thermal_geometry_read"}
            <= direct("thermal_observation_totals")
            and not {"thermal_partition_joint", "thermal_output_history", "thermal_channel_gain"}
            & scope("thermal_observation_totals"),
            "Measure both totals on the given observation before comparing energies")
    require("thermal_partition_joint" in direct("thermal_channel_gain")
            and not {"RetainedObservation", "CellOutputs", "OutputAfter"} & scope("thermal_channel_gain")
            and not {"ShellTotal", "ModeGeometry", "thermal_partition_joint", "RetainedObservation"}
            & scope("thermal_channel_balance"),
            "Separate one channel and the cancellation of the two changes")
    require({"thermal_observation_totals", "thermal_observation_growth", "thermal_ratio_exchange",
             "thermal_channel_gain", "thermal_channel_balance"} <= direct("thermal_measured_exchange")
            and "OutputAfter" not in scope("thermal_measured_exchange"),
            "Identify the common temperature step and order the two capacities")
    require({"thermal_output_after", "thermal_output_observed", "thermal_measured_exchange",
             "polar_select", "hs_member_rule"} <= direct("thermal_exchange_return")
            and "polar_closed" not in scope("thermal_exchange_return"),
            "Return the measured energy change on the cell sequence")
    require({EXCHANGE, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, EXCHANGE_MODEL),
            "Realize the opposed changes on one closed solution")


def paired_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"PairedOutputs", "IntrinsicSum", "SameRow"} <= direct("PairedAfter")
            and not {"Origin", "RetainedRows", "CellOutputs"} & direct("PairedAfter")
            and not {"CellOutputs", "OutputAfter", "RetentionAfter", "RetainedRows",
                     "LabelMate", "ReachedRows", "SingleBlank"} & scope("PairedAfter"),
            "Iterate just the two tables from the unit")
    require({"sixth_pair", "sixth_cube", "sixth_norm"} <= direct("thermal_pair_shift")
            and {"thermal_pair_shift", "thermal_pair_third", "cube_adjoint", "hs_cube_product"}
            <= direct("thermal_pair_inputs")
            and {"thermal_frame_split", "thermal_contact_one"} <= direct("thermal_pair_interpolate")
            and {"thermal_pair_sphere", "thermal_pair_window", "thermal_radius_step"}
            <= direct("thermal_pair_shells"),
            "Obtain both inverse shifts and realize them on the matched spheres")
    require({"thermal_pair_inputs", "thermal_pair_interpolate", "thermal_pair_shells", "thermal_pair_unit"}
            <= direct("thermal_pair_blank")
            and not {"CellOutputs", "RetainedRows", "RetentionAfter", "OutputAfter", "ReachedRows",
                     "thermal_output_seed", "thermal_contact_cell", "thermal_mate_read"}
            & scope("thermal_pair_blank"),
            "Produce the blank through the compact cell alone")
    require({"thermal_pair_unit", "thermal_pair_map"} <= direct("thermal_pair_keep")
            and {"thermal_pair_keep", "thermal_pair_maximum", "thermal_output_peak", "thermal_mate_single"}
            <= direct("thermal_pair_new_test")
            and not {"RetentionAfter", "RetainedRows", "OutputAfter", "ReachedRows"}
            & scope("thermal_pair_new_test"),
            "Keep the old answers and gain a new one before comparing histories")
    require({"thermal_pair_blank", "thermal_reached_least", "thermal_reached_fixed",
             "thermal_pair_unit", "thermal_pair_map"} <= direct("thermal_pair_least")
            and {"thermal_pair_history", "thermal_pair_blank", "thermal_output_history"}
            <= direct("thermal_pair_union")
            and {"thermal_pair_blank", "thermal_output_independent"} <= direct("thermal_pair_agree")
            and {"thermal_pair_history", "thermal_output_observed", "thermal_single_without_empty"}
            <= direct("thermal_pair_observed"),
            "Identify the least collection and the thermal observations")
    require({"polar_select", "hs_member_rule", "thermal_pair_agree", "thermal_pair_least",
             "thermal_pair_union", "thermal_pair_observed", "thermal_pair_new_test", "thermal_pair_after"}
            <= direct("thermal_paired_return") and "polar_closed" not in scope("thermal_paired_return")
            and {PAIRED, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, PAIRED_MODEL),
            "Recover the paired sequence from the locked input")


def precision_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"thermal_response", "thermal_cut_finite", "thermal_mass_radii", "thermal_geometry_read"}
            <= direct("thermal_energy_deficit")
            and not {"RetainedObservation", "RetentionAfter", "thermal_measured_exchange"}
            & scope("thermal_energy_deficit"),
            "Measure the energy deficit directly on a shell")
    require({"thermal_observation_read", "thermal_retained_count", "thermal_energy_deficit",
             "thermal_contact_fit", "thermal_coupled_at"} <= direct("thermal_observation_energy")
            and not {"thermal_cold_cofinal", "PairedAfter", "OutputAfter"} & scope("thermal_observation_energy"),
            "Control the contact energy by the actual count")
    require({"polar_select", "hs_member_rule", "thermal_observation_exists", "thermal_observation_energy"}
            <= direct("thermal_energy_precision") and "polar_closed" not in scope("thermal_energy_precision")
            and {PRECISION, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, PRECISION_MODEL),
            "Realize the energy estimate without a limit premise")


def gains_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"RetainedObservation", "ModeGeometry", "am_mul", "IntrinsicSum"}
            <= direct("ContactEnergyAt") and not
            {"ro_less", "rc_count", "ColdVanishes", "RadialLe", "InsideRadii"} & direct("ContactEnergyAt"),
            "Read the energy before testing any tolerance")
    require({"thermal_contact_energy_same", "thermal_observation_energy", "thermal_retention_cases"}
            <= direct("thermal_energy_stage")
            and not {"thermal_cold_cofinal", "thermal_energy_threshold"} & scope("thermal_energy_stage"),
            "Derive both sides of the energy comparison from one observation")
    require({"thermal_add_lt", "count_add", "thermal_le_scale"} <= direct("thermal_energy_threshold")
            and "thermal_energy_threshold" in direct("thermal_energy_gain")
            and not {"thermal_cold_cofinal", "thermal_pass_unique", "thermal_energy_precision"}
            & scope("thermal_energy_gain"), "Recover a count from a single successful measurement")
    require({"polar_select", "thermal_energy_stage", "thermal_energy_threshold", "thermal_energy_gain",
             "thermal_contact_energy_exists", "thermal_cold_count", "thermal_cold_cofinal", "hs_member_rule"}
            <= direct("thermal_gains_return") and "polar_closed" not in scope("thermal_gains_return")
            and {GAINS, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, GAINS_MODEL),
            "Compare the count, energy and cold tests on the selected solution")


def period_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require("PairedOutputs" in direct("PairPass")
            and {"ap_value", "ro_less"} <= direct("InsideRadii")
            and not {"CellOutputs", "OutputAfter", "RetainedRows", "RetentionAfter", "ReachedRows",
                     "InsideRadii", "RadiusPeak", "SingleBlank", "rc_count"} & scope("PairPass"),
            "No retention or radius comparison in the definition of passage")
    require({"thermal_partner_cover", "thermal_partner_repeat"} <= direct("thermal_partner_transport")
            and {"thermal_pair_interpolate", "rm_cauchy"} <= direct("thermal_partner_repeat")
            and {"thermal_trace_shift", "thermal_trace_window", "thermal_pair_sphere",
                 "thermal_pair_interpolate"} <= direct("thermal_trace_output"),
            "Realize the partner cells on the matched spheres")
    require({"thermal_turn_orientation", "thermal_turn_square"} <= direct("thermal_turn_root")
            and {"thermal_turn_fourth", "thermal_turn_factor"} <= direct("thermal_turn_large")
            and {"thermal_turn_norm", "thermal_turn_lower", "thermal_turn_upper"}
            <= direct("thermal_turn_small")
            and {"thermal_pass_cube", "thermal_turn_root", "thermal_inside_root", "thermal_turn_small",
                 "thermal_turn_large", "thermal_inside_emit", "thermal_partner_transport"}
            <= direct("thermal_compact_again"),
            "Reproduce the compact cell through both trace cases")
    require({"thermal_inside_count", "thermal_inside_product", "thermal_trace_output"}
            <= direct("thermal_inside_emit")
            and {"thermal_inside_product", "norm_cube", "rm_cauchy"} <= direct("thermal_inside_root")
            and {"thermal_pass_compare", "thermal_pass_radii", "thermal_pair_map"}
            <= direct("thermal_pass_period")
            and {"thermal_compact_again", "thermal_partner_transport"} <= direct("thermal_pass_compare")
            and not {"thermal_retention_period", "RetainedRows", "RetentionAfter", "ReachedRows",
                     "thermal_cold_cofinal", "thermal_retention_cofinal", "thermal_energy_gain",
                     "thermal_pair_least", "thermal_pass_unique", "RadiusPeak", "SingleBlank"}
            & scope("thermal_pass_period"),
            "Exclude cycles without retaining rows, a peak or scalar cofinality")
    require({"thermal_trace_output", "thermal_inside_diagonal"} <= direct("thermal_large_supply")
            and {"thermal_large_supply", "thermal_pair_map"} <= direct("thermal_pass_greatest")
            and {"thermal_pass_order", "thermal_pass_greatest", "thermal_pair_least",
                 "thermal_retention_cofinal"} <= direct("thermal_pass_unique")
            and "ContactEnergyAt" not in scope("thermal_pass_unique"),
            "Prove the greatest return and both directions of the uniqueness criterion")
    require({"thermal_pair_unit", "thermal_pair_map", "thermal_pair_least"}
            <= direct("thermal_pass_past")
            and {"thermal_pass_past", "thermal_pass_predecessor", "thermal_cold_reached"}
            <= direct("thermal_pass_cold"),
            "Test predecessor families separately from the energy estimates")
    require({"polar_select", "hs_member_rule", "thermal_pass_period", "thermal_pass_unique",
             "thermal_pass_cold", "thermal_pass_split", "thermal_energy_gain", "thermal_energy_stage",
             "thermal_pass_greatest", "thermal_cold_cofinal"} <= direct("thermal_period_return")
            and "polar_closed" not in scope("thermal_period_return")
            and {PERIOD, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, PERIOD_MODEL),
            "Join the return, energy and precision results under the original binders")


def census_boundary(data):
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("ShellProjection") == {"Exists", "And", "ap_value"}
            and direct("ShellReports") == {"And", "rc_count", "ShellProjection"}
            and direct("ProjectionIndex") == {"Exists", "And", "am_mul", "IntrinsicSum"}
            and {"ShellProjection", "ShellReports", "ProjectionIndex", "rc_count", "ro_less"}
            <= direct("ProjectionCensus")
            and not {"BandCell", "ShellRow", "ShellWeight", "ProjectionTotals",
                     "StepLoss", "thermal_index_same", "thermal_census_shape"} & scope("ProjectionCensus"),
            "Start the census at actual projection readings without a formula for the count")
    require({"rm_cauchy", "ap_formula", "ap_coordinates"} <= direct("thermal_projection_iff")
            and {"thermal_projection_iff", "roc_gap"} <= direct("thermal_projection_count")
            and {"thermal_index_below", "thermal_index_same", "count_remainder", "band_cell_iff",
                 "thermal_projection_count"} <= direct("thermal_projection_grid")
            and {"thermal_index_cut", "thermal_index_move", "thermal_projection_grid"}
            <= direct("thermal_census_shape")
            and not {"DistinctAxis", "grid_size_laws", "ShellWeight", "StepLoss",
                     "thermal_retained_peak", "thermal_curve_step"} & scope("thermal_census_shape"),
            "Prove exactly which reports occur and index their pairs up to row agreement")
    require({"thermal_projection_iff", "thermal_le_scale", "PartnerProjection"}
            <= direct("thermal_projection_transfer")
            and {"thermal_projection_transfer", "thermal_pair_sphere", "thermal_labels_fixed",
                 "ac_total", "RetainedRows"} <= direct("thermal_census_cells")
            and {"thermal_census_cells", "thermal_census_collision"} <= direct("thermal_census_return")
            and {"thermal_projection_diagonal", "am_cancel", "ap_unique"}
            <= direct("thermal_census_collision")
            and not {"ProjectionIndex", "ProjectionCensus", "thermal_census_peak", "PeakRatio"}
            & scope("thermal_census_cells"),
            "Realize both slots on the actual partner sphere independently of enumeration")
    require({"thermal_retained_peak", "thermal_contact_fit", "thermal_census_shape",
             "hs_real_cube", "aq_quad"} <= direct("thermal_census_peak")
            and {"thermal_census_peak", "thermal_retained_contact", "thermal_projection_grid",
                 "thermal_retention_exists", "polar_select", "hs_member_rule"} <= direct("thermal_census_return")
            and "polar_closed" not in scope("thermal_census_return")
            and {CENSUS, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, CENSUS_MODEL),
            "Compare the same count with cooling and the next retained peak")
    require({"thermal_curve_step", "thermal_curve_only", "thermal_side_shift", "thermal_report_shift",
             "thermal_weight_iff", "thermal_raw_equations"} <= direct("thermal_shell_step_counts")
            and {"thermal_curve_step", "thermal_curve_same", "thermal_curve_at"}
            <= direct("thermal_curve_unit")
            and {"thermal_census_separate", "thermal_shell_step_counts", "thermal_weight_end"}
            <= direct("thermal_census_unit")
            and not {"thermal_census_unit", "ShellWeight", "ProjectionCensus",
                     "thermal_shell_step_counts"} & scope("thermal_curve_unit")
            and not {"ProjectionCensus", "ProjectionTotals", "thermal_curve_unit",
                     "thermal_curve_same"} & scope("thermal_census_unit"),
            "Identify the unit spacing from each of the two shell tests independently of counting")
    require({"ProjectionCensus", "IntrinsicSum", "SameRow"} <= direct("ProjectionTotals")
            and not {"am_mul", "ShellWeight", "StepLoss", "thermal_census_shape",
                     "thermal_projection_grid"} & direct("ProjectionTotals")
            and {"thermal_census_shape", "thermal_shell_step_counts", "thermal_curve_at",
                 "thermal_raw_shell"} <= direct("thermal_census_prefix")
            and {"thermal_census_prefix", "thermal_projection_totals", "thermal_totals_move",
                 "thermal_totals_count", "thermal_raw_equations"} <= direct("thermal_census_endpoint")
            and not {"RetainedRows", "RadiusPeak", "PeakRatio", "thermal_retained_peak"}
            & scope("thermal_census_endpoint"),
            "Read cumulative counts without encoding their endpoint formula or using a history")
    require({"thermal_coupled_at", "thermal_entropy_displacement", "thermal_entropy_corrects"}
            <= direct("thermal_census_weight")
            and not {"ShellWeight", "ProjectionCensus", "thermal_shell_step_counts"}
            & (scope("thermal_entropy_displacement") | scope("thermal_entropy_corrects"))
            and "thermal_coupled_at" not in scope("thermal_shell_step_counts"),
            "Read the displacement from the four entropy factors independently of the count test")
    require({"polar_select", "hs_member_rule", "thermal_raw_pair", "thermal_curve_unit",
             "thermal_census_unit", "thermal_census_gap", "thermal_census_shifts",
             "thermal_census_endpoint", "thermal_shell_step_counts"} <= direct("thermal_census_weight")
            and "polar_closed" not in scope("thermal_census_weight")
            and {CENSUS_WEIGHT, NS + "polar_closed", NS + "polar_recover"}
            <= lock.closure(data, CENSUS_WEIGHT_MODEL),
            "Keep both calibrations, the nonintegral interval and the closed solution")


def span_boundary(data):
    """Separate the two geometric readings from enumeration and calibration."""
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require(direct("OrthogonalRead") == {"Exists", "And", "ap_value", "IntrinsicSum"}
            and direct("ProjectionSpan") == {"Exists", "And", "OrthogonalRead"}
            and direct("SpanReach") == {"SameRow", "ProjectionSpan"}
            and direct("SpanGrid") == {"SpanReach", "And", "Exists", "ProjectionSpan"}
            and {"ro_real_square", "ro_less", "RadialLe", "ProjectionSpan", "SameRow"}
            <= direct("UnitPartition")
            and not {"rc_count", "SpanReach", "SpanGrid", "ProjectionCensus", "PeakRatio",
                     "ShellWeight", "PeakReport", "ReportCode"}
            & (scope("UnitPartition") | scope("ProjectionSpan"))
            and not {"rc_count", "PeakRatio", "ProjectionCensus", "UnitPartition"}
            & scope("SpanGrid"),
            "Read the two spheres and test coverage without building in a grid or count")
    require({"ap_formula", "ap_add", "ap_linear", "ap_swap", "ap_coordinates"}
            <= direct("thermal_orthogonal_iff")
            and {"thermal_orthogonal_iff", "az_difference", "az_rotate"} <= direct("thermal_span_iff")
            and {"thermal_span_iff", "thermal_span_order", "rc_induct", "rc_succ"}
            <= direct("thermal_span_rank")
            and {"thermal_span_rank", "rc_cases", "am_cancel"} <= direct("thermal_span_return_iff")
            and {"thermal_span_scale", "thermal_span_rank", "thermal_span_iff"}
            <= direct("thermal_span_grid")
            and not {"thermal_unit_floor", "ProjectionCensus", "PeakRatio", "UnitPartition"}
            & scope("thermal_span_grid"),
            "Derive interval width and identify the reachable starts before enumeration")
    require({"thermal_unit_floor", "thermal_span_grid", "thermal_le_scale", "ro_dilate"}
            <= direct("thermal_span_cover")
            and {"thermal_floor_unique", "rc_induct"} <= direct("thermal_unit_floor")
            and {"thermal_span_move", "thermal_le_cancel", "UnitPartition", "SpanReach"}
            <= direct("thermal_span_forced")
            and {"thermal_span_forced", "thermal_grid_move"} <= direct("thermal_cover_unique")
            and not {"rc_count", "thermal_unit_floor", "thermal_span_rank",
                     "thermal_span_cover", "ProjectionCensus", "PeakRatio"} & scope("thermal_span_forced")
            and {"thermal_span_forced", "rc_induct"} <= direct("thermal_cover_advance")
            and {"thermal_cover_advance", "thermal_span_cover", "thermal_span_return_iff"}
            <= direct("thermal_cover_iff"),
            "Test an arbitrary cover and prove each generated start is forced before counting")
    require({"thermal_contact_fit", "thermal_span_iff", "ri_double", "am_cancel"}
            <= direct("thermal_span_fit")
            and not {"SpanGrid", "UnitPartition", "ProjectionCensus", "thermal_span_reports"}
            & scope("thermal_span_fit")
            and {"thermal_span_fit", "thermal_orthogonal_first", "thermal_cover_unique",
                 "thermal_cover_iff", "thermal_span_grid", "thermal_span_cover",
                 "thermal_census_shape", "thermal_coefficients", "polar_select", "hs_member_rule"}
            <= direct("thermal_span_return")
            and "polar_closed" not in scope("thermal_span_return")
            and {SPAN, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, SPAN_MODEL),
            "Recover both fitted ratios from the two extremal spans and realize both outcomes")
    require(direct("PeakReport") == {"Exists", "And", "PartnerProjection"}
            and {"SameRow", "ro_less", "rc_count"} <= direct("ReportCode")
            and not {"SpanGrid", "PeakRatio", "ShellProjection", "PeakReport", "UnitPartition"}
            & scope("ReportCode")
            and {"thermal_projection_transfer", "ap_unique", "am_cancel", "thermal_projection_diagonal"}
            <= direct("thermal_peak_report")
            and not {"ProjectionCensus", "SpanGrid", "ShellReports", "ReportCode",
                     "thermal_census_collision", "thermal_projection_tags", "UnitPartition"}
            & scope("thermal_peak_report"),
            "Determine peak admission on the full sphere independently of finite codes")
    require({"rc_induct", "thermal_divide", "thermal_projection_iff", "thermal_projection_count"}
            <= direct("thermal_projection_tags")
            and not {"PeakReport", "ProjectionCensus", "ReportCode", "SpanGrid", "PeakRatio"}
            & scope("thermal_projection_tags")
            and {"thermal_projection_tags", "ReportCode"} <= direct("thermal_peak_no_tags")
            and {"thermal_projection_count", "ReportCode"} <= direct("thermal_peak_grid_code")
            and not {"thermal_projection_tags", "thermal_peak_no_tags"} & scope("thermal_peak_grid_code"),
            "Separate the finite code from the obstruction for arbitrary encoders")
    require({"thermal_pair_sphere", "ag_distrib"} <= direct("thermal_span_sphere")
            and {"thermal_span_sphere", "thermal_span_cover", "thermal_span_return_iff", "count_mul"}
            <= direct("thermal_span_next_cover")
            and not {"RetentionAfter", "thermal_retained_contact", "thermal_census_peak"}
            & scope("thermal_span_next_cover")
            and {"thermal_span_next_cover", "thermal_span_grid", "thermal_span_fit",
                 "thermal_span_return_iff", "thermal_peak_grid_code", "thermal_peak_no_tags",
                 "thermal_peak_report", "thermal_retained_peak", "thermal_retention_radius",
                 "polar_select", "hs_member_rule"}
            <= direct("thermal_span_reports")
            and "polar_closed" not in scope("thermal_span_reports")
            and {REPORTS, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, REPORTS_MODEL),
            "Propagate the span return through an attained peak and construct a positive example")
    require({"thermal_span_forced", "thermal_span_move", "thermal_span_next"}
            <= direct("thermal_span_room")
            and not {"rc_count", "thermal_span_cover", "thermal_span_rank",
                     "PeakRatio", "RetentionAfter", "thermal_retained_contact"}
            & (scope("thermal_span_room") | scope("thermal_mixed_cut"))
            and {"thermal_span_room", "thermal_equal_cover"} <= direct("thermal_dual_cover")
            and {"thermal_span_iff"} <= direct("thermal_mixed_cut")
            and not {"thermal_span_room", "UnitPartition"} & scope("thermal_mixed_cut"),
            "Compare the two orders and force agreement for separate covers before using a history")
    require({"thermal_span_sphere", "am_compose", "am_cancel"} <= direct("thermal_span_contact")
            and {"thermal_retained_count", "thermal_retention_unique", "thermal_peak_agreement",
                 "thermal_count_before", "thermal_retention_example"} <= direct("thermal_span_first")
            and not {"UnitPartition", "thermal_span_fit", "PeakRatio"}
            & (scope("thermal_span_contact") | scope("thermal_span_first"))
            and {"polar_select", "hs_member_rule", "thermal_dual_cover", "thermal_span_cover",
                 "thermal_span_sphere", "thermal_span_first", "thermal_span_fit", "thermal_mixed_cut",
                 "thermal_retained_contact", "thermal_span_contact", "thermal_retention_exists"}
            <= direct("thermal_dual_partition")
            and "polar_closed" not in scope("thermal_dual_partition")
            and {DUAL_PARTITION, NS + "polar_closed", NS + "polar_recover"}
            <= lock.closure(data, DUAL_PARTITION_MODEL),
            "Identify the contact sphere and the unique stage from independently attained readings")


def resolution_boundary(data):
    """Check both directions of the count, scale and composition comparisons."""
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"UnitPartition", "SpanGrid", "ProjectionCensus", "ShellProjection", "IntrinsicSum"}
            <= direct("PartitionTally")
            and {"thermal_span_cover", "thermal_span_grid", "thermal_span_sphere", "ProjectionTotals"}
            <= direct("thermal_tally_iff")
            and not {"StepLoss", "ShellWeight", "WidthMatch", "ScaleAnchor", "thermal_census_prefix"}
            & scope("thermal_tally_iff"),
            "Each counted prefix must realize the actual partitions before measuring weight")
    require(all(direct(key) == {"Exists", "And", "am_mul", "IntrinsicSum"}
                for key in ("ScaleAnchor", "ScaleCommute", "ScaleRead"))
            and direct("TallyReading") == {"Exists", "And", "ScaleAnchor", "ScaleCommute"}
            and {"thermal_scale_anchor_cancel", "ag_distrib", "az_difference"}
            <= direct("thermal_scale_anchor_unique")
            and {"thermal_scale_commute_cancel", "am_congr"} <= direct("thermal_scale_commute_unique")
            and {"thermal_scale_commute_cancel", "StepLoss"} <= direct("thermal_scale_totals_unique")
            and {"thermal_loss_product", "thermal_step_loss"} <= direct("thermal_scale_commute")
            and all(not {"StepLoss", "WidthMatch", "ShellWeight", "rc_count", "thermal_raw_pair",
                         "ProjectionCensus", "thermal_census_shifts"} & scope(key)
                    for key in ("thermal_scale_anchor_unique", "thermal_scale_commute_unique",
                                "thermal_scale_read_unique", "TallyReading")),
            "Fix the two corrections and extend by both orders independently of the measured answer")
    require({"thermal_loss_product", "thermal_step", "thermal_census_prefix", "thermal_tally_iff"}
            <= direct("thermal_scaled_tally")
            and {"thermal_scaled_tally", "thermal_scale_unit", "thermal_census_prefix"}
            <= direct("thermal_scale_anchor_at")
            and {"thermal_scale_anchor_unique", "thermal_scale_commute_unique", "thermal_scale_commute"}
            <= direct("thermal_tally_reading")
            and {"thermal_scale_anchor_unique", "thermal_scale_totals_unique"}
            <= direct("thermal_tally_totals")
            and {"thermal_tally_reading", "thermal_weight_iff"} <= direct("thermal_tally_interval")
            and {"thermal_raw_pair", "thermal_census_shifts", "thermal_scale_anchor_at",
                 "thermal_tally_totals", "thermal_tally_reading", "thermal_tally_interval",
                 "thermal_projection_totals", "WidthMatch"} <= direct("thermal_tally_return"),
            "Connect the finite calibration to the independent width and quotient tests")
    require({"SpanReach", "ro_positive", "am_mul", "IntrinsicSum"} <= direct("PartitionRefinement")
            and not {"rc_count", "UnitPartition", "ProjectionCensus", "StepLoss", "ShellWeight",
                     "PartitionTally", "RefinedReading"} & scope("PartitionRefinement")
            and {"thermal_span_rank", "thermal_reassociate", "count_mul"} <= direct("thermal_lift_reach")
            and not {"UnitPartition", "thermal_lift_count", "thermal_lift_grid", "ProjectionCensus"}
            & scope("thermal_lift_reach")
            and {"thermal_span_cover", "thermal_span_sphere", "thermal_census_shape"}
            <= direct("thermal_lift_grid")
            and {"thermal_lift_reach", "thermal_lift_grid", "thermal_span_return_iff"}
            <= direct("thermal_refinement_iff")
            and {"thermal_refinement_iff", "thermal_lift_count", "thermal_lift_clear"}
            <= direct("thermal_refinement_exists"),
            "Derive integer scaling and the exact fraction domain from retaining boundaries")
    require({"PartitionTally", "ShellRow", "ScaleRead", "ap_value"} <= direct("RefinedReading")
            and not {"StepLoss", "ShellWeight", "WidthMatch", "PartitionRefinement", "ScaleCommute",
                     "TallyReading", "thermal_raw_pair"} & scope("RefinedReading")
            and {"thermal_scaled_tally", "thermal_scale_read_unique", "thermal_census_prefix"}
            <= direct("thermal_refined_sound")
            and {"thermal_refined_sound", "thermal_scaled_tally", "thermal_projection_totals"}
            <= direct("thermal_refined_iff")
            and {"thermal_refinement_iff", "thermal_refined_sound", "thermal_refined_iff",
                 "thermal_totals_count"} <= direct("thermal_resolution")
            and {"thermal_refined_sound", "thermal_refined_iff", "thermal_weight_iff"}
            <= direct("thermal_resolved_weight")
            and {"thermal_resolution", "thermal_subunit_noncount", "thermal_span_return_iff"}
            <= direct("thermal_resolution_half")
            and {"thermal_scale_anchor_at", "thermal_scale_anchor_unique", "thermal_refinement_exists",
                 "thermal_resolution", "thermal_resolution_half", "thermal_resolved_weight"}
            <= direct("thermal_resolution_return"),
            "Recover the same two readings at every resolution and allow independent endpoints")
    require({"thermal_count_multiple", "thermal_reassociate"} <= direct("thermal_lift_coprime")
            and {"thermal_lift_coprime", "thermal_span_rank", "thermal_subunit_noncount"}
            <= direct("thermal_lift_intersection")
            and {"thermal_lift_product", "thermal_lift_reach", "thermal_lift_coprime"}
            <= direct("thermal_lift_merge")
            and not {"thermal_retained_peak", "RadiusPeak", "ShellWeight", "RefinedReading",
                     "thermal_census_shape"} & (scope("thermal_lift_intersection") | scope("thermal_lift_merge"))
            and {"thermal_lift_intersection", "thermal_lift_grid", "thermal_lift_merge",
                 "thermal_retained_peak", "thermal_span_next_cover", "thermal_census_shape",
                 "thermal_step", "thermal_resolved_weight"} <= direct("thermal_merged_counts")
            and {"thermal_merged_counts", "thermal_retention_radius", "thermal_retained_count"}
            <= direct("thermal_merge_return"),
            "Check the least joint refinement independently before recovering the interval")
    require({"thermal_count_multiple", "thermal_span_rank"} <= direct("thermal_span_gap")
            and {"thermal_span_gap", "thermal_span_rank", "count_mul"} <= direct("thermal_span_adjacent")
            and not {"PeakRatio", "UnitPartition", "EntropyBand", "ProjectionCensus", "RetentionAfter",
                     "CoupledModes"} & scope("thermal_span_adjacent")
            and {"thermal_cell_iff", "thermal_geometry_read", "thermal_twice"} <= direct("thermal_mode_cuts")
            and {"thermal_mode_cuts", "thermal_cell_iff"} <= direct("thermal_four_cells")
            and {"thermal_channel_gap", "thermal_divide", "thermal_reassociate"} <= direct("thermal_four_ranks")
            and not {"SpanReach", "ProjectionCensus", "EntropyBand", "UnitPartition", "RetentionAfter"}
            & scope("thermal_four_ranks"),
            "Obtain the gap from measured modes independently of the grid and the entropy")
    require({"thermal_span_adjacent", "thermal_span_rank", "count_mul"} <= direct("thermal_four_test")
            and {"thermal_lift_grid", "thermal_span_return_iff", "thermal_census_shape", "aq_quad"}
            <= direct("thermal_four_grid")
            and {"thermal_retention_exists", "thermal_retained_contact", "thermal_coupled_at",
                 "thermal_four_cells", "thermal_four_ranks", "thermal_four_grid", "thermal_four_test",
                 "EntropyBand", "PeakRatio"} <= direct("thermal_four_return")
            and not {"thermal_scale_anchor_at", "thermal_resolution_return", "thermal_merge_return"}
            & scope("thermal_four_return"),
            "Check that two contact cuts force the whole measured partition for the four readings")
    for theorem, model in ((TALLY, TALLY_MODEL), (RESOLUTION, RESOLUTION_MODEL),
                           (MERGE, MERGE_MODEL), (FOUR, FOUR_MODEL)):
        require({"hs_member_rule", "polar_select"} <= {n.split(".")[-1] for n in data[theorem][3]}
                and NS + "polar_closed" not in lock.closure(data, theorem)
                and {theorem, NS + "polar_closed", NS + "polar_recover"} <= set(data[model][3]),
                "Start from the locked input and instantiate the same theorem on the closed model")


def window_boundary(data):
    """Recover the two fitted products from actual intervals in the same grid."""
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"ProjectionSpan", "SpanReach", "RadialLe", "rc_count", "am_mul"} <= direct("WindowRank")
            and {"RankRange", "RankPair", "WindowRank"} <= direct("WindowBox")
            and {"ProjectionIndex", "RankRange"} <= direct("RankPair")
            and not {"ModeReading", "ModeGeometry", "EntropyBand", "CoupledModes", "EmittedProduct",
                     "thermal_window_rank", "thermal_rectangle", "ProjectionCensus", "RetentionAfter"}
            & scope("WindowBox"), "Use only the measured steps and the index ranges")
    require({"thermal_span_rank", "thermal_span_iff", "roc_gap"} <= direct("thermal_window_rank")
            and {"count_remainder", "thermal_index_same", "thermal_index_below"} <= direct("thermal_rectangle")
            and {"thermal_range_unique", "thermal_rectangle", "thermal_index_move"} <= direct("thermal_range_pair")
            and {"thermal_range_pair", "aq_quad"} <= direct("thermal_window_join")
            and {"thermal_range_unique", "am_cancel"} <= direct("thermal_window_unique"),
            "Count the rectangular ranges and check the two quotients")
    require({"thermal_span_rank", "thermal_cell_iff", "roc_gap"} <= direct("thermal_window_cell")
            and {"thermal_window_cell", "thermal_window_scale", "thermal_window_rank"}
            <= direct("thermal_window_channel")
            and {"thermal_window_channel", "thermal_window_join", "thermal_window_rank"}
            <= direct("thermal_window_mode")
            and {"thermal_span_gap", "thermal_mode_cuts", "thermal_mass_radii", "thermal_window_mode",
                 "thermal_response"} <= direct("thermal_window_fit")
            and {"thermal_window_fit", "thermal_window_join", "thermal_window_unique"}
            <= direct("thermal_window_joint")
            and not {"ModeGeometry", "ModeReading", "EntropyBand", "EmittedProduct", "CoupledModes",
                     "thermal_mass_radii"} & scope("thermal_window_mode"),
            "Separate the count equations from the thermal calibration")
    require({"thermal_window_square", "thermal_span_rank"} <= direct("thermal_window_factor")
            and {"thermal_window_size", "thermal_window_transfer", "thermal_window_factor"}
            <= direct("thermal_window_increase")
            and {"thermal_window_joint", "thermal_window_minimum", "thermal_window_increase",
                 "thermal_mass_family", "thermal_contact_fit"} <= direct("thermal_window_at")
            and {"thermal_window_at", "thermal_window_realize", "thermal_four_test", "thermal_four_grid",
                 "thermal_coupled_at", "thermal_retained_contact", "EntropyBand", "EmittedProduct"}
            <= direct("thermal_window_return")
            and not {"thermal_mass_at", "thermal_mass_identity", "thermal_mass_scale",
                     "thermal_mass_product", "thermal_mass_divides", "thermal_mass_stages"}
            & scope("thermal_window_return"), "Compare all resolutions without the previous conversion")
    require({"thermal_excess_shell", "thermal_divide", "ModeGeometry"} <= direct("thermal_scalar_modes")
            and {"thermal_band_point", "thermal_entropy_overlap", "thermal_second_same"}
            <= direct("thermal_cold_endpoint")
            and {"thermal_cold_interval", "thermal_cold_scale", "thermal_mode_radius_order",
                 "thermal_scalar_modes"} <= direct("thermal_cold_control")
            and not {"rc_count", "RetentionAfter", "ContactModes", "ModeReading", "ColdVanishes",
                     "EntropyBand", "PeakRatio"} & direct("thermal_scalar_modes")
            and not {"RetentionAfter", "PeakRatio", "ModeReading", "thermal_contact_fit",
                     "thermal_cold_tail", "thermal_contact_cofinal"} & scope("thermal_cold_control"),
            "Test all positive scalar modes before using the retained sequence")
    require({"RetentionAfter", "NearestContact", "PeakRatio", "ModeGeometry"} <= direct("ContactModes")
            and not {"EntropyBand", "thermal_cold_control", "thermal_cold_read", "thermal_contact_fit"}
            & scope("ContactModes")
            and not {"ro_positive", "RadialLe", "rc_count", "ro_less"} & direct("ContactModes")
            and {"thermal_retained_contact", "thermal_contact_fit", "thermal_peak_ratio_unique",
                 "thermal_mode_radius_order", "thermal_cold_scale", "thermal_cold_interval"}
            <= direct("thermal_cold_read")
            and {"thermal_cold_read", "thermal_cold_reading"} <= direct("thermal_cold_tail")
            and {"thermal_cold_tail", "thermal_cold_read"} <= direct("thermal_cold_entropy_iff")
            and not {"thermal_cold_control", "thermal_contact_precision", "thermal_contact_cofinal"}
            & scope("thermal_cold_entropy_iff")
            and {"thermal_cold_entropy_iff", "thermal_cold_tail", "thermal_origin_pair",
                 "thermal_cold_endpoint", "thermal_cold_control", "thermal_cold_reading",
                 "thermal_cold_read"} <= direct("thermal_cold_law"),
            "Derive finite contact positivity, count precision and the converse")
    for theorem, model in ((WINDOW, WINDOW_MODEL), (COLD_LAW, COLD_LAW_MODEL)):
        require({"hs_member_rule", "polar_select"} <= {n.split(".")[-1] for n in data[theorem][3]}
                and NS + "polar_closed" not in lock.closure(data, theorem)
                and {theorem, NS + "polar_closed", NS + "polar_recover"} <= set(data[model][3]),
                "Check the original datum and both constructed witnesses")


def law_boundary(data):
    """Keep the tangent and the independently weighted balance separate."""
    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    require({"EntropyBand", "am_mul", "IntrinsicSum"} <= direct("RawChord")
            and not {"ModeGeometry", "ModeReading", "ShellTotal", "PeakRatio", "ro_less",
                     "ro_positive", "EntropyTangent", "thermal_mode_raw_identity",
                     "thermal_partition_joint", "thermal_chord_read"} & direct("RawChord")
            and {"RawChord", "ModeGeometry", "RadialLe", "ro_less"} <= direct("EntropyTangent")
            and not {"RetentionAfter", "ShellTotal", "thermal_chord_read", "thermal_tangent_iff",
                     "thermal_tangent_support", "thermal_ratio_range", "SpreadMix"}
            & scope("EntropyTangent"), "Read the raw chord independently of the slope")
    require({"thermal_mode_raw_identity", "thermal_geometry_read"} <= direct("thermal_chord_energy")
            and {"thermal_entropy_move", "thermal_entropy_overlap", "am_cancel"}
            <= direct("thermal_chord_overlap")
            and {"thermal_partition_joint", "thermal_chord_energy", "thermal_chord_overlap"}
            <= direct("thermal_chord_read")
            and {"thermal_chord_reverse", "thermal_divide"} <= direct("thermal_chord_secant"),
            "Compare the raw radius change and all entropy reports")
    require({"thermal_blank_shell", "thermal_scalar_modes", "thermal_cell_order"}
            <= direct("thermal_ratio_range")
            and {"thermal_ratio_range", "thermal_divide"} <= direct("thermal_ratio_interior")
            and {"thermal_chord_read", "thermal_mode_radius_order"} <= direct("thermal_tangent_support")
            and {"thermal_ratio_interior", "thermal_tangent_support", "thermal_tangent_live",
                 "thermal_chord_read"} <= direct("thermal_tangent_iff")
            and not {"RetentionAfter", "ShellTotal", "thermal_partition_sample", "thermal_mode_record",
                     "thermal_contact_fit", "thermal_contact_cofinal", "thermal_cold_entropy_iff",
                     "thermal_tangent_return"} & scope("thermal_tangent_iff")
            and {"thermal_tangent_iff", "thermal_ratio_range", "thermal_partition_sample",
                 "thermal_partition_quotient", "thermal_chord_read", "thermal_chord_secant"}
            <= direct("thermal_tangent_return"), "Select the tangent on both sides at scalar precision")
    require({"RetainedObservation", "CoupledModes", "ModeGeometry"} <= direct("SpreadReport")
            and {"am_mul", "IntrinsicSum"} <= direct("SpreadMix")
            and not {"SpreadMix", "ProjectionCensus", "thermal_spread_balance", "thermal_spread_trial",
                     "thermal_coupled_order", "thermal_mode_raw_identity"} & scope("SpreadReport")
            and not {"ro_less", "ro_positive", "ro_real_square", "ModeGeometry", "SpreadReport",
                     "CoupledModes", "ProjectionCensus", "thermal_spread_read"} & direct("SpreadMix"),
            "Do not prescribe balance or weight selection in the report")
    require({"thermal_spread_equal", "am_zero"} <= direct("thermal_spread_rows")
            and {"thermal_spread_rows", "thermal_spread_trial", "thermal_spread_equal"}
            <= direct("thermal_spread_fixed")
            and {"thermal_census_shape", "thermal_reassociate", "am_cancel"}
            <= direct("thermal_spread_census")
            and not {"CoupledModes", "ModeGeometry", "SpreadReport", "thermal_spread_balance",
                     "thermal_spread_read", "thermal_spread_fixed"} & scope("thermal_spread_census")
            and not {"ProjectionCensus", "ModeGeometry", "thermal_spread_census"}
            & scope("thermal_spread_rows"), "Check the two independent weight comparisons")
    require({"thermal_pair_channels", "thermal_spread_forms", "thermal_spread_sum",
             "thermal_coupled_complement"} <= direct("thermal_spread_balance")
            and {"thermal_spread_balance", "thermal_spread_fixed", "thermal_spread_energy_same",
                 "thermal_observation_read"} <= direct("thermal_spread_read")
            and {"thermal_coupled_order", "thermal_coupled_change", "thermal_stage_extension"}
            <= direct("thermal_spread_order")
            and {"thermal_spread_order", "thermal_spread_transfer", "thermal_spread_read"}
            <= direct("thermal_spread_change")
            and {"thermal_spread_change", "thermal_spread_report", "thermal_spread_read",
                 "thermal_spread_census"} <= direct("thermal_spread_return")
            and not {"thermal_spread_order", "thermal_spread_census", "thermal_spread_transfer",
                     "thermal_spread_trial", "RetentionAfter"} & scope("thermal_spread_balance")
            and not {"SpreadReport", "SpreadMix", "thermal_spread_balance", "thermal_spread_order"}
            & scope("thermal_spread_transfer"), "Separate conservation, order and coefficient selection")
    for theorem, model in ((TANGENT, TANGENT_MODEL), (SPREAD, SPREAD_MODEL)):
        require({"hs_member_rule", "polar_select"} <= {n.split(".")[-1] for n in data[theorem][3]}
                and NS + "polar_closed" not in lock.closure(data, theorem)
                and {theorem, NS + "polar_closed", NS + "polar_recover"} <= set(data[model][3]),
                "Use the locked input and instantiate both energy laws")


def excess_boundary(data):
    """Keep energy, emissions, count windows and the endpoint test distinct."""
    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    require({"SpreadReport", "SpreadMix", "IntrinsicSum"} <= direct("WeightedEnergy")
            and not {"EnergyLower", "WindowBox", "EmittedProduct", "ModeReading",
                     "thermal_spread_read", "thermal_mass_identity", "thermal_excess_identity",
                     "thermal_excess_temperature"} & scope("WeightedEnergy")
            and {"WeightedEnergy", "IntrinsicSum", "RadialLe"} <= direct("EnergyLower")
            and not {"thermal_excess_core", "thermal_excess_range", "thermal_excess_gain",
                     "thermal_excess_contract", "thermal_excess_tail", "thermal_excess_precision"}
            & scope("EnergyLower"), "Keep measured energy independent of its gap and precision laws")
    require({"thermal_spread_read", "thermal_spread_report"} <= direct("thermal_excess_reading")
            and "thermal_spread_read" in direct("thermal_excess_balance")
            and {"thermal_excess_balance", "thermal_observation_read", "thermal_retained_count",
                 "thermal_mode_maximum", "thermal_mass_at", "thermal_coupled_products",
                 "thermal_excess_identity", "thermal_excess_range"} <= direct("thermal_excess_core")
            and not {"thermal_window_joint", "thermal_excess_count", "thermal_spread_order",
                     "thermal_excess_tail", "thermal_cold_entropy_iff"} & scope("thermal_excess_core")
            and not {"WeightedEnergy", "CoupledModes", "WindowBox", "ModeReading"}
            & scope("thermal_excess_identity"), "Recover the measured product before the count equation")
    require({"thermal_window_joint", "thermal_four_test", "thermal_four_cells", "thermal_four_ranks",
             "thermal_range_unique", "thermal_excess_count"} <= direct("thermal_excess_grid")
            and not {"WeightedEnergy", "WindowBox", "thermal_window_joint", "thermal_mass_identity",
                     "thermal_excess_identity", "thermal_excess_temperature"} & scope("thermal_excess_count")
            and {"thermal_excess_core", "thermal_excess_grid", "thermal_excess_contract",
                 "thermal_excess_temperature", "thermal_excess_order", "thermal_excess_gain"} <= direct("thermal_excess_at"),
            "Identify the unique energy from the two finite counts")
    require({"thermal_coupled_complement", "thermal_geometry_read", "am_cancel"}
            <= direct("thermal_excess_temperature")
            and not {"thermal_excess_endpoint", "thermal_excess_count", "thermal_excess_core",
                     "thermal_cold_entropy_iff"} & scope("thermal_excess_temperature")
            and {"thermal_spread_balance", "thermal_le_scale"} <= direct("thermal_excess_order")
            and "thermal_excess_endpoint" not in scope("thermal_excess_order")
            and {"thermal_excess_endpoint", "thermal_strict_weak"} <= direct("thermal_excess_oriented")
            and "am_zero" in direct("thermal_excess_endpoint")
            and not {"CoupledModes", "SpreadReport", "WeightedEnergy", "RetentionAfter",
                     "thermal_excess_temperature"} & scope("thermal_excess_endpoint"),
            "Separate the temperature polynomial from its formal endpoints")
    require({"thermal_excess_core", "thermal_cold_read", "thermal_excess_gain"}
            <= direct("thermal_excess_tail")
            and {"thermal_excess_core"} <= direct("thermal_excess_scale")
            and {"thermal_excess_reading", "thermal_excess_scale"} <= direct("thermal_excess_contract")
            and {"thermal_excess_tail", "thermal_excess_scale"} <= direct("thermal_excess_lower")
            and {"thermal_excess_scale", "thermal_excess_gain"} <= direct("thermal_excess_witness")
            and {"thermal_excess_witness", "thermal_excess_tail", "thermal_cold_entropy_iff"}
            <= direct("thermal_excess_precision")
            and all(not {"thermal_excess_precision", "thermal_cold_entropy_iff", "thermal_contact_cofinal"}
                    & scope(n) for n in ("thermal_excess_lower", "thermal_excess_tail",
                                         "thermal_excess_contract", "thermal_excess_witness")),
            "Treat scalar precision separately from count contraction")
    require({"hs_member_rule", "polar_select", "thermal_excess_reading", "thermal_excess_at",
             "thermal_excess_tail", "thermal_excess_lower", "thermal_excess_endpoint", "thermal_excess_oriented",
             "thermal_excess_precision"} <= direct("thermal_excess_return")
            and NS + "polar_closed" not in lock.closure(data, EXCESS)
            and {EXCESS, NS + "polar_closed", NS + "polar_recover"} <= set(data[EXCESS_MODEL][3]),
            "Use the original datum for the excess and its closed example")


def return_boundary(data):
    """Separate local measurements, paired return and count precision."""
    def direct(key):
        return {n.split(".")[-1] for n in data[NS + key][3]}

    def scope(key):
        return {n.split(".")[-1] for n in lock.closure(data, NS + key)}

    require({"NearestContact", "ModeGeometry", "SpreadMix", "IntrinsicSum"} <= direct("DiagonalEnergy")
            and {"DiagonalEnergy", "IntrinsicSum", "am_mul", "ro_less"} <= direct("ResolvesEnergy")
            and not {"PairPass", "ReachedRows", "InsideRadii", "WeightedEnergy", "RadiusPeak",
                     "thermal_return_gap", "thermal_return_balance", "thermal_return_test"}
            & scope("ResolvesEnergy")
            and {"thermal_return_contact", "thermal_scalar_modes"} <= direct("thermal_return_reading")
            and {"thermal_return_inverse", "thermal_return_positive", "thermal_coupled_exists",
                 "thermal_spread_energy_same", "thermal_spread_balance"} <= direct("thermal_return_balance")
            and {"thermal_return_balance", "thermal_return_gap", "thermal_excess_temperature",
                 "thermal_mode_maximum"} <= direct("thermal_return_local")
            and not {"ReachedRows", "WeightedEnergy", "thermal_excess_tail", "thermal_pass_period",
                     "thermal_retention_cofinal", "thermal_return_scale"} & scope("thermal_return_local"),
            "Recover local energy independently of stages and fixed collections")
    require({"thermal_pass_radii", "thermal_radius_step"} <= direct("thermal_return_advance")
            and {"thermal_return_advance", "thermal_return_reading", "thermal_return_local",
                 "thermal_return_drop", "thermal_contact_order", "thermal_mode_radius_order"}
            <= direct("thermal_return_move")
            and not {"thermal_pass_period", "thermal_return_test", "thermal_pass_unique",
                     "thermal_pass_greatest", "thermal_excess_tail"} & scope("thermal_return_move")
            and "thermal_return_move" in direct("thermal_return_preserve"),
            "Use an arbitrary positive passage to move the measurements")
    require({"thermal_inside_product", "thermal_inside_count"} <= direct("thermal_return_scale")
            and {"thermal_return_local", "thermal_return_scale", "thermal_pass_period"}
            <= direct("thermal_return_range")
            and {"thermal_return_range", "thermal_excess_gain"} <= direct("thermal_return_detect")
            and {"thermal_inside_product", "thermal_return_reading", "thermal_cold_interval",
                 "thermal_cold_scale", "thermal_return_range"} <= direct("thermal_return_joint")
            and {"thermal_return_detect", "thermal_return_joint"} <= direct("thermal_return_test")
            and {"thermal_pass_order", "thermal_return_detect", "thermal_return_test"}
            <= direct("thermal_return_order")
            and {"thermal_pass_greatest", "thermal_return_test", "thermal_return_order"}
            <= direct("thermal_return_greatest")
            and not {"thermal_pass_unique", "thermal_retention_cofinal", "thermal_return_finite",
                     "thermal_excess_tail", "thermal_excess_precision"} & scope("thermal_return_greatest"),
            "Identify full energy precision before any cofinality comparison")
    require({"thermal_return_contact", "thermal_contact_floor"} <= direct("thermal_return_no_nearest")
            and {"thermal_return_no_nearest", "thermal_pass_fixed", "thermal_diagonal_closed"}
            <= direct("thermal_return_no_restart")
            and {"thermal_retention_cases", "thermal_retention_growth", "thermal_contact_step"}
            <= direct("thermal_return_stage")
            and {"thermal_return_stage", "thermal_excess_tail", "thermal_return_detect",
                 "thermal_pair_least"} <= direct("thermal_return_finite"),
            "Compare the actual finite readings and rule out a paired restart")
    require({"polar_select", "hs_member_rule", "thermal_return_reading", "thermal_return_local",
             "thermal_return_move", "thermal_return_preserve", "thermal_return_no_restart",
             "thermal_return_test", "thermal_return_order", "thermal_return_greatest",
             "thermal_return_finite", "thermal_pass_unique"} <= direct("thermal_return_selection")
            and NS + "polar_closed" not in lock.closure(data, RETURN_SELECTION)
            and {RETURN_SELECTION, NS + "polar_closed", NS + "polar_recover"}
            <= set(data[RETURN_SELECTION_MODEL][3]),
            "Use the original datum for precision and its returning witness")


def inventory(raw):
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing entry")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    lock.validate(data, args, PUBLIC)
    exact_boundary(data)
    accumulation_boundary(data)
    weight_boundary(data)
    repetition_boundary(data)
    geometry_boundary(data)
    logarithm_boundary(data)
    energy_boundary(data)
    factor_boundary(data)
    interval_boundary(data)
    selection_boundary(data)
    output_boundary(data)
    retention_boundary(data)
    peak_boundary(data)
    contact_boundary(data)
    coupled_boundary(data)
    mass_boundary(data)
    density_boundary(data)
    cut_boundary(data)
    blank_boundary(data)
    saturation_boundary(data)
    pool_boundary(data)
    passage_boundary(data)
    feedback_boundary(data)
    order_boundary(data)
    successor_boundary(data)
    cell_boundary(data)
    partition_boundary(data)
    exchange_boundary(data)
    paired_boundary(data)
    precision_boundary(data)
    gains_boundary(data)
    period_boundary(data)
    census_boundary(data)
    span_boundary(data)
    resolution_boundary(data)
    window_boundary(data)
    law_boundary(data)
    excess_boundary(data)
    return_boundary(data)
    lock.no_new_foundation(data, GENERAL)
    proof_imports()
    require(all(args[n] == [] for n in CLOSED), "Model must be closed")
    require(GROUPS == [g[0] for g in groups], "Different theorem list")
    require(set.union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(), "Wrong closure")
    for k, size, proofs, _ in groups:
        scope = lock.closure(data, NS + k)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong group " + k)
        if NS + k not in CLOSED:
            require(all(n.split(".")[0] not in {"Nat", "OfNat", "HAdd", "Add", "Mul", "HMul"}
                        and not n.endswith(".DistinctAxis") for n in scope), "Extra foundation in " + k)
    needed = {"thermal_balance", "thermal_partner", "thermal_output", "thermal_excess",
              "thermal_radius_step", "thermal_peak", "thermal_escape",
              "thermal_curvature", "thermal_normal", "thermal_reading", "tensor_bisection",
              "thermal_temperature", "thermal_sharp", "thermal_double", "thermal_square_test",
              "thermal_power_cool", "thermal_power_hot", "thermal_far", "thermal_samples",
              "thermal_order_iff", "thermal_calibrate", "thermal_join", "thermal_width",
              "thermal_amp_mul", "thermal_mesh", "thermal_repeat", "thermal_factors",
              "thermal_ratio", "thermal_cleared", "thermal_resolvent", "thermal_step_exists",
              "thermal_series", "thermal_summand", "thermal_sum_exists", "thermal_gap_unique",
              "thermal_term_sign", "thermal_gap_step", "thermal_telescopes", "thermal_gap_sign",
              "thermal_floor", "thermal_cold_iff", "thermal_survival", "thermal_cooling",
              "thermal_dominate", "thermal_countergain", "thermal_uniform", "thermal_shell_cold",
              "thermal_finite", "thermal_iterate", "thermal_amplitude", "zonal_coordinate", "zonal_metric_iff",
              "zonal_response_iff", "zonal_cube_inverse", "shell_equations", "radial_exists"}
    require({NS + n for n in needed} <= lock.closure(data, ENTRY), "Missing geometric step")
    for name, required, excluded in [
        ("ResponseShell", {"CurvatureTensor", "CurvatureStep", "TangentPair"},
         {"PlaneDet", "SpaceValue", "Amplitude", "ShellDecay", "AmplitudeDecay", "thermal_balance"}),
        ("ShellRow", {"ResponseShell", "hs_pair", "hs_read", "am_mul"},
         {"ShellOrders", "StepBalance", "WeightedStep"}),
        ("ShellOrders", {"IntrinsicSum", "am_mul"}, {"ResponseShell", "ShellRow", "WeightedStep"}),
        ("WeightedStep", {"ShellRow", "Amplitude", "rpow_at"}, {"StepBalance", "AmplitudeDecay"}),
        ("ModeGeometry", {"ShellRow", "hs_read", "ap_value", "IntrinsicSum", "am_mul"},
         {"ModeReading", "ShiftFit", "ChannelPair", "WeightedStep", "rc_count", "thermal_mode_record"}),
        ("ModeReading", {"WidthUnits", "WidthLoss", "WeightedStep", "WidthMatch", "IntrinsicSum"},
         {"ShiftFit", "ChannelPair", "thermal_modes_iff", "StepBalance", "ShellSum"}),
        ("ShiftFit", {"IntrinsicSum", "am_mul"},
         {"ModeReading", "ChannelPair", "WeightedStep", "rc_count", "ro_less", "ro_positive"}),
        ("ChannelPair", {"IntrinsicSum", "am_mul"},
         {"ModeReading", "ShiftFit", "WeightedStep", "ro_less", "ro_positive", "thermal_secant"}),
        ("WidthExchange", {"IntrinsicSum", "am_mul"},
         {"WidthMatch", "StepLoss", "WeightedStep", "ro_less", "ro_positive"}),
        ("ShellWeight", {"ShellRow", "StepLoss", "IntrinsicSum", "am_mul"},
         {"WidthMatch", "WidthExchange", "WeightedStep", "thermal_interval", "thermal_subdivision"}),
        ("WidthUnits", {"SameRow", "IntrinsicSum", "rpow_at"}, {"WidthLoss", "WidthMatch", "ro_less"}),
        ("WidthLoss", {"WidthUnits", "IntrinsicSum"}, {"WidthMatch", "WeightedStep", "ro_less"}),
        ("WidthMatch", {"IntrinsicSum", "am_mul"}, {"StepBalance", "StepLoss", "WeightedStep", "ro_less"}),
        ("StepLoss", {"IntrinsicSum", "am_mul"}, {"StepBalance", "WidthMatch", "WeightedStep", "ro_less"}),
        ("StepBalance", {"IntrinsicSum", "am_mul"}, {"WeightedStep", "AmplitudeDecay", "ro_less"}),
        ("ShellSum", {"IntrinsicSum", "am_mul", "rpow_at"}, {"StepBalance", "ShellGap", "ro_less"}),
        ("ShellAccuracy", {"ShellSum", "ro_less", "rc_count"}, {"ShellGap", "StepBalance", "AmplitudeDecay"}),
        ("ShellGap", {"IntrinsicSum", "am_mul", "rpow_at"}, {"StepBalance", "ShellSum", "ro_less"}),
        ("ColdVanishes", {"Amplitude", "rpow_at", "rc_count", "ro_less"},
         {"ShellDecay", "ResponseShell", "AmplitudeDecay", "thermal_floor", "thermal_cooling"}),
        ("AmplitudeDecay", {"ResponseShell", "Amplitude", "rpow_at"},
         {"ShellDecay", "thermal_power_cool", "thermal_temperature", "thermal_balance"}),
    ]:
        deps = {n.split(".")[-1] for n in lock.closure(data, NS + name)}
        require(required <= deps and not deps & excluded, "Check definition of " + name)
    require(ENTRY in lock.closure(data, WITNESS), "The datum witness must use the general proof")
    require({ENTRY, WITNESS, NS + "polar_closed", NS + "polar_recover"} <= lock.closure(data, MODEL),
            "The model must instantiate the same result")
    return {"arithmetic": arithmetic_boundary(data), "kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
            "recorded_theorems": count, "groups": groups,
            "sources": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in
                        [prior.PATCH, *files(), *external_sources().values()]}}


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"]), "Use [--replay]")
    saved = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary = inventory(saved)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed inventory or source")
    print("Checked", summary["recorded_theorems"], "saved theorem statements.")
    stats = summary["arithmetic"]
    print("The general proof and its witness have", stats["general_declarations"],
          "declarations without Nat. Nat namespace size with model =", stats["closed_nat_namespace"])
    if "--replay" in sys.argv:
        require(replay() == saved, "Fresh replay differs from the ledger")
        print("Fresh kernel replay matches the saved proof inventory.")
