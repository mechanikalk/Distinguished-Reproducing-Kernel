"""Check the complexity derivation with the original selection source and a locked premise."""
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "audit"))
import check_exact_line as prior
import datum_lock as lock
import premises
from check_exact_line import JOINT, NS, require, sha

SAVED = ROOT / "verification/complexity"
NEW = [HERE / (name + ".lean") for name in (
    "BranchContact", "BranchPin", "BranchNormal", "BranchFaces", "BranchCommon",
    "BranchCoordinates", "BranchThrough", "BranchMatch", "BranchScale",
    "BranchSquare", "BranchAlternatives", "BranchUnit", "BranchInterval",
    "BranchJoin", "BranchCount", "BranchDiagonal", "BranchFeedback", "BranchTables",
    "BranchMixed", "BranchComposition", "BranchGrowth", "BranchMirror",
    "BranchTranspose", "BranchReal", "BranchFixed", "BranchReflection", "BranchSupport",
    "BranchFamily", "BranchPositiveProduct", "BranchSeparation", "BranchTurn",
    "BranchBalance", "BranchNormalize", "BranchDirection", "BranchBuild", "BranchDirect",
    "BranchSuccessor", "BranchIterate", "BranchRoute", "BranchInterface", "BranchConsensus",
    "BranchTransport", "BranchDiagonalProduct", "BranchMagnitude", "BranchMagnitudeProduct",
    "BranchFactor", "BranchReadPower", "BranchPositivePower", "BranchExtraction", "BranchEdge",
    "BranchEdgeMeasure", "BranchEdgeDepth", "BranchUnitScale", "BranchReverseScale",
    "BranchDifferent", "BranchLeaf", "BranchCompare", "BranchSwitch", "BranchSubtree",
    "BranchRelative", "BranchCell", "BranchWeights", "BranchAdditive", "BranchFold",
    "BranchExamplesTree", "BranchWitness",
    "BranchProjection", "BranchDisplacement", "BranchInvolution", "BranchContext",
    "BranchDecision", "BranchExchange", "BranchDistinguish", "BranchDescent",
    "BranchFaithful", "BranchCutStep", "BranchCutoff", "BranchClassCount",
    "BranchTwoCoordinates", "BranchCrossing", "BranchPairedReading", "BranchFactorTest",
    "BranchDirectReturn", "BranchObstruction", "BranchSingle", "BranchExactReturn",
    "BranchNested", "BranchSection", "BranchSolve", "BranchFill",
    "BranchCommonWitness", "BranchCheckSupport", "BranchContextChoice", "BranchChoiceDecision",
    "BranchChoicePin", "BranchSingleBlock", "BranchReturnChoice", "BranchQuery",
    "BranchQueryChoice",
    "BranchExclusions", "BranchRootChoice", "BranchSingleAnswer", "BranchNegativeForm",
    "BranchUniformChoice", "BranchEarlierAnswers", "BranchDeletion", "BranchOneSurvivor",
    "BranchAnswerSupport", "BranchRestrictedChoice", "BranchChoiceSupport", "BranchSharpSupport",
    "BranchSpareParents", "BranchSupportGap",
    "BranchJoined", "BranchJoinedRead", "BranchOverlay", "BranchOverlayReturn",
    "BranchSharedProbe", "BranchNamedReturn", "BranchOverlaySupport", "BranchRestored",
    "BranchKeptContact", "BranchReturnSupport", "BranchRepeatable", "BranchCombine",
    "BranchCombineSound", "BranchCombineReturn",
    "BranchMarks", "BranchShuffle", "BranchNestedInputs", "BranchInputChain",
    "BranchNewFactor", "BranchFactorization", "BranchBoundAdd", "BranchLiveJoin",
    "BranchLiveProduct", "BranchChainOutputs", "BranchAnswerRecovery", "BranchSetAnswer",
    "BranchIndexOutput", "BranchAppendBit", "BranchDoubleRange", "BranchAllAnswers",
    "BranchOutputCounts", "BranchAcrossProduct", "BranchLiftOutput", "BranchAcrossSize",
    "BranchReversible", "BranchOneBit", "BranchPartialWitness", "BranchLocalInterval",
    "BranchFixedBit", "BranchSignOutput", "BranchWitnessReturn",
    "BranchSizeOrder", "BranchTwoHalves", "BranchDepthOrder", "BranchInsert",
    "BranchDistinctImages", "BranchReport", "BranchIndexLevel", "BranchHistory",
    "BranchHistorySize", "BranchQuestionDepth", "BranchWalk", "BranchWalkProduct",
    "BranchRequiredReads", "BranchReportSize", "BranchReadEmpty", "BranchWalkReads",
    "BranchFollow", "BranchFollowDepth", "BranchVisited", "BranchReportReturn",
    "BranchReportExchange", "BranchLastRead", "BranchAdaptiveReturn",
    "BranchFixedCoordinate", "BranchExtendSupport", "BranchCertificateDepth", "BranchOverlayLocal",
    "BranchEmptyFixed", "BranchUnitBit", "BranchSuppliedCells", "BranchTableRead",
    "BranchScanSupport", "BranchScanPrefix", "BranchScanWitness", "BranchScanReport",
    "BranchCompareInputs", "BranchPairedUnit", "BranchTableSwitch", "BranchScanFailure",
    "BranchScanCross", "BranchScanReturn",
    "BranchBundleSupport", "BranchWalkLayers", "BranchReuseBundle", "BranchJoinBundle",
    "BranchJoinAppend", "BranchJoinRow", "BranchJoinTwo", "BranchExpandLayers",
    "BranchJoinRead", "BranchAppendMark", "BranchIndexBundle", "BranchFullLayers",
    "BranchRecordNext", "BranchRecordBundle", "BranchMarkReturn", "BranchSupportCount",
    "BranchFactorCount", "BranchJoinSupport", "BranchJoinExact", "BranchCoverLower",
    "BranchShortLayer", "BranchJoinLower", "BranchFullCapacity", "BranchOmittedSupport",
    "BranchAfterPair", "BranchSharedReturn",
    "BranchImageRelation", "BranchCommonCheck", "BranchSupportPrefix", "BranchFullSubset",
    "BranchAnswerImage", "BranchUniformCheck", "BranchKnownCheck", "BranchAnswerCapacity",
    "BranchFullOpposite", "BranchProtectRecord", "BranchPairedCapacity", "BranchCheckOpposite",
    "BranchCheckPath", "BranchCheckDifference", "BranchPairedSection", "BranchCheckDepth",
    "BranchCheckRecord", "BranchVerificationReturn",
    "BranchRunBundle", "BranchRunRow", "BranchRunAppend", "BranchRunLeaf",
    "BranchRunSplit", "BranchWalkJoins", "BranchRunSupport", "BranchRunLower",
    "BranchRunGate", "BranchReportFork", "BranchRunWalk", "BranchRunNonconstant",
    "BranchRunOne", "BranchRunCheck", "BranchRunDecision", "BranchRunEqual",
    "BranchRunScan", "BranchRunAll", "BranchInterleavedReturn", "BranchRunRoute",
    "BranchRunBound",
    "BranchDirectStep", "BranchLocalAgreement", "BranchLocalRelax", "BranchFixParent",
    "BranchDirectPair", "BranchLocalHistory", "BranchLocalFix", "BranchLocalCombine",
    "BranchLocalQuestion", "BranchLocalReduce", "BranchLocalScan", "BranchLocalArchive",
    "BranchLocalResolve", "BranchLocalStore", "BranchLocalStart", "BranchLocalJoin",
    "BranchLocalProbe", "BranchLocalLift", "BranchLocalForget", "BranchLocalSides",
    "BranchLocalRoute", "BranchLocalExtend", "BranchLocalExact", "BranchLocalReturn",
    "BranchFreshAgreement", "BranchFreshStock", "BranchFreshPull", "BranchFreshHistory",
    "BranchFreshDepth", "BranchFreshReduce", "BranchFreshInclude", "BranchFreshTotal",
    "BranchFreshStop", "BranchFreshReturn",
    "BranchWireSelect", "BranchWireBit", "BranchWireHistory", "BranchWirePair",
    "BranchWireStable", "BranchWireAgreement", "BranchWireRun", "BranchWireDigits",
    "BranchWireRead", "BranchWireCapacity", "BranchWireSecure", "BranchWireExecute",
    "BranchWireMask", "BranchWireJoined", "BranchWireNecessary", "BranchWireJoint",
    "BranchWireAllow", "BranchWireFull", "BranchWireExact", "BranchWireClose",
    "BranchWireRecode", "BranchWireLower", "BranchWireTwo", "BranchWireRecover",
    "BranchWireTransfer", "BranchWireSize", "BranchWirePrice", "BranchWireInherit",
    "BranchWireUpper", "BranchWireBinary", "BranchWireCost", "BranchWireRelay",
    "BranchWireGap", "BranchWireReturn",
    "BranchCarrierTest", "BranchFiberPair", "BranchOverlapExample", "BranchFiberBoolean",
    "BranchFiberMember", "BranchFiberDecode", "BranchFiberCriterion", "BranchFiberCommon",
    "BranchFiberPost", "BranchFiberVerify", "BranchFiberRestrict", "BranchFiberCompare",
    "BranchFiberOpposite", "BranchFiberCross", "BranchFiberExtend", "BranchFiberSplit",
    "BranchFiberTrace", "BranchFiberProtect", "BranchFiberExact", "BranchFiberUniform",
    "BranchFiberIndexed", "BranchFiberTransfer", "BranchFiberPath", "BranchFiberCheck",
    "BranchFiberRates", "BranchFiberUniversal", "BranchFiberSeparation", "BranchFiberBook",
    "BranchFiberExamples", "BranchFiberCollision", "BranchFiberSharp", "BranchFiberAll",
    "BranchFiberReturn",
    "BranchSlotPull", "BranchSlotFill", "BranchSlotParent", "BranchSlotRead",
    "BranchSlotNecessary", "BranchSlotChoose", "BranchSlotDepth", "BranchSlotSingle",
    "BranchSlotCompose", "BranchSlotPlace", "BranchSlotApply", "BranchSlotPad",
    "BranchSlotConstant", "BranchSlotImage", "BranchSlotList", "BranchSlotSet",
    "BranchSlotZero", "BranchSlotDirect", "BranchSlotExact", "BranchSlotMinimum",
    "BranchSlotCheck", "BranchSlotSupplied", "BranchSlotThreshold", "BranchSlotPinned",
    "BranchSlotReturn",
    "BranchSpanBit", "BranchSpanSelect", "BranchSpanTag", "BranchSpanStep",
    "BranchSpanProduct", "BranchSpanCompare", "BranchSpanMask", "BranchSpanCapacity",
    "BranchSpanSlice", "BranchSpanRows", "BranchSpanPatch", "BranchSpanConditional",
    "BranchSpanJoint", "BranchSpanParallel", "BranchSpanRecode", "BranchSpanLeast",
    "BranchSpanSubset", "BranchSpanHit", "BranchSpanSerial", "BranchSpanMembers",
    "BranchSpanCount", "BranchSpanDecision", "BranchSpanMinimum", "BranchSpanDepth",
    "BranchSpanZero", "BranchSpanRepair", "BranchSpanLoss", "BranchSpanInterfaces",
    "BranchSpanArchive", "BranchSpanValue", "BranchSpanExact", "BranchSpanChoice",
    "BranchSpanSupplied", "BranchSpanTransfer", "BranchSpanReturn",
    "BranchPrefixOrder", "BranchPrefixComplete", "BranchPrefixLoss",
    "BranchPrefixPair", "BranchPrefixCuts", "BranchPrefixReturn",
    "BranchResidualTest", "BranchResidualCompose", "BranchResidualPair",
    "BranchResidualMinimum", "BranchResidualValue", "BranchResidualPin",
    "BranchResidualReplace", "BranchResidualTrans", "BranchResidualChain",
    "BranchResidualPack", "BranchResidualRoutes", "BranchResidualOutcome",
    "BranchResidualStep", "BranchResidualStart", "BranchResidualAll",
    "BranchResidualReturn",
    "BranchExecuteMono", "BranchExecuteGraft", "BranchExecuteLevel",
    "BranchExecuteTrace", "BranchExecuteRestricted", "BranchExecuteDecode",
    "BranchExecuteExtend", "BranchExecuteChange", "BranchExecuteCombine",
    "BranchExecuteDirect", "BranchExecuteJoint", "BranchExecuteNormal",
    "BranchExecuteSuffices", "BranchExecuteExact", "BranchExecuteReturn",
    "BranchRateSelector", "BranchRateImage", "BranchRateTwo",
    "BranchRateCorners", "BranchRateSides", "BranchRateCompare",
    "BranchRateSplit", "BranchRateCover", "BranchRateReduce",
    "BranchRatePad", "BranchRateUpper", "BranchRateHalf",
    "BranchRatePull", "BranchRatePattern", "BranchRateSection",
    "BranchRateMove", "BranchRateFull", "BranchRateSharp",
    "BranchRateSum", "BranchRateFirst", "BranchRateNext",
    "BranchRateFamilies", "BranchRateCriterion", "BranchRateFixed",
    "BranchRateEquality", "BranchRateReturn",
    "BranchScaleEncode", "BranchScaleRecord", "BranchScaleRise",
    "BranchScaleProduct", "BranchScaleMarks", "BranchScaleUnique",
    "BranchScaleMeasure", "BranchScaleStep", "BranchScaleLater",
    "BranchScaleTower", "BranchScaleSquare", "BranchScaleWiden",
    "BranchScalePair", "BranchScalePromote", "BranchScaleStart",
    "BranchScaleCombine", "BranchScaleBound", "BranchScaleGap",
    "BranchScaleCheck", "BranchScaleSeparate", "BranchScaleWhole",
    "BranchScaleReturn", "BranchScalePrefix", "BranchScaleFold",
    "BranchScaleReading", "BranchScaleVerdict", "BranchScaleNeed",
    "BranchScaleDecisions", "BranchScaleContrast", "BranchScaleWidths",
    "BranchScaleDecision",
    "BranchHeightTop", "BranchHeightCommon", "BranchHeightTags",
    "BranchHeightZero", "BranchHeightStep", "BranchHeightSides",
    "BranchHeightTest", "BranchHeightLaw", "BranchHeightNormalize",
    "BranchHeightPaths", "BranchHeightMinimum", "BranchHeightUnique",
    "BranchHeightCut", "BranchHeightBalance", "BranchHeightBit",
    "BranchHeightReport", "BranchHeightQuestion", "BranchHeightDefinite",
    "BranchHeightAll", "BranchHeightLeast", "BranchHeightEqual",
    "BranchHeightThree", "BranchHeightCover", "BranchHeightSupply",
    "BranchHeightRequire", "BranchHeightFamilies", "BranchHeightTask",
    "BranchHeightReturn",
    "BranchSparseBound", "BranchSparseTarget", "BranchSparseCells",
    "BranchSparseBlock", "BranchSparseOmit", "BranchSparseCollision",
    "BranchSparseSharp", "BranchSparseNative", "BranchSparseRead",
    "BranchSparseForm", "BranchSparseDecision", "BranchSparseSkip",
    "BranchSparseDefault", "BranchSparseChild", "BranchSparseWitness",
    "BranchSparseIndex", "BranchSparseDomain", "BranchSparseLimits",
    "BranchSparseTogether", "BranchSparsePrice", "BranchSparseReturn",
    "BranchSparseProbe", "BranchSparseAxis", "BranchSparseLiteral",
    "BranchSparsePin", "BranchSparseInput", "BranchSparseCriteria",
    "BranchSparseCrossing",
    "BranchRepeatPoints", "BranchRepeatBound", "BranchRepeatProduct",
    "BranchRepeatAxis", "BranchRepeatReverse", "BranchRepeatRaw",
    "BranchRepeatStep", "BranchRepeatNormal", "BranchRepeatCanonical",
    "BranchRepeatRead", "BranchRepeatFiber", "BranchRepeatCross",
    "BranchRepeatIndex", "BranchRepeatIntrinsic", "BranchRepeatForget",
    "BranchRepeatPositive", "BranchRepeatNegative", "BranchRepeatNecessary",
    "BranchRepeatRow", "BranchRepeatOutput", "BranchRepeatSharp",
    "BranchRepeatWitness", "BranchRepeatReturn",
    "BranchTraceCommon", "BranchTraceLocal", "BranchTraceFactors",
    "BranchTraceControl", "BranchTracePoints", "BranchTraceSparse",
    "BranchTraceMatch", "BranchTraceCount", "BranchTraceRecover",
    "BranchTraceFlip", "BranchTraceReverse", "BranchTraceDiagonal",
    "BranchTraceSharp", "BranchTraceLoss", "BranchTraceZero",
    "BranchTraceCorner", "BranchTracePair", "BranchTraceNamed",
    "BranchTraceJoin", "BranchTraceTree", "BranchTraceObstruction",
    "BranchTraceWalk", "BranchTraceHeight", "BranchTraceShadow",
    "BranchTraceEmpty", "BranchTraceDual", "BranchTraceDefinite",
    "BranchTraceSign", "BranchTracePresence", "BranchTraceStart",
    "BranchTraceShort", "BranchTraceDecision", "BranchTraceFull",
    "BranchTraceUnit", "BranchTraceReturn",
    "BranchInquiryControl", "BranchInquiryLiteral", "BranchInquiryParents",
    "BranchInquiryRows", "BranchInquiryCells", "BranchInquirySupply",
    "BranchInquiryAgreement", "BranchInquirySupport", "BranchInquiryExact",
    "BranchInquiryLevel", "BranchInquiryFull", "BranchInquiryOmit",
    "BranchInquiryLower", "BranchInquiryMiddle", "BranchInquiryBit",
    "BranchInquiryPrices", "BranchInquiryLabels", "BranchInquiryAnswers",
    "BranchInquiryUniversal", "BranchInquiryDefault", "BranchInquiryTransfer",
    "BranchInquiryZero", "BranchInquiryIdentity", "BranchInquiryExtra",
    "BranchInquiryForward", "BranchInquiryReverse", "BranchInquiryJoint",
    "BranchInquiryRange", "BranchInquiryPredecessor", "BranchInquiryWidth",
    "BranchInquiryUnit", "BranchInquiryNecessary", "BranchInquiryFamilies",
    "BranchInquiryReturn", "BranchInquiryRecords", "BranchInquiryNext",
    "BranchInquirySize", "BranchInquiryPolynomial", "BranchInquiryGap",
    "BranchInquirySeparation", "BranchInquiryMeasured", "BranchInquiryFilter",
    "BranchInquiryHalves", "BranchInquiryJoin", "BranchInquiryDescend",
    "BranchInquiryComplete", "BranchInquiryProducts", "BranchInquiryChoice",
    "BranchInquiryEncounter", "BranchInquiryTriangle",
    "BranchSourceRecord", "BranchSourceRead", "BranchSourceNormal",
    "BranchSourceChain", "BranchSourceAxis", "BranchSourceProbe",
    "BranchSourcePart", "BranchSourceCapacity", "BranchSourceEntry",
    "BranchSourceCertain", "BranchSourceOutside", "BranchSourceClassify",
    "BranchSourceLift", "BranchSourcePath", "BranchSourceJoin",
    "BranchSourceDescend", "BranchSourceLabels", "BranchSourceSupply",
    "BranchSourceNeed", "BranchSourceExact", "BranchSourceReflect",
    "BranchSourceLower", "BranchSourceWidth", "BranchSourceSign",
    "BranchSourceHeight", "BranchSourceEquivalence", "BranchSourceTasks",
    "BranchSourceFamilies", "BranchSourceReturn",
    "BranchPoolCell", "BranchPoolShift", "BranchPoolFlip",
    "BranchPoolRow", "BranchPoolCollision", "BranchPoolProduct",
    "BranchPoolNormal", "BranchPoolCount", "BranchPoolSignal",
    "BranchPoolTests", "BranchPoolSplit", "BranchPoolSupport",
    "BranchPoolFull", "BranchPoolNeed", "BranchPoolInclude",
    "BranchPoolSupply", "BranchPoolExact", "BranchPoolChildren",
    "BranchPoolIndex", "BranchPoolPreserve", "BranchPoolLiteral",
    "BranchPoolParents", "BranchPoolReindex", "BranchPoolLive",
    "BranchPoolObstruction", "BranchPoolCycle", "BranchPoolStage",
    "BranchPoolPath", "BranchPoolCompare", "BranchPoolTasks",
    "BranchPoolFamilies", "BranchPoolReturn", "BranchPoolUnion",
    "BranchPoolLower", "BranchPoolUndo", "BranchPoolSymmetry",
    "BranchPoolEntry", "BranchPoolTwo", "BranchPoolIterate",
    "BranchPoolFollow", "BranchPoolMinimum", "BranchPoolExtension",
    "BranchMatchKind", "BranchMatchThin", "BranchMatchBase",
    "BranchMatchShift", "BranchMatchTransport", "BranchMatchFlip",
    "BranchMatchImage", "BranchMatchLeft", "BranchMatchRight",
    "BranchMatchProduct", "BranchMatchForm", "BranchMatchGraph",
    "BranchMatchSignal", "BranchMatchLiteral", "BranchMatchPresence",
    "BranchMatchInclude", "BranchMatchSupport", "BranchMatchHalf",
    "BranchMatchDivide", "BranchMatchMark", "BranchMatchUnit",
    "BranchMatchCheck", "BranchMatchPlan", "BranchMatchUpper",
    "BranchMatchHidden", "BranchMatchMake", "BranchMatchDecide",
    "BranchMatchLaw", "BranchMatchDouble", "BranchMatchOffer",
    "BranchMatchGap", "BranchMatchFamilies", "BranchMatchProbe",
    "BranchMatchWindow", "BranchMatchReturn",
    "BranchTwinTriple", "BranchTwinForce", "BranchTwinInclude",
    "BranchTwinRows", "BranchTwinAxis", "BranchTwinSymmetry",
    "BranchTwinApart", "BranchTwinAlign", "BranchTwinThree",
    "BranchTwinPair", "BranchTwinExtend", "BranchTwinWitness",
    "BranchTwinTransport", "BranchTwinViews", "BranchTwinReference",
    "BranchTwinProduct", "BranchTwinMultiply", "BranchTwinFlip",
    "BranchTwinMembers", "BranchTwinInput", "BranchTwinPin",
    "BranchTwinCells", "BranchTwinSteps", "BranchTwinChange",
    "BranchTwinChain", "BranchTwinStage", "BranchTwinPath",
    "BranchTwinTotal", "BranchTwinHeight", "BranchTwinCertain",
    "BranchTwinForget", "BranchTwinExact", "BranchTwinPart",
    "BranchTwinHalf", "BranchTwinTasks", "BranchTwinFamilies",
    "BranchTwinReturn",
    "BranchReachPad", "BranchReachDistance", "BranchReachProjection",
    "BranchReachMark", "BranchReachCell", "BranchReachInhabited",
    "BranchReachLocal", "BranchReachResidual", "BranchReachCertain",
    "BranchReachAvoid", "BranchReachLate", "BranchReachConstant",
    "BranchReachNeed", "BranchReachLower", "BranchReachJoin",
    "BranchReachScan", "BranchReachUpper", "BranchReachPresence",
    "BranchReachExact", "BranchReachSingle", "BranchReachCheck",
    "BranchReachTasks", "BranchReachExtra", "BranchReachPick",
    "BranchReachMake", "BranchReachSharp", "BranchReachDual",
    "BranchReachCut", "BranchReachUnit", "BranchReachNecessary",
    "BranchReachAllowance", "BranchReachFamilies", "BranchReachHalf",
    "BranchReachFull", "BranchReachReturn",
    "BranchRelayCell", "BranchRelaySame", "BranchRelayShift",
    "BranchRelayRows", "BranchRelayTest", "BranchRelayStep",
    "BranchRelayTwo", "BranchRelayWalk", "BranchRelaySteps",
    "BranchRelayActive", "BranchRelayRead", "BranchRelayCount",
    "BranchRelayCover", "BranchRelayUnfold", "BranchRelayTriple",
    "BranchRelayRoot", "BranchRelayPair", "BranchRelayPrepare",
    "BranchRelayWidth", "BranchRelayLiteral", "BranchRelaySupply",
    "BranchRelayDefinite", "BranchRelaySilent", "BranchRelayStable",
    "BranchRelayBlank", "BranchRelayExact",
    "BranchFootProduct", "BranchFootShared", "BranchFootInput",
    "BranchFootPrefix", "BranchFootStage", "BranchFootReverse",
    "BranchFootBit", "BranchFootValue", "BranchFootReading",
    "BranchFootContinue", "BranchFootSimulate", "BranchFootTransfer",
    "BranchFootNeed", "BranchFootFamily", "BranchFootEmbed",
    "BranchFootBudget", "BranchFootCompare", "BranchFootParents",
    "BranchFootChanges", "BranchFootScore", "BranchFootValid",
    "BranchFootDefault", "BranchFootLimit", "BranchFootTasks",
    "BranchFootIntrinsic", "BranchFootReturn", "BranchReturn")]
ENTRY, MODEL = NS + "complexity_return", NS + "complexity_model"
GROUPS = ["branch_entry", "branch_unique", "branch_pin", "branch_pin_unique",
          "branch_normal", "branch_faces", "branch_extend", "branch_common", "branch_axis",
          "branch_examples", "branch_through", "branch_match", "branch_level", "branch_identify",
          "branch_square", "branch_alternatives", "branch_unit",
          "branch_join", "branch_count", "branch_diagonal", "branch_feedback", "branch_tables",
          "branch_mixed", "branch_path", "branch_composition", "branch_growth",
          "branch_mirror", "branch_symmetric", "branch_hit", "branch_fixed", "branch_reflection",
          "branch_continue", "branch_support", "branch_minimal", "branch_compatible",
          "branch_separation", "branch_turn",
          "branch_balance", "branch_regular", "branch_normalize", "branch_normalized_square",
          "branch_direction", "branch_build", "branch_agree", "branch_direct", "branch_reproduce",
          "branch_successor", "branch_iterate", "branch_route", "branch_interface", "branch_calibration",
          "branch_consensus", "branch_transport", "branch_diagonal_product", "branch_magnitude",
          "branch_magnitude_product", "branch_factor", "branch_read_power", "branch_positive_unique",
          "branch_extract", "branch_edge", "branch_edge_measure", "branch_edge_depth",
          "branch_unit_scale", "branch_reverse_scale", "branch_different",
          "branch_binary", "branch_leaf", "branch_front", "branch_compare", "branch_switch",
          "branch_leaf_test", "branch_subtree", "branch_relative", "branch_relative_join",
          "branch_cell", "branch_occurs", "branch_weight", "branch_bottom", "branch_additive",
          "branch_fold_sound", "branch_fold", "branch_two_questions", "branch_witness",
          "branch_unit_return", "branch_project", "branch_displacement", "branch_transitive",
          "branch_involution", "branch_context", "branch_period", "branch_decision",
          "branch_exchange", "branch_erasure", "branch_test_pair", "branch_distinguish",
          "branch_exchange_test", "branch_descent", "branch_faithful", "branch_cutoff",
          "branch_context_count", "branch_two_coordinates", "branch_reciprocal", "branch_crossing",
          "branch_paired_reading", "branch_factor_test", "branch_cross_product", "branch_direct_return",
          "branch_binary_entry", "branch_visible_entry", "branch_exact_return",
          "branch_nested", "branch_section", "branch_solve", "branch_solve_depth",
          "branch_fill", "branch_fill_test", "branch_common_witness", "branch_check_support",
          "branch_context_choice", "branch_choice_decision", "branch_first_choice", "branch_single_block",
          "branch_return_choice", "branch_query", "branch_query_test", "branch_query_choice",
          "branch_target_cover", "branch_orientation", "branch_exclusions", "branch_root_choice",
          "branch_single_answer", "branch_negative_form", "branch_uniform_choice", "branch_earlier_answers",
          "branch_table_test", "branch_one_survivor", "branch_answer_support", "branch_restricted_choice",
          "branch_choice_support", "branch_sharp_support", "branch_spare_parents", "branch_support_gap",
          "branch_included_rows", "branch_joined_views", "branch_joined_read", "branch_overlay_cells",
          "branch_overlay_agreement", "branch_overlay_return", "branch_shared_probe", "branch_named_return",
          "branch_overlay_support", "branch_restored", "branch_product_contact", "branch_kept_contact",
          "branch_return_support", "branch_repeatable", "branch_combine", "branch_combine_sound",
          "branch_combine_return",
          "branch_marks_move", "branch_marks", "branch_four", "branch_shuffle",
          "branch_nested_inputs", "branch_bounds", "branch_input_chain", "branch_new_factor",
          "branch_factorization", "branch_bound_add", "branch_live_join", "branch_live_product",
          "branch_chain_outputs", "branch_chain_marks", "branch_test_difference", "branch_disjoint_inputs",
          "branch_output_witness", "branch_set_answer", "branch_index_output", "branch_append_bit",
          "branch_double_range", "branch_all_answers", "branch_detector_size", "branch_selector_size",
          "branch_across_product", "branch_lift_output", "branch_across_size", "branch_reversible",
          "branch_one_bit", "branch_partial_witness", "branch_local_interval", "branch_fixed_bit",
          "branch_sign_output", "branch_witness_return",
          "branch_size_mono", "branch_two_halves", "branch_depth_order", "branch_insert",
          "branch_distinct_images", "branch_report", "branch_index_level", "branch_history",
          "branch_history_size", "branch_question_depth", "branch_walk", "branch_walk_product",
          "branch_required_reads", "branch_report_size", "branch_read_empty", "branch_walk_reads",
          "branch_empty_agreement", "branch_follow", "branch_questions_restrict", "branch_follow_depth",
          "branch_visited", "branch_report_return", "branch_report_exchange", "branch_last_read",
          "branch_adaptive_return",
          "branch_fixed_coordinate", "branch_extend_support", "branch_certificate_depth", "branch_overlay_local_cells",
          "branch_empty_fixed", "branch_unit_bit", "branch_supplied_cells", "branch_table_read",
          "branch_scan_support", "branch_scan_prefix", "branch_scan_witness", "branch_scan_report",
          "branch_compare_inputs", "branch_paired_unit", "branch_table_switch", "branch_scan_failure",
          "branch_scan_cross", "branch_scan_return",
          "branch_bundle_support", "branch_walk_layers", "branch_reuse_bundle", "branch_join_bundle",
          "branch_join_append", "branch_join_row", "branch_join_two", "branch_expand_layers",
          "branch_join_read", "branch_append_mark", "branch_index_bundle", "branch_full_layers",
          "branch_record_next", "branch_record_bundle", "branch_mark_return", "branch_support_count",
          "branch_factor_count", "branch_join_support", "branch_join_exact", "branch_cover_lower",
          "branch_short_layer", "branch_join_lower", "branch_full_capacity", "branch_omitted_support",
          "branch_after_pair", "branch_shared_return",
          "branch_image_relation", "branch_common_check", "branch_support_prefix", "branch_full_subset",
          "branch_answer_image", "branch_uniform_check", "branch_known_check", "branch_answer_capacity",
          "branch_full_opposite", "branch_protect_record", "branch_paired_capacity", "branch_check_opposite",
          "branch_check_path", "branch_check_difference", "branch_paired_section", "branch_check_depth",
          "branch_check_record", "branch_verification_return",
          "branch_run_bundle", "branch_run_row", "branch_run_append", "branch_run_leaf",
          "branch_run_split", "branch_walk_joins", "branch_run_support", "branch_run_lower",
          "branch_run_gate", "branch_report_fork", "branch_run_walk", "branch_run_nonconstant",
          "branch_run_one", "branch_run_check", "branch_run_decision", "branch_run_equal",
          "branch_run_scan", "branch_run_all", "branch_interleaved_return", "branch_run_route",
          "branch_run_bound",
          "branch_direct_step", "branch_local_agreement", "branch_local_relax", "branch_fix_parent",
          "branch_direct_pair", "branch_local_history", "branch_local_fix", "branch_local_combine",
          "branch_local_question", "branch_local_reduce", "branch_local_scan", "branch_local_archive",
          "branch_local_resolve", "branch_local_store", "branch_local_start", "branch_local_join",
          "branch_local_probe", "branch_local_lift", "branch_local_forget", "branch_local_sides",
          "branch_local_route", "branch_local_extend", "branch_local_exact", "branch_local_return",
          "branch_fresh_agreement", "branch_fresh_stock", "branch_fresh_pull", "branch_fresh_history",
          "branch_fresh_depth", "branch_fresh_reduce", "branch_fresh_include", "branch_fresh_total",
          "branch_fresh_stop", "branch_fresh_return",
          "branch_wire_select", "branch_wire_bit", "branch_wire_history", "branch_wire_pair",
          "branch_wire_stable", "branch_wire_agreement", "branch_wire_run", "branch_wire_digits",
          "branch_wire_read", "branch_wire_capacity", "branch_wire_secure", "branch_wire_execute",
          "branch_wire_mask", "branch_wire_joined", "branch_wire_necessary", "branch_wire_joint",
          "branch_wire_allow", "branch_wire_full", "branch_wire_exact", "branch_wire_close",
          "branch_wire_recode", "branch_wire_lower", "branch_wire_two", "branch_wire_recover",
          "branch_wire_transfer", "branch_wire_size", "branch_wire_price", "branch_wire_inherit",
          "branch_wire_upper", "branch_wire_binary", "branch_wire_cost", "branch_wire_relay",
          "branch_wire_gap", "branch_wire_return",
          "branch_carrier_test", "branch_fiber_pair", "branch_overlap_example", "branch_fiber_boolean",
          "branch_fiber_member", "branch_fiber_decode", "branch_fiber_criterion", "branch_fiber_common",
          "branch_fiber_post", "branch_fiber_verify", "branch_fiber_restrict", "branch_fiber_compare",
          "branch_fiber_opposite", "branch_fiber_cross", "branch_fiber_extend", "branch_fiber_split",
          "branch_fiber_trace", "branch_fiber_protect", "branch_fiber_exact", "branch_fiber_uniform",
          "branch_fiber_indexed", "branch_fiber_transfer", "branch_fiber_path", "branch_fiber_check",
          "branch_fiber_rates", "branch_fiber_universal", "branch_fiber_separation", "branch_fiber_book",
          "branch_fiber_examples", "branch_fiber_collision", "branch_fiber_sharp", "branch_fiber_all",
          "branch_fiber_return",
          "branch_slot_pull", "branch_slot_fill", "branch_slot_parent", "branch_slot_read",
          "branch_slot_necessary", "branch_slot_choose", "branch_slot_depth", "branch_slot_single",
          "branch_slot_compose", "branch_slot_place", "branch_slot_apply", "branch_slot_pad",
          "branch_slot_constant", "branch_slot_image", "branch_slot_list", "branch_slot_set",
          "branch_slot_zero", "branch_slot_direct", "branch_slot_exact", "branch_slot_minimum",
          "branch_slot_check", "branch_slot_supplied", "branch_slot_threshold", "branch_slot_pinned",
          "branch_slot_return",
          "branch_span_bit", "branch_span_select", "branch_span_tag", "branch_span_step",
          "branch_span_product", "branch_span_compare", "branch_span_mask", "branch_span_capacity",
          "branch_span_slice", "branch_span_rows", "branch_span_patch", "branch_span_conditional",
          "branch_span_joint", "branch_span_parallel", "branch_span_recode", "branch_span_least",
          "branch_span_subset", "branch_span_hit", "branch_span_serial", "branch_span_members",
          "branch_span_count", "branch_span_decision", "branch_span_minimum", "branch_span_depth",
          "branch_span_zero", "branch_span_repair", "branch_span_loss", "branch_span_interfaces",
          "branch_span_archive", "branch_span_value", "branch_span_exact", "branch_span_choice",
          "branch_span_supplied", "branch_span_transfer", "branch_span_return",
          "branch_prefix_order", "branch_prefix_complete", "branch_prefix_loss",
          "branch_prefix_pair", "branch_prefix_cuts", "branch_prefix_return",
          "branch_residual_test", "branch_residual_compose", "branch_residual_pair",
          "branch_residual_minimum", "branch_residual_value", "branch_residual_pin",
          "branch_residual_replace", "branch_residual_trans", "branch_residual_chain",
          "branch_residual_pack", "branch_residual_routes", "branch_residual_outcome",
          "branch_residual_step", "branch_residual_start", "branch_residual_all",
          "branch_residual_return",
          "branch_execute_mono", "branch_execute_graft", "branch_execute_level",
          "branch_execute_trace", "branch_execute_restricted", "branch_execute_decode",
          "branch_execute_extend", "branch_execute_change", "branch_execute_combine",
          "branch_execute_direct", "branch_execute_joint", "branch_execute_normal",
          "branch_execute_suffices", "branch_execute_exact", "branch_execute_return",
          "branch_rate_selector", "branch_rate_image", "branch_rate_two",
          "branch_rate_corners", "branch_rate_sides", "branch_rate_compare",
          "branch_rate_split", "branch_rate_cover", "branch_rate_reduce",
          "branch_rate_pad", "branch_rate_upper", "branch_rate_half",
          "branch_rate_pull", "branch_rate_pattern", "branch_rate_section",
          "branch_rate_move", "branch_rate_full", "branch_rate_sharp",
          "branch_rate_sum", "branch_rate_first", "branch_rate_next",
          "branch_rate_families", "branch_rate_criterion", "branch_rate_fixed",
          "branch_rate_equality", "branch_rate_return",
          "branch_scale_encode", "branch_scale_record", "branch_scale_rise",
          "branch_scale_product", "branch_scale_marks", "branch_scale_unique",
          "branch_scale_measure", "branch_scale_step", "branch_scale_later",
          "branch_scale_tower", "branch_scale_square", "branch_scale_widen",
          "branch_scale_pair", "branch_scale_promote", "branch_scale_start",
          "branch_scale_combine", "branch_scale_bound", "branch_scale_gap",
          "branch_scale_check", "branch_scale_separate", "branch_scale_whole",
          "branch_scale_return", "branch_scale_prefix", "branch_scale_fold",
          "branch_scale_reading", "branch_scale_verdict", "branch_scale_need",
          "branch_scale_decisions", "branch_scale_contrast", "branch_scale_widths",
          "branch_scale_decision",
          "branch_height_top", "branch_height_common", "branch_height_tags",
          "branch_height_zero", "branch_height_step", "branch_height_sides",
          "branch_height_test", "branch_height_law", "branch_height_normalize",
          "branch_height_paths", "branch_height_minimum", "branch_height_unique",
          "branch_height_cut", "branch_height_balance", "branch_height_bit",
          "branch_height_report", "branch_height_question", "branch_height_definite",
          "branch_height_all", "branch_height_least", "branch_height_equal",
          "branch_height_three", "branch_height_cover", "branch_height_supply",
          "branch_height_require", "branch_height_families", "branch_height_task",
          "branch_height_return",
          "branch_sparse_bound", "branch_sparse_target", "branch_sparse_cells",
          "branch_sparse_block", "branch_sparse_omit", "branch_sparse_collision",
          "branch_sparse_sharp", "branch_sparse_native", "branch_sparse_read",
          "branch_sparse_form", "branch_sparse_decision", "branch_sparse_skip",
          "branch_sparse_default", "branch_sparse_child", "branch_sparse_witness",
          "branch_sparse_index", "branch_sparse_domain", "branch_sparse_limits",
          "branch_sparse_together", "branch_sparse_price", "branch_sparse_return",
          "branch_sparse_probe", "branch_sparse_axis", "branch_sparse_literal",
          "branch_sparse_pin", "branch_sparse_input", "branch_sparse_criteria",
          "branch_sparse_crossing",
          "branch_repeat_points", "branch_repeat_bound", "branch_repeat_product",
          "branch_repeat_axis", "branch_repeat_reverse", "branch_repeat_raw",
          "branch_repeat_step", "branch_repeat_normal", "branch_repeat_canonical",
          "branch_repeat_read", "branch_repeat_fiber", "branch_repeat_cross",
          "branch_repeat_index", "branch_repeat_intrinsic", "branch_repeat_forget",
          "branch_repeat_positive", "branch_repeat_negative", "branch_repeat_necessary",
          "branch_repeat_row", "branch_repeat_output", "branch_repeat_sharp",
          "branch_repeat_witness", "branch_repeat_return",
          "branch_trace_common", "branch_trace_local", "branch_trace_factors",
          "branch_trace_control", "branch_trace_points", "branch_trace_sparse",
          "branch_trace_match", "branch_trace_count", "branch_trace_recover",
          "branch_trace_flip", "branch_trace_reverse", "branch_trace_diagonal",
          "branch_trace_sharp", "branch_trace_loss", "branch_trace_zero",
          "branch_trace_corner", "branch_trace_pair", "branch_trace_named",
          "branch_trace_join", "branch_trace_tree", "branch_trace_obstruction",
          "branch_trace_walk", "branch_trace_height", "branch_trace_shadow",
          "branch_trace_empty", "branch_trace_dual", "branch_trace_definite",
          "branch_trace_sign", "branch_trace_presence", "branch_trace_start",
          "branch_trace_short", "branch_trace_decision", "branch_trace_full",
          "branch_trace_unit", "branch_trace_return",
          "branch_inquiry_control", "branch_inquiry_literal", "branch_inquiry_parents",
          "branch_inquiry_rows", "branch_inquiry_cells", "branch_inquiry_supply",
          "branch_inquiry_agreement", "branch_inquiry_support", "branch_inquiry_exact",
          "branch_inquiry_level", "branch_inquiry_full", "branch_inquiry_omit",
          "branch_inquiry_lower", "branch_inquiry_middle", "branch_inquiry_bit",
          "branch_inquiry_prices", "branch_inquiry_labels", "branch_inquiry_answers",
          "branch_inquiry_universal", "branch_inquiry_default", "branch_inquiry_transfer",
          "branch_inquiry_zero", "branch_inquiry_identity", "branch_inquiry_extra",
          "branch_inquiry_forward", "branch_inquiry_reverse", "branch_inquiry_joint",
          "branch_inquiry_range", "branch_inquiry_predecessor", "branch_inquiry_width",
          "branch_inquiry_unit", "branch_inquiry_necessary", "branch_inquiry_families",
          "branch_inquiry_return", "branch_inquiry_records", "branch_inquiry_next",
          "branch_inquiry_size", "branch_inquiry_polynomial", "branch_inquiry_gap",
          "branch_inquiry_separation", "branch_inquiry_measured", "branch_inquiry_filter",
          "branch_inquiry_halves", "branch_inquiry_join", "branch_inquiry_descend",
          "branch_inquiry_complete", "branch_inquiry_products", "branch_inquiry_choice",
          "branch_inquiry_encounter", "branch_inquiry_triangle",
          "branch_source_record", "branch_source_read", "branch_source_normal",
          "branch_source_chain", "branch_source_axis", "branch_source_probe",
          "branch_source_part", "branch_source_capacity", "branch_source_entry",
          "branch_source_certain", "branch_source_outside", "branch_source_classify",
          "branch_source_lift", "branch_source_path", "branch_source_join",
          "branch_source_descend", "branch_source_labels", "branch_source_supply",
          "branch_source_need", "branch_source_exact", "branch_source_reflect",
          "branch_source_lower", "branch_source_width", "branch_source_sign",
          "branch_source_height", "branch_source_equivalence", "branch_source_tasks",
          "branch_source_families", "branch_source_return",
          "branch_pool_cell", "branch_pool_shift", "branch_pool_flip",
          "branch_pool_row", "branch_pool_collision", "branch_pool_product",
          "branch_pool_normal", "branch_pool_count", "branch_pool_signal",
          "branch_pool_tests", "branch_pool_split", "branch_pool_support",
          "branch_pool_full", "branch_pool_need", "branch_pool_include",
          "branch_pool_supply", "branch_pool_exact", "branch_pool_children",
          "branch_pool_index", "branch_pool_preserve", "branch_pool_literal",
          "branch_pool_parents", "branch_pool_reindex", "branch_pool_live",
          "branch_pool_obstruction", "branch_pool_cycle", "branch_pool_stage",
          "branch_pool_path", "branch_pool_compare", "branch_pool_tasks",
          "branch_pool_families", "branch_pool_return", "branch_pool_union",
          "branch_pool_lower", "branch_pool_undo", "branch_pool_symmetry",
          "branch_pool_entry", "branch_pool_two", "branch_pool_iterate",
          "branch_pool_follow", "branch_pool_minimum", "branch_pool_extension",
          "branch_match_kind", "branch_match_thin", "branch_match_base",
          "branch_match_shift", "branch_match_transport", "branch_match_flip",
          "branch_match_image", "branch_match_left", "branch_match_right",
          "branch_match_product", "branch_match_form", "branch_match_graph",
          "branch_match_signal", "branch_match_literal", "branch_match_presence",
          "branch_match_include", "branch_match_support", "branch_match_half",
          "branch_match_divide", "branch_match_mark", "branch_match_unit",
          "branch_match_check", "branch_match_plan", "branch_match_upper",
          "branch_match_hidden", "branch_match_make", "branch_match_decide",
          "branch_match_law", "branch_match_double", "branch_match_offer",
          "branch_match_gap", "branch_match_families", "branch_match_probe",
          "branch_match_window", "branch_match_return",
          "branch_twin_triple", "branch_twin_force", "branch_twin_include",
          "branch_twin_rows", "branch_twin_axis", "branch_twin_symmetry",
          "branch_twin_apart", "branch_twin_align", "branch_twin_three",
          "branch_twin_pair", "branch_twin_extend", "branch_twin_witness",
          "branch_twin_transport", "branch_twin_views", "branch_twin_reference",
          "branch_twin_product", "branch_twin_multiply", "branch_twin_flip",
          "branch_twin_members", "branch_twin_input", "branch_twin_pin",
          "branch_twin_cells", "branch_twin_steps", "branch_twin_change",
          "branch_twin_chain", "branch_twin_stage", "branch_twin_path",
          "branch_twin_total", "branch_twin_height", "branch_twin_certain",
          "branch_twin_forget", "branch_twin_exact", "branch_twin_part",
          "branch_twin_half", "branch_twin_tasks", "branch_twin_families",
          "branch_twin_return",
          "branch_reach_pad", "branch_reach_distance", "branch_reach_projection",
          "branch_reach_mark", "branch_reach_cell", "branch_reach_inhabited",
          "branch_reach_local", "branch_reach_residual", "branch_reach_certain",
          "branch_reach_avoid", "branch_reach_late", "branch_reach_constant",
          "branch_reach_need", "branch_reach_lower", "branch_reach_join",
          "branch_reach_scan", "branch_reach_upper", "branch_reach_presence",
          "branch_reach_exact", "branch_reach_single", "branch_reach_check",
          "branch_reach_tasks", "branch_reach_extra", "branch_reach_pick",
          "branch_reach_make", "branch_reach_sharp", "branch_reach_dual",
          "branch_reach_cut", "branch_reach_unit", "branch_reach_necessary",
          "branch_reach_allowance", "branch_reach_families", "branch_reach_half",
          "branch_reach_full", "branch_reach_return",
          "branch_relay_cell", "branch_relay_same", "branch_relay_shift",
          "branch_relay_rows", "branch_relay_test", "branch_relay_step",
          "branch_relay_two", "branch_relay_walk", "branch_relay_steps",
          "branch_relay_active", "branch_relay_read", "branch_relay_count",
          "branch_relay_cover", "branch_relay_unfold", "branch_relay_triple",
          "branch_relay_root", "branch_relay_pair", "branch_relay_prepare",
          "branch_relay_width", "branch_relay_literal", "branch_relay_supply",
          "branch_relay_definite", "branch_relay_silent", "branch_relay_stable",
          "branch_relay_blank", "branch_relay_exact",
          "branch_foot_product", "branch_foot_shared", "branch_foot_input",
          "branch_foot_prefix", "branch_foot_stage", "branch_foot_reverse",
          "branch_foot_bit", "branch_foot_value", "branch_foot_reading",
          "branch_foot_continue", "branch_foot_simulate", "branch_foot_transfer",
          "branch_foot_need", "branch_foot_family", "branch_foot_embed",
          "branch_foot_budget", "branch_foot_compare", "branch_foot_parents",
          "branch_foot_changes", "branch_foot_score", "branch_foot_valid",
          "branch_foot_default", "branch_foot_limit", "branch_foot_tasks",
          "branch_foot_intrinsic", "branch_foot_return",
          "complexity_return", "complexity_model"]
ROOTS = [MODEL, JOINT + "hs_member_write"]
# Local direct references in the preceding return proof (0d0c87f54).
# Reductions are allowed. A new direct reference to an inherited primitive
# must be detected even when the transitive selection closure is unchanged.
DIRECT_HOST = frozenset("""
    And And.casesOn And.intro And.left And.right
    Exists Exists.casesOn Exists.elim Exists.intro False False.elim
    Iff Iff.intro Iff.mp Iff.mpr Iff.rfl Iff.symm Iff.trans Not
    Or Or.casesOn Or.elim Or.inl Or.inr Or.resolve_left Or.resolve_right
""".split())
# Reviewed complete kernel statements. This also catches conditions added
# inside a conclusion, after the three locked binder domains.
STATEMENTS = {
    ENTRY: "7ae37a5388365e88c41d414f6e343aad17da1be93b6a37d9be84ad0727b6449e",
    MODEL: "83d33ef6794f45085a0c1de50749a363bd51017938db06e7a98406c09f42879a",
}


def files():
    return prior.inputs()[:-1] + NEW


def setup():
    lock.sources()
    sys.path.insert(0, str(prior.BASE))
    import check as base
    require(base.digest(base.LEAN) == base.COMPILER and base.BUDGET == 9536, "Compiler or budget")
    base.guard.LEAN_MB = base.guard.RSS_MB = base.BUDGET
    require(base.digest(prior.pivot.AUDIT) == prior.pivot.AUDIT_SHA, "Changed audit driver")
    require(base.digest(base.BUILD / "proofs") ==
            "74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490",
            "Changed predecessor proof data")
    sources = files()
    external = {m for p in sources for m in re.findall(r"^import (\w+)$", p.read_text(), re.M)}
    providers = {p.name: p for folder in ("axisread", "normalize", "recovery")
                 for p in (ROOT / folder).glob("*.lean")}
    for name in sorted(external - {p.stem for p in sources}):
        built = base.BUILD / (name + ".lean")
        tag = json.loads(built.with_suffix(".json").read_text())
        require(providers.get(built.name, ROOT / built.name).read_bytes() == built.read_bytes()
                and base.digest(built.with_suffix(".olean")) == tag[1], "Refresh " + name)
    return base


def general_replay():
    """Replay the general result without importing the field witness into the general kernel."""
    roots = "`" + ENTRY
    return f"""
  let general ← collect src [{roots}]
  let (standalone, _) ← replay general
  for (n, _) in standalone.constants.toList do
    if [`Nat, `OfNat, `HAdd, `HMul, `Add, `Mul].any (fun p => p.isPrefixOf n) ||
       n == `{MODEL} || n == `{NS}polar_closed then
      throwError s!"External construction in datum proof: {{n}}"
  let recorded ← record general standalone
  IO.println s!"Independent kernel without Nat or the field model: {{general.size}} declarations, {{recorded}} theorems"
"""


def arithmetic_boundary(data):
    """Every path to Nat in the closed example must pass through polar_closed."""
    general = lock.closure(data, ENTRY)
    unrestricted = lock.closure(data, MODEL)
    anchor = NS + "polar_closed"
    todo, outside = [MODEL], set()
    while todo:
        n = todo.pop()
        if n == anchor or n in outside:
            continue
        outside.add(n)
        todo.extend(data[n][3])
    require("Nat" in unrestricted and "Nat" in lock.closure(data, anchor),
            "Review the changed basis for the closed example")
    require(not ({MODEL, anchor, "Nat"} & general) and "Nat" not in outside,
            "Nat bypassed the isolated field model")
    require(all(not n.startswith("Concise.FieldModel.") for n in general),
            "Field witness used by a general theorem")
    return {"general_declarations": len(general),
            "general_theorems": sum(data[n][1] == "theorem" for n in general),
            "closed_nat_namespace": sum(n.split(".")[0] == "Nat" for n in unrestricted),
            "model_entry": anchor}


def driver(stage):
    script = prior.pivot.AUDIT.read_text().replace("import Response\nimport Model", "import BranchReturn")
    script = script.replace(".hs_response_exists]?", ".RH.complexity_return]?").replace(
        "Corrupted existence proof", "Corrupted complexity_return proof").replace(
        "Missing constructed solution", "Missing complexity_return")
    marker = "  let (checked, generated) ← replay input\n"
    require(ENTRY + "]?" in script and script.count(marker) == 1, "Check audit hooks")
    # Print the complete conclusions of the roots and the longer support comparisons. Keep the
    # locked selection's original rendering for bytewise comparisons.
    printer = "opt.setBool `pp.proofs true"
    require(script.count(printer) == 1, "Check statement printer")
    script = script.replace(printer, f"""
        let opt := opt.setBool `pp.proofs true
        if n == `{ENTRY} || n == `{MODEL} || n == `{NS}branch_support_gap ||
            n == `{NS}branch_kept_contact || n == `{NS}branch_return_support ||
            n == `{NS}branch_combine_return || n == `{NS}branch_reversible ||
            n == `{NS}branch_detector_size || n == `{NS}branch_selector_size ||
            n == `{NS}branch_witness_return || n == `{NS}branch_sign_output ||
            n == `{NS}branch_adaptive_return || n == `{NS}branch_report_return ||
            n == `{NS}branch_walk_reads || n == `{NS}branch_follow_depth ||
            n == `{NS}branch_scan_return || n == `{NS}branch_compare_inputs ||
            n == `{NS}branch_shared_return || n == `{NS}branch_join_exact ||
            n == `{NS}branch_after_pair ||
            n == `{NS}branch_check_path || n == `{NS}branch_check_record ||
            n == `{NS}branch_verification_return ||
            n == `{NS}branch_interleaved_return || n == `{NS}branch_run_walk ||
            n == `{NS}branch_run_lower || n == `{NS}branch_run_decision ||
            n == `{NS}branch_local_extend || n == `{NS}branch_local_return ||
            n == `{NS}branch_local_exact || n == `{NS}branch_local_scan ||
            n == `{NS}branch_local_route || n == `{NS}branch_local_reduce ||
            n == `{NS}branch_fresh_reduce || n == `{NS}branch_fresh_history ||
            n == `{NS}branch_fresh_return || n == `{NS}branch_fresh_total ||
            n == `{NS}branch_wire_exact || n == `{NS}branch_wire_return ||
            n == `{NS}branch_wire_necessary || n == `{NS}branch_wire_joint ||
            n == `{NS}branch_wire_digits || n == `{NS}branch_wire_read ||
            n == `{NS}branch_wire_execute || n == `{NS}branch_wire_allow ||
            n == `{NS}branch_wire_cost || n == `{NS}branch_wire_gap ||
            n == `{NS}branch_wire_relay ||
            n == `{NS}branch_fiber_split || n == `{NS}branch_fiber_trace ||
            n == `{NS}branch_fiber_protect || n == `{NS}branch_fiber_exact ||
            n == `{NS}branch_fiber_check || n == `{NS}branch_fiber_path ||
            n == `{NS}branch_fiber_cross || n == `{NS}branch_fiber_transfer ||
            n == `{NS}branch_fiber_separation || n == `{NS}branch_fiber_rates ||
            n == `{NS}branch_fiber_all || n == `{NS}branch_fiber_return ||
            n == `{NS}branch_slot_pull ||
            n == `{NS}branch_slot_fill ||
            n == `{NS}branch_slot_parent ||
            n == `{NS}branch_slot_read ||
            n == `{NS}branch_slot_necessary ||
            n == `{NS}branch_slot_choose ||
            n == `{NS}branch_slot_depth ||
            n == `{NS}branch_slot_single ||
            n == `{NS}branch_slot_compose ||
            n == `{NS}branch_slot_place ||
            n == `{NS}branch_slot_apply ||
            n == `{NS}branch_slot_pad ||
            n == `{NS}branch_slot_constant ||
            n == `{NS}branch_slot_image ||
            n == `{NS}branch_slot_list ||
            n == `{NS}branch_slot_set ||
            n == `{NS}branch_slot_zero ||
            n == `{NS}branch_slot_direct ||
            n == `{NS}branch_slot_exact ||
            n == `{NS}branch_slot_minimum ||
            n == `{NS}branch_slot_check ||
            n == `{NS}branch_slot_supplied ||
            n == `{NS}branch_slot_threshold ||
            n == `{NS}branch_slot_pinned ||
            n == `{NS}branch_slot_return ||
            n == `{NS}branch_span_bit ||
            n == `{NS}branch_span_select ||
            n == `{NS}branch_span_tag ||
            n == `{NS}branch_span_step ||
            n == `{NS}branch_span_product ||
            n == `{NS}branch_span_compare ||
            n == `{NS}branch_span_mask ||
            n == `{NS}branch_span_capacity ||
            n == `{NS}branch_span_slice ||
            n == `{NS}branch_span_rows ||
            n == `{NS}branch_span_patch ||
            n == `{NS}branch_span_conditional ||
            n == `{NS}branch_span_joint ||
            n == `{NS}branch_span_parallel ||
            n == `{NS}branch_span_recode ||
            n == `{NS}branch_span_least ||
            n == `{NS}branch_span_subset ||
            n == `{NS}branch_span_hit ||
            n == `{NS}branch_span_serial ||
            n == `{NS}branch_span_members ||
            n == `{NS}branch_span_count ||
            n == `{NS}branch_span_decision ||
            n == `{NS}branch_span_minimum ||
            n == `{NS}branch_span_depth ||
            n == `{NS}branch_span_zero ||
            n == `{NS}branch_span_repair ||
            n == `{NS}branch_span_loss ||
            n == `{NS}branch_span_interfaces ||
            n == `{NS}branch_span_archive ||
            n == `{NS}branch_span_value ||
            n == `{NS}branch_span_exact ||
            n == `{NS}branch_span_choice ||
            n == `{NS}branch_span_supplied ||
            n == `{NS}branch_span_transfer ||
            n == `{NS}branch_span_return ||
            n == `{NS}branch_prefix_order ||
            n == `{NS}branch_prefix_complete ||
            n == `{NS}branch_prefix_loss ||
            n == `{NS}branch_prefix_pair ||
            n == `{NS}branch_prefix_cuts ||
            n == `{NS}branch_prefix_return ||
            n == `{NS}branch_residual_test ||
            n == `{NS}branch_residual_compose ||
            n == `{NS}branch_residual_pair ||
            n == `{NS}branch_residual_minimum ||
            n == `{NS}branch_residual_value ||
            n == `{NS}branch_residual_pin ||
            n == `{NS}branch_residual_replace ||
            n == `{NS}branch_residual_trans ||
            n == `{NS}branch_residual_chain ||
            n == `{NS}branch_residual_pack ||
            n == `{NS}branch_residual_routes ||
            n == `{NS}branch_residual_outcome ||
            n == `{NS}branch_residual_step ||
            n == `{NS}branch_residual_start ||
            n == `{NS}branch_residual_all ||
            n == `{NS}branch_residual_return ||
            n == `{NS}branch_execute_mono ||
            n == `{NS}branch_execute_graft ||
            n == `{NS}branch_execute_level ||
            n == `{NS}branch_execute_trace ||
            n == `{NS}branch_execute_restricted ||
            n == `{NS}branch_execute_decode ||
            n == `{NS}branch_execute_extend ||
            n == `{NS}branch_execute_change ||
            n == `{NS}branch_execute_combine ||
            n == `{NS}branch_execute_direct ||
            n == `{NS}branch_execute_joint ||
            n == `{NS}branch_execute_normal ||
            n == `{NS}branch_execute_suffices ||
            n == `{NS}branch_execute_exact ||
            n == `{NS}branch_execute_return ||
            n == `{NS}branch_rate_selector ||
            n == `{NS}branch_rate_image ||
            n == `{NS}branch_rate_two ||
            n == `{NS}branch_rate_corners ||
            n == `{NS}branch_rate_sides ||
            n == `{NS}branch_rate_compare ||
            n == `{NS}branch_rate_split ||
            n == `{NS}branch_rate_cover ||
            n == `{NS}branch_rate_reduce ||
            n == `{NS}branch_rate_pad ||
            n == `{NS}branch_rate_upper ||
            n == `{NS}branch_rate_half ||
            n == `{NS}branch_rate_pull ||
            n == `{NS}branch_rate_pattern ||
            n == `{NS}branch_rate_section ||
            n == `{NS}branch_rate_move ||
            n == `{NS}branch_rate_full ||
            n == `{NS}branch_rate_sharp ||
            n == `{NS}branch_rate_sum ||
            n == `{NS}branch_rate_first ||
            n == `{NS}branch_rate_next ||
            n == `{NS}branch_rate_families ||
            n == `{NS}branch_rate_criterion ||
            n == `{NS}branch_rate_fixed ||
            n == `{NS}branch_rate_equality ||
            n == `{NS}branch_rate_return ||
            n == `{NS}branch_scale_encode ||
            n == `{NS}branch_scale_record ||
            n == `{NS}branch_scale_rise ||
            n == `{NS}branch_scale_product ||
            n == `{NS}branch_scale_marks ||
            n == `{NS}branch_scale_unique ||
            n == `{NS}branch_scale_measure ||
            n == `{NS}branch_scale_step ||
            n == `{NS}branch_scale_later ||
            n == `{NS}branch_scale_tower ||
            n == `{NS}branch_scale_square ||
            n == `{NS}branch_scale_widen ||
            n == `{NS}branch_scale_pair ||
            n == `{NS}branch_scale_promote ||
            n == `{NS}branch_scale_start ||
            n == `{NS}branch_scale_combine ||
            n == `{NS}branch_scale_bound ||
            n == `{NS}branch_scale_gap ||
            n == `{NS}branch_scale_check ||
            n == `{NS}branch_scale_separate ||
            n == `{NS}branch_scale_whole ||
            n == `{NS}branch_scale_return ||
            n == `{NS}branch_scale_prefix ||
            n == `{NS}branch_scale_fold ||
            n == `{NS}branch_scale_reading ||
            n == `{NS}branch_scale_verdict ||
            n == `{NS}branch_scale_need ||
            n == `{NS}branch_scale_decisions ||
            n == `{NS}branch_scale_contrast ||
            n == `{NS}branch_scale_widths ||
            n == `{NS}branch_scale_decision ||
            n == `{NS}branch_height_top ||
            n == `{NS}branch_height_common ||
            n == `{NS}branch_height_tags ||
            n == `{NS}branch_height_zero ||
            n == `{NS}branch_height_step ||
            n == `{NS}branch_height_sides ||
            n == `{NS}branch_height_test ||
            n == `{NS}branch_height_law ||
            n == `{NS}branch_height_normalize ||
            n == `{NS}branch_height_paths ||
            n == `{NS}branch_height_minimum ||
            n == `{NS}branch_height_unique ||
            n == `{NS}branch_height_cut ||
            n == `{NS}branch_height_balance ||
            n == `{NS}branch_height_bit ||
            n == `{NS}branch_height_report ||
            n == `{NS}branch_height_question ||
            n == `{NS}branch_height_definite ||
            n == `{NS}branch_height_all ||
            n == `{NS}branch_height_least ||
            n == `{NS}branch_height_equal ||
            n == `{NS}branch_height_three ||
            n == `{NS}branch_height_cover ||
            n == `{NS}branch_height_supply ||
            n == `{NS}branch_height_require ||
            n == `{NS}branch_height_families ||
            n == `{NS}branch_height_task ||
            n == `{NS}branch_height_return ||
            n == `{NS}branch_sparse_bound ||
            n == `{NS}branch_sparse_target ||
            n == `{NS}branch_sparse_cells ||
            n == `{NS}branch_sparse_block ||
            n == `{NS}branch_sparse_omit ||
            n == `{NS}branch_sparse_collision ||
            n == `{NS}branch_sparse_sharp ||
            n == `{NS}branch_sparse_native ||
            n == `{NS}branch_sparse_read ||
            n == `{NS}branch_sparse_form ||
            n == `{NS}branch_sparse_decision ||
            n == `{NS}branch_sparse_skip ||
            n == `{NS}branch_sparse_default ||
            n == `{NS}branch_sparse_child ||
            n == `{NS}branch_sparse_witness ||
            n == `{NS}branch_sparse_index ||
            n == `{NS}branch_sparse_domain ||
            n == `{NS}branch_sparse_limits ||
            n == `{NS}branch_sparse_together ||
            n == `{NS}branch_sparse_price ||
            n == `{NS}branch_sparse_return ||
            n == `{NS}branch_sparse_probe ||
            n == `{NS}branch_sparse_axis ||
            n == `{NS}branch_sparse_literal ||
            n == `{NS}branch_sparse_pin ||
            n == `{NS}branch_sparse_input ||
            n == `{NS}branch_sparse_criteria ||
            n == `{NS}branch_sparse_crossing ||
            n == `{NS}branch_repeat_points ||
            n == `{NS}branch_repeat_bound ||
            n == `{NS}branch_repeat_product ||
            n == `{NS}branch_repeat_axis ||
            n == `{NS}branch_repeat_reverse ||
            n == `{NS}branch_repeat_raw ||
            n == `{NS}branch_repeat_step ||
            n == `{NS}branch_repeat_normal ||
            n == `{NS}branch_repeat_canonical ||
            n == `{NS}branch_repeat_read ||
            n == `{NS}branch_repeat_fiber ||
            n == `{NS}branch_repeat_cross ||
            n == `{NS}branch_repeat_index ||
            n == `{NS}branch_repeat_intrinsic ||
            n == `{NS}branch_repeat_forget ||
            n == `{NS}branch_repeat_positive ||
            n == `{NS}branch_repeat_negative ||
            n == `{NS}branch_repeat_necessary ||
            n == `{NS}branch_repeat_row ||
            n == `{NS}branch_repeat_output ||
            n == `{NS}branch_repeat_sharp ||
            n == `{NS}branch_repeat_witness ||
            n == `{NS}branch_repeat_return ||
            n == `{NS}branch_trace_common ||
            n == `{NS}branch_trace_local ||
            n == `{NS}branch_trace_factors ||
            n == `{NS}branch_trace_control ||
            n == `{NS}branch_trace_points ||
            n == `{NS}branch_trace_sparse ||
            n == `{NS}branch_trace_match ||
            n == `{NS}branch_trace_count ||
            n == `{NS}branch_trace_recover ||
            n == `{NS}branch_trace_flip ||
            n == `{NS}branch_trace_reverse ||
            n == `{NS}branch_trace_diagonal ||
            n == `{NS}branch_trace_sharp ||
            n == `{NS}branch_trace_loss ||
            n == `{NS}branch_trace_zero ||
            n == `{NS}branch_trace_corner ||
            n == `{NS}branch_trace_pair ||
            n == `{NS}branch_trace_named ||
            n == `{NS}branch_trace_join ||
            n == `{NS}branch_trace_tree ||
            n == `{NS}branch_trace_obstruction ||
            n == `{NS}branch_trace_walk ||
            n == `{NS}branch_trace_height ||
            n == `{NS}branch_trace_shadow ||
            n == `{NS}branch_trace_empty ||
            n == `{NS}branch_trace_dual ||
            n == `{NS}branch_trace_definite ||
            n == `{NS}branch_trace_sign ||
            n == `{NS}branch_trace_presence ||
            n == `{NS}branch_trace_start ||
            n == `{NS}branch_trace_short ||
            n == `{NS}branch_trace_decision ||
            n == `{NS}branch_trace_full ||
            n == `{NS}branch_trace_unit ||
            n == `{NS}branch_trace_return ||
            n == `{NS}branch_inquiry_control ||
            n == `{NS}branch_inquiry_literal ||
            n == `{NS}branch_inquiry_parents ||
            n == `{NS}branch_inquiry_rows ||
            n == `{NS}branch_inquiry_cells ||
            n == `{NS}branch_inquiry_supply ||
            n == `{NS}branch_inquiry_agreement ||
            n == `{NS}branch_inquiry_support ||
            n == `{NS}branch_inquiry_exact ||
            n == `{NS}branch_inquiry_level ||
            n == `{NS}branch_inquiry_full ||
            n == `{NS}branch_inquiry_omit ||
            n == `{NS}branch_inquiry_lower ||
            n == `{NS}branch_inquiry_middle ||
            n == `{NS}branch_inquiry_bit ||
            n == `{NS}branch_inquiry_prices ||
            n == `{NS}branch_inquiry_labels ||
            n == `{NS}branch_inquiry_answers ||
            n == `{NS}branch_inquiry_universal ||
            n == `{NS}branch_inquiry_default ||
            n == `{NS}branch_inquiry_transfer ||
            n == `{NS}branch_inquiry_zero ||
            n == `{NS}branch_inquiry_identity ||
            n == `{NS}branch_inquiry_extra ||
            n == `{NS}branch_inquiry_forward ||
            n == `{NS}branch_inquiry_reverse ||
            n == `{NS}branch_inquiry_joint ||
            n == `{NS}branch_inquiry_range ||
            n == `{NS}branch_inquiry_predecessor ||
            n == `{NS}branch_inquiry_width ||
            n == `{NS}branch_inquiry_unit ||
            n == `{NS}branch_inquiry_necessary ||
            n == `{NS}branch_inquiry_families ||
            n == `{NS}branch_inquiry_return ||
            n == `{NS}branch_inquiry_records ||
            n == `{NS}branch_inquiry_next ||
            n == `{NS}branch_inquiry_size ||
            n == `{NS}branch_inquiry_polynomial ||
            n == `{NS}branch_inquiry_gap ||
            n == `{NS}branch_inquiry_separation ||
            n == `{NS}branch_inquiry_measured ||
            n == `{NS}branch_inquiry_filter ||
            n == `{NS}branch_inquiry_halves ||
            n == `{NS}branch_inquiry_join ||
            n == `{NS}branch_inquiry_descend ||
            n == `{NS}branch_inquiry_complete ||
            n == `{NS}branch_inquiry_products ||
            n == `{NS}branch_inquiry_choice ||
            n == `{NS}branch_inquiry_encounter ||
            n == `{NS}branch_inquiry_triangle ||
            n == `{NS}branch_source_record ||
            n == `{NS}branch_source_read ||
            n == `{NS}branch_source_normal ||
            n == `{NS}branch_source_chain ||
            n == `{NS}branch_source_axis ||
            n == `{NS}branch_source_probe ||
            n == `{NS}branch_source_part ||
            n == `{NS}branch_source_capacity ||
            n == `{NS}branch_source_entry ||
            n == `{NS}branch_source_certain ||
            n == `{NS}branch_source_outside ||
            n == `{NS}branch_source_classify ||
            n == `{NS}branch_source_lift ||
            n == `{NS}branch_source_path ||
            n == `{NS}branch_source_join ||
            n == `{NS}branch_source_descend ||
            n == `{NS}branch_source_labels ||
            n == `{NS}branch_source_supply ||
            n == `{NS}branch_source_need ||
            n == `{NS}branch_source_exact ||
            n == `{NS}branch_source_reflect ||
            n == `{NS}branch_source_lower ||
            n == `{NS}branch_source_width ||
            n == `{NS}branch_source_sign ||
            n == `{NS}branch_source_height ||
            n == `{NS}branch_source_equivalence ||
            n == `{NS}branch_source_tasks ||
            n == `{NS}branch_source_families ||
            n == `{NS}branch_source_return ||
            n == `{NS}branch_pool_cell ||
            n == `{NS}branch_pool_shift ||
            n == `{NS}branch_pool_flip ||
            n == `{NS}branch_pool_row ||
            n == `{NS}branch_pool_collision ||
            n == `{NS}branch_pool_product ||
            n == `{NS}branch_pool_normal ||
            n == `{NS}branch_pool_count ||
            n == `{NS}branch_pool_signal ||
            n == `{NS}branch_pool_tests ||
            n == `{NS}branch_pool_split ||
            n == `{NS}branch_pool_support ||
            n == `{NS}branch_pool_full ||
            n == `{NS}branch_pool_need ||
            n == `{NS}branch_pool_include ||
            n == `{NS}branch_pool_supply ||
            n == `{NS}branch_pool_exact ||
            n == `{NS}branch_pool_children ||
            n == `{NS}branch_pool_index ||
            n == `{NS}branch_pool_preserve ||
            n == `{NS}branch_pool_literal ||
            n == `{NS}branch_pool_parents ||
            n == `{NS}branch_pool_reindex ||
            n == `{NS}branch_pool_live ||
            n == `{NS}branch_pool_obstruction ||
            n == `{NS}branch_pool_cycle ||
            n == `{NS}branch_pool_stage ||
            n == `{NS}branch_pool_path ||
            n == `{NS}branch_pool_compare ||
            n == `{NS}branch_pool_tasks ||
            n == `{NS}branch_pool_families ||
            n == `{NS}branch_pool_return ||
            n == `{NS}branch_pool_union ||
            n == `{NS}branch_pool_lower ||
            n == `{NS}branch_pool_undo ||
            n == `{NS}branch_pool_symmetry ||
            n == `{NS}branch_pool_entry ||
            n == `{NS}branch_pool_two ||
            n == `{NS}branch_pool_iterate ||
            n == `{NS}branch_pool_follow ||
            n == `{NS}branch_pool_minimum ||
            n == `{NS}branch_pool_extension ||
            n == `{NS}branch_match_kind ||
            n == `{NS}branch_match_thin ||
            n == `{NS}branch_match_base ||
            n == `{NS}branch_match_shift ||
            n == `{NS}branch_match_transport ||
            n == `{NS}branch_match_flip ||
            n == `{NS}branch_match_image ||
            n == `{NS}branch_match_left ||
            n == `{NS}branch_match_right ||
            n == `{NS}branch_match_product ||
            n == `{NS}branch_match_form ||
            n == `{NS}branch_match_graph ||
            n == `{NS}branch_match_signal ||
            n == `{NS}branch_match_literal ||
            n == `{NS}branch_match_presence ||
            n == `{NS}branch_match_include ||
            n == `{NS}branch_match_support ||
            n == `{NS}branch_match_half ||
            n == `{NS}branch_match_divide ||
            n == `{NS}branch_match_mark ||
            n == `{NS}branch_match_unit ||
            n == `{NS}branch_match_check ||
            n == `{NS}branch_match_plan ||
            n == `{NS}branch_match_upper ||
            n == `{NS}branch_match_hidden ||
            n == `{NS}branch_match_make ||
            n == `{NS}branch_match_decide ||
            n == `{NS}branch_match_law ||
            n == `{NS}branch_match_double ||
            n == `{NS}branch_match_offer ||
            n == `{NS}branch_match_gap ||
            n == `{NS}branch_match_families ||
            n == `{NS}branch_match_probe ||
            n == `{NS}branch_match_window ||
            n == `{NS}branch_match_return ||
            n == `{NS}branch_twin_triple ||
            n == `{NS}branch_twin_force ||
            n == `{NS}branch_twin_include ||
            n == `{NS}branch_twin_rows ||
            n == `{NS}branch_twin_axis ||
            n == `{NS}branch_twin_symmetry ||
            n == `{NS}branch_twin_apart ||
            n == `{NS}branch_twin_align ||
            n == `{NS}branch_twin_three ||
            n == `{NS}branch_twin_pair ||
            n == `{NS}branch_twin_extend ||
            n == `{NS}branch_twin_witness ||
            n == `{NS}branch_twin_transport ||
            n == `{NS}branch_twin_views ||
            n == `{NS}branch_twin_reference ||
            n == `{NS}branch_twin_product ||
            n == `{NS}branch_twin_multiply ||
            n == `{NS}branch_twin_flip ||
            n == `{NS}branch_twin_members ||
            n == `{NS}branch_twin_input ||
            n == `{NS}branch_twin_pin ||
            n == `{NS}branch_twin_cells ||
            n == `{NS}branch_twin_steps ||
            n == `{NS}branch_twin_change ||
            n == `{NS}branch_twin_chain ||
            n == `{NS}branch_twin_stage ||
            n == `{NS}branch_twin_path ||
            n == `{NS}branch_twin_total ||
            n == `{NS}branch_twin_height ||
            n == `{NS}branch_twin_certain ||
            n == `{NS}branch_twin_forget ||
            n == `{NS}branch_twin_exact ||
            n == `{NS}branch_twin_part ||
            n == `{NS}branch_twin_half ||
            n == `{NS}branch_twin_tasks ||
            n == `{NS}branch_twin_families ||
            n == `{NS}branch_twin_return ||
            n == `{NS}branch_reach_pad ||
            n == `{NS}branch_reach_distance ||
            n == `{NS}branch_reach_projection ||
            n == `{NS}branch_reach_mark ||
            n == `{NS}branch_reach_cell ||
            n == `{NS}branch_reach_inhabited ||
            n == `{NS}branch_reach_local ||
            n == `{NS}branch_reach_residual ||
            n == `{NS}branch_reach_certain ||
            n == `{NS}branch_reach_avoid ||
            n == `{NS}branch_reach_late ||
            n == `{NS}branch_reach_constant ||
            n == `{NS}branch_reach_need ||
            n == `{NS}branch_reach_lower ||
            n == `{NS}branch_reach_join ||
            n == `{NS}branch_reach_scan ||
            n == `{NS}branch_reach_upper ||
            n == `{NS}branch_reach_presence ||
            n == `{NS}branch_reach_exact ||
            n == `{NS}branch_reach_single ||
            n == `{NS}branch_reach_check ||
            n == `{NS}branch_reach_tasks ||
            n == `{NS}branch_reach_extra ||
            n == `{NS}branch_reach_pick ||
            n == `{NS}branch_reach_make ||
            n == `{NS}branch_reach_sharp ||
            n == `{NS}branch_reach_dual ||
            n == `{NS}branch_reach_cut ||
            n == `{NS}branch_reach_unit ||
            n == `{NS}branch_reach_necessary ||
            n == `{NS}branch_reach_allowance ||
            n == `{NS}branch_reach_families ||
            n == `{NS}branch_reach_half ||
            n == `{NS}branch_reach_full ||
            n == `{NS}branch_reach_return ||
            n == `{NS}branch_relay_cell ||
            n == `{NS}branch_relay_same ||
            n == `{NS}branch_relay_shift ||
            n == `{NS}branch_relay_rows ||
            n == `{NS}branch_relay_test ||
            n == `{NS}branch_relay_step ||
            n == `{NS}branch_relay_two ||
            n == `{NS}branch_relay_walk ||
            n == `{NS}branch_relay_steps ||
            n == `{NS}branch_relay_active ||
            n == `{NS}branch_relay_read ||
            n == `{NS}branch_relay_count ||
            n == `{NS}branch_relay_cover ||
            n == `{NS}branch_relay_unfold ||
            n == `{NS}branch_relay_triple ||
            n == `{NS}branch_relay_root ||
            n == `{NS}branch_relay_pair ||
            n == `{NS}branch_relay_prepare ||
            n == `{NS}branch_relay_width ||
            n == `{NS}branch_relay_literal ||
            n == `{NS}branch_relay_supply ||
            n == `{NS}branch_relay_definite ||
            n == `{NS}branch_relay_silent ||
            n == `{NS}branch_relay_stable ||
            n == `{NS}branch_relay_blank ||
            n == `{NS}branch_relay_exact ||
            n == `{NS}branch_foot_product ||
            n == `{NS}branch_foot_shared ||
            n == `{NS}branch_foot_input ||
            n == `{NS}branch_foot_prefix ||
            n == `{NS}branch_foot_stage ||
            n == `{NS}branch_foot_reverse ||
            n == `{NS}branch_foot_bit ||
            n == `{NS}branch_foot_value ||
            n == `{NS}branch_foot_reading ||
            n == `{NS}branch_foot_continue ||
            n == `{NS}branch_foot_simulate ||
            n == `{NS}branch_foot_transfer ||
            n == `{NS}branch_foot_need ||
            n == `{NS}branch_foot_family ||
            n == `{NS}branch_foot_embed ||
            n == `{NS}branch_foot_budget ||
            n == `{NS}branch_foot_compare ||
            n == `{NS}branch_foot_parents ||
            n == `{NS}branch_foot_changes ||
            n == `{NS}branch_foot_score ||
            n == `{NS}branch_foot_valid ||
            n == `{NS}branch_foot_default ||
            n == `{NS}branch_foot_limit ||
            n == `{NS}branch_foot_tasks ||
            n == `{NS}branch_foot_intrinsic ||
            n == `{NS}branch_foot_return then
          (opt.setBool `pp.deepTerms true).set `pp.maxSteps (1000000 : Nat)
        else opt""")
    target = stage / "SectorCheck.lean"
    target.write_text(script.replace(marker, general_replay() + marker + lock.kernel_probe([ENTRY])))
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
        old = os.environ.get("LEAN_PATH")
        fd = base.guard.exclusive(base.guard.LOCK)
        try:
            os.chdir(stage)
            os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(base.BUILD)])
            for p in [*sources, check]:
                print("Checking", p.name, flush=True)
                args = [*base.FLAGS, "-R", ".", "-o", p.stem + ".olean", p.name]
                require(base.guard.supervise(base.guard.command(str(base.LEAN), args), fd) == 0,
                        "Failed " + p.name)
            return (stage / "audit.json").read_bytes()
        finally:
            os.close(fd)
            os.chdir(cwd)
            if old is None:
                os.environ.pop("LEAN_PATH", None)
            else:
                os.environ["LEAN_PATH"] = old


def local_names():
    require(set(NEW) == set(HERE.glob("*.lean")), "Incomplete source list")
    names = {}
    approved = {"RHPolarSelection"}
    for p in NEW:
        text = p.read_text()
        lock.local_header(text, approved)
        approved.add(p.stem)
        require(not re.search(r"\b(?:axiom|sorry|admit|unsafe|opaque|class|instance|structure|"
                              r"inductive|abbrev|partial|macro|syntax|Classical|Nat)\b",
                              text), "Review source " + p.name)
        declarations = re.findall(r"^(def|theorem) (\w+)", text, re.M)
        require([n for _, n in declarations] == re.findall(r"^#print axioms (\w+)$", text, re.M),
                "Incomplete axiom reports in " + p.name)
        for kind, name in declarations:
            require(name not in names, "Duplicate " + name)
            require(kind == "theorem", "Only theorems are expected here")
            names[name] = kind
    return names


def validate(data, args, names):
    lock.validate(data, args, [ENTRY])
    lock.no_new_foundation(data, [ENTRY])
    require(args[MODEL] == [], "The example has a new premise")
    for key, digest in STATEMENTS.items():
        require(sha(data[key][2].encode()) == digest, "Changed conclusion of " + key)
    model = lock.closure(data, MODEL)
    require({ENTRY, NS + "polar_recover", NS + "polar_closed"} <= model,
            "The example must instantiate the datum derivation")
    general = lock.closure(data, ENTRY)
    for n, kind in names.items():
        key = NS + n
        require(key in (model if key == MODEL else general) and data[key][1] == kind,
                "Unreachable or mistyped " + n)
        require("⋯" not in data[key][2], "Abbreviated local statement " + n)
    extra = general - lock.closure(data, lock.ANCHOR)
    # No new primitives, inductive types, external libraries or solver facts.
    allowed = set(names) - {"complexity_model"}
    require(extra == {NS + name for name in allowed}, "Unlisted selection dependency")
    require(set.union(*(lock.closure(data, n) for n in ROOTS)) == data.keys(),
            "Unexpected declaration outside the tree")
    # Check the direct sources of the comparison, projection and witness.
    for target, required in {
        "branch_unique": {"rd_common", "branch_cases"},
        "branch_pin": {"hs_ray_split", "branch_difference"},
        "branch_pin_unique": {"hs_probe_identify"},
        "branch_normal": {"ap_divide", "am_cancel", "ah_anisotropic", "branch_entry"},
        "branch_common": {"branch_pin", "branch_pin_unique", "branch_normal", "branch_extend"},
        "branch_faces": {"au_pair", "hs_face_order"},
        "branch_through": {"views_inverse", "views_product", "branch_row"},
        "branch_match": {"branch_second", "branch_pin", "branch_normal", "branch_unique", "branch_row"},
        "branch_second": {"frame_complete"},
        "branch_scale": {"views_paired", "am_of", "branch_row"},
        "branch_level": {"branch_scale", "ap_linear", "am_cancel"},
        "branch_identify": {"branch_level", "ap_unique"},
        "branch_square": {"branch_twice", "ap_sep"},
        "branch_other": {"rr_square_product", "views_table"},
        "branch_alternatives": {"branch_empty", "branch_square", "branch_other", "rr_square_split"},
        "branch_unit": {"branch_twice", "branch_square", "branch_compact", "rr_square_split"},
        "branch_join": {"branch_cut", "branch_lower", "branch_shift", "branch_add"},
        "branch_partition": {"rr_root", "branch_other", "rr_square_split", "rpow_congr", "rpow_add_iff"},
        "branch_count": {"branch_join", "branch_partition", "branch_first", "rpow_induct", "ad_right"},
        "branch_diag_square": {"aq_norm", "ap_unique"},
        "branch_diag_step": {"branch_diag_square", "ro_proper", "ro_diag", "rr_square_split"},
        "branch_diagonal": {"branch_diag_step", "rpow_induct", "rpow_add_iff"},
        "branch_self": {"branch_diagonal", "branch_entry", "rc_induct"},
        "branch_realize": {"ra_axis", "views_table", "rpow_cases"},
        "branch_local": {"branch_product", "branch_square", "views_through", "branch_empty"},
        "branch_feedback": {"branch_product", "branch_local", "rpow_product", "rpow_add_iff"},
        "branch_tables": {"branch_realize", "branch_count", "branch_same_scale"},
        "branch_path": {"branch_lift", "branch_feedback", "views_table", "rpow_induct", "branch_add"},
        "branch_growth": {"branch_path", "branch_tables", "branch_self", "branch_feedback", "branch_diagonal", "rpow_total"},
        "branch_lift": {"branch_local", "branch_same_scale", "branch_identify"},
        "branch_mixed": {"branch_product", "branch_compact", "rr_square_split", "am_cancel", "ad_right"},
        "branch_obstruction": {"views_self", "views_through"},
        "branch_composition": {"branch_obstruction", "branch_lift", "branch_alternatives", "branch_mixed"},
        "branch_reverse_value": {"ap_formula", "aq_comm", "ap_unique"},
        "branch_mirror": {"av_coordinates", "am_star_total", "branch_reverse_value", "branch_level"},
        "branch_transpose": {"views_transpose", "am_adjoint"},
        "branch_symmetric": {"branch_transpose", "branch_same_scale"},
        "branch_hit": {"branch_level", "ro_diag", "ro_quot", "am_inverse", "am_adjoint"},
        "branch_real_root": {"rr_sign", "rr_square_product"},
        "branch_real_pair": {"branch_diagonal", "rr_square_split", "aq_norm"},
        "branch_fixed": {"branch_real_power", "branch_real_depth", "branch_even",
                         "branch_real_pair", "branch_symmetric", "branch_hit", "ro_proper"},
        "branch_stage_transpose": {"branch_star_power", "branch_transpose"},
        "branch_reflection": {"branch_fixed", "branch_stage_transpose", "branch_hit", "branch_path"},
        "branch_next_symmetry": {"branch_real_square", "branch_root_scale", "branch_symmetric", "branch_hit"},
        "branch_continue": {"branch_hit", "branch_real_root", "views_table", "ro_proper", "rr_square_split"},
        "branch_support": {"branch_next_symmetry", "branch_continue", "views_self"},
        "branch_family": {"branch_support", "branch_real_pair", "branch_advance", "rpow_induct"},
        "branch_minimal": {"branch_family", "branch_advance", "branch_support", "branch_feedback"},
        "branch_product_square": {"branch_root_scale", "branch_product", "rr_square_product"},
        "branch_compatible": {"branch_positive_product", "branch_product_square", "branch_continue"},
        "branch_separation": {"branch_reverse_root", "branch_next_symmetry", "branch_continue"},
        "branch_turn_graph": {"hs_selected_iff", "hs_selected_both", "branch_root_scale"},
        "branch_turn": {"branch_turn_graph", "branch_separation", "branch_identify",
                        "branch_lift", "an_skew", "branch_transpose"},
        "branch_positive_eq": {"rr_square_split", "ro_proper"},
        "branch_positive_root": {"branch_real_root", "am_zero"},
        "branch_axis_pair": {"aq_norm", "ap_unique"},
        "branch_balance": {"branch_axis_pair", "ap_star_add", "ag_distrib", "ad_right",
                           "ro_quot", "aq_null"},
        "branch_regular": {"branch_real_neg", "branch_positive_eq", "rr_sign", "ro_proper"},
        "branch_normalize": {"branch_positive_root", "branch_balance", "ro_cases", "ap_divide"},
        "branch_normalized_square": {"branch_regular", "branch_balance", "rr_square_product",
                                     "am_cancel", "ro_quot"},
        "branch_direction": {"branch_regular", "branch_positive_eq", "am_cancel", "am_star_congr"},
        "branch_turn_normal": {"an_self", "aq_norm", "ro_unit"},
        "branch_build": {"branch_normalize", "branch_normalized_square", "branch_direction",
                         "branch_root_scale", "branch_hit", "branch_symmetric", "views_table"},
        "branch_agree": {"branch_direction", "branch_build", "branch_same_scale", "branch_hit"},
        "branch_direct": {"branch_regular", "branch_symmetric", "branch_hit", "am_zero"},
        "branch_reproduce": {"branch_turn_normal", "branch_build", "branch_same_scale"},
        "branch_parent": {"branch_root_scale", "branch_same_scale", "am_congr"},
        "branch_successor": {"branch_direct", "branch_build", "branch_agree", "branch_parent"},
        "branch_iterate": {"rpow_induct", "branch_successor", "branch_add", "branch_advance"},
        "branch_route": {"branch_iterate", "branch_agree", "branch_build", "rpow_add", "rpow_succ"},
        "branch_interface": {"branch_hit", "branch_action", "views_table", "branch_root_scale"},
        "branch_consensus": {"branch_direct", "branch_identify", "branch_agree", "branch_build"},
        "branch_calibration": {"branch_balance", "branch_diag_square", "branch_regular",
                               "branch_positive_eq", "branch_root_scale"},
        "branch_pair_move": {"ap_linear", "ah_right", "branch_axis_pair", "am_compose"},
        "branch_diag_row": {"branch_transpose", "branch_product", "branch_hit", "ro_diag"},
        "branch_transport": {"branch_pair_move", "branch_diag_row", "branch_same_scale", "ap_scalar"},
        "branch_transport_product": {"branch_pair_move", "branch_diag_row", "branch_product"},
        "branch_diagonal_product": {"branch_transport", "branch_transport_product", "branch_continue"},
        "branch_positive_cancel": {"branch_positive_eq", "branch_same_scale", "branch_hit"},
        "branch_magnitude": {"branch_lift", "branch_diagonal_product", "branch_positive_cancel"},
        "branch_magnitude_product": {"branch_product_congr", "branch_product_square", "branch_magnitude",
                                     "branch_positive_product", "branch_positive_cancel"},
        "branch_factor": {"branch_magnitude_product", "branch_magnitude", "branch_transport",
                          "branch_positive_cancel", "branch_product_congr"},
        "branch_cancel_table": {"am_cancel", "branch_product", "branch_same_scale"},
        "branch_read_unit": {"branch_cancel_table", "views_right_unit"},
        "branch_read_power": {"branch_read_unit", "branch_product", "rpow_induct", "rpow_succ"},
        "branch_positive_power": {"rpow_induct", "ro_times"},
        "branch_power_cancel": {"rpow_induct", "branch_add", "branch_positive_eq",
                                "branch_positive_power", "rpow_add_iff"},
        "branch_positive_unique": {"branch_power_cancel", "branch_hit", "branch_same_scale"},
        "branch_extract": {"branch_lift", "branch_path", "branch_feedback", "branch_magnitude",
                           "branch_read_power", "branch_positive_unique"},
        "branch_edge": {"views_inverse", "views_associate", "branch_product_congr", "branch_cancel_table"},
        "branch_edge_measure": {"branch_edge", "branch_cancel_table", "branch_product_congr"},
        "branch_edge_depth": {"branch_read_power", "branch_positive_unique", "branch_edge_measure",
                              "branch_read_unit", "rc_induct"},
        "branch_unit_scale": {"branch_compact", "branch_positive_cancel", "branch_edge_depth",
                              "branch_edge_measure", "branch_cancel_table"},
        "branch_reverse_scale": {"branch_edge_measure", "branch_positive_cancel", "branch_cancel_table"},
        "branch_different": {"branch_interface", "branch_magnitude_product", "branch_reverse_scale",
                             "branch_magnitude", "branch_edge", "an_not_two"},
        "branch_binary": {"branch_cut", "branch_first", "roc_next"},
        "branch_leaf": {"branch_same_scale", "rpow_one", "rpow_congr"},
        "branch_front": {"rpow_total", "rpow_add_iff", "branch_root_scale", "views_table"},
        "branch_terminal_product": {"branch_product", "rpow_product", "branch_leaf"},
        "branch_compare": {"branch_terminal_product", "branch_product_congr", "branch_cancel_table"},
        "branch_root_test": {"branch_root_scale", "rr_square_split", "an_fixed"},
        "branch_switch": {"branch_root_test", "branch_mixed", "branch_compact", "branch_cancel_table"},
        "branch_leaf_test": {"branch_leaf"},
        "branch_subtree": {"branch_alternatives", "branch_path", "branch_front", "branch_leaf"},
        "branch_relative": {"branch_edge", "branch_compare", "branch_switch", "branch_binary"},
        "branch_relative_join": {"branch_front", "branch_compare", "branch_edge"},
        "branch_cell": {"ap_total", "branch_level", "am_inverse", "views_table", "ap_linear",
                        "branch_identify", "branch_same_scale", "rpow_move"},
        "branch_row_cases": {"an_group", "ro_cases", "ag_rows"},
        "branch_occurs": {"branch_cell", "branch_row_cases", "rpow_total", "rpow_unique"},
        "branch_weight": {"branch_binary", "branch_occurs"},
        "branch_bottom": {"branch_leaf_test", "rpow_move"},
        "branch_exclusive_sum": {"rc_add_zero", "an_swap"},
        "branch_cover": {"branch_root_scale", "rr_square_split", "branch_same_scale"},
        "branch_additive": {"branch_front", "branch_cover", "branch_leaf", "branch_identify",
                            "branch_exclusive_sum"},
        "branch_fold_sound": {"branch_bottom", "branch_additive", "branch_add"},
        "branch_fold": {"branch_fold_sound", "branch_bottom", "branch_subtree", "branch_additive",
                        "branch_weight", "rpow_induct"},
        "branch_two_questions": {"branch_identify", "branch_subtree", "branch_additive",
                                 "branch_fold", "rpow_succ", "ap_compat"},
        "branch_witness": {"branch_fold", "branch_level", "branch_identify", "views_congr",
                           "ap_unique", "ap_compat"},
        "branch_change": {"views_congr"},
        "branch_unit_return": {"rc_induct", "rpow_succ", "rpow_zero"},
        "branch_project": {"branch_feedback", "an_group"},
        "branch_commute": {"branch_product", "branch_same_scale", "aq_comm"},
        "branch_displacement": {"rpow_product", "am_cancel", "branch_terminal_product", "branch_change"},
        "branch_transitive": {"branch_edge", "branch_displacement"},
        "branch_involution": {"rpow_induct", "branch_leaf", "branch_cover", "branch_project",
                              "branch_row_cases", "branch_compact"},
        "branch_context": {"branch_commute", "branch_transitive", "branch_terminal_product",
                           "views_associate", "branch_product_congr"},
        "branch_period": {"branch_context", "branch_transitive", "branch_involution",
                          "branch_terminal_product", "branch_change"},
        "branch_leaf_row": {"branch_leaf", "rpow_move"},
        "branch_root_level": {"branch_project", "branch_change"},
        "branch_decision": {"rpow_induct", "branch_leaf_row", "branch_subtree"},
        "branch_exchange": {"branch_compact", "branch_cancel_table", "branch_product_square"},
        "branch_erasure": {"branch_switch", "branch_exchange", "branch_edge", "branch_lower_stable"},
        "branch_test_pair": {"branch_decision"},
        "branch_distinguish": {"branch_test_pair", "branch_terminal_product"},
        "branch_exchange_test": {"branch_test_pair", "branch_project", "branch_exchange", "rpow_succ"},
        "branch_level_lift": {"branch_subtree", "branch_root_level"},
        "branch_descent": {"branch_erasure", "branch_level_lift", "branch_product_square",
                           "branch_terminal_product", "branch_root_level"},
        "branch_equal_test": {"branch_product_congr"},
        "branch_faithful": {"branch_period", "branch_row_cases", "branch_equal_test"},
        "branch_full_cut": {"branch_leaf", "branch_change", "rpow_zero"},
        "branch_raise_cut": {"rc_add_step", "branch_project", "rpow_succ"},
        "branch_cutoff": {"branch_full_cut", "branch_raise_cut", "rpow_induct", "branch_descent",
                          "branch_faithful", "branch_exchange_test"},
        "branch_context_count": {"branch_path", "branch_tables", "branch_lift", "rpow_move"},
        "branch_two_coordinates": {"branch_coordinates", "hs_negate_pair", "ah_coordinates", "ag_rows"},
        "branch_reciprocal": {"branch_two_coordinates", "ac_dual_iff", "ac_total", "ac_vanish",
                              "ac_recip_zero", "hs_inverse_flip", "act_reciprocal", "am_one_live"},
        "branch_crossing": {"branch_two_coordinates", "views_through", "branch_commute",
                            "branch_exchange", "views_associate"},
        "branch_paired_reading": {"branch_crossing", "branch_cross_congr", "branch_cover"},
        "branch_factor_test": {"branch_crossing", "branch_paired_reading", "branch_erasure",
                               "branch_lower_stable", "branch_root_level"},
        "branch_cross_product": {"branch_crossing", "branch_paired_reading", "branch_commute",
                                 "views_associate"},
        "branch_direct_return": {"branch_cross_product", "branch_level_lift", "branch_project"},
        "branch_binary_entry": {"branch_occurs", "branch_bottom"},
        "branch_visible_entry": {"branch_crossing", "branch_identify", "branch_binary_entry",
                                 "branch_factor_test", "branch_faithful", "branch_distinguish"},
        "branch_single_context": {"branch_transitive", "branch_commute", "branch_cancel_table"},
        "branch_return_entry": {"branch_binary_entry", "branch_leaf", "branch_product_congr"},
        "branch_exact_return": {"branch_direct_return", "branch_factor_test", "branch_descent",
                                "branch_single_context", "branch_raise_cut", "branch_identify",
                                "branch_cancel_table", "branch_cross_product", "branch_return_entry"},
        "branch_level_move": {"rpow_move"},
        "branch_nested": {"rpow_induct", "branch_level_move", "branch_leaf_row", "branch_project",
                          "rpow_step", "branch_add"},
        "branch_section": {"branch_route", "branch_leaf", "branch_level_move", "branch_leaf_row"},
        "branch_solve": {"branch_edge", "branch_product_congr"},
        "branch_solve_depth": {"branch_solve", "branch_transitive", "branch_unit_return",
                               "branch_terminal_product", "branch_change"},
        "branch_fill": {"branch_terminal_product", "branch_transitive", "branch_commute",
                        "views_associate", "branch_change"},
        "branch_fill_test": {"branch_fill"},
        "branch_common_witness": {"branch_section", "branch_nested", "branch_fill_test",
                                  "branch_terminal_product", "branch_solve_depth", "branch_solve"},
        "branch_reparent": {"views_congr"},
        "branch_check_support": {"branch_section", "branch_nested", "branch_common_witness",
                                 "branch_fill", "branch_terminal_product", "branch_reparent"},
        "branch_context_choice": {"branch_unit_return", "branch_terminal_product",
                                  "branch_solve_depth", "branch_solve"},
        "branch_choice_decision": {"branch_nested", "branch_common_witness", "branch_reparent",
                                   "branch_decision", "branch_negate", "branch_fill_test",
                                   "branch_section", "branch_terminal_product"},
        "branch_choice_pin": {"branch_context_choice", "branch_transitive", "branch_identify",
                              "branch_cancel_table", "branch_binary_entry", "branch_commute"},
        "branch_first_choice": {"branch_choice_pin", "branch_common_witness", "branch_subtree",
                                "branch_identify", "branch_negate", "branch_root_level"},
        "branch_single_block": {"branch_check_support", "branch_common_witness", "branch_leaf",
                                "branch_cancel_table", "branch_terminal_product", "branch_nested"},
        "branch_return_choice": {"branch_single_block", "branch_cross_product", "branch_paired_reading",
                                 "branch_identify", "branch_cancel_table", "branch_return_entry",
                                 "branch_project", "branch_leaf"},
        "branch_query": {"views_row", "branch_level", "ap_unique", "ap_compat",
                         "branch_cross_product", "views_through"},
        "branch_query_test": {"branch_query", "branch_occurs", "branch_change"},
        "branch_query_choice": {"branch_query", "branch_query_test", "branch_section",
                                "branch_root_level", "branch_project", "branch_leaf"},
        "branch_target_cover": {"branch_query", "branch_identify"},
        "branch_orientation": {"branch_section", "branch_leaf", "branch_project"},
        "branch_exclusions": {"branch_target_cover", "branch_query", "branch_orientation",
                              "branch_query_test", "branch_project", "branch_root_level"},
        "branch_root_choice": {"branch_gate", "branch_orientation", "branch_crossing",
                               "branch_paired_reading", "branch_lower_stable", "branch_root_level"},
        "branch_single_answer": {"branch_exclusions", "branch_target_cover", "branch_query"},
        "branch_negative_form": {"branch_factor_test", "branch_root_choice", "branch_exclusions",
                                 "branch_single_answer", "branch_crossing", "branch_query"},
        "branch_uniform_choice": {"rpow_induct", "branch_leaf_row", "branch_root_choice",
                                  "branch_root_level", "branch_power_cancel"},
        "branch_earlier_answers": {"branch_orientation", "branch_target_cover", "branch_query",
                                   "branch_root_level", "branch_project", "branch_change"},
        "branch_cut_successor": {"roc_gap", "rc_cases", "rc_injective", "rc_add_step"},
        "branch_delete": {"branch_cut_successor", "branch_lower", "ro_total", "ro_strict"},
        "branch_omit": {"branch_tables", "branch_lift", "branch_count", "branch_delete"},
        "branch_table_test": {"branch_identify", "branch_binary_entry"},
        "branch_one_survivor": {"branch_exclusions", "branch_table_test", "branch_single_answer"},
        "branch_answer_support": {"branch_earlier_answers", "branch_one_survivor", "branch_project"},
        "branch_restricted_choice": {"branch_restrict", "branch_gate", "branch_uniform_choice",
                                     "branch_negate", "branch_change"},
        "branch_choice_support": {"branch_one_survivor", "branch_restricted_choice",
                                  "branch_orientation", "branch_earlier_answers"},
        "branch_sharp_support": {"branch_answer_support", "branch_choice_support", "branch_table_test",
                                 "branch_uniform_choice", "branch_negate", "branch_omit"},
        "branch_double_depth": {"ad_right", "rpow_succ", "am_total"},
        "branch_spare_parents": {"branch_orientation", "branch_parent", "branch_crossing",
                                 "branch_project", "branch_root_level"},
        "branch_support_gap": {"branch_double_depth", "branch_spare_parents", "branch_unit_return",
                               "branch_answer_support", "branch_choice_support", "branch_table_test",
                               "branch_sharp_support", "rpow_total"},
        "branch_included_rows": {"branch_identify", "branch_match", "views_transpose"},
        "branch_joined_views": {"branch_identify", "views_congr"},
        "branch_joined_read": {"branch_included_rows", "branch_joined_views", "branch_product_congr"},
        "branch_overlay_cells": {"branch_query", "branch_last", "branch_change", "branch_product_congr"},
        "branch_overlay_agreement": {"branch_exchange", "branch_root_level", "branch_project",
                                     "branch_earlier_answers"},
        "branch_overlay_return": {"branch_overlay_cells", "branch_overlay_agreement", "branch_joined_read",
                                  "branch_joined_views", "branch_product_congr"},
        "branch_shared_probe": {"branch_query", "branch_target_cover", "branch_paired_reading"},
        "branch_named_return": {"branch_shared_probe", "branch_overlay_return", "branch_crossing"},
        "branch_overlay_support": {"branch_query_test", "branch_project", "branch_table_test",
                                   "branch_query", "branch_target_cover", "branch_answer_support"},
        "branch_restored": {"branch_earlier_answers", "branch_uniform_choice", "branch_named_return",
                            "branch_overlay_return", "views_right_unit"},
        "branch_product_contact": {"branch_identify", "views_transpose"},
        "branch_kept_contact": {"branch_product_contact", "branch_identify", "branch_product_congr"},
        "branch_return_support": {"branch_one_survivor", "branch_named_return", "branch_restored",
                                  "branch_answer_support", "branch_crossing", "branch_identify"},
        "branch_repeatable": {"branch_cancel_table", "branch_product_contact", "views_right_unit"},
        "branch_combine": {"branch_orientation", "branch_exchange", "branch_identify", "rpow_induct"},
        "branch_combine_sound": {"branch_repeatable", "branch_front", "branch_cover", "branch_orientation",
                                 "branch_root_level", "branch_target_cover", "branch_query", "branch_project"},
        "branch_combine_return": {"branch_combine", "branch_combine_sound", "branch_named_return",
                                  "branch_repeatable", "branch_overlay_return"},
        "branch_marks_move": {"views_congr"},
        "branch_marks": {"branch_positive_cancel", "branch_positive_power", "rpow_faithful",
                         "branch_product", "rpow_add", "ro_proper", "views_inverse", "branch_realize"},
        "branch_four": {"branch_commute", "views_associate", "branch_product_congr"},
        "branch_shuffle": {"branch_gate", "branch_four", "views_product", "branch_commute"},
        "branch_nested_inputs": {"branch_cancel_table", "branch_product_congr"},
        "branch_bounds": {"branch_lower", "ro_trans"},
        "branch_input_chain": {"branch_tables", "branch_bounds", "branch_cut_successor",
                               "branch_lift", "ro_total"},
        "branch_new_factor": {"branch_table_test", "branch_cancel_table", "views_associate"},
        "branch_factorization": {"branch_input_chain", "branch_edge", "branch_new_factor",
                                 "branch_nested_inputs", "branch_gate", "branch_shuffle", "rc_induct"},
        "branch_bound_add": {"branch_add", "branch_lower", "raq_medial"},
        "branch_live_join": {"branch_front", "branch_cover", "branch_bound_add", "branch_marks",
                             "branch_table_test", "branch_leaf"},
        "branch_live_product": {"branch_live_join", "branch_marks", "branch_gate", "branch_exchange",
                                "branch_orientation", "rpow_induct"},
        "branch_chain_outputs": {"branch_nested_inputs", "ro_total"},
        "branch_chain_marks": {"branch_new_factor", "branch_marks", "branch_marks_move", "rc_induct"},
        "branch_disjoint_inputs": {"branch_test_difference", "branch_cancel_table",
                                   "branch_nested_inputs"},
        "branch_output_witness": {"branch_disjoint_inputs", "branch_uniform_choice"},
        "branch_set_answer": {"branch_table_test"},
        "branch_index_output": {"branch_marks"},
        "branch_append_bit": {"branch_marks", "branch_lower", "branch_cancel_table", "branch_gate"},
        "branch_double_range": {"branch_append_bit", "branch_set_answer", "branch_cut", "branch_shift",
                                "branch_realize"},
        "branch_all_answers": {"branch_input_chain", "branch_double_range", "branch_first",
                               "branch_marks", "rpow_induct"},
        "branch_detector_size": {"branch_input_chain", "branch_chain_outputs", "branch_chain_marks",
                                 "branch_live_product", "branch_index_output", "branch_shuffle"},
        "branch_selector_size": {"branch_disjoint_inputs", "branch_output_witness", "branch_all_answers",
                                 "branch_index_output", "branch_shuffle"},
        "branch_across_product": {"branch_factorization", "branch_crossing", "branch_paired_reading",
                                  "branch_positive_cancel"},
        "branch_lift_output": {"branch_exclusions", "branch_orientation", "branch_root_level",
                               "branch_project"},
        "branch_across_size": {"branch_across_product", "branch_index_output", "branch_marks"},
        "branch_reversible": {"branch_detector_size", "branch_selector_size", "branch_output_witness",
                              "branch_chain_marks", "branch_across_size", "branch_across_product",
                              "branch_lift_output", "branch_exclusions", "branch_single_answer",
                              "branch_unit_return", "branch_marks", "branch_table_test", "branch_query"},
        "branch_one_bit": {"branch_nested_inputs", "branch_test_difference", "branch_cancel_table"},
        "branch_partial_witness": {"branch_restricted_choice"},
        "branch_local_interval": {"branch_marks", "branch_double_range", "branch_bounds",
                                  "branch_cut_successor", "rpow_induct"},
        "branch_fixed_bit": {"branch_index_output", "branch_table_test", "branch_test_difference"},
        "branch_sign_output": {"branch_gate", "branch_crossing", "branch_paired_reading",
                               "branch_cross_congr", "branch_cancel_table", "branch_across_size"},
        "branch_witness_return": {"branch_omit", "branch_local_interval", "branch_lift_output",
                                  "branch_one_bit", "branch_fixed_bit", "branch_sign_output",
                                  "branch_output_witness", "branch_index_output",
                                  "branch_partial_witness", "branch_across_product"},
        "branch_size_mono": {"branch_delete", "rc_induct", "rc_injective", "branch_cut_successor"},
        "branch_two_halves": {"branch_leaf", "branch_front", "branch_cover"},
        "branch_depth_order": {"branch_cut_successor", "branch_power_cancel", "branch_positive_power",
                               "rpow_induct", "rpow_congr"},
        "branch_insert": {"branch_cut_successor", "ro_strict", "roc_next"},
        "branch_distinct_images": {"branch_delete", "branch_insert", "rc_induct"},
        "branch_report": {"branch_orientation", "branch_exchange", "branch_gate"},
        "branch_index_level": {"branch_tables", "branch_lift"},
        "branch_history": {"branch_report", "branch_root_level", "branch_gate", "rpow_succ"},
        "branch_history_size": {"branch_distinct_images", "branch_insert", "branch_table_test"},
        "branch_question_depth": {"branch_history", "branch_history_size", "branch_size_mono",
                                  "branch_index_level", "branch_depth_order"},
        "branch_walk": {"branch_orientation", "branch_exchange", "branch_marks", "rpow_induct"},
        "branch_walk_product": {"branch_live_join", "branch_marks", "branch_leaf_row", "branch_gate"},
        "branch_required_reads": {"branch_table_test"},
        "branch_report_size": {"branch_insert", "branch_table_test", "branch_change"},
        "branch_read_empty": {"branch_marks", "branch_target_cover", "branch_query", "branch_row_cases"},
        "branch_walk_reads": {"branch_walk_product", "branch_read_empty"},
        "branch_follow": {"branch_two_halves", "branch_empty_agreement", "branch_change", "branch_gate"},
        "branch_follow_depth": {"branch_questions_restrict", "branch_two_halves", "branch_follow",
                                "branch_gate", "branch_leaf_row"},
        "branch_visited": {"branch_empty_agreement", "branch_two_halves", "branch_follow", "branch_gate"},
        "branch_report_return": {"branch_cross_congr", "branch_paired_reading", "branch_exclusions",
                                 "branch_table_test", "branch_root_level"},
        "branch_report_exchange": {"branch_factorization", "branch_disjoint_inputs", "branch_index_level",
                                   "branch_size_mono", "branch_depth_order", "branch_table_test"},
        "branch_last_read": {"branch_table_test", "branch_omit", "branch_change"},
        "branch_adaptive_return": {"branch_report", "branch_lift_output", "branch_required_reads",
                                   "branch_walk", "branch_walk_reads", "branch_follow", "branch_follow_depth",
                                   "branch_question_depth", "branch_visited", "branch_report_return",
                                   "branch_report_size", "branch_last_read", "branch_report_exchange"},
        "branch_fixed_coordinate": {"branch_table_test", "branch_set_answer"},
        "branch_extend_support": {"branch_table_test", "branch_insert", "branch_cut_successor"},
        "branch_certificate_depth": {"branch_required_reads", "branch_omit", "branch_size_mono",
                                     "branch_index_level"},
        "branch_overlay_local_cells": {"branch_add", "branch_query_test", "branch_project",
                                       "branch_exclusions"},
        "branch_empty_fixed": {"branch_last", "branch_table_test", "branch_leaf",
                               "branch_size_mono", "branch_power_cancel", "branch_index_level",
                               "branch_lower", "branch_depth_order", "branch_leaf_row"},
        "branch_unit_bit": {"branch_marks", "branch_gate", "branch_product_congr",
                            "branch_target_cover", "branch_query"},
        "branch_supplied_cells": {"branch_fixed_coordinate", "branch_identify", "branch_table_test",
                                  "branch_set_answer"},
        "branch_table_read": {"branch_supplied_cells", "branch_unit_bit", "branch_product_congr"},
        "branch_scan_support": {"branch_bounds", "branch_table_read", "branch_extend_support",
                                "branch_change"},
        "branch_scan_prefix": {"branch_bounds", "branch_table_read", "branch_gate"},
        "branch_scan_witness": {"branch_power_cancel", "branch_input_chain", "branch_bounds",
                                "branch_scan_prefix", "branch_change", "branch_table_test"},
        "branch_scan_report": {"branch_power_cancel", "branch_input_chain", "branch_report",
                               "branch_scan_prefix", "branch_bounds", "branch_last",
                               "branch_product_congr", "branch_change"},
        "branch_compare_inputs": {"branch_power_cancel", "branch_live_product", "branch_read_empty",
                                  "branch_table_read", "branch_empty_fixed", "branch_overlay_local_cells",
                                  "branch_overlay_return", "branch_exclusions", "branch_leaf_row",
                                  "branch_gate", "branch_product_congr"},
        "branch_paired_unit": {"branch_paired_reading", "branch_target_cover", "branch_query",
                               "branch_table_read"},
        "branch_table_switch": {"branch_supplied_cells", "branch_gate", "branch_paired_unit",
                                "branch_product_congr"},
        "branch_scan_failure": {"branch_scan_support", "branch_table_test", "branch_size_mono",
                                "branch_power_cancel", "branch_index_level"},
        "branch_scan_cross": {"branch_paired_unit"},
        "branch_scan_return": {"branch_power_cancel", "branch_positive_power", "branch_unit_return",
                               "branch_lift_output", "branch_scan_cross", "branch_scan_witness",
                               "branch_scan_report", "branch_compare_inputs", "branch_paired_unit",
                               "branch_scan_failure", "branch_scan_support", "branch_certificate_depth"},
        "branch_bundle_support": {"branch_bounds", "branch_extend_support", "branch_change"},
        "branch_walk_layers": {"branch_leaf_row", "branch_gate", "branch_two_halves",
                               "branch_product_congr"},
        "branch_join_bundle": {"branch_reuse_bundle"},
        "branch_join_append": {"branch_add", "rc_add_step", "rc_add_zero"},
        "branch_join_row": {"ag_rows"},
        "branch_join_two": {"branch_join_append", "branch_join_row", "branch_add",
                            "rc_add_step"},
        "branch_expand_layers": {"branch_join_two", "rpow_succ", "ad_right"},
        "branch_append_mark": {"branch_realize", "branch_positive_power", "branch_append_bit",
                               "branch_add", "branch_shift"},
        "branch_index_bundle": {"branch_bounds", "branch_delete", "branch_cut_successor",
                                "branch_table_test"},
        "branch_full_layers": {"branch_leaf_row", "branch_two_halves", "branch_all_answers",
                               "rpow_succ"},
        "branch_record_next": {"branch_power_cancel", "branch_positive_power", "branch_append_mark"},
        "branch_record_bundle": {"branch_marks", "branch_record_next", "rpow_succ",
                                 "ad_right"},
        "branch_mark_return": {"branch_paired_reading", "branch_marks"},
        "branch_support_count": {"branch_certificate_depth", "branch_table_test", "branch_size_mono",
                                 "branch_index_level"},
        "branch_factor_count": {"branch_gate", "branch_product_congr", "branch_join_two",
                                "branch_join_row"},
        "branch_join_support": {"branch_join_bundle", "branch_bundle_support"},
        "branch_join_exact": {"branch_join_support", "branch_index_bundle", "branch_record_bundle",
                              "branch_mark_return", "branch_factor_count", "branch_join_read"},
        "branch_cover_lower": {"branch_support_count"},
        "branch_short_layer": {"branch_power_cancel", "branch_depth_order", "branch_cut_successor",
                               "branch_positive_power", "branch_first", "branch_shift",
                               "rpow_faithful"},
        "branch_join_lower": {"branch_lift_output", "branch_join_support", "branch_cover_lower",
                              "branch_expand_layers", "branch_short_layer", "branch_depth_order"},
        "branch_full_capacity": {"branch_expand_layers", "branch_join_row", "branch_join_support",
                                 "branch_full_layers"},
        "branch_omitted_support": {"branch_omit", "branch_table_test", "branch_change",
                                   "branch_bounds", "branch_first"},
        "branch_after_pair": {"branch_omitted_support", "branch_full_layers", "branch_join_exact"},
        "branch_shared_return": {"branch_witness_return", "branch_walk", "branch_full_capacity",
                                 "branch_walk_layers", "branch_walk_product", "branch_read_empty",
                                 "branch_product_congr", "branch_join_lower", "branch_index_level",
                                 "branch_join_exact", "branch_after_pair", "branch_table_test"},
        "branch_image_relation": {"branch_lower", "branch_count_row", "branch_delete",
                                  "branch_insert"},
        "branch_common_check": {"branch_exclusions", "branch_orientation", "branch_last",
                                "branch_root_level", "branch_project"},
        "branch_support_prefix": {"branch_bounds", "branch_table_test", "branch_table_read"},
        "branch_full_subset": {"branch_lower", "branch_delete", "branch_count_row"},
        "branch_answer_image": {"branch_all_answers", "branch_index_output", "branch_image_relation",
                                "branch_power_cancel"},
        "branch_uniform_check": {"branch_unit_bit", "branch_exclusions", "branch_project",
                                 "branch_paired_unit", "branch_cross_congr", "branch_paired_reading"},
        "branch_known_check": {"branch_uniform_check", "branch_exclusions"},
        "branch_answer_capacity": {"branch_power_cancel", "branch_answer_image", "branch_index_level",
                                   "branch_size_mono", "branch_depth_order", "branch_change",
                                   "branch_full_subset", "branch_table_test"},
        "branch_full_opposite": {"branch_answer_capacity", "branch_power_cancel", "branch_positive_power",
                                 "branch_project", "branch_level_move", "branch_crossing",
                                 "branch_root_level", "branch_last", "branch_paired_reading"},
        "branch_protect_record": {"branch_orientation", "branch_last", "branch_paired_reading",
                                  "branch_root_level"},
        "branch_paired_capacity": {"branch_last", "branch_paired_reading", "branch_answer_capacity",
                                   "branch_level_move", "branch_full_opposite"},
        "branch_check_opposite": {"branch_common_check", "branch_paired_reading"},
        "branch_check_path": {"branch_power_cancel", "branch_all_answers", "branch_shuffle",
                              "branch_across_size", "branch_across_product", "branch_output_witness",
                              "branch_lift_output", "branch_common_check", "branch_input_chain",
                              "branch_support_prefix", "branch_bounds", "branch_scan_cross"},
        "branch_check_difference": {"branch_power_cancel", "branch_exclusions", "branch_uniform_choice",
                                    "branch_orientation", "branch_test_difference", "branch_last",
                                    "branch_root_level", "branch_project"},
        "branch_paired_section": {"branch_orientation", "branch_crossing", "branch_paired_reading",
                                  "branch_cross_congr"},
        "branch_check_depth": {"branch_common_check", "branch_power_cancel", "branch_history",
                               "branch_answer_capacity", "branch_level_move"},
        "branch_check_record": {"branch_common_check", "branch_power_cancel", "branch_full_opposite",
                                "branch_protect_record", "branch_paired_capacity", "branch_exclusions",
                                "branch_check_difference"},
        "branch_verification_return": {"branch_power_cancel", "branch_double_depth", "branch_unit_return",
                                       "branch_known_check", "branch_check_depth", "branch_check_record",
                                       "branch_check_path", "branch_paired_capacity", "branch_common_check"},
        "branch_run_bundle": {"branch_reuse_bundle", "rc_induct"},
        "branch_run_row": {"ag_rows"},
        "branch_run_append": {"branch_add", "rc_add_step"},
        "branch_run_leaf": {"branch_unit_bit", "branch_paired_unit", "branch_last"},
        "branch_run_split": {"branch_run_append", "branch_run_row"},
        "branch_walk_joins": {"branch_leaf_row", "branch_gate", "branch_two_halves",
                              "branch_join_two", "branch_product_congr"},
        "branch_run_support": {"branch_run_bundle", "branch_bundle_support"},
        "branch_run_lower": {"branch_index_level", "branch_run_support", "branch_table_test",
                             "branch_size_mono", "branch_lift_output", "branch_certificate_depth",
                             "branch_question_depth", "branch_check_depth"},
        "branch_run_gate": {"branch_walk_product", "branch_read_empty", "branch_shuffle",
                            "branch_paired_unit", "branch_product_congr"},
        "branch_report_fork": {"branch_change", "branch_last"},
        "branch_run_walk": {"branch_leaf_row", "branch_run_leaf", "branch_run_row",
                            "branch_two_halves", "branch_walk_joins", "branch_run_gate",
                            "branch_run_split", "branch_gate", "branch_follow",
                            "branch_walk_reads", "branch_report_fork"},
        "branch_run_nonconstant": {"branch_lower"},
        "branch_run_one": {"branch_unit_bit", "branch_paired_unit", "branch_run_split",
                           "branch_gate"},
        "branch_run_check": {"branch_known_check", "branch_run_nonconstant", "branch_unit_bit",
                             "branch_project", "branch_exclusions", "branch_run_one"},
        "branch_run_decision": {"branch_exclusions", "branch_walk_joins", "branch_join_row",
                                "branch_run_gate", "branch_walk_product", "branch_read_empty",
                                "branch_run_one", "branch_index_level", "branch_table_test",
                                "branch_run_nonconstant", "branch_run_lower"},
        "branch_run_equal": {"branch_cut_successor", "branch_table_read", "branch_paired_unit"},
        "branch_run_scan": {"branch_run_equal", "branch_supplied_cells", "branch_paired_reading",
                            "branch_cross_congr"},
        "branch_run_all": {"branch_index_level", "branch_check_path", "branch_run_scan",
                           "branch_run_lower", "branch_common_check"},
        "branch_interleaved_return": {"branch_report", "branch_power_cancel", "branch_positive_power",
                                      "branch_unit_return", "branch_walk", "branch_follow",
                                      "branch_walk_reads", "branch_run_walk", "branch_report_return",
                                      "branch_report_size", "branch_index_level", "branch_lift_output",
                                      "branch_run_check", "branch_run_lower", "branch_run_decision",
                                      "branch_run_all"},
        "branch_run_route": {"branch_unit_bit", "branch_paired_unit"},
        "branch_run_bound": {"rc_null"},
        "branch_fix_parent": {"branch_table_test"},
        "branch_direct_pair": {"branch_paired_unit", "branch_table_read"},
        "branch_local_history": {"branch_gate", "rc_induct"},
        "branch_local_fix": {"branch_fix_parent"},
        "branch_local_combine": {"branch_local_fix"},
        "branch_local_question": {"branch_local_fix"},
        "branch_local_reduce": {"branch_local_combine", "branch_direct_step", "branch_local_agreement",
                                "branch_local_question"},
        "branch_local_scan": {"branch_local_reduce", "branch_direct_pair", "branch_run_bound",
                              "branch_run_scan", "branch_local_relax"},
        "branch_local_archive": {"rpow_congr", "branch_power_cancel", "branch_all_answers", "branch_input_chain",
                                 "branch_support_prefix", "branch_bounds", "branch_history",
                                 "branch_level_move", "branch_answer_capacity"},
        "branch_local_resolve": {"branch_uniform_choice"},
        "branch_local_start": {"branch_table_test"},
        "branch_local_probe": {"branch_table_test"},
        "branch_local_lift": {"branch_last", "branch_paired_reading", "branch_root_level"},
        "branch_local_route": {"branch_gate"},
        "branch_local_extend": {"branch_local_join", "branch_local_probe", "branch_local_sides",
                                "branch_local_route"},
        "branch_local_exact": {"branch_local_lift", "branch_power_cancel", "branch_local_archive",
                               "branch_local_resolve", "branch_local_store", "branch_local_start",
                               "branch_local_extend", "branch_local_forget", "branch_local_relax"},
        "branch_local_return": {"rpow_total", "branch_orientation", "branch_interleaved_return", "branch_power_cancel",
                                "branch_local_exact", "branch_uniform_choice", "branch_local_scan",
                                "branch_run_bound"},
        "branch_fresh_stock": {"branch_supplied_cells", "branch_unit_bit"},
        "branch_fresh_pull": {"branch_supplied_cells"},
        "branch_fresh_history": {"branch_local_history"},
        "branch_fresh_depth": {"branch_power_cancel", "branch_lift_output", "branch_question_depth",
                               "branch_check_depth"},
        "branch_fresh_reduce": {"branch_fresh_pull", "branch_local_combine", "branch_direct_step",
                                "branch_fresh_agreement", "branch_local_question"},
        "branch_fresh_total": {"branch_fresh_stock", "branch_local_scan", "branch_fresh_reduce",
                               "branch_fresh_include"},
        "branch_fresh_stop": {"branch_lower", "rc_null"},
        "branch_fresh_return": {"branch_local_return", "branch_fresh_stock", "branch_uniform_choice",
                                "branch_fresh_total", "branch_local_relax", "branch_fresh_history",
                                "branch_fresh_depth", "branch_fresh_include", "branch_fresh_stop"},
        "branch_wire_select": {"rc_induct", "branch_lower", "branch_count_row",
                               "branch_delete", "branch_gate"},
        "branch_wire_bit": {"branch_project", "branch_root_level", "branch_table_test",
                            "branch_paired_reading", "branch_last", "branch_product_congr"},
        "branch_wire_history": {"branch_history", "branch_level_move"},
        "branch_wire_pair": {"branch_protect_record", "branch_project", "branch_paired_reading"},
        "branch_wire_stable": {"branch_wire_select", "branch_power_cancel", "branch_index_level",
                               "branch_table_test", "branch_change"},
        "branch_wire_run": {"branch_wire_agreement"},
        "branch_wire_digits": {"rpow_induct", "branch_leaf_row", "branch_power_cancel",
                               "branch_wire_bit", "branch_project", "branch_last",
                               "branch_paired_reading", "branch_product_congr"},
        "branch_wire_read": {"branch_wire_digits", "branch_wire_run"},
        "branch_wire_capacity": {"branch_wire_history", "branch_wire_pair", "branch_power_cancel",
                                 "branch_orientation", "branch_wire_digits", "branch_wire_run"},
        "branch_wire_secure": {"branch_local_lift", "branch_last", "branch_project",
                               "branch_product_congr", "branch_paired_reading"},
        "branch_wire_execute": {"branch_wire_run", "branch_join_read", "branch_run_append"},
        "branch_wire_joined": {"branch_local_lift", "branch_join_read", "branch_last",
                               "branch_project", "branch_product_congr", "branch_paired_reading"},
        "branch_wire_necessary": {"branch_fresh_stock", "branch_fresh_agreement", "branch_fresh_history"},
        "branch_wire_joint": {"rpow_total", "branch_join_exact", "branch_wire_history",
                              "branch_wire_stable", "branch_wire_mask", "branch_wire_digits",
                              "branch_wire_execute", "branch_wire_joined", "branch_power_cancel"},
        "branch_wire_allow": {"branch_fresh_stock", "branch_local_relax", "branch_run_bound",
                              "branch_fresh_include"},
        "branch_wire_full": {"branch_walk", "branch_full_capacity"},
        "branch_wire_exact": {"branch_local_archive", "branch_index_level", "branch_wire_joint",
                              "branch_wire_full", "branch_wire_necessary", "branch_wire_execute",
                              "branch_wire_allow", "branch_wire_capacity", "branch_wire_stable",
                              "branch_wire_secure", "branch_power_cancel"},
        "branch_wire_lower": {"branch_power_cancel", "branch_wire_close", "branch_lift_output",
                              "branch_table_test", "branch_index_level", "branch_distinct_images",
                              "branch_size_mono", "branch_insert", "branch_common_check",
                              "branch_answer_image"},
        "branch_wire_two": {"branch_report", "branch_index_level", "branch_root_level",
                            "branch_unit_return", "branch_binary", "branch_bounds",
                            "branch_first"},
        "branch_wire_transfer": {"branch_wire_recode"},
        "branch_wire_size": {"branch_power_cancel", "branch_index_level", "branch_wire_transfer",
                             "branch_change", "branch_bounds"},
        "branch_wire_price": {"branch_wire_transfer"},
        "branch_wire_inherit": {"branch_wire_recover"},
        "branch_wire_upper": {"branch_power_cancel", "branch_report", "branch_uniform_choice",
                              "branch_report_return", "branch_lift_output", "branch_index_level",
                              "branch_report_size", "branch_local_archive", "branch_wire_size",
                              "branch_common_check"},
        "branch_wire_binary": {"branch_power_cancel", "branch_exclusions", "branch_wire_two",
                               "branch_uniform_choice", "branch_known_check"},
        "branch_wire_cost": {"branch_power_cancel", "branch_wire_inherit", "branch_wire_binary",
                             "branch_wire_upper", "branch_wire_lower", "branch_wire_price"},
        "branch_wire_relay": {"branch_power_cancel", "branch_wire_exact", "branch_wire_secure",
                              "branch_wire_recode", "branch_index_level", "branch_paired_reading",
                              "branch_last", "branch_wire_recover"},
        "branch_wire_gap": {"branch_index_level", "rpow_total", "branch_depth_order",
                            "branch_power_cancel", "branch_bounds", "branch_wire_cost",
                            "branch_orientation", "branch_uniform_choice", "branch_root_level",
                            "branch_last", "branch_wire_history", "branch_wire_size",
                            "branch_wire_lower", "branch_wire_exact", "branch_wire_capacity",
                            "branch_lift_output", "branch_change"},
        "branch_wire_return": {"branch_orientation", "branch_wire_gap", "rpow_total",
                               "branch_unit_return", "branch_power_cancel", "branch_index_level",
                               "branch_wire_digits", "branch_wire_capacity", "branch_wire_size",
                               "branch_positive_power", "branch_last", "branch_root_level",
                               "branch_wire_cost", "branch_wire_exact", "branch_wire_relay"},
        "branch_fiber_pair": {"branch_paired_reading"},
        "branch_overlap_example": {"branch_omit", "branch_cut_successor", "branch_table_test",
                                   "branch_index_level", "branch_negate"},
        "branch_fiber_decode": {"branch_wire_recover"},
        "branch_fiber_criterion": {"branch_fiber_decode", "branch_change"},
        "branch_fiber_common": {"branch_fiber_criterion", "branch_fiber_boolean", "branch_fiber_member"},
        "branch_fiber_verify": {"branch_change"},
        "branch_fiber_restrict": {"branch_change"},
        "branch_fiber_compare": {"branch_last", "branch_paired_reading", "branch_crossing",
                                 "branch_project", "branch_change", "branch_table_test"},
        "branch_fiber_cross": {"branch_fiber_compare", "branch_fiber_verify", "branch_paired_reading",
                               "branch_fiber_restrict", "branch_fiber_boolean", "branch_fiber_opposite",
                               "branch_fiber_pair", "branch_fiber_common"},
        "branch_fiber_split": {"branch_fiber_extend", "branch_gate", "branch_change",
                               "branch_last", "branch_fiber_post", "branch_root_level"},
        "branch_fiber_trace": {"branch_report", "branch_unit_return", "branch_power_cancel",
                               "rpow_total", "branch_fiber_split", "branch_level_move"},
        "branch_fiber_protect": {"branch_fiber_extend", "branch_last", "branch_product_congr",
                                 "branch_fiber_post", "branch_paired_reading", "branch_root_level",
                                 "branch_cross_congr"},
        "branch_fiber_exact": {"branch_fiber_decode", "branch_fiber_post", "branch_fiber_trace",
                               "branch_fiber_protect", "branch_power_cancel", "branch_product_congr",
                               "branch_cross_congr"},
        "branch_fiber_uniform": {"branch_fiber_verify", "branch_fiber_restrict", "branch_fiber_criterion"},
        "branch_fiber_indexed": {"branch_fiber_restrict", "branch_fiber_common", "branch_carrier_test"},
        "branch_fiber_transfer": {"branch_wire_necessary", "branch_fiber_uniform", "branch_fiber_post"},
        "branch_fiber_path": {"branch_fiber_trace", "branch_fiber_protect", "branch_power_cancel",
                              "branch_wire_necessary", "branch_fiber_compare", "branch_fiber_indexed",
                              "branch_fiber_post", "branch_product_congr", "branch_cross_congr"},
        "branch_fiber_check": {"branch_fiber_trace", "branch_fiber_protect", "branch_power_cancel",
                               "branch_wire_necessary", "branch_fiber_verify", "branch_fiber_post",
                               "branch_product_congr", "branch_cross_congr", "branch_fiber_transfer"},
        "branch_fiber_rates": {"branch_fresh_return", "branch_common_check", "branch_follow",
                               "branch_walk_reads", "branch_fiber_extend", "branch_fiber_post",
                               "branch_last", "branch_change", "branch_root_level",
                               "branch_product_congr", "branch_exclusions"},
        "branch_fiber_universal": {"branch_wire_necessary", "branch_fiber_verify", "branch_fiber_transfer"},
        "branch_fiber_separation": {"branch_exclusions", "branch_project", "branch_wire_necessary",
                                    "branch_fiber_verify", "branch_common_check"},
        "branch_fiber_book": {"branch_fiber_decode", "branch_fiber_post", "branch_change"},
        "branch_fiber_examples": {"branch_table_test", "branch_change"},
        "branch_fiber_collision": {"branch_unit_return", "branch_crossing", "branch_root_level",
                                   "branch_project", "branch_last", "branch_paired_reading",
                                   "branch_cross_congr", "branch_fiber_examples"},
        "branch_fiber_all": {"rpow_total", "branch_uniform_choice", "branch_unit_return",
                             "branch_power_cancel", "branch_fiber_universal", "branch_fiber_transfer",
                             "branch_fiber_indexed", "branch_fiber_check", "branch_fiber_path",
                             "branch_fiber_cross"},
        "branch_fiber_return": {"branch_orientation", "branch_fiber_rates", "branch_fiber_protect",
                                "rpow_total", "branch_fiber_exact", "branch_unit_return",
                                "branch_local_archive", "branch_local_resolve", "branch_fiber_book",
                                "branch_fiber_collision", "branch_power_cancel", "branch_fiber_sharp",
                                "branch_fiber_separation", "branch_fiber_all", "branch_depth_order",
                                "branch_overlap_example"},
        "branch_slot_fill": {"branch_gate", "branch_table_test", "branch_change"},
        "branch_slot_parent": {"branch_fresh_total"},
        "branch_slot_read": {"branch_change"},
        "branch_slot_necessary": {"branch_fiber_trace", "branch_wire_necessary", "branch_fiber_decode",
                                  "branch_slot_fill", "branch_change"},
        "branch_slot_choose": {"branch_slot_read"},
        "branch_slot_depth": {"branch_orientation", "branch_local_archive", "branch_local_resolve",
                              "branch_slot_necessary", "branch_uniform_choice", "branch_slot_choose",
                              "branch_wire_exact", "branch_local_relax", "branch_run_bound",
                              "branch_fresh_stock", "branch_fresh_include", "branch_change"},
        "branch_slot_single": {"branch_slot_parent", "branch_fresh_stock"},
        "branch_slot_compose": {"branch_slot_pull", "branch_fresh_stock"},
        "branch_slot_place": {"branch_slot_read"},
        "branch_slot_apply": {"branch_slot_place", "branch_slot_compose", "branch_fiber_post",
                              "branch_slot_read"},
        "branch_slot_pad": {"branch_bounds", "branch_cut_successor"},
        "branch_slot_image": {"branch_bounds", "rc_induct", "branch_extend_support",
                              "branch_change", "branch_cut_successor"},
        "branch_slot_list": {"branch_change"},
        "branch_slot_set": {"branch_power_cancel", "branch_index_level", "branch_slot_list",
                            "branch_slot_image"},
        "branch_slot_zero": {"branch_slot_constant", "branch_fiber_restrict"},
        "branch_slot_direct": {"branch_slot_set", "branch_slot_single", "branch_report",
                               "branch_walk", "branch_follow", "branch_walk_reads",
                               "branch_run_walk", "branch_local_relax", "branch_run_bound",
                               "branch_fresh_stock", "branch_fresh_include", "branch_slot_apply"},
        "branch_slot_exact": {"branch_slot_set", "branch_slot_depth", "branch_index_level",
                              "branch_slot_direct"},
        "branch_slot_minimum": {"branch_power_cancel", "branch_index_level", "branch_exclusions",
                                "branch_table_test", "branch_product_congr", "branch_image_relation",
                                "branch_size_mono", "branch_wire_close", "branch_orientation",
                                "branch_last", "branch_root_level", "branch_change"},
        "branch_slot_check": {"branch_join_exact", "branch_run_one", "branch_local_relax",
                              "branch_run_bound", "branch_fresh_stock", "branch_fresh_include"},
        "branch_slot_supplied": {"branch_index_level", "branch_change", "branch_slot_check",
                                 "branch_bounds"},
        "branch_slot_threshold": {"branch_uniform_choice", "branch_fiber_universal", "branch_slot_pad",
                                  "branch_slot_zero", "branch_first", "branch_bounds"},
        "branch_slot_pinned": {"branch_power_cancel", "branch_index_level", "branch_size_mono",
                               "branch_wire_close"},
        "branch_slot_return": {"branch_fiber_rates", "rpow_total", "branch_unit_return",
                               "branch_local_archive", "branch_fiber_book", "branch_fiber_sharp",
                               "branch_power_cancel", "branch_fiber_examples", "branch_fiber_verify",
                               "branch_slot_supplied", "branch_slot_minimum", "branch_slot_pinned",
                               "branch_slot_threshold", "branch_uniform_choice", "branch_slot_zero",
                               "branch_slot_exact"},
        "branch_span_bit": {"branch_wire_bit", "branch_project", "branch_product_congr",
                            "branch_last", "branch_paired_reading"},
        "branch_span_select": {"rc_induct", "branch_bounds", "branch_count_row",
                               "branch_delete", "branch_gate"},
        "branch_span_tag": {"branch_span_bit", "branch_last", "branch_root_level"},
        "branch_span_step": {"branch_span_tag"},
        "branch_span_product": {"branch_report", "rpow_induct", "branch_level_move",
                                "branch_leaf_row", "branch_add", "rpow_total",
                                "branch_span_step", "branch_power_cancel", "branch_last",
                                "branch_project"},
        "branch_span_mask": {"branch_table_test"},
        "branch_span_capacity": {"branch_slot_set", "branch_uniform_choice", "branch_slot_choose",
                                 "branch_fiber_indexed", "branch_table_test", "branch_slot_fill"},
        "branch_span_slice": {"branch_table_test"},
        "branch_span_rows": {"branch_power_cancel", "branch_index_level", "branch_span_select",
                             "branch_table_test", "branch_change"},
        "branch_span_patch": {"branch_span_rows", "branch_span_mask", "branch_slot_read"},
        "branch_span_conditional": {"branch_span_mask", "branch_span_slice", "branch_span_capacity",
                                    "branch_uniform_choice", "branch_span_patch", "branch_slot_set"},
        "branch_span_joint": {"branch_span_compare"},
        "branch_span_parallel": {"branch_span_product", "branch_span_joint", "branch_span_capacity",
                                 "branch_span_conditional"},
        "branch_span_recode": {"branch_wire_recode", "branch_change"},
        "branch_span_least": {"rc_induct", "branch_bounds", "branch_cut_successor"},
        "branch_span_subset": {"branch_bounds", "rc_induct", "branch_cut_successor",
                               "branch_extend_support", "branch_change"},
        "branch_span_hit": {"branch_fiber_restrict", "branch_fiber_boolean"},
        "branch_span_serial": {"branch_power_cancel", "branch_index_level", "branch_span_recode"},
        "branch_span_members": {"rc_induct", "branch_bounds", "branch_count_row",
                                "branch_table_test", "branch_delete", "branch_wire_close",
                                "branch_change"},
        "branch_span_count": {"branch_span_subset", "branch_size_mono"},
        "branch_span_decision": {"branch_span_hit", "branch_span_count", "branch_span_members"},
        "branch_span_minimum": {"branch_span_decision", "branch_bounds", "branch_span_least"},
        "branch_span_depth": {"rpow_total", "branch_power_cancel", "branch_depth_order",
                              "branch_span_least"},
        "branch_span_zero": {"branch_leaf_row"},
        "branch_span_repair": {"branch_report", "branch_span_tag", "branch_span_bit",
                               "branch_last", "branch_paired_reading", "branch_root_level",
                               "branch_unit_return"},
        "branch_span_loss": {"branch_add", "branch_unit_return", "branch_span_zero",
                             "branch_fiber_collision", "branch_span_repair"},
        "branch_span_interfaces": {"branch_power_cancel", "branch_span_capacity", "branch_span_serial",
                                   "branch_span_conditional", "branch_add", "rpow_total",
                                   "branch_span_parallel"},
        "branch_span_archive": {"branch_power_cancel", "branch_all_answers", "branch_index_output",
                                "branch_index_level", "branch_wire_recode", "branch_bounds",
                                "branch_change", "branch_answer_capacity"},
        "branch_span_value": {"branch_power_cancel", "branch_span_archive", "branch_local_resolve",
                              "rpow_total", "branch_index_level", "branch_uniform_choice",
                              "branch_span_minimum", "branch_fiber_restrict", "branch_span_capacity",
                              "branch_span_depth", "branch_span_interfaces"},
        "branch_span_exact": {"branch_span_archive", "branch_local_resolve", "branch_uniform_choice",
                              "branch_span_interfaces", "branch_depth_order"},
        "branch_span_choice": {"branch_power_cancel", "branch_exclusions", "branch_project",
                               "branch_slot_minimum", "branch_span_exact"},
        "branch_span_supplied": {"branch_leaf_row", "branch_report", "rpow_total",
                                 "branch_power_cancel", "branch_root_level", "branch_unit_return"},
        "branch_span_transfer": {"branch_span_supplied", "branch_span_value", "branch_unit_return",
                                 "branch_power_cancel"},
        "branch_span_return": {"rpow_total", "branch_add", "branch_span_product",
                               "branch_power_cancel", "branch_positive_power", "branch_unit_return",
                               "branch_span_archive", "branch_span_choice", "branch_fiber_examples",
                               "branch_fiber_verify", "branch_slot_pinned", "branch_span_exact",
                               "branch_span_supplied", "branch_span_loss", "branch_span_transfer",
                               "branch_span_value"},
        "branch_prefix_order": {"branch_add"},
        "branch_prefix_complete": {"branch_span_compare"},
        "branch_prefix_loss": {"branch_prefix_order", "branch_power_cancel", "branch_depth_order",
                               "branch_span_recode", "branch_index_level"},
        "branch_prefix_pair": {"branch_span_zero", "branch_leaf_row", "branch_unit_return",
                               "branch_add", "rpow_total", "branch_power_cancel",
                               "branch_span_repair", "branch_project", "branch_product_congr",
                               "branch_last", "branch_paired_reading"},
        "branch_prefix_cuts": {"rpow_total", "branch_prefix_pair", "branch_span_product",
                               "branch_leaf", "branch_prefix_complete", "branch_prefix_loss"},
        "branch_prefix_return": {"branch_span_return", "branch_prefix_cuts"},
        "branch_residual_test": {"branch_span_mask", "branch_span_decision", "branch_negate"},
        "branch_residual_compose": {"branch_span_compare"},
        "branch_residual_pair": {"branch_project", "branch_paired_reading", "branch_product_congr",
                                 "branch_span_repair"},
        "branch_residual_minimum": {"rpow_total", "branch_span_least", "branch_power_cancel",
                                    "branch_span_depth"},
        "branch_residual_value": {"branch_power_cancel", "rpow_total", "branch_span_value",
                                  "branch_span_archive", "branch_local_resolve", "branch_index_level",
                                  "branch_uniform_choice", "branch_residual_minimum", "branch_residual_test"},
        "branch_residual_pin": {"branch_unit_return", "branch_power_cancel", "branch_fiber_examples",
                                "branch_fiber_verify", "branch_span_zero"},
        "branch_residual_replace": {"branch_residual_pin", "branch_span_product", "branch_residual_compose"},
        "branch_residual_trans": {"rpow_total", "branch_add"},
        "branch_residual_chain": {"branch_residual_trans", "branch_add"},
        "branch_residual_pack": {"rpow_total", "branch_add", "branch_span_product",
                                 "branch_span_compare", "branch_residual_chain", "branch_residual_replace"},
        "branch_residual_routes": {"branch_residual_pack", "branch_residual_chain", "branch_span_zero"},
        "branch_residual_outcome": {"rpow_total", "branch_span_zero", "branch_bounds",
                                    "branch_residual_routes"},
        "branch_residual_step": {"branch_residual_pair", "rpow_total", "branch_span_product",
                                 "branch_residual_compose", "branch_cut_successor"},
        "branch_residual_start": {"branch_unit_return", "branch_power_cancel"},
        "branch_residual_all": {"branch_residual_pin", "branch_span_supplied", "branch_uniform_choice",
                                "branch_unit_return", "branch_power_cancel", "branch_residual_replace",
                                "branch_span_zero", "branch_fiber_restrict"},
        "branch_residual_return": {"branch_span_return", "branch_residual_value", "branch_residual_outcome",
                                   "branch_residual_start", "branch_residual_all", "rpow_total",
                                   "branch_power_cancel", "branch_residual_pair", "branch_residual_step"},
        "branch_execute_mono": {"branch_slot_pull"},
        "branch_execute_graft": {"branch_fiber_post", "branch_slot_pad", "branch_add",
                                 "branch_lower", "branch_execute_mono"},
        "branch_execute_level": {"branch_wire_exact", "branch_local_relax", "branch_run_bound",
                                 "branch_fresh_stock", "branch_fresh_include"},
        "branch_execute_trace": {"branch_fiber_trace", "branch_wire_necessary"},
        "branch_execute_restricted": {"branch_add", "branch_power_cancel", "branch_positive_power",
                                      "branch_span_mask", "branch_slot_exact", "branch_slot_pad"},
        "branch_execute_decode": {"branch_span_compare", "branch_fiber_indexed", "branch_table_test"},
        "branch_execute_extend": {"branch_span_compare"},
        "branch_execute_change": {"branch_change"},
        "branch_execute_combine": {"branch_execute_graft", "branch_execute_change"},
        "branch_execute_direct": {"branch_add", "rpow_total", "branch_span_product",
                                  "branch_span_archive", "branch_local_resolve", "branch_uniform_choice",
                                  "branch_execute_decode", "branch_execute_extend", "branch_execute_change",
                                  "branch_execute_graft"},
        "branch_execute_joint": {"branch_span_compare", "branch_execute_level", "branch_fiber_post",
                                 "branch_execute_change"},
        "branch_execute_normal": {"branch_execute_trace", "branch_add", "rpow_total",
                                  "branch_span_product", "branch_span_archive", "branch_local_resolve",
                                  "branch_uniform_choice", "branch_execute_decode", "branch_execute_extend",
                                  "branch_execute_change", "branch_fiber_protect", "branch_power_cancel",
                                  "branch_execute_combine", "branch_cross_congr", "branch_execute_joint"},
        "branch_execute_suffices": {"branch_execute_trace", "branch_execute_level", "branch_slot_pad",
                                    "branch_add"},
        "branch_execute_exact": {"branch_execute_suffices", "branch_execute_normal", "branch_execute_restricted"},
        "branch_execute_return": {"branch_residual_return", "branch_orientation", "branch_power_cancel",
                                  "branch_positive_power", "rpow_total", "branch_execute_exact",
                                  "branch_execute_level", "branch_execute_direct"},
        "branch_rate_selector": {"branch_root_choice", "branch_leaf_row", "branch_power_cancel",
                                 "branch_root_level", "branch_change"},
        "branch_rate_image": {"branch_bounds", "branch_extend_support", "branch_change",
                              "branch_cut_successor"},
        "branch_rate_two": {"branch_gate", "branch_change"},
        "branch_rate_corners": {"branch_negate", "branch_table_test"},
        "branch_rate_sides": {"branch_table_test", "branch_rate_corners", "branch_change",
                              "branch_negate"},
        "branch_rate_compare": {"branch_change"},
        "branch_rate_split": {"branch_rate_compare", "branch_rate_sides"},
        "branch_rate_cover": {"branch_rate_sides", "branch_rate_compare"},
        "branch_rate_reduce": {"branch_slot_single", "branch_rate_split", "branch_rate_two",
                               "branch_rate_cover", "branch_index_level", "branch_rate_image",
                               "branch_power_cancel"},
        "branch_rate_pad": {"branch_slot_pad"},
        "branch_rate_upper": {"branch_rate_reduce", "branch_first", "branch_slot_pad",
                              "branch_slot_direct"},
        "branch_rate_half": {"branch_last", "branch_root_level", "branch_project",
                             "branch_change", "branch_product_congr"},
        "branch_rate_pull": {"branch_slot_compose"},
        "branch_rate_pattern": {"branch_span_archive", "branch_fiber_book", "branch_fiber_sharp",
                                "branch_unit_return", "branch_power_cancel", "branch_fiber_examples",
                                "branch_fiber_verify", "branch_slot_supplied"},
        "branch_rate_section": {"branch_rate_half", "branch_rate_pull"},
        "branch_rate_move": {"branch_level_move", "branch_fresh_stock", "branch_execute_mono"},
        "branch_rate_full": {"branch_power_cancel", "branch_rate_move", "branch_slot_pad",
                             "rpow_total", "branch_span_archive", "branch_fiber_book",
                             "branch_unit_return", "branch_fiber_examples", "branch_fiber_verify",
                             "branch_fiber_sharp", "branch_rate_pad", "branch_fiber_universal"},
        "branch_rate_sharp": {"rpow_total", "branch_span_choice", "branch_rate_pad",
                              "branch_rate_upper"},
        "branch_rate_sum": {"branch_shift", "branch_add"},
        "branch_rate_first": {"branch_rate_sharp", "rpow_total", "branch_rate_pattern",
                              "branch_slot_pad", "branch_first"},
        "branch_rate_next": {"branch_rate_first", "branch_orientation", "rpow_total",
                             "branch_rate_pattern", "branch_rate_pad", "branch_first",
                             "branch_add", "branch_lower", "branch_positive_power",
                             "branch_power_cancel", "branch_cut_successor", "branch_rate_section",
                             "branch_rate_sum"},
        "branch_rate_criterion": {"branch_rate_families", "branch_rate_next", "branch_rate_full"},
        "branch_rate_fixed": {"branch_add", "rpow_total", "branch_span_choice",
                              "branch_rate_criterion", "branch_rate_first"},
        "branch_rate_equality": {"branch_rate_criterion", "branch_rate_full", "branch_power_cancel",
                                 "branch_positive_power", "rpow_total", "branch_slot_supplied",
                                 "branch_rate_pad", "branch_first"},
        "branch_rate_return": {"branch_fiber_rates", "branch_rate_selector", "branch_rate_criterion",
                               "branch_rate_equality", "branch_rate_fixed", "branch_rate_full",
                               "branch_rate_sharp", "branch_rate_reduce", "branch_power_cancel"},
        "branch_scale_encode": {"branch_power_cancel", "branch_index_level", "branch_depth_order",
                                "branch_distinct_images", "branch_size_mono", "branch_change",
                                "branch_wire_recode"},
        "branch_scale_record": {"branch_rate_move", "branch_slot_pad"},
        "branch_scale_rise": {"branch_power_cancel", "branch_positive_power", "branch_add",
                              "branch_cut_successor", "rpow_induct", "roc_gap"},
        "branch_scale_product": {"am_zero", "ro_times", "ro_dilate",
                                 "aq_comm"},
        "branch_scale_marks": {"branch_index_level", "branch_scale_encode", "branch_answer_capacity",
                               "branch_span_archive"},
        "branch_scale_unique": {"rpow_total", "branch_count_row"},
        "branch_scale_measure": {"branch_scale_encode", "branch_index_level", "branch_power_cancel",
                                 "rpow_total", "branch_scale_marks", "branch_scale_unique"},
        "branch_scale_step": {"rpow_total", "branch_double_depth", "branch_scale_measure"},
        "branch_scale_later": {"branch_scale_record"},
        "branch_scale_tower": {"rpow_total", "branch_power_cancel", "branch_depth_order"},
        "branch_scale_square": {"branch_double_depth", "branch_depth_order", "branch_prefix_order",
                                "branch_positive_power", "branch_first", "rpow_add_iff",
                                "rpow_step"},
        "branch_scale_widen": {"ro_total", "ro_lt_rows", "ro_trans"},
        "branch_scale_pair": {"branch_scale_square", "branch_power_cancel", "branch_positive_power",
                              "branch_scale_widen", "branch_bound_add", "branch_add",
                              "branch_scale_product"},
        "branch_scale_promote": {"branch_scale_tower", "branch_add", "branch_prefix_order",
                                 "branch_power_cancel", "branch_scale_widen"},
        "branch_scale_start": {"branch_scale_tower", "branch_power_cancel", "branch_positive_power",
                               "branch_first", "branch_scale_widen", "branch_scale_measure"},
        "branch_scale_combine": {"branch_add", "branch_scale_promote", "branch_lower",
                                 "branch_scale_tower", "branch_scale_pair"},
        "branch_scale_bound": {"branch_scale_start", "branch_scale_combine", "branch_power_cancel",
                               "branch_scale_widen"},
        "branch_scale_gap": {"rpow_total", "branch_power_cancel", "branch_double_depth",
                             "branch_add", "branch_scale_rise", "branch_prefix_order",
                             "branch_shift", "branch_scale_tower", "branch_cut_successor"},
        "branch_scale_check": {"branch_level_move", "branch_fresh_stock", "branch_execute_mono"},
        "branch_scale_separate": {"branch_scale_check", "branch_scale_bound", "branch_scale_gap",
                                  "rpow_total", "branch_span_choice"},
        "branch_scale_whole": {"branch_power_cancel", "branch_scale_measure"},
        "branch_scale_return": {"branch_rate_return", "branch_scale_later", "branch_scale_separate",
                                "branch_scale_whole", "branch_scale_measure", "branch_scale_step"},
        "branch_scale_prefix": {"branch_cut_successor"},
        "branch_scale_fold": {"branch_scale_prefix", "branch_add", "branch_fresh_stock",
                              "rc_induct", "rc_add_step"},
        "branch_scale_reading": {"branch_power_cancel", "branch_positive_power", "branch_index_level",
                                 "branch_scale_fold", "branch_fresh_stock", "branch_scale_prefix",
                                 "branch_first"},
        "branch_scale_verdict": {"branch_fiber_restrict", "branch_fiber_boolean", "branch_scale_reading",
                                 "branch_slot_pad"},
        "branch_scale_need": {"branch_fresh_return", "branch_span_choice"},
        "branch_scale_decisions": {"branch_scale_check", "branch_scale_need", "branch_scale_verdict"},
        "branch_scale_contrast": {"branch_power_cancel", "branch_add", "rpow_total",
                                  "branch_scale_rise"},
        "branch_scale_widths": {"branch_scale_bound", "branch_scale_gap", "rpow_total",
                                "branch_power_cancel", "branch_positive_power", "branch_scale_whole",
                                "branch_scale_widen", "branch_first"},
        "branch_scale_decision": {"branch_rate_return", "branch_scale_decisions", "branch_scale_later",
                                  "branch_scale_contrast", "branch_scale_widths", "branch_scale_separate",
                                  "branch_scale_whole"},
        "branch_height_top": {"branch_count_row", "rc_injective", "roc_live"},
        "branch_height_common": {"branch_fiber_restrict", "branch_fiber_boolean"},
        "branch_height_tags": {"branch_index_level", "ro_strict"},
        "branch_height_zero": {"branch_height_top", "branch_change"},
        "branch_height_step": {"branch_change", "branch_height_top"},
        "branch_height_test": {"branch_height_zero", "branch_height_common", "branch_height_sides",
                               "branch_height_step", "rc_induct"},
        "branch_height_law": {"branch_height_zero", "branch_height_step", "branch_height_sides",
                              "rc_induct"},
        "branch_height_normalize": {"branch_fresh_total", "branch_run_scan", "branch_local_relax",
                                    "branch_run_bound", "branch_fresh_include", "branch_fresh_stock"},
        "branch_height_paths": {"branch_height_normalize", "branch_slot_pad"},
        "branch_height_minimum": {"branch_power_cancel", "rpow_total", "branch_span_archive",
                                  "branch_local_resolve", "branch_height_paths", "branch_height_test",
                                  "branch_scale_record", "branch_fiber_universal", "branch_span_least"},
        "branch_height_unique": {"ro_total", "ro_strict"},
        "branch_height_cut": {"branch_prefix_order", "branch_height_step"},
        "branch_height_balance": {"branch_height_cut", "branch_bounds"},
        "branch_height_bit": {"branch_table_test"},
        "branch_height_report": {"branch_height_bit", "branch_height_normalize", "branch_fiber_post",
                                 "branch_change"},
        "branch_height_question": {"branch_power_cancel", "rpow_total", "branch_span_archive",
                                   "branch_local_resolve", "branch_height_tags", "branch_height_report",
                                   "branch_height_bit", "branch_height_test", "branch_height_paths",
                                   "branch_height_minimum"},
        "branch_height_definite": {"branch_fiber_restrict", "branch_fiber_boolean"},
        "branch_height_all": {"branch_change"},
        "branch_height_least": {"branch_span_least", "branch_bounds"},
        "branch_height_equal": {"branch_height_normalize"},
        "branch_height_three": {"branch_power_cancel", "branch_height_definite", "branch_height_question",
                                "branch_height_least", "branch_height_all", "branch_height_minimum",
                                "branch_bounds"},
        "branch_height_cover": {"rpow_total", "branch_scale_measure", "branch_lower"},
        "branch_height_supply": {"branch_height_three", "branch_scale_widen", "branch_power_cancel"},
        "branch_height_require": {"branch_height_equal", "branch_scale_check", "branch_scale_need",
                                  "rpow_total", "branch_span_choice", "branch_prefix_order"},
        "branch_height_families": {"branch_height_require", "branch_height_supply"},
        "branch_height_task": {"branch_power_cancel", "rpow_total", "branch_span_archive",
                               "branch_local_resolve", "branch_height_law", "branch_height_minimum",
                               "branch_height_three", "branch_height_unique", "branch_bounds",
                               "branch_height_sides", "branch_height_balance"},
        "branch_height_return": {"branch_rate_return", "branch_height_families", "branch_scale_decisions",
                                 "branch_height_cover", "branch_scale_contrast", "branch_height_task",
                                 "branch_scale_widths"},
        "branch_sparse_bound": {"branch_scan_support", "branch_table_test", "branch_uniform_choice",
                                "branch_negate", "branch_omit", "branch_size_mono",
                                "branch_index_level"},
        "branch_sparse_target": {"branch_query", "branch_last", "branch_root_level",
                                 "branch_change", "branch_project", "branch_product_congr"},
        "branch_sparse_cells": {"branch_count", "branch_index_level", "branch_sparse_target",
                                "branch_query_test", "branch_add", "branch_project",
                                "roc_gap"},
        "branch_sparse_block": {"branch_identify", "branch_table_test"},
        "branch_sparse_omit": {"branch_identify", "branch_change", "branch_uniform_choice",
                               "branch_table_test"},
        "branch_sparse_collision": {"branch_last", "branch_crossing", "branch_included_rows"},
        "branch_sparse_sharp": {"branch_table_test", "branch_scan_witness", "branch_scan_report",
                                "branch_direct_pair", "branch_sparse_bound", "branch_scan_cross"},
        "branch_sparse_native": {"branch_last", "branch_identify", "branch_uniform_choice"},
        "branch_sparse_read": {"branch_last", "branch_paired_reading", "branch_cross_congr",
                               "branch_product_congr", "branch_sparse_collision"},
        "branch_sparse_form": {"branch_sparse_native", "branch_sparse_read", "branch_last",
                               "branch_identify", "branch_uniform_choice", "branch_sparse_collision",
                               "branch_query", "branch_change"},
        "branch_sparse_decision": {"branch_sparse_block", "branch_cross_congr", "branch_product_congr",
                                   "branch_sparse_form", "branch_sparse_cells", "branch_orientation"},
        "branch_sparse_skip": {"branch_table_test"},
        "branch_sparse_default": {"branch_sparse_skip", "branch_sparse_native", "branch_uniform_choice",
                                  "branch_identify", "branch_last", "branch_change",
                                  "branch_table_test"},
        "branch_sparse_child": {"branch_power_cancel", "branch_sparse_skip", "branch_sparse_form",
                                "branch_sparse_cells", "branch_sparse_default", "branch_last",
                                "branch_root_level", "branch_exclusions"},
        "branch_sparse_witness": {"branch_power_cancel", "branch_cross_congr", "branch_product_congr",
                                  "branch_exclusions", "branch_sparse_omit", "branch_orientation",
                                  "branch_sparse_child"},
        "branch_sparse_index": {"branch_first", "ro_total", "ro_strict"},
        "branch_sparse_domain": {"branch_table_test", "branch_sparse_native", "branch_count",
                                 "branch_index_level"},
        "branch_sparse_limits": {"branch_sparse_domain", "branch_sparse_decision", "branch_sparse_witness",
                                 "branch_sparse_index", "branch_index_level", "branch_omit",
                                 "rc_injective"},
        "branch_sparse_together": {"branch_power_cancel", "branch_sparse_domain", "branch_sparse_decision",
                                   "branch_sparse_read", "branch_sparse_native", "branch_uniform_choice",
                                   "branch_identify", "branch_last", "branch_change",
                                   "branch_root_level", "branch_exclusions"},
        "branch_sparse_price": {"branch_sparse_domain", "branch_sparse_read", "branch_sparse_sharp",
                                "branch_identify", "branch_last"},
        "branch_sparse_return": {"branch_orientation", "branch_count", "branch_sparse_domain",
                                 "branch_sparse_together", "branch_sparse_limits", "branch_sparse_price",
                                 "branch_sparse_decision", "branch_sparse_witness", "branch_sparse_native",
                                 "rc_cases"},
        "branch_sparse_probe": {"branch_query", "branch_query_test", "branch_last",
                                "branch_root_level", "branch_change", "branch_sparse_read",
                                "branch_identify"},
        "branch_sparse_axis": {"branch_identify", "branch_level", "branch_last",
                               "am_star_total", "ap_swap", "ap_scalar",
                               "am_star_rev"},
        "branch_sparse_literal": {"branch_power_cancel", "branch_orientation", "branch_query",
                                  "branch_project", "branch_last", "branch_root_level",
                                  "branch_sparse_probe", "branch_sparse_axis"},
        "branch_sparse_pin": {"branch_query_test", "branch_query", "branch_sparse_read",
                              "branch_identify", "branch_last"},
        "branch_sparse_input": {"branch_query", "branch_query_test", "branch_table_test",
                                "branch_change", "branch_project"},
        "branch_sparse_criteria": {"branch_sparse_native", "branch_sparse_literal", "branch_sparse_decision",
                                   "branch_sparse_witness", "branch_sparse_skip"},
        "branch_sparse_crossing": {"branch_orientation", "branch_power_cancel", "branch_sparse_literal",
                                   "branch_sparse_criteria", "branch_sparse_together", "branch_sparse_input",
                                   "branch_sparse_probe", "branch_binary_entry", "branch_sparse_pin"},
        "branch_repeat_points": {"branch_identify"},
        "branch_repeat_bound": {"branch_power_cancel", "branch_index_level", "branch_distinct_images",
                                "branch_depth_order", "branch_size_mono", "branch_change"},
        "branch_repeat_product": {"branch_four", "branch_project", "branch_last",
                                  "branch_terminal_product"},
        "branch_repeat_axis": {"branch_identify", "branch_level", "am_star_total",
                               "ap_swap", "ap_scalar", "am_star_rev"},
        "branch_repeat_reverse": {"branch_identify", "branch_index_level", "branch_sparse_index",
                                  "branch_power_cancel"},
        "branch_repeat_raw": {"branch_count", "branch_uniform_choice", "branch_query",
                              "branch_last", "branch_change", "branch_query_test",
                              "branch_sparse_native", "branch_sparse_form"},
        "branch_repeat_step": {"branch_repeat_product", "branch_commute", "branch_product_congr"},
        "branch_repeat_normal": {"branch_leaf_row", "branch_product_congr", "rpow_total",
                                 "branch_repeat_step", "branch_power_cancel", "rpow_congr",
                                 "rpow_succ", "ad_right"},
        "branch_repeat_canonical": {"branch_leaf_row", "branch_repeat_step", "branch_power_cancel",
                                    "branch_product_congr", "rpow_induct"},
        "branch_repeat_read": {"branch_last", "branch_leaf", "branch_product_congr",
                               "branch_change"},
        "branch_repeat_fiber": {"branch_repeat_read", "branch_identify", "branch_cancel_table"},
        "branch_repeat_cross": {"branch_paired_reading", "branch_commute", "branch_product_congr"},
        "branch_repeat_index": {"branch_repeat_normal", "branch_identify", "branch_repeat_fiber",
                                "branch_index_level", "branch_last"},
        "branch_repeat_intrinsic": {"branch_repeat_normal", "rpow_total", "branch_power_cancel",
                                    "branch_repeat_index", "branch_size_mono", "branch_depth_order",
                                    "ro_total"},
        "branch_repeat_forget": {"branch_repeat_normal", "branch_repeat_read", "branch_last",
                                 "branch_identify", "branch_repeat_fiber"},
        "branch_repeat_positive": {"branch_repeat_read", "branch_repeat_fiber"},
        "branch_repeat_negative": {"branch_repeat_normal", "rpow_total", "branch_repeat_read",
                                   "branch_repeat_reverse"},
        "branch_repeat_necessary": {"branch_repeat_normal", "rpow_total", "branch_repeat_positive",
                                    "branch_repeat_points", "branch_index_level", "branch_power_cancel",
                                    "branch_sparse_block", "branch_count", "branch_repeat_fiber",
                                    "branch_repeat_bound", "branch_sparse_index", "roc_gap"},
        "branch_repeat_row": {"branch_sparse_native", "branch_repeat_axis", "branch_last",
                              "branch_repeat_normal", "rpow_total", "branch_repeat_read"},
        "branch_repeat_output": {"branch_sparse_native", "branch_repeat_read", "branch_change",
                                 "branch_repeat_axis"},
        "branch_repeat_sharp": {"branch_repeat_axis", "branch_sparse_native", "branch_repeat_raw",
                                "branch_repeat_output", "branch_repeat_necessary"},
        "branch_repeat_witness": {"branch_sparse_native", "branch_change", "branch_repeat_necessary",
                                  "branch_index_level", "branch_sparse_index", "branch_power_cancel",
                                  "branch_sparse_domain"},
        "branch_repeat_return": {"branch_repeat_canonical", "branch_repeat_index", "branch_repeat_forget",
                                 "branch_repeat_sharp", "branch_sparse_domain", "branch_repeat_witness",
                                 "branch_repeat_raw", "branch_repeat_row", "branch_repeat_output",
                                 "branch_repeat_negative"},
        "branch_trace_common": {"branch_index_level", "branch_count", "branch_diagonal_product",
                                "branch_last", "branch_repeat_axis", "branch_edge_depth",
                                "branch_transport", "roc_gap"},
        "branch_trace_local": {"branch_identify"},
        "branch_trace_factors": {"branch_product_contact", "branch_identify", "branch_product_congr",
                                 "branch_cancel_table", "branch_commute"},
        "branch_trace_control": {"branch_trace_factors", "branch_trace_local", "branch_product_congr"},
        "branch_trace_points": {"branch_trace_factors", "branch_product_contact"},
        "branch_trace_sparse": {"branch_trace_points", "branch_trace_control"},
        "branch_trace_match": {"branch_trace_control", "branch_trace_factors", "branch_product_contact",
                               "branch_identify", "branch_trace_points"},
        "branch_trace_count": {"branch_index_level", "branch_trace_match"},
        "branch_trace_recover": {"branch_trace_match", "branch_change"},
        "branch_trace_flip": {"branch_transport"},
        "branch_trace_reverse": {"branch_transport", "views_through_column", "views_through"},
        "branch_trace_diagonal": {"branch_sparse_native", "branch_product_congr"},
        "branch_trace_sharp": {"branch_trace_common", "branch_trace_diagonal", "branch_sparse_native",
                               "branch_repeat_raw", "branch_trace_flip", "branch_trace_sparse"},
        "branch_trace_loss": {"branch_trace_count", "branch_trace_recover", "branch_index_level",
                              "branch_power_cancel", "branch_sparse_index", "branch_trace_factors",
                              "branch_count", "roc_gap"},
        "branch_trace_zero": {"branch_index_level", "branch_power_cancel", "branch_sparse_index",
                              "branch_count"},
        "branch_trace_corner": {"branch_identify"},
        "branch_trace_pair": {"branch_identify", "branch_trace_local", "branch_trace_corner",
                              "branch_product_congr", "branch_commute"},
        "branch_trace_named": {"branch_identify", "branch_product_contact", "branch_transport"},
        "branch_trace_join": {"branch_transport", "branch_trace_reverse", "branch_commute",
                              "branch_product_congr", "branch_four"},
        "branch_trace_tree": {"branch_trace_pair", "branch_trace_named", "branch_trace_join"},
        "branch_trace_obstruction": {"branch_trace_tree", "branch_identify", "branch_product_congr",
                                     "branch_cancel_table", "branch_commute"},
        "branch_trace_walk": {"branch_leaf_row", "branch_gate", "branch_two_halves"},
        "branch_trace_height": {"branch_add", "rc_induct", "rc_add_step",
                                "rc_add_zero"},
        "branch_trace_shadow": {"branch_identify", "branch_trace_named", "branch_product_congr"},
        "branch_trace_empty": {"branch_trace_shadow", "branch_expand_layers", "rpow_total",
                               "branch_join_support", "branch_table_test", "branch_power_cancel",
                               "branch_size_mono", "branch_index_level", "branch_depth_order",
                               "ro_total"},
        "branch_trace_dual": {"branch_walk", "branch_walk_reads", "branch_walk_product",
                              "branch_follow", "branch_trace_walk", "branch_marks",
                              "branch_row_cases"},
        "branch_trace_definite": {"branch_trace_named", "branch_entry", "branch_row_cases",
                                  "ap_total", "ap_compat", "ap_unique"},
        "branch_trace_sign": {"branch_trace_definite"},
        "branch_trace_presence": {"branch_sparse_block", "branch_identify", "branch_trace_named"},
        "branch_trace_start": {"branch_trace_flip"},
        "branch_trace_short": {"branch_trace_start", "branch_trace_height", "branch_sparse_domain",
                               "branch_trace_empty", "branch_trace_sign", "branch_trace_definite",
                               "branch_trace_presence", "branch_sparse_native", "branch_first",
                               "branch_trace_zero", "branch_depth_order"},
        "branch_trace_decision": {"branch_trace_start", "branch_trace_short", "branch_trace_dual",
                                  "branch_trace_sharp", "ro_total"},
        "branch_trace_full": {"branch_sparse_domain", "branch_index_level", "branch_sparse_index",
                              "branch_power_cancel", "branch_depth_order", "branch_lower",
                              "branch_trace_obstruction", "branch_trace_zero", "branch_trace_decision"},
        "branch_trace_unit": {"branch_trace_sharp", "branch_sparse_domain", "branch_identify"},
        "branch_trace_return": {"branch_trace_unit", "branch_diagonal_product", "branch_trace_full",
                                "branch_trace_sharp", "branch_sparse_domain", "branch_trace_loss",
                                "branch_trace_dual", "branch_trace_zero", "branch_trace_decision"},
        "branch_inquiry_control": {"branch_trace_definite", "views_row", "views_reverse",
                                   "views_transpose", "views_through_column"},
        "branch_inquiry_literal": {"branch_inquiry_control", "branch_trace_control", "branch_row_cases",
                                   "views_through"},
        "branch_inquiry_rows": {"branch_inquiry_literal"},
        "branch_inquiry_cells": {"branch_trace_control", "branch_trace_definite", "branch_product_contact"},
        "branch_inquiry_supply": {"branch_bounds", "branch_delete", "branch_cut_successor",
                                  "branch_table_test", "branch_gate", "rc_induct",
                                  "rc_cases", "ro_total"},
        "branch_inquiry_support": {"branch_inquiry_agreement", "branch_bounds", "branch_extend_support",
                                   "branch_change"},
        "branch_inquiry_exact": {"branch_inquiry_supply", "branch_inquiry_support"},
        "branch_inquiry_level": {"branch_change", "branch_negate", "branch_table_test"},
        "branch_inquiry_full": {"branch_inquiry_level", "branch_power_cancel", "branch_index_level"},
        "branch_inquiry_omit": {"branch_omit", "branch_inquiry_level", "rc_injective"},
        "branch_inquiry_lower": {"branch_size_mono", "branch_index_level", "branch_uniform_choice",
                                 "branch_negate", "branch_omit", "ro_total",
                                 "rc_injective"},
        "branch_inquiry_middle": {"branch_trace_control", "branch_product_contact", "branch_trace_match"},
        "branch_inquiry_prices": {"branch_trace_sparse", "branch_inquiry_exact", "branch_inquiry_lower",
                                  "branch_inquiry_full", "branch_inquiry_middle", "branch_inquiry_bit",
                                  "branch_sparse_domain", "branch_inquiry_omit"},
        "branch_inquiry_answers": {"branch_uniform_choice", "branch_height_definite", "branch_fiber_restrict",
                                   "branch_change"},
        "branch_inquiry_universal": {"branch_inquiry_labels", "branch_inquiry_supply", "branch_inquiry_full",
                                     "branch_inquiry_answers"},
        "branch_inquiry_default": {"branch_inquiry_support", "branch_inquiry_supply", "branch_change"},
        "branch_inquiry_transfer": {"branch_inquiry_answers", "branch_inquiry_labels", "branch_uniform_choice",
                                    "branch_height_definite", "branch_inquiry_default", "branch_sparse_domain",
                                    "branch_inquiry_supply", "branch_inquiry_omit"},
        "branch_inquiry_zero": {"branch_inquiry_answers", "roc_live"},
        "branch_inquiry_identity": {"branch_inquiry_bit", "rc_cases"},
        "branch_inquiry_extra": {"branch_height_tags", "branch_uniform_choice", "branch_height_definite",
                                 "branch_table_test", "branch_change"},
        "branch_inquiry_forward": {"branch_inquiry_identity", "branch_inquiry_exact", "branch_inquiry_lower",
                                   "branch_inquiry_zero", "branch_inquiry_transfer", "branch_inquiry_universal",
                                   "rc_cases"},
        "branch_inquiry_reverse": {"branch_inquiry_universal", "branch_inquiry_extra", "branch_inquiry_exact",
                                   "branch_inquiry_lower", "rpow_one"},
        "branch_inquiry_joint": {"branch_trace_sparse", "branch_inquiry_exact", "branch_inquiry_prices",
                                 "branch_inquiry_forward", "branch_inquiry_reverse", "branch_inquiry_cells",
                                 "branch_inquiry_rows", "branch_inquiry_parents"},
        "branch_inquiry_range": {"branch_sparse_domain", "branch_inquiry_rows", "branch_inquiry_cells",
                                 "branch_trace_sharp"},
        "branch_inquiry_predecessor": {"branch_count", "rc_cases"},
        "branch_inquiry_width": {"branch_inquiry_range", "branch_inquiry_universal"},
        "branch_inquiry_unit": {"rc_succ", "rc_null", "ra_origin"},
        "branch_inquiry_necessary": {"branch_inquiry_unit", "branch_inquiry_range", "branch_inquiry_predecessor",
                                     "branch_inquiry_identity", "branch_inquiry_exact", "branch_inquiry_lower",
                                     "branch_prefix_order", "branch_inquiry_extra", "rpow_one"},
        "branch_inquiry_families": {"branch_inquiry_necessary", "branch_inquiry_width"},
        "branch_inquiry_return": {"branch_height_return", "branch_inquiry_families", "branch_height_cover",
                                  "branch_inquiry_predecessor", "branch_inquiry_range", "branch_trace_sharp",
                                  "branch_inquiry_prices", "branch_inquiry_joint", "branch_inquiry_exact",
                                  "branch_inquiry_forward", "branch_inquiry_reverse"},
        "branch_inquiry_records": {"branch_sparse_native", "branch_inquiry_range", "branch_identify",
                                   "branch_change", "branch_insert", "branch_count",
                                   "branch_index_level", "branch_last"},
        "branch_inquiry_next": {"branch_cut_successor", "ro_total", "roc_next"},
        "branch_inquiry_size": {"branch_count", "branch_inquiry_records", "branch_index_level",
                                "branch_inquiry_next", "branch_depth_order", "branch_distinct_images",
                                "branch_size_mono", "branch_change", "branch_wire_recode",
                                "branch_scale_unique"},
        "branch_inquiry_polynomial": {"rpow_total", "branch_scale_measure", "branch_inquiry_size",
                                      "ro_strict"},
        "branch_inquiry_gap": {"branch_inquiry_polynomial", "branch_scale_bound", "branch_scale_gap",
                               "rpow_total", "branch_inquiry_predecessor", "branch_inquiry_range",
                               "branch_inquiry_identity", "branch_inquiry_size", "branch_inquiry_exact",
                               "branch_inquiry_lower"},
        "branch_inquiry_separation": {"branch_inquiry_gap", "rc_succ", "rc_null",
                                      "ra_origin"},
        "branch_inquiry_measured": {"branch_inquiry_separation", "branch_inquiry_gap", "branch_inquiry_records",
                                    "branch_scale_measure", "branch_inquiry_size"},
        "branch_inquiry_filter": {"branch_inquiry_range", "branch_trace_sharp", "branch_restrict",
                                  "branch_sparse_native", "branch_trace_flip", "branch_trace_definite"},
        "branch_inquiry_halves": {"branch_inquiry_level"},
        "branch_inquiry_join": {"branch_gate"},
        "branch_inquiry_descend": {"branch_leaf_row", "branch_orientation", "branch_exchange",
                                   "branch_two_halves", "branch_power_cancel", "branch_inquiry_halves",
                                   "branch_inquiry_filter", "branch_inquiry_join"},
        "branch_inquiry_complete": {"branch_inquiry_range", "branch_inquiry_labels", "branch_inquiry_level",
                                    "branch_inquiry_filter", "branch_inquiry_join", "branch_inquiry_descend"},
        "branch_inquiry_products": {"branch_inquiry_complete", "branch_inquiry_answers"},
        "branch_inquiry_choice": {"branch_inquiry_size", "branch_inquiry_products", "branch_inquiry_separation"},
        "branch_inquiry_encounter": {"branch_add", "branch_entry", "branch_unique",
                                     "ap_coordinates", "ap_linear", "am_inverse",
                                     "ap_add", "ap_swap", "ap_total"},
        "branch_inquiry_triangle": {"branch_inquiry_encounter", "branch_unique"},
        "branch_source_record": {"branch_identify", "branch_last", "branch_binary_entry"},
        "branch_source_read": {"branch_repeat_read", "branch_level_move", "rpow_congr",
                               "views_through"},
        "branch_source_normal": {"branch_repeat_canonical", "branch_source_read"},
        "branch_source_chain": {"branch_leaf_row", "branch_source_read", "rpow_total",
                                "branch_source_normal", "branch_repeat_read", "branch_repeat_step",
                                "branch_power_cancel", "branch_product_congr", "rpow_succ",
                                "rpow_zero", "views_right_unit"},
        "branch_source_axis": {"branch_repeat_axis", "branch_identify", "branch_level_move"},
        "branch_source_probe": {"branch_repeat_normal", "branch_row", "branch_cell",
                                "branch_repeat_read"},
        "branch_source_part": {"branch_source_record", "branch_change"},
        "branch_source_capacity": {"branch_index_level", "branch_count", "rpow_total",
                                   "branch_orientation", "branch_exchange", "branch_two_halves",
                                   "branch_power_cancel", "branch_gate", "branch_change",
                                   "rpow_succ", "rpow_congr", "roc_gap"},
        "branch_source_entry": {"branch_row", "branch_cases"},
        "branch_source_certain": {"branch_source_chain", "branch_source_axis", "branch_row",
                                  "branch_cases", "branch_source_entry"},
        "branch_source_outside": {"branch_source_certain", "branch_change", "branch_source_record"},
        "branch_source_classify": {"branch_source_probe", "branch_repeat_normal", "branch_last",
                                   "branch_source_outside", "branch_size_mono", "branch_count",
                                   "branch_index_level", "branch_source_axis", "branch_depth_order",
                                   "branch_source_part"},
        "branch_source_lift": {"branch_source_axis", "branch_source_part"},
        "branch_source_join": {"branch_gate", "branch_source_certain"},
        "branch_source_descend": {"branch_leaf_row", "branch_orientation", "branch_exchange",
                                  "branch_two_halves", "branch_power_cancel", "branch_source_lift",
                                  "branch_source_join"},
        "branch_source_labels": {"branch_sparse_domain"},
        "branch_source_supply": {"branch_source_labels", "branch_source_lift", "branch_source_join",
                                 "branch_source_descend"},
        "branch_source_need": {"rpow_total", "branch_source_capacity"},
        "branch_source_exact": {"branch_source_certain", "branch_source_path", "branch_source_supply",
                                "branch_source_need"},
        "branch_source_reflect": {"branch_last", "branch_source_record"},
        "branch_source_lower": {"rpow_total", "branch_source_capacity", "branch_inquiry_size",
                                "branch_level_move", "branch_source_reflect", "branch_source_record",
                                "rpow_congr"},
        "branch_source_width": {"branch_source_supply", "branch_source_lower"},
        "branch_source_sign": {"branch_repeat_normal", "rpow_total", "branch_repeat_read",
                               "branch_identify", "branch_last", "branch_row",
                               "branch_cases", "branch_index_level", "branch_count"},
        "branch_source_height": {"branch_source_axis", "branch_source_part", "branch_source_sign",
                                 "branch_repeat_normal", "rpow_total", "branch_index_level",
                                 "branch_count", "branch_source_probe", "branch_last",
                                 "branch_size_mono", "branch_depth_order", "branch_source_normal",
                                 "ro_total", "rpow_move"},
        "branch_source_equivalence": {"branch_source_probe", "branch_row", "branch_source_axis",
                                      "branch_source_normal", "am_null", "ra_origin"},
        "branch_source_tasks": {"branch_source_supply", "branch_inquiry_answers"},
        "branch_source_families": {"branch_inquiry_size", "branch_source_tasks"},
        "branch_source_return": {"branch_source_chain", "branch_inquiry_separation", "branch_source_families",
                                 "branch_source_height", "branch_source_width", "branch_inquiry_size",
                                 "branch_source_exact"},
        "branch_pool_cell": {"branch_occurs", "branch_identify", "branch_last"},
        "branch_pool_shift": {"branch_product_congr", "branch_cancel_table", "views_product",
                              "views_through"},
        "branch_pool_flip": {"branch_transport"},
        "branch_pool_row": {"views_row", "views_transpose"},
        "branch_pool_collision": {"branch_included_rows"},
        "branch_pool_product": {"branch_pool_collision", "branch_product_congr", "branch_pool_row",
                                "branch_pool_shift", "views_product"},
        "branch_pool_normal": {"branch_pool_flip", "branch_pool_product", "branch_last"},
        "branch_pool_count": {"branch_uniform_choice", "branch_sparse_skip", "branch_table_test"},
        "branch_pool_signal": {"branch_trace_common", "branch_last", "branch_transport",
                               "branch_pool_row", "branch_pool_collision", "branch_sparse_native",
                               "branch_trace_diagonal"},
        "branch_pool_tests": {"branch_pool_signal", "branch_last", "branch_identify",
                              "branch_pool_count"},
        "branch_pool_split": {"branch_pool_normal", "branch_row", "branch_cases",
                              "branch_pool_cell", "branch_count"},
        "branch_pool_support": {"branch_bounds", "branch_change", "branch_extend_support",
                                "branch_cut_successor", "ro_total", "rc_cases"},
        "branch_pool_full": {"branch_negate", "branch_uniform_choice", "branch_omit",
                             "branch_size_mono", "branch_cut_successor"},
        "branch_pool_need": {"branch_pool_support", "branch_pool_split", "branch_size_mono",
                             "branch_count", "branch_index_level", "branch_pool_count"},
        "branch_pool_include": {"branch_pool_tests"},
        "branch_pool_supply": {"branch_inquiry_parents", "branch_pool_include", "branch_inquiry_bit",
                               "branch_inquiry_supply", "branch_inquiry_full", "branch_bounds",
                               "branch_cut_successor", "branch_pool_tests", "branch_gate"},
        "branch_pool_exact": {"branch_pool_need", "branch_pool_supply", "branch_sparse_domain",
                              "branch_scale_measure", "branch_pool_full"},
        "branch_pool_children": {"branch_orientation", "branch_project", "branch_last",
                                 "branch_exchange", "branch_change", "branch_cover",
                                 "branch_product_congr"},
        "branch_pool_index": {"branch_last", "branch_repeat_axis", "branch_identify",
                              "branch_project", "branch_change", "branch_product_congr"},
        "branch_pool_preserve": {"branch_pool_index", "branch_pool_children", "branch_project"},
        "branch_pool_literal": {"branch_pool_children", "branch_pool_normal", "branch_row",
                                "branch_cases", "branch_pool_cell", "branch_add",
                                "branch_project"},
        "branch_pool_parents": {"branch_count", "branch_sparse_domain", "branch_pool_literal",
                                "branch_pool_children", "branch_pool_index"},
        "branch_pool_reindex": {"branch_pool_children", "branch_pool_index", "branch_pool_cell",
                                "branch_add", "branch_project"},
        "branch_pool_live": {"branch_pool_children", "branch_pool_normal", "branch_pool_row",
                             "branch_pool_collision", "branch_identify", "views_right_unit"},
        "branch_pool_obstruction": {"branch_sparse_domain", "branch_last", "branch_sparse_native",
                                    "branch_pool_live", "branch_count", "branch_identify"},
        "branch_pool_stage": {"rpow_total", "branch_source_normal", "branch_pool_cycle",
                              "branch_sparse_native"},
        "branch_pool_path": {"branch_pool_stage"},
        "branch_pool_compare": {"branch_inquiry_range", "branch_pool_parents", "branch_inquiry_exact"},
        "branch_pool_tasks": {"branch_source_tasks", "branch_pool_path", "branch_pool_compare"},
        "branch_pool_families": {"branch_source_families", "branch_pool_path", "branch_inquiry_separation",
                                 "branch_pool_compare"},
        "branch_pool_return": {"branch_pool_families", "branch_count", "branch_pool_reindex",
                               "branch_pool_exact", "branch_inquiry_size", "branch_pool_obstruction",
                               "branch_pool_literal", "branch_pool_preserve", "branch_pool_tasks"},
        "branch_pool_union": {"branch_identify", "branch_product_congr"},
        "branch_pool_lower": {"branch_last", "branch_project", "branch_root_level"},
        "branch_pool_undo": {"branch_pool_children", "branch_pool_lower"},
        "branch_pool_symmetry": {"branch_add", "branch_root_choice", "branch_pool_children",
                                 "branch_pool_preserve", "branch_erasure", "branch_pool_lower"},
        "branch_pool_entry": {"branch_pool_children", "branch_last", "branch_repeat_axis",
                              "branch_identify", "branch_pool_lower", "branch_lower_stable"},
        "branch_pool_two": {"branch_add", "branch_pool_children", "branch_table_test",
                            "branch_pool_normal", "branch_pool_cell"},
        "branch_pool_iterate": {"branch_leaf_row", "branch_power_cancel", "branch_pool_lower",
                                "branch_root_level", "branch_project", "rpow_induct",
                                "ad_right"},
        "branch_pool_follow": {"branch_leaf", "branch_project", "branch_power_cancel",
                               "branch_change", "rpow_succ", "rpow_move",
                               "views_product"},
        "branch_pool_minimum": {"branch_pool_follow", "branch_last", "branch_count",
                                "branch_index_level", "branch_repeat_bound", "branch_identify",
                                "branch_reparent"},
        "branch_pool_extension": {"branch_pool_union", "branch_pool_iterate", "branch_repeat_axis",
                                  "branch_pool_minimum", "branch_pool_undo", "branch_pool_symmetry",
                                  "branch_pool_entry", "branch_pool_two"},
        "branch_match_kind": {"views_row", "views_transpose", "ag_classify"},
        "branch_match_thin": {"branch_examples"},
        "branch_match_base": {"branch_row_cases", "branch_second"},
        "branch_match_shift": {"branch_match_kind", "views_row", "views_reverse",
                               "views_transpose"},
        "branch_match_transport": {"branch_match_kind"},
        "branch_match_flip": {"branch_transport"},
        "branch_match_image": {"branch_included_rows"},
        "branch_match_left": {"branch_match_image", "branch_match_thin"},
        "branch_match_right": {"branch_pool_row"},
        "branch_match_product": {"branch_product_congr", "branch_pool_shift", "branch_match_shift",
                                 "branch_match_transport", "branch_match_left", "branch_match_right",
                                 "views_product"},
        "branch_match_form": {"branch_match_base", "branch_match_flip", "branch_match_product",
                              "branch_last"},
        "branch_match_graph": {"ra_origin"},
        "branch_match_signal": {"branch_match_graph", "branch_identify", "branch_last",
                                "branch_included_rows"},
        "branch_match_literal": {"branch_pool_children", "branch_match_form", "branch_row",
                                 "branch_cases", "branch_pool_cell", "branch_add",
                                 "branch_project"},
        "branch_match_presence": {"branch_pool_children", "branch_count", "branch_match_signal",
                                  "branch_uniform_choice"},
        "branch_match_support": {"branch_bounds", "branch_extend_support", "branch_change",
                                 "ro_trans", "roc_next"},
        "branch_match_half": {"branch_identify", "branch_last", "branch_occurs",
                              "branch_change", "branch_inquiry_level"},
        "branch_match_divide": {"branch_orientation", "branch_exchange", "branch_two_halves",
                                "branch_power_cancel", "rpow_induct", "ad_right"},
        "branch_match_mark": {"branch_pool_children", "branch_pool_index"},
        "branch_match_check": {"branch_match_half", "branch_match_unit", "branch_match_mark"},
        "branch_match_plan": {"branch_inquiry_supply", "branch_inquiry_parents", "branch_match_mark"},
        "branch_match_upper": {"branch_match_plan", "branch_count", "branch_inquiry_full",
                               "branch_change", "branch_sparse_domain", "branch_inquiry_omit"},
        "branch_match_hidden": {"branch_inquiry_range", "branch_match_literal", "branch_count",
                                "branch_match_support"},
        "branch_match_make": {"branch_match_upper", "branch_match_hidden", "branch_uniform_choice",
                              "branch_negate", "branch_omit", "branch_size_mono"},
        "branch_match_decide": {"branch_match_upper", "branch_match_hidden", "branch_count",
                                "branch_size_mono", "branch_index_level", "branch_change"},
        "branch_match_law": {"branch_match_unit", "branch_match_presence", "branch_match_divide",
                             "branch_inquiry_predecessor", "branch_match_check", "branch_count",
                             "branch_match_decide", "branch_match_make"},
        "branch_match_double": {"branch_prefix_order", "branch_shift", "branch_cut_successor",
                                "ro_total", "ro_trans"},
        "branch_match_offer": {"branch_add", "rc_succ"},
        "branch_match_gap": {"branch_match_offer", "branch_inquiry_gap", "branch_row_cases",
                             "branch_count", "branch_match_check", "branch_bounds",
                             "branch_match_law", "branch_match_double", "rpow_congr",
                             "rc_injective"},
        "branch_match_families": {"branch_match_gap"},
        "branch_match_probe": {"am_refl"},
        "branch_match_window": {"branch_pool_children", "branch_match_signal", "branch_match_graph"},
        "branch_match_return": {"branch_match_presence", "branch_match_literal", "branch_count",
                                "branch_match_law", "branch_match_families", "branch_pool_families"},
        "branch_twin_triple": {"branch_second", "branch_entry", "branch_difference",
                               "an_fixed", "an_group"},
        "branch_twin_force": {"branch_row_cases", "branch_unique", "an_group"},
        "branch_twin_include": {"branch_twin_triple", "branch_twin_force"},
        "branch_twin_rows": {"branch_compact", "branch_twin_include", "views_equal",
                             "ag_classify"},
        "branch_twin_axis": {"branch_twin_rows", "branch_row_cases", "an_map",
                             "frame_direction"},
        "branch_twin_symmetry": {"branch_compact", "views_through"},
        "branch_twin_apart": {"branch_identify", "branch_compact", "an_fixed"},
        "branch_twin_align": {"branch_twin_rows"},
        "branch_twin_three": {"branch_twin_align", "branch_twin_symmetry", "branch_twin_rows",
                              "branch_twin_force"},
        "branch_twin_pair": {"branch_twin_align", "branch_twin_rows", "branch_single",
                             "branch_twin_symmetry", "branch_twin_apart", "an_map",
                             "frame_direction"},
        "branch_twin_extend": {"branch_twin_align", "branch_twin_triple", "branch_twin_rows",
                               "branch_twin_apart", "branch_twin_pair"},
        "branch_twin_witness": {"branch_twin_extend", "branch_twin_three", "views_row",
                                "views_transpose"},
        "branch_twin_transport": {"branch_compact", "views_through"},
        "branch_twin_views": {"branch_compact", "branch_commute", "branch_twin_axis",
                              "branch_twin_symmetry", "branch_twin_transport", "views_paired",
                              "views_commute_iff", "views_table"},
        "branch_twin_reference": {"branch_twin_views", "branch_compact", "branch_twin_rows",
                                  "branch_twin_include", "views_row", "views_congr"},
        "branch_twin_product": {"branch_twin_views", "branch_twin_transport", "views_through"},
        "branch_twin_multiply": {"branch_twin_views", "branch_product_square", "branch_product_congr",
                                 "branch_twin_product", "views_product"},
        "branch_twin_flip": {"branch_transport", "branch_compact", "branch_product_congr",
                             "branch_trace_reverse", "branch_commute"},
        "branch_twin_members": {"branch_identify", "branch_exchange", "branch_cover",
                                "branch_orientation", "views_product"},
        "branch_twin_input": {"branch_project", "branch_count", "branch_sparse_native",
                              "branch_twin_members", "branch_identify", "branch_change"},
        "branch_twin_pin": {"branch_twin_members", "branch_identify", "branch_product_congr"},
        "branch_twin_cells": {"branch_cell", "branch_twin_members", "branch_identify",
                              "branch_orientation", "branch_repeat_axis", "branch_twin_pin"},
        "branch_twin_steps": {"rc_induct", "rc_succ", "rc_null"},
        "branch_twin_chain": {"branch_twin_members", "branch_source_chain", "branch_twin_change",
                              "branch_twin_multiply", "branch_product_congr", "rpow_move",
                              "views_through"},
        "branch_twin_stage": {"branch_twin_steps", "branch_twin_cells", "branch_twin_input",
                              "branch_sparse_native", "branch_twin_chain"},
        "branch_twin_path": {"branch_twin_stage"},
        "branch_twin_total": {"branch_twin_members", "branch_twin_cells"},
        "branch_twin_height": {"branch_twin_chain", "branch_twin_steps", "rpow_total",
                               "branch_source_normal", "branch_twin_cells", "branch_source_height",
                               "branch_source_sign", "branch_twin_total", "branch_source_axis",
                               "rpow_move", "rpow_count"},
        "branch_twin_certain": {"branch_twin_steps", "branch_source_chain", "branch_twin_cells",
                                "branch_twin_chain", "branch_twin_input", "branch_sparse_native",
                                "branch_cases", "branch_change"},
        "branch_twin_exact": {"branch_source_width", "branch_twin_certain", "branch_twin_path",
                              "branch_source_supply", "branch_source_need", "branch_twin_forget",
                              "rc_succ", "rpow_count"},
        "branch_twin_part": {"branch_source_axis", "branch_twin_stage", "branch_source_part"},
        "branch_twin_half": {"branch_match_law", "branch_twin_part", "branch_match_unit"},
        "branch_twin_tasks": {"branch_twin_path", "branch_source_tasks"},
        "branch_twin_families": {"branch_inquiry_size", "branch_twin_tasks", "rc_succ",
                                 "rpow_count"},
        "branch_twin_return": {"branch_sparse_native", "branch_twin_input", "branch_identify",
                               "branch_twin_reference", "branch_twin_exact", "branch_inquiry_size",
                               "branch_twin_tasks", "branch_match_families", "branch_twin_families"},
        "branch_reach_pad": {"branch_inquiry_next", "branch_bounds", "branch_cut_successor",
                             "rc_cases", "ro_strict"},
        "branch_reach_distance": {"rc_distance", "rc_cases", "rc_add_zero",
                                  "roc_gap", "roc_live"},
        "branch_reach_projection": {"branch_nested", "branch_sparse_native", "branch_level_move",
                                    "branch_identify", "branch_last", "branch_change",
                                    "branch_leaf", "rpow_congr"},
        "branch_reach_mark": {"branch_nested", "branch_twin_part", "branch_last"},
        "branch_reach_cell": {"branch_twin_cells", "branch_twin_chain", "branch_twin_input",
                              "branch_reach_projection", "branch_pool_cell", "branch_count",
                              "branch_reparent", "branch_reach_mark"},
        "branch_reach_inhabited": {"branch_index_level", "branch_count", "roc_gap",
                                   "rc_null", "an_group"},
        "branch_reach_local": {"branch_reach_distance", "branch_add", "rpow_total",
                               "branch_reach_cell", "branch_reach_inhabited", "branch_nested",
                               "rpow_count", "an_group"},
        "branch_reach_residual": {"branch_bounds", "branch_extend_support", "branch_change",
                                  "rc_cases", "rc_add_zero", "an_group",
                                  "rc_injective", "rc_add_step"},
        "branch_reach_certain": {"branch_twin_certain"},
        "branch_reach_avoid": {"branch_uniform_choice", "branch_negate", "branch_size_mono",
                               "branch_count", "branch_index_level", "ro_total"},
        "branch_reach_late": {"branch_reach_local", "branch_reach_residual", "branch_reach_avoid",
                              "branch_source_reflect", "branch_source_record", "branch_leaf"},
        "branch_reach_constant": {"roc_live"},
        "branch_reach_need": {"branch_reach_late", "branch_reach_inhabited", "branch_last",
                              "branch_nested", "branch_source_record", "branch_reach_constant",
                              "an_group", "rc_null"},
        "branch_reach_lower": {"branch_reach_certain", "branch_inquiry_next", "branch_source_lower",
                               "branch_lower", "branch_reach_distance", "branch_prefix_order",
                               "branch_count", "branch_reach_late", "branch_source_capacity",
                               "branch_inquiry_size", "branch_last", "branch_level_move",
                               "branch_nested", "branch_source_reflect", "branch_source_record",
                               "an_group", "rpow_count", "views_self",
                               "rpow_congr", "roc_next"},
        "branch_reach_join": {"branch_gate", "branch_reach_certain"},
        "branch_reach_scan": {"branch_reach_pad", "branch_add", "branch_lower",
                              "branch_bounds", "branch_count_row", "branch_delete",
                              "branch_reach_mark", "branch_reach_join", "branch_table_test",
                              "branch_reparent", "rc_induct", "rc_null",
                              "rc_succ", "roc_next", "an_group",
                              "rpow_count", "ro_strict", "rc_add_step",
                              "rc_injective"},
        "branch_reach_upper": {"branch_source_labels", "branch_reach_scan", "branch_count",
                               "branch_index_level", "branch_nested", "branch_source_descend",
                               "branch_last", "branch_twin_path", "branch_inquiry_next",
                               "rpow_count", "ro_strict"},
        "branch_reach_presence": {"branch_reach_need", "branch_reach_scan", "branch_count",
                                  "branch_index_level", "branch_nested", "rc_null",
                                  "an_group"},
        "branch_reach_exact": {"branch_add", "branch_count", "branch_reach_certain",
                               "branch_reach_upper", "branch_twin_exact", "branch_source_need",
                               "branch_reach_lower", "rpow_count", "an_group"},
        "branch_reach_single": {"branch_reach_mark", "branch_leaf", "branch_last",
                                "branch_bounds", "rpow_zero", "an_group"},
        "branch_reach_check": {"branch_reach_single", "branch_reach_join", "rc_null",
                               "an_group"},
        "branch_reach_tasks": {"branch_reach_upper", "branch_inquiry_answers"},
        "branch_reach_extra": {"branch_sparse_domain", "branch_reach_single", "branch_last",
                               "branch_source_record", "branch_reach_join", "branch_change",
                               "branch_reach_certain", "rpow_total", "branch_source_capacity",
                               "views_self"},
        "branch_reach_pick": {"branch_leaf_row", "branch_inquiry_next", "branch_orientation",
                              "branch_exchange", "branch_two_halves", "branch_power_cancel",
                              "branch_twin_part", "branch_reach_join", "rpow_induct",
                              "ro_strict", "rc_null", "rpow_count",
                              "an_group"},
        "branch_reach_make": {"branch_reach_inhabited", "branch_omit", "branch_reach_pick",
                              "branch_last", "branch_nested", "branch_reach_scan",
                              "branch_table_test", "branch_reparent", "rc_injective",
                              "rpow_count"},
        "branch_reach_sharp": {"branch_add", "branch_reach_pad", "branch_reach_exact",
                               "branch_reach_presence", "branch_reach_make", "branch_reach_extra",
                               "branch_prefix_order", "rpow_count", "rc_succ",
                               "rc_add_step", "an_group", "rc_null"},
        "branch_reach_dual": {"branch_reach_need", "branch_uniform_choice"},
        "branch_reach_cut": {"branch_bounds", "branch_depth_order", "branch_scale_widen",
                             "branch_reach_distance", "rpow_total", "rpow_count",
                             "ro_strict"},
        "branch_reach_unit": {"rc_succ", "rc_null", "an_group"},
        "branch_reach_necessary": {"branch_reach_check", "branch_reach_cut", "branch_reach_extra",
                                   "branch_reach_lower", "branch_count", "branch_lower",
                                   "branch_scale_widen", "branch_add", "branch_reach_need",
                                   "branch_inquiry_unit", "branch_inquiry_extra", "branch_reach_dual",
                                   "rc_succ", "rc_null", "an_group",
                                   "views_self", "rpow_count"},
        "branch_reach_allowance": {"branch_count", "branch_add", "branch_prefix_order",
                                   "branch_scale_widen", "branch_inquiry_size", "branch_reach_pad",
                                   "branch_reach_tasks", "an_group", "rpow_count",
                                   "rc_succ", "roc_next"},
        "branch_reach_families": {"branch_reach_necessary", "branch_reach_allowance", "branch_reach_unit"},
        "branch_reach_half": {"branch_inquiry_polynomial", "branch_scale_bound", "branch_scale_widen",
                              "branch_scale_combine", "branch_scale_gap", "rpow_total",
                              "branch_inquiry_predecessor", "branch_bounds", "branch_count",
                              "branch_depth_order", "rpow_count", "rpow_add_iff",
                              "rc_succ", "roc_next"},
        "branch_reach_full": {"branch_reach_cut", "branch_bounds", "rc_succ",
                              "rc_null", "an_group", "rpow_count",
                              "rpow_zero", "ro_strict"},
        "branch_reach_return": {"branch_reach_unit", "branch_reach_half", "branch_reach_families",
                                "branch_reach_full", "branch_reach_necessary", "branch_reach_allowance"},
        "branch_relay_cell": {"branch_twin_members", "branch_twin_change", "branch_twin_pin",
                              "views_congr"},
        "branch_relay_same": {"branch_twin_cells"},
        "branch_relay_shift": {"branch_twin_views", "views_equal"},
        "branch_relay_rows": {"branch_relay_shift"},
        "branch_relay_test": {"branch_relay_cell", "branch_relay_same"},
        "branch_relay_step": {"branch_relay_cell", "branch_twin_multiply", "branch_twin_total",
                              "branch_relay_same", "branch_relay_test", "branch_relay_shift"},
        "branch_relay_two": {"branch_relay_cell", "branch_orientation", "branch_exchange",
                             "branch_relay_step", "branch_cover", "branch_relay_shift",
                             "branch_relay_test"},
        "branch_relay_walk": {"branch_relay_cell", "branch_relay_rows", "branch_leaf_row",
                              "rpow_total", "branch_front", "branch_power_cancel",
                              "branch_relay_step", "branch_leaf", "am_unit",
                              "am_refl", "ad_right", "an_group"},
        "branch_relay_steps": {"rc_induct", "rc_null", "rc_succ"},
        "branch_relay_active": {"branch_orientation", "branch_repeat_axis"},
        "branch_relay_read": {"branch_twin_chain", "branch_relay_cell", "branch_source_axis",
                              "branch_level_move", "branch_leaf", "branch_relay_same",
                              "rpow_congr", "am_refl"},
        "branch_relay_count": {"branch_relay_walk", "branch_relay_cell", "branch_index_level"},
        "branch_relay_cover": {"branch_relay_cell", "branch_count", "branch_index_level",
                               "branch_twin_total", "branch_last", "branch_relay_read",
                               "branch_wire_select", "branch_table_test", "branch_distinct_images",
                               "branch_size_mono"},
        "branch_relay_unfold": {"branch_relay_walk", "branch_relay_read", "branch_relay_same",
                                "branch_relay_cell", "branch_change"},
        "branch_relay_triple": {"branch_twin_views", "branch_twin_extend", "branch_relay_test",
                                "views_reverse"},
        "branch_relay_root": {"branch_twin_multiply", "branch_relay_same", "branch_twin_transport",
                              "branch_twin_views"},
        "branch_relay_pair": {"branch_twin_multiply", "branch_relay_two", "branch_relay_shift",
                              "branch_relay_test"},
        "branch_relay_prepare": {"branch_orientation", "branch_cell", "branch_twin_members",
                                 "branch_twin_multiply", "branch_exchange", "branch_relay_root",
                                 "branch_relay_step", "branch_relay_pair", "views_reverse"},
        "branch_relay_width": {"branch_relay_count", "branch_scale_encode", "rpow_count"},
        "branch_relay_literal": {"branch_twin_cells", "branch_twin_members", "branch_cases",
                                 "branch_relay_same", "views_reverse"},
        "branch_relay_supply": {"branch_relay_count", "branch_relay_literal", "branch_relay_rows",
                                "branch_relay_unfold"},
        "branch_relay_definite": {"branch_bounds", "branch_relay_literal", "branch_cut_successor",
                                  "rc_induct", "am_refl", "roc_next"},
        "branch_relay_silent": {"branch_relay_cover", "branch_relay_definite"},
        "branch_relay_stable": {"branch_relay_active", "branch_relay_literal", "branch_relay_cell",
                                "branch_relay_same", "branch_product_congr"},
        "branch_relay_exact": {"branch_relay_steps", "branch_relay_supply", "branch_relay_silent",
                               "branch_relay_blank", "rpow_count"},
        "branch_foot_product": {"branch_add", "rc_induct", "rc_null",
                                "am_refl", "am_total", "am_unit",
                                "ad_right", "an_group"},
        "branch_foot_shared": {"branch_twin_input", "branch_relay_cell", "branch_identify",
                               "branch_last"},
        "branch_foot_input": {"branch_relay_active", "branch_last", "branch_twin_input",
                              "branch_sparse_native", "branch_relay_cell", "branch_relay_literal",
                              "an_group", "rc_null", "am_refl"},
        "branch_foot_prefix": {"branch_reach_pad", "branch_add", "branch_lower",
                               "branch_bounds", "branch_reach_join", "branch_cut_successor",
                               "branch_twin_input", "branch_relay_literal", "branch_foot_shared",
                               "rc_induct", "rc_null", "am_refl",
                               "roc_next", "ro_strict", "an_group",
                               "rc_add_step"},
        "branch_foot_stage": {"branch_twin_certain", "branch_twin_input", "branch_sparse_domain",
                              "branch_relay_prepare", "branch_twin_chain", "branch_relay_exact",
                              "branch_relay_blank"},
        "branch_foot_reverse": {"branch_sparse_domain", "branch_bounds", "branch_inquiry_next",
                                "branch_twin_input", "branch_relay_same", "branch_cut_successor",
                                "an_group", "rc_null", "am_refl",
                                "ro_strict", "roc_next"},
        "branch_foot_bit": {"branch_reach_certain", "branch_source_need", "branch_foot_reverse",
                            "branch_sparse_domain", "rc_succ"},
        "branch_foot_value": {"branch_source_need", "branch_reach_certain", "branch_foot_reverse",
                              "branch_sparse_domain", "branch_foot_prefix", "rc_null",
                              "am_refl", "an_group"},
        "branch_foot_reading": {"branch_foot_bit", "branch_foot_value"},
        "branch_foot_continue": {"branch_foot_prefix"},
        "branch_foot_simulate": {"branch_sparse_domain", "branch_foot_product", "branch_foot_continue",
                                 "ad_right", "an_group"},
        "branch_foot_transfer": {"branch_foot_simulate"},
        "branch_foot_need": {"branch_foot_transfer", "branch_reach_sharp", "an_group",
                             "rpow_zero", "am_unit"},
        "branch_foot_family": {"branch_inquiry_polynomial", "branch_scale_bound", "branch_scale_combine",
                               "branch_scale_gap", "rpow_total", "branch_inquiry_predecessor",
                               "branch_match_unit", "branch_foot_input", "branch_foot_product",
                               "branch_foot_need", "rc_succ", "rc_null",
                               "am_refl", "an_group", "am_unit",
                               "roc_next"},
        "branch_foot_embed": {"branch_bounds", "branch_match_unit", "branch_foot_reading",
                              "branch_reach_certain", "branch_reach_pad", "branch_lower",
                              "rc_cases", "roc_next", "am_refl",
                              "rc_succ", "rc_null", "an_group"},
        "branch_foot_compare": {"branch_foot_budget", "branch_foot_product", "branch_foot_transfer",
                                "branch_foot_embed"},
        "branch_foot_parents": {"branch_sparse_domain", "branch_reach_certain", "branch_reach_local",
                                "branch_leaf", "branch_last", "branch_reach_single",
                                "branch_inquiry_exact", "rpow_zero", "am_unit",
                                "an_group", "rc_null", "am_refl"},
        "branch_foot_changes": {"branch_sparse_domain", "branch_change", "branch_span_subset",
                                "branch_count", "branch_index_level"},
        "branch_foot_score": {"branch_sparse_domain", "branch_foot_parents", "branch_size_mono",
                              "branch_foot_changes", "branch_pool_count", "branch_foot_reading",
                              "ro_total", "am_refl"},
        "branch_foot_valid": {"branch_uniform_choice", "branch_height_definite"},
        "branch_foot_default": {"branch_sparse_domain", "branch_foot_valid", "branch_foot_reverse",
                                "branch_foot_parents", "branch_foot_reading", "branch_inquiry_answers",
                                "branch_source_labels", "branch_change"},
        "branch_foot_limit": {"branch_foot_score", "branch_foot_changes"},
        "branch_foot_tasks": {"branch_foot_valid", "branch_foot_limit", "branch_foot_default"},
        "branch_foot_intrinsic": {"branch_foot_compare", "branch_foot_tasks"},
        "branch_foot_return": {"branch_foot_family", "branch_foot_intrinsic", "branch_reach_return"},
        "complexity_return": {"branch_foot_product", "branch_foot_shared", "branch_foot_input",
                              "branch_foot_prefix", "branch_foot_stage", "branch_foot_reverse",
                              "branch_foot_bit", "branch_foot_value", "branch_foot_reading",
                              "branch_foot_continue", "branch_foot_simulate", "branch_foot_transfer",
                              "branch_foot_need", "branch_foot_family", "branch_foot_embed",
                              "branch_foot_budget", "branch_foot_compare", "branch_foot_parents",
                              "branch_foot_changes", "branch_foot_score", "branch_foot_valid",
                              "branch_foot_default", "branch_foot_limit", "branch_foot_tasks",
                              "branch_foot_intrinsic", "branch_foot_return",
                              "branch_relay_cell", "branch_relay_same", "branch_relay_shift",
                              "branch_relay_rows", "branch_relay_test", "branch_relay_step",
                              "branch_relay_two", "branch_relay_walk", "branch_relay_steps",
                              "branch_relay_active", "branch_relay_read", "branch_relay_count",
                              "branch_relay_cover", "branch_relay_unfold", "branch_relay_triple",
                              "branch_relay_root", "branch_relay_pair", "branch_relay_prepare",
                              "branch_relay_width", "branch_relay_literal", "branch_relay_supply",
                              "branch_relay_definite", "branch_relay_silent", "branch_relay_stable",
                              "branch_relay_blank", "branch_relay_exact",
                              "branch_reach_pad", "branch_reach_distance", "branch_reach_projection",
                              "branch_reach_mark", "branch_reach_cell", "branch_reach_inhabited",
                              "branch_reach_local", "branch_reach_residual", "branch_reach_certain",
                              "branch_reach_avoid", "branch_reach_late", "branch_reach_constant",
                              "branch_reach_need", "branch_reach_lower", "branch_reach_join",
                              "branch_reach_scan", "branch_reach_upper", "branch_reach_presence",
                              "branch_reach_exact", "branch_reach_single", "branch_reach_check",
                              "branch_reach_tasks", "branch_reach_extra", "branch_reach_pick",
                              "branch_reach_make", "branch_reach_sharp", "branch_reach_dual",
                              "branch_reach_cut", "branch_reach_unit", "branch_reach_necessary",
                              "branch_reach_allowance", "branch_reach_families", "branch_reach_half",
                              "branch_reach_full", "branch_reach_return",
                              "branch_twin_triple", "branch_twin_force", "branch_twin_include",
                              "branch_twin_rows", "branch_twin_axis", "branch_twin_symmetry",
                              "branch_twin_apart", "branch_twin_align", "branch_twin_three",
                              "branch_twin_pair", "branch_twin_extend", "branch_twin_witness",
                              "branch_twin_transport", "branch_twin_views", "branch_twin_reference",
                              "branch_twin_product", "branch_twin_multiply", "branch_twin_flip",
                              "branch_twin_members", "branch_twin_input", "branch_twin_pin",
                              "branch_twin_cells", "branch_twin_steps", "branch_twin_change",
                              "branch_twin_chain", "branch_twin_stage", "branch_twin_path",
                              "branch_twin_total", "branch_twin_height", "branch_twin_certain",
                              "branch_twin_forget", "branch_twin_exact", "branch_twin_part",
                              "branch_twin_half", "branch_twin_tasks", "branch_twin_families",
                              "branch_twin_return",
                              "branch_match_kind", "branch_match_thin", "branch_match_base",
                              "branch_match_shift", "branch_match_transport", "branch_match_flip",
                              "branch_match_image", "branch_match_left", "branch_match_right",
                              "branch_match_product", "branch_match_form", "branch_match_graph",
                              "branch_match_signal", "branch_match_literal", "branch_match_presence",
                              "branch_match_include", "branch_match_support", "branch_match_half",
                              "branch_match_divide", "branch_match_mark", "branch_match_unit",
                              "branch_match_check", "branch_match_plan", "branch_match_upper",
                              "branch_match_hidden", "branch_match_make", "branch_match_decide",
                              "branch_match_law", "branch_match_double", "branch_match_offer",
                              "branch_match_gap", "branch_match_families", "branch_match_probe",
                              "branch_match_window", "branch_match_return",
                              "branch_pool_cell", "branch_pool_shift", "branch_pool_flip",
                              "branch_pool_row", "branch_pool_collision", "branch_pool_product",
                              "branch_pool_normal", "branch_pool_count", "branch_pool_signal",
                              "branch_pool_tests", "branch_pool_split", "branch_pool_support",
                              "branch_pool_full", "branch_pool_need", "branch_pool_include",
                              "branch_pool_supply", "branch_pool_exact", "branch_pool_children",
                              "branch_pool_index", "branch_pool_preserve", "branch_pool_literal",
                              "branch_pool_parents", "branch_pool_reindex", "branch_pool_live",
                              "branch_pool_obstruction", "branch_pool_cycle", "branch_pool_stage",
                              "branch_pool_path", "branch_pool_compare", "branch_pool_tasks",
                              "branch_pool_families", "branch_pool_return", "branch_pool_union",
                              "branch_pool_lower", "branch_pool_undo", "branch_pool_symmetry",
                              "branch_pool_entry", "branch_pool_two", "branch_pool_iterate",
                              "branch_pool_follow", "branch_pool_minimum", "branch_pool_extension",
                              "branch_source_record", "branch_source_read", "branch_source_normal",
                              "branch_source_chain", "branch_source_axis", "branch_source_probe",
                              "branch_source_part", "branch_source_capacity", "branch_source_entry",
                              "branch_source_certain", "branch_source_outside", "branch_source_classify",
                              "branch_source_lift", "branch_source_path", "branch_source_join",
                              "branch_source_descend", "branch_source_labels", "branch_source_supply",
                              "branch_source_need", "branch_source_exact", "branch_source_reflect",
                              "branch_source_lower", "branch_source_width", "branch_source_sign",
                              "branch_source_height", "branch_source_equivalence", "branch_source_tasks",
                              "branch_source_families", "branch_source_return",
                              "branch_inquiry_control", "branch_inquiry_literal", "branch_inquiry_parents",
                              "branch_inquiry_rows", "branch_inquiry_cells", "branch_inquiry_supply",
                              "branch_inquiry_agreement", "branch_inquiry_support", "branch_inquiry_exact",
                              "branch_inquiry_level", "branch_inquiry_full", "branch_inquiry_omit",
                              "branch_inquiry_lower", "branch_inquiry_middle", "branch_inquiry_bit",
                              "branch_inquiry_prices", "branch_inquiry_labels", "branch_inquiry_answers",
                              "branch_inquiry_universal", "branch_inquiry_default", "branch_inquiry_transfer",
                              "branch_inquiry_zero", "branch_inquiry_identity", "branch_inquiry_extra",
                              "branch_inquiry_forward", "branch_inquiry_reverse", "branch_inquiry_joint",
                              "branch_inquiry_range", "branch_inquiry_predecessor", "branch_inquiry_width",
                              "branch_inquiry_unit", "branch_inquiry_necessary", "branch_inquiry_families",
                              "branch_inquiry_return", "branch_inquiry_records", "branch_inquiry_next",
                              "branch_inquiry_size", "branch_inquiry_polynomial", "branch_inquiry_gap",
                              "branch_inquiry_separation", "branch_inquiry_measured", "branch_inquiry_filter",
                              "branch_inquiry_halves", "branch_inquiry_join", "branch_inquiry_descend",
                              "branch_inquiry_complete", "branch_inquiry_products", "branch_inquiry_choice",
                              "branch_inquiry_encounter", "branch_inquiry_triangle",
                              "branch_trace_common", "branch_trace_local", "branch_trace_factors",
                              "branch_trace_control", "branch_trace_points", "branch_trace_sparse",
                              "branch_trace_match", "branch_trace_count", "branch_trace_recover",
                              "branch_trace_flip", "branch_trace_reverse", "branch_trace_diagonal",
                              "branch_trace_sharp", "branch_trace_loss", "branch_trace_zero",
                              "branch_trace_corner", "branch_trace_pair", "branch_trace_named",
                              "branch_trace_join", "branch_trace_tree", "branch_trace_obstruction",
                              "branch_trace_walk", "branch_trace_height", "branch_trace_shadow",
                              "branch_trace_empty", "branch_trace_dual", "branch_trace_definite",
                              "branch_trace_sign", "branch_trace_presence", "branch_trace_start",
                              "branch_trace_short", "branch_trace_decision", "branch_trace_full",
                              "branch_trace_unit", "branch_trace_return",
                              "branch_repeat_points", "branch_repeat_bound", "branch_repeat_product",
                              "branch_repeat_axis", "branch_repeat_reverse", "branch_repeat_raw",
                              "branch_repeat_step", "branch_repeat_normal", "branch_repeat_canonical",
                              "branch_repeat_read", "branch_repeat_fiber", "branch_repeat_cross",
                              "branch_repeat_index", "branch_repeat_intrinsic", "branch_repeat_forget",
                              "branch_repeat_positive", "branch_repeat_negative", "branch_repeat_necessary",
                              "branch_repeat_row", "branch_repeat_output", "branch_repeat_sharp",
                              "branch_repeat_witness", "branch_repeat_return",
                              "branch_sparse_bound", "branch_sparse_target", "branch_sparse_cells",
                              "branch_sparse_block", "branch_sparse_omit", "branch_sparse_collision",
                              "branch_sparse_sharp", "branch_sparse_native", "branch_sparse_read",
                              "branch_sparse_form", "branch_sparse_decision", "branch_sparse_skip",
                              "branch_sparse_default", "branch_sparse_child", "branch_sparse_witness",
                              "branch_sparse_index", "branch_sparse_domain", "branch_sparse_limits",
                              "branch_sparse_together", "branch_sparse_price", "branch_sparse_return",
                              "branch_sparse_probe", "branch_sparse_axis", "branch_sparse_literal",
                              "branch_sparse_pin", "branch_sparse_input", "branch_sparse_criteria",
                              "branch_sparse_crossing",
                              "branch_height_top", "branch_height_common", "branch_height_tags",
                              "branch_height_zero", "branch_height_step", "branch_height_sides",
                              "branch_height_test", "branch_height_law", "branch_height_normalize",
                              "branch_height_paths", "branch_height_minimum", "branch_height_unique",
                              "branch_height_cut", "branch_height_balance", "branch_height_bit",
                              "branch_height_report", "branch_height_question", "branch_height_definite",
                              "branch_height_all", "branch_height_least", "branch_height_equal",
                              "branch_height_three", "branch_height_cover", "branch_height_supply",
                              "branch_height_require", "branch_height_families", "branch_height_task",
                              "branch_height_return",
                              "branch_scale_encode", "branch_scale_record", "branch_scale_rise",
                              "branch_scale_product", "branch_scale_marks", "branch_scale_unique",
                              "branch_scale_measure", "branch_scale_step", "branch_scale_later",
                              "branch_scale_tower", "branch_scale_square", "branch_scale_widen",
                              "branch_scale_pair", "branch_scale_promote", "branch_scale_start",
                              "branch_scale_combine", "branch_scale_bound", "branch_scale_gap",
                              "branch_scale_check", "branch_scale_separate", "branch_scale_whole",
                              "branch_scale_return", "branch_scale_prefix", "branch_scale_fold",
                              "branch_scale_reading", "branch_scale_verdict", "branch_scale_need",
                              "branch_scale_decisions", "branch_scale_contrast", "branch_scale_widths",
                              "branch_scale_decision",
                              "branch_rate_selector", "branch_rate_image", "branch_rate_two",
                              "branch_rate_corners", "branch_rate_sides", "branch_rate_compare",
                              "branch_rate_split", "branch_rate_cover", "branch_rate_reduce",
                              "branch_rate_pad", "branch_rate_upper", "branch_rate_half",
                              "branch_rate_pull", "branch_rate_pattern", "branch_rate_section",
                              "branch_rate_move", "branch_rate_full", "branch_rate_sharp",
                              "branch_rate_sum", "branch_rate_first", "branch_rate_next",
                              "branch_rate_families", "branch_rate_criterion", "branch_rate_fixed",
                              "branch_rate_equality", "branch_rate_return",
                              "branch_execute_mono", "branch_execute_graft", "branch_execute_level",
                              "branch_execute_trace", "branch_execute_restricted", "branch_execute_decode",
                              "branch_execute_extend", "branch_execute_change", "branch_execute_combine",
                              "branch_execute_direct", "branch_execute_joint", "branch_execute_normal",
                              "branch_execute_suffices", "branch_execute_exact", "branch_execute_return",
                              "branch_residual_test", "branch_residual_compose", "branch_residual_pair",
                              "branch_residual_minimum", "branch_residual_value", "branch_residual_pin",
                              "branch_residual_replace", "branch_residual_trans", "branch_residual_chain",
                              "branch_residual_pack", "branch_residual_routes", "branch_residual_outcome",
                              "branch_residual_step", "branch_residual_start", "branch_residual_all",
                              "branch_residual_return",
                              "branch_prefix_order", "branch_prefix_complete", "branch_prefix_loss",
                              "branch_prefix_pair", "branch_prefix_cuts", "branch_prefix_return",
                              "branch_span_bit", "branch_span_select", "branch_span_tag",
                              "branch_span_step", "branch_span_product", "branch_span_compare",
                              "branch_span_mask", "branch_span_capacity", "branch_span_slice",
                              "branch_span_rows", "branch_span_patch", "branch_span_conditional",
                              "branch_span_joint", "branch_span_parallel", "branch_span_recode",
                              "branch_span_least", "branch_span_subset", "branch_span_hit",
                              "branch_span_serial", "branch_span_members", "branch_span_count",
                              "branch_span_decision", "branch_span_minimum", "branch_span_depth",
                              "branch_span_zero", "branch_span_repair", "branch_span_loss",
                              "branch_span_interfaces", "branch_span_archive", "branch_span_value",
                              "branch_span_exact", "branch_span_choice", "branch_span_supplied",
                              "branch_span_transfer", "branch_span_return",
                              "branch_slot_pull", "branch_slot_fill", "branch_slot_parent",
                              "branch_slot_read", "branch_slot_necessary", "branch_slot_choose",
                              "branch_slot_depth", "branch_slot_single", "branch_slot_compose",
                              "branch_slot_place", "branch_slot_apply", "branch_slot_pad",
                              "branch_slot_constant", "branch_slot_image", "branch_slot_list",
                              "branch_slot_set", "branch_slot_zero", "branch_slot_direct",
                              "branch_slot_exact", "branch_slot_minimum", "branch_slot_check",
                              "branch_slot_supplied", "branch_slot_threshold", "branch_slot_pinned",
                              "branch_slot_return",
                              "branch_carrier_test", "branch_fiber_pair", "branch_overlap_example",
                              "branch_fiber_boolean", "branch_fiber_member", "branch_fiber_decode",
                              "branch_fiber_criterion", "branch_fiber_common", "branch_fiber_post",
                              "branch_fiber_verify", "branch_fiber_restrict", "branch_fiber_compare",
                              "branch_fiber_opposite", "branch_fiber_cross", "branch_fiber_extend",
                              "branch_fiber_split", "branch_fiber_trace", "branch_fiber_protect",
                              "branch_fiber_exact", "branch_fiber_uniform", "branch_fiber_indexed",
                              "branch_fiber_transfer", "branch_fiber_path", "branch_fiber_check",
                              "branch_fiber_rates", "branch_fiber_universal", "branch_fiber_separation",
                              "branch_fiber_book", "branch_fiber_examples", "branch_fiber_collision",
                              "branch_fiber_sharp", "branch_fiber_all", "branch_fiber_return",
                              "branch_wire_select", "branch_wire_bit", "branch_wire_history",
                              "branch_wire_pair", "branch_wire_stable", "branch_wire_agreement",
                              "branch_wire_run", "branch_wire_digits", "branch_wire_read",
                              "branch_wire_capacity", "branch_wire_secure", "branch_wire_execute",
                              "branch_wire_mask", "branch_wire_joined", "branch_wire_necessary",
                              "branch_wire_joint", "branch_wire_allow", "branch_wire_full",
                              "branch_wire_exact", "branch_wire_close", "branch_wire_recode",
                              "branch_wire_lower", "branch_wire_two", "branch_wire_recover",
                              "branch_wire_transfer", "branch_wire_size", "branch_wire_price",
                              "branch_wire_inherit", "branch_wire_upper", "branch_wire_binary",
                              "branch_wire_cost", "branch_wire_relay", "branch_wire_gap",
                              "branch_wire_return",
                              "branch_direct_step", "branch_local_agreement", "branch_local_relax",
                              "branch_fix_parent", "branch_direct_pair", "branch_local_history",
                              "branch_local_fix", "branch_local_combine", "branch_local_question",
                              "branch_local_reduce", "branch_local_scan", "branch_local_archive",
                              "branch_local_resolve", "branch_local_store", "branch_local_start",
                              "branch_local_join", "branch_local_probe", "branch_local_lift",
                              "branch_local_forget", "branch_local_sides", "branch_local_route",
                              "branch_local_extend", "branch_local_exact", "branch_local_return",
                              "branch_fresh_agreement", "branch_fresh_stock", "branch_fresh_pull",
                              "branch_fresh_history", "branch_fresh_depth", "branch_fresh_reduce",
                              "branch_fresh_include", "branch_fresh_total", "branch_fresh_stop",
                              "branch_fresh_return",
                              "branch_run_bundle", "branch_run_row", "branch_run_append",
                              "branch_run_leaf", "branch_run_split", "branch_walk_joins",
                              "branch_run_support", "branch_run_lower", "branch_run_gate",
                              "branch_report_fork", "branch_run_walk", "branch_run_nonconstant",
                              "branch_run_one", "branch_run_check", "branch_run_decision",
                              "branch_run_equal", "branch_run_scan", "branch_run_all",
                              "branch_interleaved_return", "branch_run_route", "branch_run_bound",
                              "branch_image_relation", "branch_common_check", "branch_support_prefix",
                              "branch_full_subset", "branch_answer_image", "branch_uniform_check",
                              "branch_known_check", "branch_answer_capacity", "branch_full_opposite",
                              "branch_protect_record", "branch_paired_capacity", "branch_check_opposite",
                              "branch_check_path", "branch_check_difference", "branch_paired_section",
                              "branch_check_depth", "branch_check_record", "branch_verification_return",
                              "branch_bundle_support", "branch_walk_layers", "branch_reuse_bundle",
                              "branch_join_bundle", "branch_join_append", "branch_join_row",
                              "branch_join_two", "branch_expand_layers", "branch_join_read",
                              "branch_append_mark", "branch_index_bundle", "branch_full_layers",
                              "branch_record_next", "branch_record_bundle", "branch_mark_return",
                              "branch_support_count", "branch_factor_count", "branch_join_support",
                              "branch_join_exact", "branch_cover_lower", "branch_short_layer",
                              "branch_join_lower", "branch_full_capacity", "branch_omitted_support",
                              "branch_after_pair", "branch_shared_return",
                              "branch_fixed_coordinate", "branch_extend_support", "branch_certificate_depth",
                              "branch_overlay_local_cells", "branch_empty_fixed", "branch_unit_bit",
                              "branch_supplied_cells", "branch_table_read", "branch_scan_support",
                              "branch_scan_prefix", "branch_scan_witness", "branch_scan_report",
                              "branch_compare_inputs", "branch_paired_unit", "branch_table_switch",
                              "branch_scan_failure", "branch_scan_cross", "branch_scan_return",
                              "branch_size_mono", "branch_two_halves", "branch_depth_order",
                              "branch_insert", "branch_distinct_images", "branch_report",
                              "branch_index_level", "branch_history", "branch_history_size",
                              "branch_question_depth", "branch_walk", "branch_walk_product",
                              "branch_required_reads", "branch_report_size", "branch_read_empty",
                              "branch_walk_reads", "branch_empty_agreement", "branch_follow",
                              "branch_questions_restrict", "branch_follow_depth", "branch_visited",
                              "branch_report_return", "branch_report_exchange", "branch_last_read",
                              "branch_adaptive_return",
                              "branch_marks_move", "branch_marks", "branch_four",
                              "branch_shuffle", "branch_nested_inputs", "branch_bounds",
                              "branch_input_chain", "branch_new_factor", "branch_factorization",
                              "branch_bound_add", "branch_live_join", "branch_live_product",
                              "branch_chain_outputs", "branch_chain_marks", "branch_test_difference",
                              "branch_disjoint_inputs", "branch_output_witness", "branch_set_answer",
                              "branch_index_output", "branch_append_bit", "branch_double_range",
                              "branch_all_answers", "branch_detector_size", "branch_selector_size",
                              "branch_across_product", "branch_lift_output", "branch_across_size",
                              "branch_reversible", "branch_one_bit", "branch_partial_witness",
                              "branch_local_interval", "branch_fixed_bit", "branch_sign_output",
                              "branch_witness_return",
                              "branch_included_rows", "branch_joined_views", "branch_joined_read",
                              "branch_overlay_cells", "branch_overlay_agreement", "branch_overlay_return",
                              "branch_shared_probe", "branch_named_return", "branch_overlay_support",
                              "branch_restored", "branch_product_contact", "branch_kept_contact",
                              "branch_return_support", "branch_repeatable", "branch_combine",
                              "branch_combine_sound", "branch_combine_return",
                              "branch_target_cover", "branch_orientation", "branch_exclusions",
                              "branch_root_choice", "branch_single_answer", "branch_negative_form",
                              "branch_uniform_choice", "branch_earlier_answers", "branch_table_test",
                              "branch_one_survivor", "branch_answer_support", "branch_restricted_choice",
                              "branch_choice_support", "branch_sharp_support", "branch_spare_parents",
                              "branch_support_gap",
                              "branch_nested", "branch_section", "branch_solve",
                              "branch_solve_depth", "branch_fill", "branch_fill_test",
                              "branch_common_witness", "branch_check_support", "branch_context_choice",
                              "branch_choice_decision", "branch_first_choice", "branch_single_block",
                              "branch_return_choice", "branch_query", "branch_query_test",
                              "branch_query_choice",
                              "branch_unit_return", "branch_project", "branch_displacement",
                              "branch_transitive", "branch_involution", "branch_context",
                              "branch_period", "branch_decision", "branch_exchange",
                              "branch_erasure", "branch_test_pair", "branch_distinguish",
                              "branch_exchange_test", "branch_descent", "branch_faithful",
                              "branch_cutoff", "branch_context_count", "branch_two_coordinates",
                              "branch_reciprocal", "branch_crossing", "branch_paired_reading",
                              "branch_factor_test", "branch_cross_product", "branch_direct_return",
                              "branch_binary_entry", "branch_visible_entry", "branch_exact_return",
                              "branch_binary", "branch_leaf", "branch_front", "branch_compare",
                              "branch_switch", "branch_leaf_test", "branch_subtree", "branch_relative",
                              "branch_relative_join", "branch_cell", "branch_occurs", "branch_weight",
                              "branch_bottom", "branch_additive", "branch_fold_sound", "branch_fold",
                              "branch_two_questions", "branch_witness", "branch_transport", "branch_diagonal_product", "branch_magnitude",
                              "branch_magnitude_product", "branch_factor", "branch_read_power",
                              "branch_positive_unique", "branch_extract", "branch_edge",
                              "branch_edge_measure", "branch_edge_depth", "branch_unit_scale",
                              "branch_reverse_scale", "branch_different",
                              "branch_calibration", "branch_interface", "branch_build",
                              "branch_reproduce", "branch_agree",
                              "branch_consensus", "branch_successor", "branch_route",
                              "branch_mirror", "branch_reflection", "branch_support", "branch_minimal",
                              "branch_compatible", "branch_separation", "branch_turn",
                              "branch_growth", "branch_composition", "branch_identify", "branch_alternatives", "branch_unit",
                              "polar_select", "branch_through", "branch_match",
                              "branch_level", "branch_faces",
                              "branch_common", "branch_examples", "branch_axis", "hs_member_rule"},
    }.items():
        row = data[NS + target]
        proof = {n.rsplit(".", 1)[-1] for n in set(row[3]) - set(row[4])}
        require(required <= proof, "Check proof of " + target + ": " + str(sorted(required - proof)))
    path = lock.closure(data, NS + "branch_path")
    forbidden = {"branch_join", "branch_cut", "branch_partition", "branch_count",
                 "branch_alternatives", "branch_other", "branch_tables", "branch_realize"}
    require(not path.intersection(NS + k for k in forbidden),
            "Witness construction depends on the enumeration or the second sign")
    # Continuing from the input uses the recovered order and constructs
    # the table directly. It never indexes the family of alternatives.
    single = lock.closure(data, NS + "branch_continue")
    require(not single.intersection(NS + k for k in forbidden | {"branch_fixed", "branch_path"}),
            "Diagonal selection depends on enumeration or the unrestricted path")
    # The return formula and its iterates may use the existing positive
    # square-root theory. Exclude a shortcut through the enumeration of
    # answers, a separately supplied path, or the two-turn classification.
    for name in ("branch_route", "branch_consensus", "branch_reproduce", "branch_interface"):
        cone = lock.closure(data, NS + name)
        excluded = forbidden | {"branch_path", "branch_fixed", "branch_turn", "branch_composition"}
        require(not cone.intersection(NS + k for k in excluded),
                "Orientation proof depends on a separate choice or count in " + name)
    # Extraction gets existence from the literal return path. Neither
    # cancellation nor the universal scale tests use a count of alternatives.
    for name in ("branch_extract", "branch_edge_depth", "branch_factor", "branch_different"):
        cone = lock.closure(data, NS + name)
        excluded = forbidden | {"branch_build", "branch_route", "branch_turn"}
        if name != "branch_extract":
            excluded.add("branch_path")
        require(not cone.intersection(NS + k for k in excluded),
                "Transport proof uses an unrelated choice or enumeration in " + name)
    # A fixed entry can be tested directly, before constructing the
    # subtrees or enumerating any terminal. Keep the two proofs separate.
    for name in ("branch_cell", "branch_occurs", "branch_additive", "branch_fold_sound"):
        cone = lock.closure(data, NS + name)
        excluded = forbidden | {"branch_path", "branch_build", "branch_route", "branch_subtree"}
        if name in ("branch_cell", "branch_occurs"):
            excluded.update(("branch_front", "branch_additive", "branch_fold"))
        require(not cone.intersection(NS + k for k in excluded),
                "Entry proof depends on a separate tree or enumeration in " + name)
    # Check the projection and crossing independently of the earlier
    # enumeration and the particular formulas for constructing a root.
    for name in ("branch_involution", "branch_period", "branch_factor_test",
                 "branch_cross_product", "branch_cutoff", "branch_exact_return"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_join", "branch_count", "branch_tables", "branch_context_count",
                    "branch_route", "branch_build", "branch_iterate"}
        if name not in ("branch_cutoff", "branch_exact_return"):
            excluded.update(("branch_path", "branch_subtree", "branch_decision"))
        require(not cone.intersection(NS + k for k in excluded),
                "Branch projection uses a separate enumeration or construction in " + name)
    # Separate deriving a rule from testing the entire tree for one.
    # The first-split example uses the two children, never the decision proof.
    for name in ("branch_nested", "branch_section", "branch_solve_depth", "branch_fill_test",
                 "branch_common_witness", "branch_check_support", "branch_context_choice",
                 "branch_choice_pin", "branch_first_choice", "branch_single_block",
                 "branch_return_choice", "branch_query_test", "branch_query_choice"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_join", "branch_count", "branch_tables", "branch_context_count",
                    "branch_decision", "branch_choice_decision", "branch_cutoff", "branch_fold"}
        if name != "branch_first_choice":
            excluded.update(("branch_path", "branch_subtree"))
        if name in ("branch_nested", "branch_solve_depth", "branch_fill_test",
                    "branch_context_choice", "branch_choice_pin", "branch_query_test"):
            excluded.update(("branch_route", "branch_build", "branch_iterate"))
        require(not cone.intersection(NS + k for k in excluded),
                "Choice proof uses a separate search or construction in " + name)
    # The support bounds precede enumeration. Only the final numerical
    # indexing of a complement calls the independent counting branch.
    for name in ("branch_single_answer", "branch_negative_form", "branch_uniform_choice",
                 "branch_earlier_answers", "branch_one_survivor", "branch_answer_support",
                 "branch_restricted_choice", "branch_choice_support"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_join", "branch_count", "branch_tables", "branch_context_count",
                    "branch_delete", "branch_omit", "branch_fold", "branch_cutoff",
                    "branch_subtree", "branch_decision", "branch_choice_decision"}
        if name not in ("branch_uniform_choice", "branch_restricted_choice", "branch_choice_support"):
            excluded.add("branch_uniform_choice")
        require(not cone.intersection(NS + k for k in excluded),
                "Support proof depends on a separate search or enumeration in " + name)
    # Only the restored witness and its sharp example need the earlier
    # selection rule. Whole-row agreement itself makes no existence decision.
    for name in ("branch_included_rows", "branch_joined_views", "branch_joined_read",
                 "branch_overlay_cells", "branch_overlay_agreement", "branch_overlay_return",
                 "branch_shared_probe", "branch_named_return", "branch_overlay_support",
                 "branch_restored", "branch_product_contact", "branch_kept_contact",
                 "branch_return_support", "branch_repeatable", "branch_combine",
                 "branch_combine_sound", "branch_combine_return"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_join", "branch_count", "branch_tables", "branch_context_count",
                    "branch_delete", "branch_omit", "branch_fold", "branch_cutoff",
                    "branch_subtree", "branch_decision", "branch_choice_decision"}
        if name not in ("branch_restored", "branch_return_support"):
            excluded.add("branch_uniform_choice")
        if name in ("branch_repeatable", "branch_combine", "branch_combine_sound", "branch_combine_return"):
            excluded.update(("branch_restored", "branch_return_support", "branch_root_choice"))
        if name in ("branch_overlay_cells", "branch_shared_probe", "branch_joined_read",
                    "branch_product_contact", "branch_kept_contact"):
            excluded.update(("branch_earlier_answers", "branch_answer_support", "branch_one_survivor"))
        require(not cone.intersection(NS + k for k in excluded),
                "Whole-row comparison uses a separate search or support proof in " + name)
    # Separate algebraic necessity, construction and decoding. The
    # selector enters only when decoding the output.
    for name in ("branch_marks", "branch_shuffle", "branch_nested_inputs", "branch_new_factor",
                 "branch_factorization", "branch_disjoint_inputs", "branch_output_witness",
                 "branch_live_product", "branch_chain_outputs", "branch_chain_marks",
                 "branch_all_answers", "branch_detector_size", "branch_selector_size",
                 "branch_across_product", "branch_lift_output", "branch_across_size", "branch_reversible",
                 "branch_one_bit", "branch_partial_witness", "branch_local_interval",
                 "branch_fixed_bit", "branch_sign_output", "branch_witness_return"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_combine", "branch_combine_return", "branch_decision", "branch_subtree",
                    "branch_fold", "branch_restored", "branch_return_support", "branch_answer_support"}
        if name not in ("branch_output_witness", "branch_selector_size", "branch_reversible",
                        "branch_partial_witness", "branch_witness_return"):
            excluded.add("branch_uniform_choice")
        if name in ("branch_shuffle", "branch_nested_inputs", "branch_new_factor", "branch_live_product",
                    "branch_chain_outputs", "branch_chain_marks", "branch_disjoint_inputs",
                    "branch_one_bit", "branch_local_interval", "branch_fixed_bit", "branch_partial_witness"):
            excluded.update(("branch_tables", "branch_count", "branch_input_chain", "branch_all_answers"))
        if name in ("branch_one_bit", "branch_disjoint_inputs", "branch_nested_inputs", "branch_shuffle"):
            excluded.update(("branch_marks", "branch_double_range", "branch_live_product", "branch_root_choice"))
        require(not cone.intersection(NS + k for k in excluded),
                "Reversible product uses a separate construction or search in " + name)
    # A history counts binary answers, including when their sources are
    # unrestricted. Its lower bound must not use the product exchange law.
    for name in ("branch_question_depth", "branch_history_size", "branch_required_reads",
                 "branch_walk", "branch_walk_product", "branch_walk_reads", "branch_follow",
                 "branch_follow_depth", "branch_visited", "branch_report_return",
                 "branch_report_size", "branch_last_read", "branch_adaptive_return"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_uniform_choice", "branch_restricted_choice", "branch_decision",
                    "branch_output_witness", "branch_detector_size", "branch_selector_size",
                    "branch_witness_return", "branch_reversible", "branch_choice_support",
                    "branch_answer_support", "branch_combine", "branch_combine_return"}
        if name != "branch_adaptive_return":
            excluded.update(("branch_shuffle", "branch_factorization", "branch_disjoint_inputs"))
        if name in ("branch_question_depth", "branch_history_size", "branch_required_reads"):
            excluded.update(("branch_marks", "branch_live_join", "branch_walk", "branch_visited",
                             "branch_follow", "branch_read_empty", "branch_report_size"))
        if name in ("branch_walk", "branch_walk_product", "branch_walk_reads", "branch_follow",
                    "branch_follow_depth", "branch_visited", "branch_required_reads"):
            excluded.update(("branch_tables", "branch_count", "branch_input_chain",
                             "branch_all_answers", "branch_omit", "branch_history_size"))
        require(not cone.intersection(NS + k for k in excluded),
                "Adaptive proof used a separate decision or counting argument in " + name)
    # A single table and the route lower bounds cannot rely on the
    # constructed scan, a product classifier or a pre-existing selector.
    for name in ("branch_fixed_coordinate", "branch_supplied_cells", "branch_table_read",
                 "branch_paired_unit", "branch_table_switch", "branch_scan_cross", "branch_scan_support",
                 "branch_certificate_depth", "branch_scan_failure", "branch_empty_fixed"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_scan_prefix", "branch_scan_witness", "branch_scan_report",
                    "branch_adaptive_return", "branch_follow_depth", "branch_walk", "branch_decision",
                    "branch_uniform_choice", "branch_live_product", "branch_factorization",
                    "branch_report_size", "branch_history_size", "branch_input_chain"}
        if name not in ("branch_certificate_depth", "branch_scan_failure", "branch_empty_fixed"):
            excluded.update(("branch_index_level", "branch_omit", "branch_size_mono"))
        require(not cone.intersection(NS + k for k in excluded),
                "Independent comparison used a separate construction in " + name)
    # Substitution for a shared input, counting and the lower bounds
    # precede the construction of a product realizing the comparison.
    for name in ("branch_bundle_support", "branch_reuse_bundle", "branch_join_bundle",
                 "branch_join_support", "branch_expand_layers", "branch_walk_layers",
                 "branch_support_count", "branch_cover_lower", "branch_join_lower"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_all_answers", "branch_full_layers", "branch_record_next",
                    "branch_record_bundle", "branch_index_bundle", "branch_factor_count",
                    "branch_scan_prefix", "branch_scan_support", "branch_omitted_support",
                    "branch_shared_return", "branch_witness_return", "branch_decision",
                    "branch_walk_product", "branch_follow_depth", "branch_live_product"}
        if name not in ("branch_join_lower", "branch_support_count", "branch_cover_lower"):
            excluded.update(("branch_tables", "branch_index_level", "branch_omit", "branch_size_mono"))
        require(not cone.intersection(NS + k for k in excluded),
                "A bound on binary combinations used a separate construction in " + name)
    # The path lower bound allows arbitrary definite questions. Its proof
    # counts the patterns independently of the path realizing the bound.
    for name in ("branch_answer_image", "branch_answer_capacity", "branch_full_opposite",
                 "branch_paired_capacity", "branch_check_depth", "branch_paired_section"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_check_path", "branch_support_prefix", "branch_protect_record",
                    "branch_check_record", "branch_verification_return", "branch_check_difference",
                    "branch_scan_support", "branch_scan_prefix", "branch_witness_return",
                    "branch_shared_return", "branch_known_check", "branch_paired_unit"}
        if name == "branch_paired_section":
            excluded.update(("branch_all_answers", "branch_index_level", "branch_history",
                             "branch_common_check", "branch_answer_capacity"))
        require(not cone.intersection(NS + k for k in excluded),
                "The verification bound or section depends on a separate construction in " + name)
    # Keep the support and question arguments independent of the
    # execution of the walk and the conversion into paired readings.
    for name in ("branch_run_bundle", "branch_run_support", "branch_run_nonconstant",
                 "branch_run_lower"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_run_leaf", "branch_run_one", "branch_run_append",
                    "branch_run_split", "branch_run_walk", "branch_run_decision",
                    "branch_run_check", "branch_run_route", "branch_run_gate",
                    "branch_walk_joins", "branch_interleaved_return", "branch_run_all",
                    "branch_run_scan", "branch_check_path", "branch_shared_return"}
        if name in ("branch_run_bundle", "branch_run_nonconstant"):
            excluded.update(("branch_index_level", "branch_walk", "branch_history",
                             "branch_certificate_depth", "branch_all_answers"))
        require(not cone.intersection(NS + k for k in excluded),
                "A path bound depends on the attaining construction in " + name)
    # The reduction at fixed total depth uses only restrictions on
    # individual parents. It does not enumerate answer patterns or
    # invoke the attaining walk or the two-allowance extension.
    for name in ("branch_local_reduce", "branch_local_agreement",
                 "branch_local_question", "branch_local_combine",
                 "branch_fresh_reduce", "branch_fresh_pull"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_local_archive", "branch_local_resolve", "branch_local_extend",
                    "branch_all_answers", "branch_uniform_choice", "branch_run_scan",
                    "branch_interleaved_return", "branch_run_lower", "branch_walk",
                    "branch_protect_record", "branch_local_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Parent restriction depends on a global construction in " + name)
    # The extension must work for arbitrary returned tables before
    # specializing to any particular witness, decision or check.
    for name in ("branch_local_exact", "branch_local_extend", "branch_local_probe"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_run_walk", "branch_run_lower", "branch_run_check",
                    "branch_interleaved_return", "branch_run_decision", "branch_run_all",
                    "branch_run_scan", "branch_local_reduce", "branch_local_scan"}
        require(not cone.intersection(NS + k for k in excluded),
                "Local extension depends on a particular path in " + name)
    # Size lower bounds must survive independently of the choice
    # of reader or a particular attaining path.
    for name in ("branch_wire_lower", "branch_wire_two"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_wire_upper", "branch_wire_recode", "branch_wire_price",
                    "branch_wire_relay", "branch_wire_run", "branch_wire_digits",
                    "branch_wire_exact", "branch_wire_capacity", "branch_wire_joint",
                    "branch_run_walk", "branch_interleaved_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Signal bound depends on a path or recoding in " + name)
    # The questions distinguishing a level precede the input archive.
    cone = lock.closure(data, NS + "branch_wire_digits")
    excluded = {"branch_wire_history", "branch_wire_stable", "branch_wire_mask",
                "branch_wire_full", "branch_local_archive", "branch_wire_run",
                "branch_wire_capacity", "branch_wire_joint", "branch_wire_cost"}
    require(not cone.intersection(NS + k for k in excluded),
            "Digit separation depends on a particular record or task")
    # A common witness must come from compatibility of the answers.
    # The concrete examples and search paths cannot supply it.
    for name in ("branch_fiber_common", "branch_fiber_pair", "branch_fiber_verify",
                 "branch_fiber_cross", "branch_fiber_uniform"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_fiber_rates", "branch_fiber_collision", "branch_fiber_all",
                    "branch_fiber_sharp", "branch_fiber_separation", "branch_overlap_example",
                    "branch_fiber_trace", "branch_fiber_post", "branch_fresh_return",
                    "branch_wire_exact", "branch_interleaved_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Recovery uses a particular path or example in " + name)
    # The fixed-allowance record must be formed without assuming a
    # larger length bound or first computing an archive of all inputs.
    for name in ("branch_fiber_trace", "branch_fiber_protect", "branch_fiber_exact"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_wire_execute", "branch_wire_full", "branch_wire_exact",
                    "branch_local_archive", "branch_fiber_book", "branch_run_all",
                    "branch_fiber_rates", "branch_fiber_common"}
        require(not cone.intersection(NS + k for k in excluded),
                "Path recording uses an unrestricted length in " + name)
    # The lower bounds on final candidates do not use any path count.
    for name in ("branch_slot_minimum", "branch_slot_pinned", "branch_slot_set"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_fiber_trace", "branch_fiber_rates", "branch_slot_depth",
                    "branch_slot_direct", "branch_slot_supplied", "branch_wire_exact",
                    "branch_local_archive", "branch_fresh_total", "branch_wire_history"}
        require(not cone.intersection(NS + k for k in excluded),
                "Counting final candidates depends on a path in " + name)
    # The direct construction substitutes the tests into the derived
    # walk. Only the converse needs a record of its answers.
    for name in ("branch_slot_direct", "branch_slot_apply", "branch_slot_compose"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_slot_necessary", "branch_slot_fill", "branch_slot_depth",
                    "branch_fiber_trace", "branch_wire_history", "branch_wire_exact",
                    "branch_slot_threshold", "branch_slot_pinned", "branch_fiber_rates",
                    "branch_fresh_history", "branch_local_history", "branch_run_history",
                    "branch_local_archive"}
        require(not cone.intersection(NS + k for k in excluded),
                "Direct substitution depends on a history in " + name)
    # Capacities and the comparison of interfaces are derived without
    # assuming a cost for a path, or recording the path's answers.
    for name in ("branch_span_capacity", "branch_span_conditional", "branch_span_joint",
                 "branch_span_serial", "branch_span_value", "branch_span_transfer",
                 "branch_span_archive", "branch_span_return", "branch_prefix_return",
                 "branch_residual_return", "branch_execute_direct"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_history", "branch_local_archive", "branch_slot_threshold", "branch_slot_exact", "branch_slot_supplied",
                    "branch_slot_direct", "branch_slot_necessary", "branch_fiber_rates",
                    "branch_fiber_trace", "branch_wire_history", "branch_wire_exact",
                    "branch_fresh_history", "branch_local_history", "branch_run_history"}
        require(not cone.intersection(NS + k for k in excluded),
                "Interface comparison uses a path calculation in " + name)
    # The paired product comes from the two-child correspondence alone.
    for name in ("branch_span_product", "branch_span_repair"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_span_minimum", "branch_span_decision", "branch_span_value",
                    "branch_span_parallel", "branch_span_select", "branch_slot_minimum",
                    "branch_local_archive", "branch_fiber_collision", "branch_fiber_verify"}
        require(not cone.intersection(NS + k for k in excluded),
                "Full-level geometry uses a witness task in " + name)
    # No task-specific example can supply the general loss comparison.
    for name in ("branch_prefix_pair", "branch_prefix_loss", "branch_prefix_cuts"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_span_archive", "branch_span_choice", "branch_span_transfer",
                    "branch_span_loss", "branch_fiber_collision", "branch_span_minimum"}
        require(not cone.intersection(NS + k for k in excluded),
                "Ancestor comparison assumes a task or its minimum in " + name)
    # These implications compare arbitrary readings directly. No
    # numerical minimization or complete input reading is required.
    for name in ("branch_residual_chain", "branch_residual_routes", "branch_residual_step",
                 "branch_residual_replace"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_span_minimum", "branch_span_value", "branch_span_archive",
                    "branch_prefix_cuts", "branch_prefix_return", "branch_span_loss",
                    "branch_residual_minimum", "branch_residual_all"}
        require(not cone.intersection(NS + k for k in excluded),
                "Route comparison assumes an optimizing input in " + name)
    # Grafting is independent of the construction of an optimal path.
    # Decoding needs a common answer but no execution history.
    for name in ("branch_execute_mono", "branch_execute_graft",
                 "branch_execute_decode", "branch_execute_extend"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_execute_level", "branch_execute_trace", "branch_fiber_trace",
                    "branch_wire_exact", "branch_slot_exact", "branch_span_archive",
                    "branch_residual_minimum", "branch_residual_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Composition or decoding assumes a path construction in " + name)
    # One-step tests are resolved from the parent values without
    # consulting the full input pattern or an optimal path.
    for name in ("branch_rate_selector", "branch_rate_sides", "branch_rate_cover",
                 "branch_rate_reduce", "branch_rate_upper"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_execute_trace", "branch_fiber_trace", "branch_local_archive",
                    "branch_slot_exact", "branch_span_archive", "branch_span_minimum",
                    "branch_rate_pattern", "branch_rate_full", "branch_rate_first"}
        require(not cone.intersection(NS + k for k in excluded),
                "Parent selection assumes the complete pattern in " + name)
    # The two width tests and the gap use no supplied
    # witness-path lower bound or assumption of family equality.
    for name in ("branch_scale_measure", "branch_scale_step", "branch_scale_gap",
                 "branch_scale_bound"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_rate_return", "branch_rate_equality", "branch_rate_criterion",
                    "branch_rate_fixed", "branch_fiber_rates", "branch_scale_later",
                    "branch_scale_separate"}
        require(not cone.intersection(NS + k for k in excluded),
                "Branch measurement presupposes a path comparison in " + name)
    # Reading just the verdict cannot assume a previously
    # computed complete return or either family criterion.
    for name in ("branch_scale_fold", "branch_scale_reading", "branch_scale_verdict"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_scale_record", "branch_scale_later", "branch_fiber_rates",
                    "branch_scale_measure", "branch_scale_separate", "branch_rate_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Decision assumes a complete return in " + name)
    # The local equations are independent of the supplied
    # height bound, the tag construction and any family criterion.
    for name in ("branch_height_zero", "branch_height_step", "branch_height_sides",
                 "branch_height_law", "branch_height_balance"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_fresh_total", "branch_fiber_rates", "branch_scale_decision",
                    "branch_scale_record", "branch_scale_measure", "branch_rate_return",
                    "branch_height_normalize", "branch_height_minimum", "branch_height_bit",
                    "branch_height_families"}
        require(not cone.intersection(NS + k for k in excluded),
                "Local split assumes a route or budget comparison in " + name)
    # The entry formula and the collision argument use no
    # selection on the marks or cost bound on the resulting paths.
    for name in ("branch_sparse_target", "branch_sparse_cells",
                 "branch_sparse_collision", "branch_sparse_read", "branch_sparse_axis",
                 "branch_sparse_pin", "branch_sparse_probe", "branch_sparse_input",
                 "branch_sparse_literal"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_uniform_choice", "branch_scan_support", "branch_height_law",
                    "branch_sparse_bound", "branch_sparse_block", "branch_sparse_omit",
                    "branch_sparse_native", "branch_sparse_decision", "branch_sparse_witness"}
        require(not cone.intersection(NS + k for k in excluded),
                "Entry calculation assumes a selector or path bound in " + name)
    # A common power and the test for forgetting the input must follow
    # directly from the returns, independently of a selector or mark bound.
    for name in ("branch_repeat_product", "branch_repeat_step", "branch_repeat_normal",
                 "branch_repeat_canonical", "branch_repeat_read", "branch_repeat_fiber",
                 "branch_repeat_cross", "branch_repeat_index", "branch_repeat_intrinsic",
                 "branch_repeat_forget"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_uniform_choice", "branch_scan_support", "branch_height_law",
                    "branch_sparse_block", "branch_sparse_native", "branch_repeat_points",
                    "branch_repeat_bound", "branch_repeat_raw", "branch_repeat_reverse"}
        require(not cone.intersection(NS + k for k in excluded),
                "Return invariant assumes a mark selection or path bound in " + name)
    # Recover the middle row and the four-corner obstruction without
    # consulting a parent selector or assuming an upper construction.
    for name in ("branch_trace_common", "branch_trace_control", "branch_trace_points",
                 "branch_trace_sparse", "branch_trace_match", "branch_trace_count",
                 "branch_trace_recover", "branch_trace_loss", "branch_trace_obstruction",
                 "branch_trace_presence", "branch_trace_empty", "branch_trace_sign"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_uniform_choice", "branch_scan_support", "branch_height_law",
                    "branch_sparse_native", "branch_repeat_raw", "branch_repeat_bound",
                    "branch_walk", "branch_walk_reads", "branch_trace_walk",
                    "branch_trace_sharp", "branch_trace_decision"}
        require(not cone.intersection(NS + k for k in excluded),
                "Row or product comparison assumes a selector or upper construction in " + name)
    # Derive the available splits and compare answers before looking at
    # the witness selection or the family schedule.
    for name in ("branch_inquiry_control", "branch_inquiry_literal", "branch_inquiry_rows",
                 "branch_inquiry_cells", "branch_inquiry_support", "branch_inquiry_supply",
                 "branch_inquiry_exact", "branch_inquiry_middle"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_uniform_choice", "branch_scan_support", "branch_height_law",
                    "branch_sparse_native", "branch_trace_sharp", "branch_trace_decision",
                    "branch_inquiry_prices", "branch_inquiry_families", "branch_height_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Individual inquiry assumes a selection or family bound in " + name)
    # The fixed chain and its cells cannot use a filtered preparation
    # or an existence-to-witness transfer. The general binary bound
    # also precedes the choice of a particular collection of tests.
    for name in ("branch_source_record", "branch_source_chain", "branch_source_axis",
                 "branch_source_probe", "branch_source_classify", "branch_source_lift",
                 "branch_source_descend", "branch_source_sign", "branch_source_height",
                 "branch_source_capacity", "branch_source_equivalence"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_inquiry_filter", "branch_inquiry_products", "branch_inquiry_choice",
                    "branch_trace_sharp", "branch_repeat_raw", "branch_repeat_output",
                    "branch_sparse_native", "branch_uniform_choice", "branch_inquiry_answers",
                    "branch_height_law"}
        require(not cone.intersection(NS + k for k in excluded),
                "Source observation uses a prepared table or a prior answer in " + name)
    # Closure of the expression rules must be established before
    # using any selection on marks, prepared filter or task answer.
    for name in ("branch_pool_cell", "branch_pool_shift", "branch_pool_flip",
                 "branch_pool_row", "branch_pool_collision", "branch_pool_product",
                 "branch_pool_normal", "branch_pool_split", "branch_pool_support",
                 "branch_pool_children", "branch_pool_index", "branch_pool_preserve",
                 "branch_pool_literal", "branch_pool_reindex", "branch_pool_live",
                 "branch_pool_cycle", "branch_pool_union", "branch_pool_lower",
                 "branch_pool_undo", "branch_pool_symmetry", "branch_pool_entry",
                 "branch_pool_two", "branch_pool_iterate", "branch_pool_follow",
                 "branch_pool_minimum", "branch_pool_extension"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_inquiry_filter", "branch_inquiry_products", "branch_inquiry_choice",
                    "branch_trace_sharp", "branch_repeat_raw", "branch_repeat_output",
                    "branch_sparse_native", "branch_uniform_choice", "branch_inquiry_answers",
                    "branch_source_supply", "branch_pool_tests", "branch_pool_tasks"}
        require(not cone.intersection(NS + k for k in excluded),
                "Pooled observation uses a prior decision or filter in " + name)
    # The row classification and its two presence readings are
    # independent of a search for the marked parent.
    for name in ("branch_match_base", "branch_match_shift", "branch_match_flip",
                 "branch_match_image", "branch_match_left", "branch_match_right",
                 "branch_match_product", "branch_match_form", "branch_match_graph",
                 "branch_match_signal", "branch_match_literal", "branch_match_probe",
                 "branch_match_window", "branch_match_mark"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_inquiry_filter", "branch_inquiry_products", "branch_inquiry_choice",
                    "branch_trace_sharp", "branch_repeat_raw", "branch_repeat_output",
                    "branch_sparse_native", "branch_uniform_choice", "branch_inquiry_answers",
                    "branch_source_supply", "branch_pool_tests", "branch_pool_tasks",
                    "branch_match_presence", "branch_match_gap"}
        require(not cone.intersection(NS + k for k in excluded),
                "Row matching uses a prior decision or filter in " + name)
    # The two-face comparison and repeated self-composition are
    # evaluated before picking any parent, request or answer.
    for name in ("branch_twin_reference", "branch_twin_views", "branch_twin_product",
                 "branch_twin_multiply", "branch_twin_members", "branch_twin_flip",
                 "branch_twin_pin", "branch_twin_cells", "branch_twin_chain",
                 "branch_twin_total", "branch_twin_witness", "branch_twin_three", "branch_twin_pair"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_inquiry_filter", "branch_inquiry_products", "branch_uniform_choice",
                    "branch_pool_undo", "branch_pool_extension", "branch_inquiry_answers",
                    "branch_sparse_native", "branch_source_supply", "branch_match_presence",
                    "branch_match_law", "branch_twin_input", "branch_twin_tasks"}
        require(not cone.intersection(NS + k for k in excluded),
                "Paired reference uses a prior search or decision in " + name)
    # Lower bounds use the available readings and must cover all paths.
    # The scanning construction and its consequences are downstream.
    for name in ("branch_reach_local", "branch_reach_residual", "branch_reach_late",
                 "branch_reach_need", "branch_reach_lower", "branch_reach_half"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_reach_scan", "branch_reach_upper", "branch_reach_presence",
                    "branch_reach_make", "branch_reach_exact", "branch_reach_tasks",
                    "branch_reach_allowance", "branch_reach_families", "branch_reach_return"}
        require(not cone.intersection(NS + k for k in excluded),
                "Stage lower bound uses a constructed route in " + name)
    # Prove the number of possible rows and the minimum at the blank
    # without using the list constructed to attain the minimum.
    for name in ("branch_relay_step", "branch_relay_test", "branch_relay_prepare",
                 "branch_relay_walk", "branch_relay_count", "branch_relay_cover",
                 "branch_relay_silent"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_relay_supply", "branch_relay_exact"}
        require(not cone.intersection(NS + k for k in excluded),
                "Row contact bound uses a supplied list in " + name)
    # Neither the raw cost formula nor the simulation may presuppose
    # the family separation or the availability of the last square.
    for name in ("branch_foot_reverse", "branch_foot_continue", "branch_foot_simulate",
                 "branch_foot_score", "branch_foot_default", "branch_foot_tasks"):
        cone = lock.closure(data, NS + name)
        excluded = {"branch_foot_family", "branch_foot_return", "branch_reach_return",
                    "branch_reach_full"}
        require(not cone.intersection(NS + k for k in excluded),
                "Blank support argument uses a family conclusion in " + name)
    direct = {n for n, uses in inherited_host(data, names).items() if uses}
    require(direct <= DIRECT_HOST, "Additional direct host dependency " + str(sorted(direct - DIRECT_HOST)))
    return arithmetic_boundary(data)


def inherited_host(data, names):
    """Report each inherited external declaration and its direct local consumers."""
    anchor = lock.closure(data, lock.ANCHOR)
    return {n: sorted(k for k in names if k != "complexity_model" and n in data[NS + k][3])
            for n in sorted(anchor) if not n.startswith(("Concise.", "Contact."))
            and ".Concise." not in n}


def inventory(raw):
    rows, records, groups, generated, count = json.loads(raw)
    data = {r[0]: r for r in rows}
    args = {r[0]: r[1] for r in records}
    require(len(rows) == len(data) and len(records) == len(args) == count, "Duplicate or missing record")
    require(args.keys() == {r[0] for r in rows if r[1] == "theorem"}, "Missing theorem recording")
    require(all(r[1] in {"theorem", "definition", "inductive", "constructor", "recursor"}
                and r[0].split(".")[0] not in {"Mathlib", "Classical"} for r in rows),
            "Unexpected dependency")
    names = local_names()
    boundary = validate(data, args, names)
    require([g[0] for g in groups] == GROUPS, "Different replay groups")
    for k, size, proofs, _ in groups:
        scope = lock.closure(data, NS + k)
        require(len(scope) == size and len(scope & args.keys()) == proofs, "Wrong group " + k)
    report = premises.render(data, args, NS, ENTRY, MODEL, names)
    summary = {"kernel_sha256": sha(raw), "declarations": len(rows), "generated_recursors": generated,
               "recorded_theorems": count, "groups": groups, "boundary": boundary,
               "selection_extension": sorted(set(names) - {"complexity_model"}),
               "inherited_host": inherited_host(data, names),
               "local_theorems": sum(k == "theorem" for k in names.values()),
               "local_definitions": sum(k == "definition" for k in names.values()),
               "sources": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [prior.PATCH, *files()]}}
    return summary, report


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--replay"]), "Use [--replay]")
    saved = gzip.decompress((SAVED / "kernel.json.gz").read_bytes())
    summary, report = inventory(saved)
    require(summary == json.loads((SAVED / "summary.json").read_text()), "Changed inventory or source")
    require(report == (SAVED / "premises.md").read_text(), "Stale premise inventory")
    print("Checked", summary["recorded_theorems"], "statements including",
          summary["local_theorems"], "local theorems. The model is closed.")
    if "--replay" in sys.argv:
        require(replay() == saved, "Fresh replay differs from the ledger")
        print("Fresh replay matches the saved proof inventory.")
