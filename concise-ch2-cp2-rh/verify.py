"""Verify the modular RH extension against the exact signed compact-dual checkpoint."""
from pathlib import Path
import argparse
import hashlib
import gzip
import os
import resource
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
BASE = '77923b8e59525c5efb65dda1de41e2c162833c87'
PACKAGE = 'concise-ch2-cp2-modular'
TREE = 'ec060a4385e9e5d97e90e3eaa8c8f03d26b9f1ed7b54eba3360ab3808be39595'
NATIVE = ('RHCenter', 'RHNodes', 'RHWhole', 'RHLattice', 'RHNorm', 'RHUnits',
          'RHProjection', 'RHPrime', 'RHArithmetic', 'RHGeneration',
          'RHMotion', 'RHReach', 'RHOrbit', 'RHImages', 'RHImmediate',
          'RHClearing', 'RHStrata', 'RHMultiples', 'RHDescent', 'RHRound',
          'RHRadius', 'RHDivision', 'RHGCD', 'RHReduce', 'RHNumbers', 'RHTranslate',
          'RHBounds', 'RHFactors', 'RHSearch', 'RHSplit', 'RHChange', 'RHValuation',
          'RHFactorization', 'RHUnique', 'RHCovers', 'RHSupport', 'RHGrade',
          'RHDepth', 'RHCofactor', 'RHLevels', 'RHBall', 'RHMixed', 'RHPrimeStar',
          'RHRead', 'RHEdge', 'RHNormalize', 'RHWeight', 'RHDirection', 'RHReadback',
          'RHNative', 'RHProbe', 'RHReenter', 'RHLabels', 'RHSmall', 'RHSmallRecord', 'RHAxis', 'RHHeightData', 'RHExchange', 'RHHeight',
          'RHChart', 'RHFeedback', 'RHPrimeParents', 'RHNormFibre', 'RHEulerData', 'RHEulerProduct', 'RHEuler', 'RHBook', 'RHBookReturn',
          'RHObservedPair', 'RHReapply', 'RHRefold', 'RHSourceReturn', 'RHSignedMinor', 'RHAxisGap', 'RHRadialGram', 'RHPlaneGap', 'RHPlaneMinor', 'RHMetricReturn',
          'RHMeasuredMinor',
          'RHRealPart', 'RHTraceSeparate', 'RHPolarize', 'RHDualRead',
          'RHMetricLaws',
          'RHScalarNorm',
          'RHMirrorDistance',
          'RHTranspose',
          'RHMirrorLaws', 'RHOrthogonal', 'RHIncidentPoint', 'RHProjectionGap', 'RHNearest', 'RHProjectionLaws',
          'RHPointScale', 'RHLineBasis', 'RHVolumeMatrix', 'RHVolumeAction', 'RHVolumePole', 'RHVolumeMotion',
          'RHPolarRows', 'RHGramVolume', 'RHJoins', 'RHAlternating', 'RHSidePacket', 'RHVolumeClass',
          'RHVolumeSpread', 'RHJoinGeometry', 'RHProjectiveLaws', 'RHCompactColumn', 'RHRealMinor',
          'RHBisector', 'RHBisectorScale', 'RHBisectorLaws',
          'RHCrossFraction', 'RHCrossVolume', 'RHQuotientLift', 'RHComplement', 'RHPencil',
          'RHTransverse', 'RHNormalizedComplement', 'RHPencilChart', 'RHPencilLaws',
          'RHGramCross', 'RHGramScale', 'RHGramReverse', 'RHMirrorPoint', 'RHMirrorRay', 'RHWedgeEnergy', 'RHMirrorReading', 'RHReversalLaws',
          'RHWord', 'RHTelescope', 'RHCycleEdge', 'RHCycleWalk', 'RHCycleScale', 'RHCycleTriangle', 'RHCycleFan',
          'RHBasedTriangles', 'RHCycleNormalize',
          'RHNormalizedWord', 'RHWordCube', 'RHKernelDiagonal', 'RHKernelCycle', 'RHCycleNorm',
          'RHTriangleTest', 'RHMirrorTriangle', 'RHSpokeGauge', 'RHCycleLaws',
          'RHFormBound', 'RHTraceBalance', 'RHBallBound', 'RHCubeBound',
          'RHKernelBound', 'RHTableGap', 'RHTwoPoint', 'RHBallRange',
          'RHShell', 'RHShellCube', 'RHShellInverse', 'RHOverlap', 'RHBoundLaws',
          'RHPlaneFrame', 'RHFrameAction', 'RHSectionSpan', 'RHShellRadius',
          'RHFrameOrbit', 'RHShellScale', 'RHFrameStabilizer', 'RHShellLimit',
          'RHCarriedFrame', 'RHFrameTurn', 'RHFrameAdjoint', 'RHRawScale', 'RHSectionValue',
          'RHFrameEvent', 'RHFrameHistory', 'RHEventCycle', 'RHFrameMarker',
          'RHSharedFrame', 'RHFrameReturn',
          'RHPlaneJacobian',
          'RHChartProbe',
          'RHChartArea',
          'RHChartInverse',
          'RHAxisHeight',
          'RHChartDifference',
          'RHChartDensity',
          'RHAxisHeightReturn',
          'RHChartWeight',
          'RHWeightPower',
          'RHAreaSelection',
          'RHFirstResponse',
          'RHWeightTower',
          'RHRadialDensity',
          'RHChartReturn',
          'RHResponseLinear',
          'RHBackVariation',
          'RHPlaneTrace',
          'RHTangentForm',
          'RHConnectionChange',
          'RHSectionals',
          'RHScalarTrace',
          'RHCurvatureOperator',
          'RHCurvatureTensor',
          'RHCurvatureTrace',
          'RHMetricDomain',
          'RHCurvatureWeight',
          'RHRicciColumns',
          'RHCurvatureLaws',
          'RHCurvatureReturn',
          'RHUnitLift',
          'RHChartLift',
          'RHAutomorphyRead',
          'RHChartStabilizer',
          'RHChartAction',
          'RHReflection',
          'RHMovingLift',
          'RHChartDomain',
          'RHDualStabilizer',
          'RHChartUnit',
          'RHChartExample',
          'RHCommonFactor',
          'RHAutomorphyWeight',
          'RHAutomorphyCubic',
          'RHChartCovariance',
          'RHAutomorphyCycle',
          'RHChartWord',
          'RHChartInvariants',
          'RHAutomorphyLaws',
          'RHAutomorphyReturn',
          'RHCarrierTrace', 'RHGramExpansion', 'RHGramRatios', 'RHProjector',
          'RHCenteredCubic', 'RHDyadProjector', 'RHGramLoop', 'RHPhaseWitness',
          'RHProjectorAction', 'RHCenterProjector', 'RHGramNormalized', 'RHProjectorWord',
          'RHCenterAction', 'RHGramTriangle', 'RHTraceDifference', 'RHGramCubic',
          'RHGramRoot', 'RHPhaseExample', 'RHProjectorGauge', 'RHProjectorPair',
          'RHCenterTrace', 'RHGramGauge', 'RHPhaseCubic', 'RHProjectionFour',
          'RHCenterPair', 'RHGramConstant', 'RHProjectorBracket', 'RHBracketSpread',
          'RHGramSpecialization', 'RHGramReturn', 'RHProjectorLaws', 'RHProjectorReturn',
          'RHOblique', 'RHObliqueTrace', 'RHObliqueAdjoint', 'RHObliqueSkew',
          'RHObliqueBound', 'RHObliqueCriterion', 'RHObliqueLaws', 'RHNormalizedCross',
          'RHIndexSum', 'RHIndexExchange', 'RHIndexPair', 'RHIndexSpectrum',
          'RHIndexMatrix', 'RHHermitianAction', 'RHIndexProduct', 'RHIndexWalk',
          'RHIndexConjugate', 'RHIndexRoutes', 'RHIndexPairs', 'RHIndexNewton',
          'RHIndexLaws', 'RHOperatorReturn',
          'RHCentral', 'RHBandGrid', 'RHBandGridLaws', 'RHBandTensor',
          'RHBandTensorLaws', 'RHBandGridCount', 'RHBandGridSize', 'RHBandSum',
          'RHSixUnit', 'RHSixClass', 'RHSixPowers', 'RHSixAction',
          'RHSixPeriod', 'RHSixList', 'RHBandDescent', 'RHBandMatrix',
          'RHBandReturn')
LOCAL = NATIVE + ('RHBalance', 'RHAdjoint', 'RHCasimir', 'RHModes', 'RHShift',
                  'RHRadial', 'RHEnergy', 'RHFirst', 'RHWeyl', 'RHForward', 'RHImageSum', 'RHTransfer',
                  'RHEndpoint', 'RHPrimeRoot', 'RHPrimeCells', 'RHPrimePacket', 'RHPrimeOrder', 'RHPrimeDistinct', 'RHPrimePaths',
                  'RHPrimeVia', 'RHPairTrace', 'RHTraceReturn', 'RHContinuant', 'RHPrimeCube',
                  'RHCubeFormula', 'RHCyclic', 'RHTripleTrace', 'RHTripleReading', 'RHDiamond', 'RHChain', 'RHComposite',
                  'RHWronskian', 'RHCommutator', 'RHFirstColumn', 'RHFourSwap', 'RHReading',
                  'RHColumns', 'RHChannels', 'RHChannelIdentity', 'RHCommutePaths', 'RHInterior',
                  'RHTraceZero', 'RHCoreStep', 'RHTraceSwap', 'RHCorePath', 'RHMidpoint',
                  'RHCellPaths', 'RHCoreReading', 'RHCubeDiagonal', 'RHCoreZero', 'RHSymmetric',
                  'RHLinearStep', 'RHLoopEnergy', 'RHDoublePass', 'RHLoopRoots',
                  'RHTraceMatrix', 'RHNormScale', 'RHMatrixSquare', 'RHMatrixConverse', 'RHFluxMatrix',
                  'RHScaledPair', 'RHScaleConverse', 'RHFourCycle',
                  'RHLocalPath', 'RHLocalFactor', 'RHMixedGap', 'RHLocalDiamond', 'RHLocalLaws',
                  'RHUnitShift',
                  'RHLineBound',
                  'RHTraceLimit',
                  'RHPrimeFive', 'RHDefectPair', 'RHTwoFive', 'RHJointDefect',
                  'RHDeletion', 'RHDeletionNorm', 'RHDeletionPair', 'RHDeletionSkew', 'RHDefectProjection',
                  'RHDefectOrder', 'RHDefectMinimum', 'RHDefectFrame', 'RHDefectGap', 'RHIncidenceProduct',
                  'RHDeletionJoint',
                  'RHDeletionChange', 'RHDeletionExtension',
                  'RHDeletionLaws',
                  'RHReadPair', 'RHReadProducts', 'RHReadDiamond', 'RHReadRoots', 'RHCompositeDelete', 'RHReadLaws',
                  'RHContactScale',
                  'RHContactProduct', 'RHContactMirror', 'RHContactFixed', 'RHContactExamples', 'RHContactLaws', 'RHPrimeBisector',
                  'RHCompositePencil', 'RHNormDifference', 'RHSignedTen', 'RHTenPencils',
                  'RHCoefficientRay', 'RHRayDiamond', 'RHCycleDiamond', 'RHCompactLabel',
                  'RHWeakLabel', 'RHDefectBound', 'RHDefectOrbit', 'RHDefectDensity', 'RHMarkerTrace', 'RHMarkerFactors', 'RHMarkerTransport', 'RHFactorReturn',
                  'RHShortMirror', 'RHDefectCommutation', 'RHDefectProjector', 'RHDefectProjectorReturn',
                  'RHReciprocalAxis', 'RHReciprocalPair', 'RHReciprocalProjector', 'RHReciprocalDeletion', 'RHReciprocalReturn',
                  'RHObliqueExample', 'RHObliqueWitness', 'RHObliqueReturn', 'RHTraceLaws', 'RHReturn',
                  'RHIntervalFocus', 'RHIntervalBound', 'RHIntervalSplit', 'RHIntervalRoots',
                  'RHIntervalReturn', 'RHProductAdjoint', 'RHProductAdjointLaws', 'RHSelfAudit',
                  'RHQuarterEnergy', 'RHQuarterRoute', 'RHQuarterGram', 'RHQuarterAction',
                  'RHQuarterLaws', 'RHQuarterTrace', 'RHPositiveReturn')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verified_files():
    """Accept either the matching release bundle or the pinned Git objects."""
    archive = ROOT/'base.zip'
    if archive.is_file():
        with zipfile.ZipFile(archive) as z:
            require(len(z.namelist()) == 41, 'wrong base file count')
            files = {str(Path(n).relative_to(PACKAGE)): z.read(n) for n in z.namelist()}
    else:
        def git(*args):
            return subprocess.check_output(['git', '-C', str(ROOT.parent), *args])
        names = git('ls-tree', '-r', '--name-only', BASE, '--', ':/'+PACKAGE).decode().splitlines()
        files = {str(Path(n).relative_to(PACKAGE)): git('show', BASE+':'+n) for n in names}
    manifest = b''.join(n.encode()+b'\0'+hashlib.sha256(files[n]).digest() for n in sorted(files))
    require(len(files) == 41 and hashlib.sha256(manifest).hexdigest() == TREE, 'base differs from checkpoint')
    return files


def foundation():
    base = ROOT/'.build'/'base'
    for name, data in verified_files().items():
        out = base/name
        out.parent.mkdir(parents=True, exist_ok=True)
        if not out.exists() or out.read_bytes() != data:
            out.write_bytes(data)
    sys.path.insert(0, str(base))
    import check
    require(Path(check.__file__).resolve() == base/'check.py', 'wrong verifier')
    check.inventory()
    return check


HEIGHT_FILES = ('audit/height.names','audit/height.gz','audit/ExtractHeight.lean','audit/extract_height.py')
HEIGHT_HASH = '47e502e46a54694d4028eb770a40e98e89878dff52b48c7d440547a1dfd281fd'
HEIGHT_NAMES = '3d976cbd3e3f12241500b60c39ff3ef67dd90162ad74ed3e653dc962c891ab27'


def height_data(stage=None):
    names=(ROOT/HEIGHT_FILES[0]).read_bytes()
    raw=gzip.decompress((ROOT/HEIGHT_FILES[1]).read_bytes())
    require(hashlib.sha256(raw).hexdigest()==HEIGHT_HASH,'changed height proofs')
    require(hashlib.sha256(names).hexdigest()==HEIGHT_NAMES,'changed height inventory')
    supplied=set(names.decode().splitlines())
    require(len(supplied)==496,'bad height inventory')
    if stage:
        (stage/'height').write_bytes(raw)
        (stage/'height.names').write_bytes(names)
    return supplied


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native',action='store_true',
                        help='only the datum and its arithmetic, independent of spectral work')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--through', choices=('base', *LOCAL))
    modes.add_argument('--inventory', action='store_true')
    modes.add_argument('--refresh', action='store_true')
    modes.add_argument('--replay', action='store_true',
                       help='run a new kernel audit and save reports, reusing verified unchanged modules')
    modes.add_argument('--book', action='store_true',
                       help='replay the union and the single-model certificate without saving an inventory')
    parser.add_argument('--fresh', action='store_true')
    args = parser.parse_args()
    chapters = NATIVE if args.native else LOCAL
    require(args.through in (None, 'base', *chapters), 'chapter outside selected development')
    base = foundation()
    if args.inventory:
        require(not args.fresh, 'choose a fresh run or inspection')
        from replay import inspect_saved
        inspect_saved(base, native=args.native)
        return
    guard = base.guard
    fd = guard.exclusive(guard.LOCK)
    try:
        base.BUILD.mkdir(exist_ok=True, parents=True)
        os.chdir(base.BUILD)
        base.prepare()
        height_data(base.BUILD)
        print('One worker, RSS limit',base.BUDGET,'MiB',flush=True)
        cache = {}
        fresh = args.fresh or args.refresh
        for chapter in base.CHAPTERS:
            base.build(chapter, cache, fd, fresh)
        if args.through == 'base':
            return
        # Use the pinned builder, changing the source root for these modules only.
        original = base.ROOT
        try:
            base.ROOT = ROOT
            base.CHAPTERS = [*base.CHAPTERS, *chapters]
            for chapter in chapters:
                base.build(chapter, cache, fd, fresh)
                if args.through == chapter:
                    return
        finally:
            base.ROOT = original
        from replay import run
        run(base, fd, args.refresh or args.replay, native=args.native,book_only=args.book)
    finally:
        os.close(fd)
        mib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024)
        print('Peak child RSS', round(mib,1), 'MiB', flush=True)


if __name__ == '__main__':
    main()
