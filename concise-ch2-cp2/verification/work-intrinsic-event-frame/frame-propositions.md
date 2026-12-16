# Checked statements in the compact-dual frame and return development

The statements below come from the elaborated Lean declarations. A theorem can have hypotheses even when its axiom list is empty.

The combined replay covers 748 theorems and 787 local declarations including generated helpers. It checked 11,066 proofs in 15,051 declarations with zero imported modules in the replay environment and trust level zero.

The local dependencies listed for each statement are transitive. The [full audit](frame-audit.json) includes the dependency terms, source hashes and generated helpers.

## Modules

| Module | Theorems | Definitions |
|---|---:|---:|
| [AxisBase](#axisbase) | 11 | 0 |
| [AxisSelect](#axisselect) | 4 | 0 |
| [AxisLocal](#axislocal) | 2 | 0 |
| [AxisBranch](#axisbranch) | 3 | 0 |
| [AxisSites](#axissites) | 2 | 0 |
| [AxisGrow](#axisgrow) | 1 | 0 |
| [AxisPair](#axispair) | 3 | 0 |
| [AxisAnchored](#axisanchored) | 2 | 0 |
| [AxisOperators](#axisoperators) | 1 | 0 |
| [AxisCells](#axiscells) | 2 | 0 |
| [AxisReal](#axisreal) | 1 | 0 |
| [AxisModel](#axismodel) | 5 | 0 |
| [OrbitRiseRatio](#orbitriseratio) | 4 | 0 |
| [OrbitRiseThermal](#orbitrisethermal) | 3 | 0 |
| [OrbitRiseRows](#orbitriserows) | 5 | 0 |
| [OrbitRiseSkew](#orbitriseskew) | 3 | 0 |
| [OrbitRiseCycle](#orbitrisecycle) | 4 | 0 |
| [OrbitRiseDual](#orbitrisedual) | 4 | 0 |
| [OrbitRiseModels](#orbitrisemodels) | 5 | 0 |
| [FibreReversal](#fibrereversal) | 4 | 0 |
| [FibreMatch](#fibrematch) | 5 | 0 |
| [FibreRadius](#fibreradius) | 4 | 0 |
| [FibreThermal](#fibrethermal) | 5 | 0 |
| [FibreEscape](#fibreescape) | 3 | 0 |
| [FibreScaleSelection](#fibrescaleselection) | 4 | 0 |
| [FibreModels](#fibremodels) | 3 | 0 |
| [AngularReadMoments](#angularreadmoments) | 6 | 1 |
| [AngularReadQuartic](#angularreadquartic) | 1 | 0 |
| [AngularReadTest](#angularreadtest) | 4 | 0 |
| [AngularReadAll](#angularreadall) | 4 | 0 |
| [AngularReadLogic](#angularreadlogic) | 2 | 0 |
| [AngularReadAdjoint](#angularreadadjoint) | 5 | 0 |
| [AngularReadPair](#angularreadpair) | 3 | 0 |
| [AngularReadCases](#angularreadcases) | 3 | 0 |
| [AngularPairMoment](#angularpairmoment) | 2 | 0 |
| [AngularPairBit](#angularpairbit) | 5 | 0 |
| [AngularSpread](#angularspread) | 10 | 1 |
| [AngularMetric](#angularmetric) | 4 | 0 |
| [AngularRowReturn](#angularrowreturn) | 3 | 0 |
| [AngularRetain](#angularretain) | 4 | 0 |
| [AngularProbes](#angularprobes) | 7 | 0 |
| [AngularProbesForward](#angularprobesforward) | 7 | 0 |
| [AngularSupport](#angularsupport) | 3 | 0 |
| [AngularUnit](#angularunit) | 5 | 0 |
| [AngularDefect](#angulardefect) | 1 | 0 |
| [AngularOne](#angularone) | 3 | 0 |
| [AngularMark](#angularmark) | 3 | 0 |
| [AngularSelection](#angularselection) | 5 | 0 |
| [AngularOrder](#angularorder) | 5 | 0 |
| [GaugeMass](#gaugemass) | 4 | 0 |
| [GaugeLift](#gaugelift) | 1 | 0 |
| [GaugeLoss](#gaugeloss) | 1 | 0 |
| [LiftCubic](#liftcubic) | 6 | 0 |
| [SliceBase](#slicebase) | 0 | 3 |
| [SliceNodes](#slicenodes) | 4 | 0 |
| [SliceFour](#slicefour) | 1 | 0 |
| [SliceSix](#slicesix) | 1 | 0 |
| [PencilAngular](#pencilangular) | 2 | 0 |
| [PencilMoments](#pencilmoments) | 2 | 0 |
| [PencilLift](#pencillift) | 3 | 0 |
| [PencilLive](#pencillive) | 2 | 0 |
| [PencilPath](#pencilpath) | 4 | 1 |
| [PencilRule](#pencilrule) | 2 | 0 |
| [PencilCancel](#pencilcancel) | 3 | 0 |
| [PencilSelection](#pencilselection) | 4 | 0 |
| [PencilSpread](#pencilspread) | 1 | 0 |
| [PencilLoss](#pencilloss) | 1 | 0 |
| [PencilPair](#pencilpair) | 2 | 0 |
| [PencilSupport](#pencilsupport) | 4 | 1 |
| [PencilSigned](#pencilsigned) | 3 | 0 |
| [PencilCycle](#pencilcycle) | 3 | 0 |
| [PencilEdge](#penciledge) | 4 | 1 |
| [PencilTable](#penciltable) | 5 | 0 |
| [RayBuild](#raybuild) | 2 | 0 |
| [RayIncidence](#rayincidence) | 2 | 0 |
| [RayScalar](#rayscalar) | 1 | 0 |
| [RayPerp](#rayperp) | 2 | 0 |
| [RayQuadrance](#rayquadrance) | 1 | 0 |
| [RayCriteria](#raycriteria) | 4 | 0 |
| [RaySplit](#raysplit) | 4 | 0 |
| [RayUnit](#rayunit) | 2 | 0 |
| [RayMirror](#raymirror) | 2 | 0 |
| [RayCells](#raycells) | 3 | 0 |
| [RayRadius](#rayradius) | 3 | 0 |
| [RayNegative](#raynegative) | 2 | 0 |
| [RayTransport](#raytransport) | 5 | 0 |
| [RayCubic](#raycubic) | 2 | 0 |
| [RayRetain](#rayretain) | 3 | 0 |
| [RaySigned](#raysigned) | 2 | 0 |
| [RayClassify](#rayclassify) | 4 | 0 |
| [RayInside](#rayinside) | 4 | 0 |
| [RayTranspose](#raytranspose) | 5 | 0 |
| [RayAxes](#rayaxes) | 4 | 0 |
| [RayProbe](#rayprobe) | 2 | 0 |
| [RayModels](#raymodels) | 3 | 0 |
| [BalanceGram](#balancegram) | 10 | 3 |
| [BalanceResponse](#balanceresponse) | 5 | 0 |
| [BalancePower](#balancepower) | 5 | 2 |
| [BalanceCone](#balancecone) | 16 | 1 |
| [BalanceArch](#balancearch) | 6 | 1 |
| [BalanceColumns](#balancecolumns) | 5 | 1 |
| [BalanceNesting](#balancenesting) | 5 | 0 |
| [BalanceError](#balanceerror) | 4 | 1 |
| [BalanceMeeting](#balancemeeting) | 4 | 0 |
| [BalanceChart](#balancechart) | 6 | 1 |
| [BalanceProbe](#balanceprobe) | 2 | 0 |
| [BalanceSelection](#balanceselection) | 3 | 0 |
| [BalanceSkew](#balanceskew) | 3 | 0 |
| [BalanceTurn](#balanceturn) | 2 | 0 |
| [BalanceRate](#balancerate) | 2 | 0 |
| [BalanceDifference](#balancedifference) | 2 | 0 |
| [BalanceApprox](#balanceapprox) | 3 | 0 |
| [BalanceAttain](#balanceattain) | 4 | 1 |
| [BalanceDesign](#balancedesign) | 3 | 0 |
| [BalanceEuclid](#balanceeuclid) | 1 | 0 |
| [BalanceGround](#balanceground) | 2 | 0 |
| [BalanceModels](#balancemodels) | 3 | 0 |
| [StreamBase](#streambase) | 6 | 2 |
| [StreamDescent](#streamdescent) | 5 | 0 |
| [StreamSum](#streamsum) | 8 | 0 |
| [StreamProduct](#streamproduct) | 4 | 0 |
| [StreamInverse](#streaminverse) | 4 | 0 |
| [StreamSlope](#streamslope) | 4 | 0 |
| [StreamSquare](#streamsquare) | 6 | 0 |
| [StreamSigns](#streamsigns) | 5 | 0 |
| [StreamSplit](#streamsplit) | 4 | 0 |
| [StreamCancel](#streamcancel) | 4 | 0 |
| [StreamDichotomy](#streamdichotomy) | 3 | 0 |
| [StreamStrict](#streamstrict) | 3 | 0 |
| [StreamUnit](#streamunit) | 3 | 0 |
| [StreamPair](#streampair) | 4 | 0 |
| [StreamTransport](#streamtransport) | 3 | 0 |
| [StreamPlane](#streamplane) | 7 | 1 |
| [StreamPole](#streampole) | 5 | 0 |
| [StreamCap](#streamcap) | 5 | 0 |
| [StreamReturn](#streamreturn) | 4 | 0 |
| [StreamThermal](#streamthermal) | 3 | 0 |
| [StreamSelection](#streamselection) | 4 | 0 |
| [StreamModels](#streammodels) | 4 | 0 |
| [GlueNative](#gluenative) | 8 | 0 |
| [GlueHistory](#gluehistory) | 6 | 0 |
| [GlueAverage](#glueaverage) | 4 | 1 |
| [GlueCubic](#gluecubic) | 6 | 0 |
| [GlueMoment](#gluemoment) | 7 | 0 |
| [GlueLocal](#gluelocal) | 6 | 0 |
| [GlueSigned](#gluesigned) | 4 | 0 |
| [GluePropagation](#gluepropagation) | 3 | 0 |
| [GlueTriangle](#gluetriangle) | 3 | 0 |
| [GlueCandidate](#gluecandidate) | 6 | 1 |
| [GlueSymmetry](#gluesymmetry) | 4 | 0 |
| [GlueStep](#gluestep) | 6 | 1 |
| [GlueOrbit](#glueorbit) | 4 | 0 |
| [GlueResolution](#glueresolution) | 5 | 0 |
| [GlueReuse](#gluereuse) | 4 | 1 |
| [GlueFixed](#gluefixed) | 6 | 1 |
| [GlueStanding](#gluestanding) | 4 | 0 |
| [GlueUniqueness](#glueuniqueness) | 5 | 0 |
| [GlueReturn](#gluereturn) | 4 | 0 |
| [GlueBranches](#gluebranches) | 3 | 0 |
| [GlueModels](#gluemodels) | 3 | 0 |
| [FramePair](#framepair) | 6 | 1 |
| [FrameBlock](#frameblock) | 3 | 0 |
| [FrameLine](#frameline) | 3 | 0 |
| [FramePlane](#frameplane) | 3 | 0 |
| [FrameSpan](#framespan) | 5 | 1 |
| [FramePencil](#framepencil) | 2 | 0 |
| [FrameUnit](#frameunit) | 3 | 0 |
| [FrameChart](#framechart) | 4 | 0 |
| [FrameMarks](#framemarks) | 3 | 0 |
| [FrameBridgeCalculate](#framebridgecalculate) | 11 | 0 |
| [FrameBridgeForm](#framebridgeform) | 6 | 0 |
| [FrameBridgeOperations](#framebridgeoperations) | 7 | 0 |
| [FrameBridgeMetrics](#framebridgemetrics) | 6 | 0 |
| [FrameGraphs](#framegraphs) | 2 | 0 |
| [FrameCoordinates](#framecoordinates) | 2 | 0 |
| [FrameReturn](#framereturn) | 2 | 0 |
| [FrameNativeNorm](#framenativenorm) | 3 | 0 |
| [FrameNativePole](#framenativepole) | 4 | 0 |
| [FrameNativeScale](#framenativescale) | 4 | 0 |
| [FrameNativeReturn](#framenativereturn) | 4 | 0 |
| [FrameNativeTriangle](#framenativetriangle) | 4 | 0 |
| [FrameNativeTest](#framenativetest) | 4 | 0 |
| [FrameNativeFixed](#framenativefixed) | 1 | 0 |
| [FrameContact](#framecontact) | 2 | 0 |
| [FrameImages](#frameimages) | 3 | 0 |
| [FrameRerun](#framererun) | 3 | 0 |
| [FrameEvent](#frameevent) | 1 | 0 |
| [FrameArithmetic](#framearithmetic) | 4 | 0 |
| [FrameUnique](#frameunique) | 2 | 0 |
| [FrameBoost](#frameboost) | 6 | 0 |
| [FrameSquare](#framesquare) | 6 | 0 |
| [FramePull](#framepull) | 6 | 0 |
| [FrameDiagonal](#framediagonal) | 5 | 0 |
| [FrameSelection](#frameselection) | 4 | 0 |
| [FrameExamples](#frameexamples) | 4 | 0 |
| [FrameSummary](#framesummary) | 2 | 0 |

## AxisBase

### [mirror_row](AxisBase.lean#L26)

Lean theorem · axioms `[]` · 3,072 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o c : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
        D K K →
      (∀ (x y : X),
          D x y →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.Acts
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f c true x y) →
        ((∃ M x y,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                M f x ∧
                  D x y ∧
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      x y) ↔
          ∃ b u,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f b u ∧
              Concise.NativeIncidencePlane.Times
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f b u e ∧
                Concise.NativeIncidencePlane.Times
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f u c b)
```

### [mirrors_iff](AxisBase.lean#L51)

Lean theorem · axioms `[]` · 3,091 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
              K D →
            ∃ M x y,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  M f x ∧
                    D x y ∧
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x y) ↔
      ∀ (c : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f c →
          ∃ b u,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f b u ∧
              Concise.NativeIncidencePlane.Times
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f b u e ∧
                Concise.NativeIncidencePlane.Times
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f u c b)
```

Local dependencies include `mirror_row`.

### [half_iff](AxisBase.lean#L65)

Lean theorem · axioms `[]` · 329 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {b c u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidencePlane.Times Q e f b u e →
        (Concise.NativeIncidencePlane.Times Q e f u c b ↔ Concise.NativeIncidencePlane.Times Q e f b b c)
```

### [unit_quotient](AxisBase.lean#L76)

Lean theorem · axioms `[]` · 345 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {c x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        ¬Concise.NativeIncidencePlane.Origin Q x →
          Concise.NativeIncidencePlane.Times Q e f c y x →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
              Q e f c
```

### [norms_of_halves](AxisBase.lean#L87)

Lean theorem · axioms `[]` · 351 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      (∀ (c : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
              Q e f c →
            ∃ b u,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b u ∧
                Concise.NativeIncidencePlane.Times Q e f b u e ∧
                  Concise.NativeIncidencePlane.Times Q e f u c b) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.FixedRoots
          Q e f
```

Local dependencies include `unit_quotient`.

### [antipode_data](AxisBase.lean#L106)

Lean theorem · axioms `[]` · 410 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {c : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e c o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f c c ∧
        Concise.NativeIncidencePlane.Times Q e f c c e
```

### [antipode_unit](AxisBase.lean#L118)

Lean theorem · axioms `[]` · 412 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {c : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e c o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
        Q e f c
```

Local dependencies include `antipode_data`.

### [phase_of_halves](AxisBase.lean#L121)

Lean theorem · axioms `[]` · 415 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (∀ (c : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
            Q e f c →
          ∃ b u,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b u ∧
              Concise.NativeIncidencePlane.Times Q e f b u e ∧
                Concise.NativeIncidencePlane.Times Q e f u c b) →
      ∃ i,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxialPhase
          Q e f o i
```

Local dependencies include `antipode_data`, `antipode_unit`.

### [normalize_chord](AxisBase.lean#L132)

Lean theorem · axioms `[]` · 351 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {c x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.FixedRoots
          Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
          ¬Concise.NativeIncidencePlane.Origin Q x →
            Concise.NativeIncidencePlane.Radial Q e c →
              Concise.NativeIncidencePlane.Times Q e f y c x →
                ∃ b u,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b u ∧
                    Concise.NativeIncidencePlane.Times Q e f b u e ∧
                      Concise.NativeIncidencePlane.Times Q e f u c b
```

### [halves_of_chord](AxisBase.lean#L155)

Lean theorem · axioms `[]` · 424 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.FixedRoots
          Q e f →
        (∃ i,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.AxialPhase
              Q e f o i) →
          ∀ (c : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                Q e f c →
              ∃ b u,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b u ∧
                  Concise.NativeIncidencePlane.Times Q e f b u e ∧
                    Concise.NativeIncidencePlane.Times Q e f u c b
```

Local dependencies include `normalize_chord`.

### [steps_iff](AxisBase.lean#L181)

Lean theorem · axioms `[]` · 3,104 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
            ∃ M,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y) ↔
      ∀ (c : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f c →
          ∃ b,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f b ∧
              Concise.NativeIncidencePlane.Times
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f b b c)
```


## AxisSelect

### [steps_mirrors](AxisSelect.lean#L23)

Lean theorem · axioms `[]` · 3,110 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
            ∃ M,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y) ↔
      ∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
              K D →
            ∃ M x y,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  M f x ∧
                    D x y ∧
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x y)
```

Local dependencies include `half_iff`, `mirror_row`, `mirrors_iff`, `steps_iff`.

### [steps_selection](AxisSelect.lean#L41)

Lean theorem · axioms `[]` · 3,135 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
            ∃ M,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.FixedRoots
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f ∧
        ∃ i j,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
            K i j)
```

Local dependencies include `antipode_data`, `antipode_unit`, `half_iff`, `halves_of_chord`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `phase_of_halves`, `steps_iff`, `steps_mirrors`, `unit_quotient`.

### [script_steps](AxisSelect.lean#L56)

Lean theorem · axioms `[]` · 4,517 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeat.Law
      K e f o →
    ∀ (D : X → X → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
          D K K →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
          ∃ M,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y
```

Local dependencies include `antipode_data`, `antipode_unit`, `half_iff`, `halves_of_chord`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `phase_of_halves`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.

### [star_from_steps](AxisSelect.lean#L62)

Lean theorem · axioms `[]` · 3,153 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
            ∃ M,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y) →
      ∃ i j,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e i j ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K i j
```

Local dependencies include `antipode_data`, `antipode_unit`, `half_iff`, `halves_of_chord`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `phase_of_halves`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.


## AxisLocal

### [local_iff](AxisLocal.lean#L25)

Lean theorem · axioms `[]` · 3,105 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (x y : X),
        (∃ D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                D K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D x y) →
          ∃ M z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧ M x z ∧ M z y) ↔
      ∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
            ∃ M,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y)
```

Local dependencies include `steps_iff`.

### [script_iff](AxisLocal.lean#L53)

Lean theorem · axioms `[]` · 4,589 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}
  (r :
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o),
  have Q :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.FlagPlane
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K)
      e f;
  have a :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.east
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.spine
        r);
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeat.Law
      K e f o ↔
    (∀ (x y : X),
        (∃ D,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                D K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D x y) →
          ∃ M z,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧ M x z ∧ M z y) ∧
      ∀
        (j :
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Flag
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Generator Q a j →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.GraphClosed Q a j ∧
            ∀
              (x y :
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Flag
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f),
              Concise.NativeIncidencePlane.Radial Q a x →
                Concise.NativeIncidencePlane.Radial Q a y →
                  Q x y →
                    (∃ U, Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.At Q a j U x) ∨
                      ∃ U, Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.At Q a j U y
```

Local dependencies include `antipode_data`, `antipode_unit`, `half_iff`, `halves_of_chord`, `local_iff`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `phase_of_halves`, `script_steps`, `star_from_steps`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.


## AxisBranch

### [scalar_dec](AxisBranch.lean#L23)

Lean theorem · axioms `[]` · 366 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e x → Concise.NativeIncidencePlane.Radial Q e y → x = y ∨ x ≠ y
```

### [other_half](AxisBranch.lean#L33)

Lean theorem · axioms `[]` · 440 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {b c : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
            Q e f b →
          Concise.NativeIncidencePlane.Times Q e f b b c →
            ∃ a,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                  Q e f a ∧
                Concise.NativeIncidencePlane.Times Q e f a a c ∧ a ≠ b
```

Local dependencies include `antipode_data`.

### [escape_site](AxisBranch.lean#L55)

Lean theorem · axioms `[]` · 38 declarations in closure.

```lean
∀ {X : Type} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites S →
    (∃ a, S a) →
      ∀ (R : X → X → Prop),
        (∀ (x y z : X), R x z → R y z → x = y) →
          (∀ (a : X), S a → ∃ b c, R a b ∧ R a c ∧ b ≠ c) →
            (∀ (x y a : X), R a x → S y → x = y ∨ x ≠ y) → ∃ a b, S a ∧ R a b ∧ ¬S b
```


## AxisSites

### [axis_list](AxisSites.lean#L28)

Lean theorem · axioms `[]` · 381 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
        S →
      (∀ (x : X),
          S x →
            ∃ c,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                  Q e f c ∧
                Concise.NativeIncidencePlane.Grid Q e f o c x) →
        ∃ U,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites U ∧
            (∀ (c : X),
                U c →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                    Q e f c) ∧
              ∀ (c : X), U c ↔ ∃ x, S x ∧ Concise.NativeIncidencePlane.Grid Q e f o c x
```

Local dependencies include `match_1_1`, `scalar_dec`.

### [fresh_scalar](AxisSites.lean#L63)

Lean theorem · axioms `[]` · 450 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        (∀ (c : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                Q e f c →
              ∃ b,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                    Q e f b ∧
                  Concise.NativeIncidencePlane.Times Q e f b b c) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.FiniteSites S →
            (∃ c, S c) →
              (∀ (c : X),
                  S c →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                      Q e f c) →
                ∃ c b,
                  S c ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                          Q e f b ∧
                        Concise.NativeIncidencePlane.Times Q e f b b c) ∧
                      ¬S b
```

Local dependencies include `antipode_data`, `escape_site`, `other_half`, `scalar_dec`.


## AxisGrow

### [growth_iff](AxisGrow.lean#L25)

Lean theorem · axioms `[]` · 3,118 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          (∃ y, S y) →
            (∀ (y : X),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : X),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w) ↔
      ∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D →
            ∃ M,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  ∀ (x y : X), D x y → ∃ z, M x z ∧ M z y)
```

Local dependencies include `antipode_data`, `axis_list`, `escape_site`, `fresh_scalar`, `match_1_1`, `other_half`, `scalar_dec`, `steps_iff`.


## AxisPair

### [transverse_edge](AxisPair.lean#L23)

Lean theorem · axioms `[]` · 418 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {c y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidencePlane.Grid Q e f o c y → (Q y f ↔ Concise.NativeIncidencePlane.Plus Q e f e c o)
```

### [opposite_target](AxisPair.lean#L34)

Lean theorem · axioms `[]` · 3,074 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∃ D y,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
          D K K ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧
          D f y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K y f
```

Local dependencies include `antipode_data`, `antipode_unit`, `transverse_edge`.

### [two_rows](AxisPair.lean#L45)

Lean theorem · axioms `[]` · 3,105 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X} {D M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
        D K K →
      D f y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K y f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              M K K →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M →
              M f x →
                M x f ∨ M x y →
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x f →
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          x y →
                      ∃ i j,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
                          K i j
```

Local dependencies include `transverse_edge`.


## AxisAnchored

### [anchored_phase](AxisAnchored.lean#L27)

Lean theorem · axioms `[]` · 3,112 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          S f →
            (∀ (y : X),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : X),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w) →
      ∃ i j,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
          K i j
```

Local dependencies include `antipode_data`, `antipode_unit`, `opposite_target`, `transverse_edge`, `two_rows`.

### [anchored_iff](AxisAnchored.lean#L52)

Lean theorem · axioms `[]` · 4,601 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}
  (r :
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o),
  have Q :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.FlagPlane
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K)
      e f;
  have a :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.east
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt.spine
        r);
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeat.Law
      K e f o ↔
    (∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          S f →
            (∀ (y : X),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : X),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w) ∧
      ∀
        (j :
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Flag
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity.Generator Q a j →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.GraphClosed Q a j ∧
            ∀
              (x y :
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Flag
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f),
              Concise.NativeIncidencePlane.Radial Q a x →
                Concise.NativeIncidencePlane.Radial Q a y →
                  Q x y →
                    (∃ U, Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.At Q a j U x) ∨
                      ∃ U, Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow.At Q a j U y
```

Local dependencies include `anchored_phase`, `antipode_data`, `antipode_unit`, `axis_list`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `opposite_target`, `other_half`, `phase_of_halves`, `scalar_dec`, `script_steps`, `steps_iff`, `steps_mirrors`, `steps_selection`, `transverse_edge`, `two_rows`, `unit_quotient`.


## AxisOperators

### [growth_operators](AxisOperators.lean#L27)

Lean theorem · axioms `[]` · 3,643 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          (∃ y, S y) →
            (∀ (y : X),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : X),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w) →
      have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have T :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
          Q e f;
      (∀ (x d : X),
          K x x d →
            ∃ u t,
              K u e t ∧
                K e u t ∧
                  (∀ (a : X), ∃ b, T t a b) ∧
                    (∀ (a b c h r : X),
                        T t a b →
                          T t c h →
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c r ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a h
                                r)) ∧
                      ∀ (a c : X),
                        (∃ b, T t a b ∧ T t b c) ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e d a c) ∧
        ∃ z i j,
          K z e i ∧
            K e z j ∧
              K i j o ∧
                i ≠ j ∧
                  (∀ (a : X), ∃ b, T i a b) ∧
                    (∀ (a b c h r : X), T i a b → T i c h → (K a c r ↔ K b h r)) ∧
                      (∀ (a b c h r s : X),
                          T i a b →
                            T i c h →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c r →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a h
                                    s →
                                  Concise.NativeIncidencePlane.Plus Q e f r s o) ∧
                        ∀ (a c : X),
                          ((∃ b, T i a b ∧ T i b c) ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a c o) ∧
                            ((∃ b h k, T i a b ∧ T i b h ∧ T i h k ∧ T i k c) ↔
                              Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a c)
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `other_half`, `phase_of_halves`, `scalar_dec`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.


## AxisCells

### [cells_growth](AxisCells.lean#L26)

Lean theorem · axioms `[]` · 3,408 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {B : X → X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        B)
      e f o →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        B;
    (∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          (∃ y, S y) →
            (∀ (y : X),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : X),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w) ↔
      Concise.FieldModel.PhaseGrowth.SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `other_half`, `phase_of_halves`, `scalar_dec`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.

### [midpoint_fresh](AxisCells.lean#L44)

Lean theorem · axioms `[]` · 48 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {x y z : X} {M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M →
    M x z →
      M z y →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              x y →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x z ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                z y
```


## AxisReal

### [real_history](AxisReal.lean#L15)

Lean theorem · axioms `[]` · 5,598 declarations in closure.

```lean
have B := Concise.FieldModel.compactPoint;
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    B;
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
    K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners K
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q Concise.ClaudeModel.pe
        false)
      Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
        K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IntrinsicChart
          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointLogic
            K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
              K K ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
                K
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                  K K) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
                  K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
                (∀ (x : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line),
                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Vanishes
                          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf x ↔
                      Concise.NativeIncidencePlane.Origin
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
                      K ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Early
                        K
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
                          K) ∧
                      Concise.FieldModel.PhaseGrowth.SymmetricReturn B ∧
                        Concise.FieldModel.PhaseGrowth.Boosts Concise.FieldModel.Euclid.Line ∧
                          (∀ (v : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line)
                              (x y : Concise.ClaudeModel.P3 Concise.FieldModel.Euclid.Line),
                              Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.boost v x) y =
                                Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.boost v y)) ∧
                            (∀ (v : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line)
                                (x y : Concise.ClaudeModel.P3 Concise.FieldModel.Euclid.Line),
                                Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.compact v x) y =
                                  -Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.compact v y)) ∧
                              (¬∃ u v,
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
                                      K u v) ∧
                                (¬∃ a b c,
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeat.Law
                                        K a b c) ∧
                                  ¬∃ a b c i j,
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
                                          K a b c ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                              K)
                                            a i j ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                            K i j
```


## AxisModel

### [model_growth](AxisModel.lean#L23)

Lean theorem · axioms `[]` · 4,179 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  (∀ (S : Concise.ClaudeModel.Pt F → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
          S →
        (∃ y, S y) →
          (∀ (y : Concise.ClaudeModel.Pt F),
              S y →
                ∃ D,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                      D K K ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧
                      D Concise.ClaudeModel.pf y) →
            ∃ M x y,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  M Concise.ClaudeModel.pf x ∧
                    M x y ∧
                      S y ∧
                        ∀ (w : Concise.ClaudeModel.Pt F),
                          S w →
                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K)
                                x w) ↔
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed F
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `cells_growth`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `other_half`, `phase_of_halves`, `scalar_dec`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.

### [unmarked_model](AxisModel.lean#L32)

Lean theorem · axioms `[]` · 4,181 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  (∀ (x y : Concise.ClaudeModel.Pt F),
      (∃ D,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              D K K ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D x y) →
        ∃ M z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              M K K ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧ M x z ∧ M z y) ↔
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed F
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `cells_growth`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `local_iff`, `match_1_1`, `mirror_row`, `mirrors_iff`, `model_growth`, `normalize_chord`, `norms_of_halves`, `other_half`, `phase_of_halves`, `scalar_dec`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.

### [real_freeze](AxisModel.lean#L42)

Lean theorem · axioms `[]` · 4,404 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
∀ (e f o : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬∀ (S : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          S f →
            (∀ (y : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w
```

Local dependencies include `anchored_phase`, `antipode_data`, `antipode_unit`, `opposite_target`, `transverse_edge`, `two_rows`.

### [complex_growth](AxisModel.lean#L52)

Lean theorem · axioms `[]` · 13,426 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
    K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners K
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q Concise.ClaudeModel.pe
        false)
      Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
        K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IntrinsicChart
          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointLogic
            K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
              K K ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
                K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
                  K ∧
                (∀ (S : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex → Prop),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                        S →
                      (∃ y, S y) →
                        (∀ (y : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
                            S y →
                              ∃ D,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                                    D K K ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧
                                    D Concise.ClaudeModel.pf y) →
                          ∃ M x y,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                                M K K ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                                M Concise.ClaudeModel.pf x ∧
                                  M x y ∧
                                    S y ∧
                                      ∀ (w : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
                                        S w →
                                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                K)
                                              x w) ∧
                  (∃ i j,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
                        K i j) ∧
                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Repeat.Law
                        K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `cells_growth`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `model_growth`, `normalize_chord`, `norms_of_halves`, `other_half`, `phase_of_halves`, `scalar_dec`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.

### [growth_inside](AxisModel.lean#L71)

Lean theorem · axioms `[]` · 5,418 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
have P :=
  ∀ (S : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex → Prop),
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
        S →
      (∃ y, S y) →
        (∀ (y : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
            S y →
              ∃ D,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    D K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧
                    D Concise.ClaudeModel.pf y) →
          ∃ M x y,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                M Concise.ClaudeModel.pf x ∧
                  M x y ∧
                    S y ∧
                      ∀ (w : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
                        S w →
                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                K)
                              x w;
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
    K P ∧
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Early
    K P
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `cells_growth`, `escape_site`, `fresh_scalar`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `model_growth`, `normalize_chord`, `norms_of_halves`, `other_half`, `phase_of_halves`, `scalar_dec`, `steps_iff`, `steps_mirrors`, `steps_selection`, `unit_quotient`.


## OrbitRiseRatio

### [ratio_at](OrbitRiseRatio.lean#L28)

Lean theorem · axioms `[]` · 417 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {t x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        x ≠ y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t →
            ∃ u v c,
              Concise.NativeIncidencePlane.Plus Q e f t x u ∧
                Concise.NativeIncidencePlane.Plus Q e f t y v ∧
                  Concise.NativeIncidencePlane.Times Q e f c v u ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                        Q e f c ∧
                      c ≠ e
```

Local dependencies include `unit_quotient`.

### [ratio_injective](OrbitRiseRatio.lean#L47)

Lean theorem · axioms `[]` · 391 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a c t u v x y u' v' : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    c ≠ e →
      Concise.NativeIncidencePlane.Plus Q e f t x u →
        Concise.NativeIncidencePlane.Plus Q e f t y v →
          Concise.NativeIncidencePlane.Times Q e f c v u →
            Concise.NativeIncidencePlane.Plus Q e f a x u' →
              Concise.NativeIncidencePlane.Plus Q e f a y v' →
                Concise.NativeIncidencePlane.Times Q e f c v' u' → t = a
```

### [detect](OrbitRiseRatio.lean#L71)

Lean theorem · axioms `[]` · 603 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o b c u v x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Radial
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TurnSecond
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f b x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TurnSecond
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f c x v →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              u v →
            b = c
```

### [row_dec](OrbitRiseRatio.lean#L84)

Lean theorem · axioms `[]` · 368 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (x y : X),
      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y ∨
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

Local dependencies include `scalar_dec`.


## OrbitRiseThermal

### [escape](OrbitRiseThermal.lean#L28)

Lean theorem · axioms `[]` · 427 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (R : Nat → X → Prop),
      (∀ (n : Nat), ∃ z, R n z) →
        (∀ (n l : Nat),
            n < l → ∀ (z w : X), R n z → R l w → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z w) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
              S →
            ∀ (N : Nat),
              ∃ n z, N ≤ n ∧ R n z ∧ ∀ (t : X), S t → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z t
```

Local dependencies include `row_dec`, `scalar_dec`.

### [shift](OrbitRiseThermal.lean#L55)

Lean theorem · axioms `[]` · 2,838 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (n : Nat),
      ∃ w t,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
            K n w ∧
          K w w t ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                K (n + 1) t ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                    K n t ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f t t
```

### [thermal_escape](OrbitRiseThermal.lean#L66)

Lean theorem · axioms `[]` · 3,389 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a x y : X} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x y →
      x ≠ y →
        ¬Concise.NativeIncidencePlane.Radial
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
              S →
            ∀ (N : Nat),
              ∃ n w t u v c z,
                N ≤ n ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                      K n w ∧
                    K w w t ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                          K (n + 1) t ∧
                        ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                              K n t ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Vanishes
                              K e f t ∧
                            (∀ (m : X),
                                Concise.NativeIncidencePlane.Numeral
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      K)
                                    e f N m →
                                  ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                                      K e f m t) ∧
                              Concise.NativeIncidencePlane.Plus
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  e f t x u ∧
                                Concise.NativeIncidencePlane.Plus
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      K)
                                    e f t y v ∧
                                  Concise.NativeIncidencePlane.Times
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                        K)
                                      e f c v u ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitTest.UnitFactor
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                          K)
                                        e f c ∧
                                      c ≠ e ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TurnSecond
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                K)
                                              e f c)
                                            K K ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
                                              K
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TurnSecond
                                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                  K)
                                                e f c) ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TurnSecond
                                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                  K)
                                                e f c a z ∧
                                              ∀ (j : X),
                                                S j →
                                                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                        K)
                                                      z j
```

Local dependencies include `detect`, `escape`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `unit_quotient`.


## OrbitRiseRows

### [third](OrbitRiseRows.lean#L29)

Lean theorem · axioms `[]` · 3,045 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X} {D M : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
        D K K →
      D f y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K y f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              M K K →
            M f x →
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    x f →
                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      x y →
                  ∃ b u,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e f b u ∧
                      b ≠ u
```

Local dependencies include `transverse_edge`.

### [two_only](OrbitRiseRows.lean#L55)

Lean theorem · axioms `[]` · 3,079 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (¬∃ b u,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f b u ∧
            b ≠ u) →
      ∃ D y,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧
            D f y ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K y f ∧
                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      y f ∧
                  ∀ (M : X → X → Prop) (x : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        M K K →
                      M f x →
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            x f ∨
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            x y
```

Local dependencies include `antipode_data`, `antipode_unit`, `opposite_target`, `row_dec`, `scalar_dec`, `third`, `transverse_edge`.

### [grows_iff](OrbitRiseRows.lean#L70)

Lean theorem · axioms `[]` · 3,401 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          ∃ M x,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                M f x ∧
                  ∀ (w : X),
                    S w →
                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          x w) ↔
      ∃ b u,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f b u ∧
          b ≠ u)
```

Local dependencies include `antipode_data`, `antipode_unit`, `detect`, `escape`, `opposite_target`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.

### [point_iff](OrbitRiseRows.lean#L86)

Lean theorem · axioms `[]` · 3,392 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x y →
      x ≠ y →
        ((∀ (S : X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                S →
              ∃ M z,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M a z ∧
                      ∀ (w : X),
                        S w →
                          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                K)
                              z w) ↔
          ¬Concise.NativeIncidencePlane.Radial
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e a)
```

Local dependencies include `detect`, `escape`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `thermal_escape`, `unit_quotient`.

### [third_iff](OrbitRiseRows.lean#L101)

Lean theorem · axioms `[]` · 3,402 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o y : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
        D K K →
      D f y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K y f →
          ((∃ M x,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                M f x ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x f ∧
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x y) ↔
            ∀ (S : X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                  S →
                ∃ M x,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                      M K K ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                      M f x ∧
                        ∀ (w : X),
                          S w →
                            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K)
                                x w)
```

Local dependencies include `antipode_data`, `antipode_unit`, `detect`, `escape`, `grows_iff`, `opposite_target`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.


## OrbitRiseSkew

### [skew_test](OrbitRiseSkew.lean#L28)

Lean theorem · axioms `[]` · 2,623 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (i : X),
      have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have A :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
          Q e f i;
      (∃ j,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j ∧
            Concise.NativeIncidencePlane.Plus Q e f i j o) ↔
        (∀ (x : X), ∃ y, A x y) ∧
          ∀ (a b c d u v : X),
            A a b →
              A c d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a d v →
                    Concise.NativeIncidencePlane.Plus Q e f u v o
```

### [pair_iff](OrbitRiseSkew.lean#L58)

Lean theorem · axioms `[]` · 3,422 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    have Q :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K;
    have T :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
        Q e f;
    (∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          ∃ M x,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                M f x ∧ ∀ (w : X), S w → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x w) ↔
      (∀ (a : X), ∃ b, T e a b) ∧
        (∀ (a b c d u : X),
            T e a b →
              T e c d →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c u ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a d u)) ∧
          ∃ i,
            ¬Concise.NativeIncidencePlane.Origin Q i ∧
              (∀ (a : X), ∃ b, T i a b) ∧
                ∀ (a b c d u v : X),
                  T i a b →
                    T i c d →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c u →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a d v →
                          Concise.NativeIncidencePlane.Plus Q e f u v o
```

Local dependencies include `antipode_data`, `antipode_unit`, `detect`, `escape`, `grows_iff`, `opposite_target`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `skew_test`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.

### [one_norm](OrbitRiseSkew.lean#L84)

Lean theorem · axioms `[]` · 2,644 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          i →
      (∀ (a : X),
          ∃ b,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f i a b) →
        (∀ (a b c d u v : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f i a b →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f i c d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e b c u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e a d v →
                    Concise.NativeIncidencePlane.Plus
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e f u v o) →
          have Q :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K;
          have T :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
              Q e f;
          ∃ d k,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e i i d ∧
              ¬Concise.NativeIncidencePlane.Origin Q d ∧
                Concise.NativeIncidencePlane.Plus Q e f k d o ∧
                  (∀ (a c : X),
                      (∃ b, T i a b ∧ T i b c) ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e k a c) ∧
                    ((∃ t,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t t ∧
                          Concise.NativeIncidencePlane.Times Q e f t t d) ↔
                      ∃ u v,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
                          K u v)
```

Local dependencies include `skew_test`.


## OrbitRiseCycle

### [skew_square](OrbitRiseCycle.lean#L30)

Lean theorem · axioms `[]` · 421 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {i j k : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
      Concise.NativeIncidencePlane.Plus Q e f i j o →
        Concise.NativeIncidencePlane.Times Q e f i i k →
          Concise.NativeIncidencePlane.Times Q e f k k e → Concise.NativeIncidencePlane.Times Q e f i j e
```

### [cycle_iff](OrbitRiseCycle.lean#L51)

Lean theorem · axioms `[]` · 3,318 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (i : X),
      have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have A :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
          Q e f i;
      ((∃ b c d, A e b ∧ A b c ∧ A c d ∧ A d e) ∧
          ∀ (a b c d u v : X),
            A a b →
              A c d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a d v →
                    Concise.NativeIncidencePlane.Plus Q e f u v o) ↔
        ∃ j,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
            K i j
```

Local dependencies include `skew_square`, `skew_test`.

### [cycle_global](OrbitRiseCycle.lean#L73)

Lean theorem · axioms `[]` · 3,808 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (i : X),
      have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have A :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
          Q e f i;
      (∃ b c d, A e b ∧ A b c ∧ A c d ∧ A d e) →
        (∀ (a b c d u v : X),
            A a b →
              A c d →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a d v →
                    Concise.NativeIncidencePlane.Plus Q e f u v o) →
          (∀ (a : X), ∃ b, A a b) ∧
            (∀ (a b c d u : X), A a b → A c d → (K a c u ↔ K b d u)) ∧
              (∀ (a z : X),
                  (∃ b, A a b ∧ A b z) ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a z o) ∧
                (∀ (a z : X),
                    (∃ b c d, A a b ∧ A b c ∧ A c d ∧ A d z) ↔
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a z) ∧
                  ∀ (S : X → Prop),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                        S →
                      ∃ M x,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                            M K K ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                            M f x ∧ ∀ (w : X), S w → ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x w
```

Local dependencies include `antipode_data`, `antipode_unit`, `cycle_iff`, `detect`, `escape`, `grows_iff`, `opposite_target`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `skew_square`, `skew_test`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.

### [split_iff](OrbitRiseCycle.lean#L93)

Lean theorem · axioms `[]` · 3,511 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (S : X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          (∃ y, S y) →
            (∀ (y : X),
                S y →
                  ∃ D,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧ D f y) →
              ∃ M x y,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    M K K ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                    M f x ∧
                      M x y ∧
                        S y ∧
                          ∀ (w : X),
                            S w →
                              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x w) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.FixedRoots
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f ∧
        ∀ (S : X → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
              S →
            ∃ M x,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  M f x ∧
                    ∀ (w : X),
                      S w →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            x w)
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `detect`, `escape`, `escape_site`, `fresh_scalar`, `grows_iff`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `normalize_chord`, `norms_of_halves`, `one_norm`, `opposite_target`, `other_half`, `pair_iff`, `phase_of_halves`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `skew_test`, `steps_iff`, `steps_mirrors`, `steps_selection`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.


## OrbitRiseDual

### [mixed_probe](OrbitRiseDual.lean#L25)

Lean theorem · axioms `[]` · 126 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  (∀ (v : Concise.ClaudeModel.Pt F),
      (Concise.ClaudeModel.CycleForms.compact (d v)
            (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe (𝟘, Concise.ClaudeModel.pe))).snd =
        (Concise.ClaudeModel.CycleForms.boost v
            (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
              (𝟘, Concise.ClaudeModel.pe))).snd) ↔
    ∃ c, c† = -c ∧ ∀ (v : Concise.ClaudeModel.Pt F), d v = Concise.ClaudeModel.sm c v
```

### [pole_test](OrbitRiseDual.lean#L48)

Lean theorem · axioms `[]` · 141 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {c : F},
  c† = -c →
    have C := Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm c Concise.ClaudeModel.pe);
    (C (C (C (C (𝟙, Concise.ClaudeModel.po))))).fst = 𝟙 ↔ c * c = -𝟙
```

### [dual_iff](OrbitRiseDual.lean#L72)

Lean theorem · axioms `[]` · 174 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  have C := Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe);
  (∀ (v : Concise.ClaudeModel.Pt F),
        (Concise.ClaudeModel.CycleForms.compact (d v)
              (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe (𝟘, Concise.ClaudeModel.pe))).snd =
          (Concise.ClaudeModel.CycleForms.boost v (C (𝟘, Concise.ClaudeModel.pe))).snd) ∧
      (C (C (C (C (𝟙, Concise.ClaudeModel.po))))).fst = 𝟙 ↔
    Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `mixed_probe`, `pole_test`.

### [dual_operators](OrbitRiseDual.lean#L92)

Lean theorem · axioms `[]` · 194 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  (∀ (v : Concise.ClaudeModel.Pt F),
      (Concise.ClaudeModel.CycleForms.compact (d v)
            (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe (𝟘, Concise.ClaudeModel.pe))).snd =
        (Concise.ClaudeModel.CycleForms.boost v
            (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
              (𝟘, Concise.ClaudeModel.pe))).snd) →
    (have C := Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe);
      (C (C (C (C (𝟙, Concise.ClaudeModel.po))))).fst = 𝟙) →
      (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.boost v x) y =
            Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.boost v y)) ∧
        (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
            Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.compact (d v) x) y =
              -Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.compact (d v) y)) ∧
          (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
              Concise.ClaudeModel.CycleForms.hhMinus (Concise.ClaudeModel.CycleForms.boost v x) y =
                -Concise.ClaudeModel.CycleForms.hhMinus x (Concise.ClaudeModel.CycleForms.boost v y)) ∧
            (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
                Concise.ClaudeModel.CycleForms.hhMinus (Concise.ClaudeModel.CycleForms.compact (d v) x) y =
                  Concise.ClaudeModel.CycleForms.hhMinus x (Concise.ClaudeModel.CycleForms.compact (d v) y)) ∧
              (∀ (v w : Concise.ClaudeModel.Pt F),
                  Concise.FieldModel.compactPoint (d v) (d w) = Concise.FieldModel.compactPoint v w) ∧
                (∀ (u v w z : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.CycleForms.compact (d u)
                        (Concise.ClaudeModel.CycleForms.compact (d v)
                          (Concise.ClaudeModel.CycleForms.compact (d w)
                            (Concise.ClaudeModel.CycleForms.compact (d z) x))) =
                      Concise.ClaudeModel.CycleForms.boost u
                        (Concise.ClaudeModel.CycleForms.boost v
                          (Concise.ClaudeModel.CycleForms.boost w
                            (Concise.ClaudeModel.CycleForms.boost z x)))) ∧
                  ∃ J,
                    (∀ (x : Concise.ClaudeModel.P3 F), J (J x) = Concise.ClaudeModel.CycleForms.act (-𝟙) x) ∧
                      (∀ (v : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
                          J (Concise.ClaudeModel.CycleForms.boost v x) =
                            Concise.ClaudeModel.CycleForms.boost v (J x)) ∧
                        (∀ (v : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
                            Concise.ClaudeModel.CycleForms.compact (d v) x =
                              J (Concise.ClaudeModel.CycleForms.boost v x)) ∧
                          ∀ (x y : Concise.ClaudeModel.P3 F),
                            Concise.ClaudeModel.hh (J x) y = -Concise.ClaudeModel.hh x (J y)
```

Local dependencies include `dual_iff`, `mixed_probe`, `pole_test`.


## OrbitRiseModels

### [mixed_iff](OrbitRiseModels.lean#L23)

Lean theorem · axioms `[]` · 3,608 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] {e f o : Concise.ClaudeModel.Pt F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint)
      e f o →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    (∀ (S : Concise.ClaudeModel.Pt F → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          ∃ M x,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                M K K ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                M f x ∧
                  ∀ (w : Concise.ClaudeModel.Pt F),
                    S w →
                      ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          x w) ↔
      ∃ d,
        d Concise.ClaudeModel.pe ≠ Concise.ClaudeModel.po ∧
          ∀ (v : Concise.ClaudeModel.Pt F),
            (Concise.ClaudeModel.CycleForms.compact (d v)
                  (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                    (𝟘, Concise.ClaudeModel.pe))).snd =
              (Concise.ClaudeModel.CycleForms.boost v
                  (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                    (𝟘, Concise.ClaudeModel.pe))).snd
```

Local dependencies include `antipode_data`, `antipode_unit`, `detect`, `escape`, `grows_iff`, `mixed_probe`, `opposite_target`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.

### [selection_iff](OrbitRiseModels.lean#L47)

Lean theorem · axioms `[]` · 3,926 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] {e f o : Concise.ClaudeModel.Pt F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint)
      e f o →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed F ↔
      Concise.FieldModel.PhaseGrowth.Boosts F ∧
        ∀ (S : Concise.ClaudeModel.Pt F → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
              S →
            ∃ M x,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  M K K ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                  M f x ∧
                    ∀ (w : Concise.ClaudeModel.Pt F),
                      S w →
                        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            x w
```

Local dependencies include `antipode_data`, `antipode_unit`, `detect`, `escape`, `grows_iff`, `opposite_target`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `shift`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.

### [real_rows](OrbitRiseModels.lean#L59)

Lean theorem · axioms `[]` · 4,206 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
∀ (e f o : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∃ D y,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
          D K K ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K D ∧
          D f y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K y f ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    y f ∧
                ∀
                  (M :
                    Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line →
                      Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line → Prop)
                  (x : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Line),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                      M K K →
                    M f x →
                      Concise.NativeIncidenceDiagram.LocalBook.SameRow
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          x f ∨
                        Concise.NativeIncidenceDiagram.LocalBook.SameRow
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          x y
```

Local dependencies include `antipode_data`, `antipode_unit`, `opposite_target`, `row_dec`, `scalar_dec`, `third`, `transverse_edge`, `two_only`.

### [unbounded_without_cycle](OrbitRiseModels.lean#L74)

Lean theorem · axioms `[]` · 5,540 declarations in closure.

```lean
∃ D x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K ∧
      (∀ (x : Concise.ClaudeModel.Pt D),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Generated
            K x) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
            K K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
            (∀ (S : Concise.ClaudeModel.Pt D → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                    S →
                  ∃ n,
                    ∀ (j : Nat),
                      n ≤ j →
                        ∀ (A : Nat → Concise.ClaudeModel.Pt D → Prop),
                          (∃ a, A 0 a) →
                            (∀ (k : Nat) (a b : Concise.ClaudeModel.Pt D), A k a → K a a b → A (k + 1) b) →
                              ∃ m,
                                A (j + 2) m ∧
                                  ∀ (x_1 : Concise.ClaudeModel.Pt D),
                                    S x_1 →
                                      ∃ w u,
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Weight
                                            K Concise.ClaudeModel.pe Concise.ClaudeModel.pf x_1 2 w ∧
                                          Concise.NativeIncidencePlane.Times
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                K)
                                              Concise.ClaudeModel.pe Concise.ClaudeModel.pf m w u ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                                K)
                                              Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                                              Concise.ClaudeModel.pe u) ∧
              (∀ (e f o : Concise.ClaudeModel.Pt D),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
                      K e f o →
                    ∀ (S : Concise.ClaudeModel.Pt D → Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                          S →
                        ∃ M x,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                              M K K ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
                              M f x ∧
                                ∀ (w : Concise.ClaudeModel.Pt D),
                                  S w →
                                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                          K)
                                        x w) ∧
                (¬∃ d,
                      (∀ (v : Concise.ClaudeModel.Pt D),
                          (Concise.ClaudeModel.CycleForms.compact (d v)
                                (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                                  (𝟘, Concise.ClaudeModel.pe))).snd =
                            (Concise.ClaudeModel.CycleForms.boost v
                                (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                                  (𝟘, Concise.ClaudeModel.pe))).snd) ∧
                        have C := Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe);
                        (C (C (C (C (𝟙, Concise.ClaudeModel.po))))).fst = 𝟙) ∧
                  ¬Concise.FieldModel.PhaseGrowth.Boosts D
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `cells_growth`, `detect`, `dual_iff`, `escape`, `escape_site`, `fresh_scalar`, `grows_iff`, `growth_iff`, `half_iff`, `halves_of_chord`, `match_1_1`, `mirror_row`, `mirrors_iff`, `mixed_iff`, `mixed_probe`, `model_growth`, `normalize_chord`, `norms_of_halves`, `opposite_target`, `other_half`, `phase_of_halves`, `pole_test`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `selection_iff`, `shift`, `steps_iff`, `steps_mirrors`, `steps_selection`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.

### [complex_both](OrbitRiseModels.lean#L104)

Lean theorem · axioms `[]` · 4,831 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
Concise.FieldModel.PhaseGrowth.Boosts Concise.FieldModel.Euclid.Complex ∧
  (∀ (S : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex → Prop),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
          S →
        ∃ M x,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              M K K ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport K M ∧
              M Concise.ClaudeModel.pf x ∧
                ∀ (w : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
                  S w →
                    ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        x w) ∧
    ∃ d,
      (∀ (v : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
          (Concise.ClaudeModel.CycleForms.compact (d v)
                (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                  (𝟘, Concise.ClaudeModel.pe))).snd =
            (Concise.ClaudeModel.CycleForms.boost v
                (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                  (𝟘, Concise.ClaudeModel.pe))).snd) ∧
        have C := Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe);
        (C (C (C (C (𝟙, Concise.ClaudeModel.po))))).fst = 𝟙
```

Local dependencies include `antipode_data`, `antipode_unit`, `detect`, `dual_iff`, `escape`, `grows_iff`, `mixed_probe`, `opposite_target`, `pole_test`, `ratio_at`, `ratio_injective`, `row_dec`, `scalar_dec`, `selection_iff`, `shift`, `thermal_escape`, `third`, `transverse_edge`, `unit_quotient`.


## FibreReversal

### [reversal_iff](FibreReversal.lean#L29)

Lean theorem · axioms `[]` · 3,077 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
              K D →
            ∀ (z : X), D x z → y = z) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x y)
```

### [sign_iff](FibreReversal.lean#L53)

Lean theorem · axioms `[]` · 3,129 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (((∀ (D : X → X → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              D K K →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                K D →
              ∀ (z : X), D i z → j = z) ∧
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              i j ∧
          ∃ H,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                K H ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                  K H Eq ∧
                H i j) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f i j ∧
        Concise.NativeIncidencePlane.Plus
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f i j o ∧
          ¬Concise.NativeIncidencePlane.Origin
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              i)
```

Local dependencies include `reversal_iff`.

### [diagonal_iff](FibreReversal.lean#L74)

Lean theorem · axioms `[]` · 3,170 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i w : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i i w →
        ((∃ b,
            K b b d ∧
              ∀ (D : X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    D K K →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                      K D →
                    ∀ (z : X), D b z → b = z) ↔
          ∃ b,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f b b ∧
              Concise.NativeIncidencePlane.Times
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f b b w)
```

Local dependencies include `reversal_iff`.

### [label_fixed](FibreReversal.lean#L93)

Lean theorem · axioms `[]` · 3,084 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      ∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
              K D →
            ∀ (z : X), D d z → d = z
```

Local dependencies include `reversal_iff`.


## FibreMatch

### [fibre_invariant](FibreMatch.lean#L28)

Lean theorem · axioms `[]` · 9 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {d x y : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
      K D →
    D x y → (K x x d ↔ K y y d)
```

### [single_iff](FibreMatch.lean#L34)

Lean theorem · axioms `[]` · 3,240 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      (∀ (D : X → X → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
              D K K →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                K D →
              ∀ (z : X), D i z → j = z) →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              i j →
          (∃ H,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                  K H ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                    K H Eq ∧
                  H i j) →
            ((∃ b,
                K b b d ∧
                  ∀ (D : X → X → Prop),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                        D K K →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                          K D →
                        ∀ (z : X), D b z → b = z) ↔
              ∃ u v,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
                  K u v)
```

Local dependencies include `diagonal_iff`, `reversal_iff`, `sign_iff`.

### [match_iff](FibreMatch.lean#L54)

Lean theorem · axioms `[]` · 3,262 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∃ i j b d,
        K i i d ∧
          K b b d ∧
            (∀ (D : X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    D K K →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                      K D →
                    ∀ (z : X), D i z → j = z) ∧
              (∀ (D : X → X → Prop),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                      D K K →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                        K D →
                      ∀ (z : X), D b z → b = z) ∧
                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      i j ∧
                  ∃ H,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                        K H ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                          K H Eq ∧
                        H i j) ↔
      ∃ u v,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
          K u v)
```

Local dependencies include `diagonal_iff`, `reversal_iff`, `sign_iff`, `single_iff`.

### [all_or_none](FibreMatch.lean#L79)

Lean theorem · axioms `[]` · 3,241 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i j t x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      K x x t →
        (∀ (D : X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                D K K →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                  K D →
                ∀ (z : X), D i z → j = z) →
          ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                i j →
            (∃ H,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                    K H ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                      K H Eq ∧
                    H i j) →
              (∀ (D : X → X → Prop),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                      D K K →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                        K D →
                      ∀ (z : X), D x z → y = z) →
                ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      x y →
                  (∃ H,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                          K H ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                            K H Eq ∧
                          H x y) →
                    ((∃ b,
                        K b b d ∧
                          ∀ (D : X → X → Prop),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                                D K K →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                                  K D →
                                ∀ (z : X), D b z → b = z) ↔
                      ∃ b,
                        K b b t ∧
                          ∀ (D : X → X → Prop),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                                D K K →
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                                  K D →
                                ∀ (z : X), D b z → b = z)
```

Local dependencies include `diagonal_iff`, `reversal_iff`, `sign_iff`, `single_iff`.

### [all_iff](FibreMatch.lean#L92)

Lean theorem · axioms `[]` · 3,182 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∀ (x d : X),
        K x x d →
          ∃ b,
            K b b d ∧
              ∀ (D : X → X → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    D K K →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                      K D →
                    ∀ (z : X), D b z → b = z) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.FixedRoots
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f)
```

Local dependencies include `diagonal_iff`, `reversal_iff`.


## FibreRadius

### [radius_eq](FibreRadius.lean#L27)

Lean theorem · axioms `[]` · 2,704 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b d x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K x x d →
      K y y d →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x x a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e y y b →
            a = b
```

### [radius_step](FibreRadius.lean#L36)

Lean theorem · axioms `[]` · 2,708 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b d i x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i i a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x x b →
          (∃ t,
              K t t d ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f t x y) →
            ∃ v,
              Concise.NativeIncidencePlane.Times
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f a b v ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e y y v
```

Local dependencies include `radius_eq`.

### [telescope](FibreRadius.lean#L60)

Lean theorem · axioms `[]` · 2,710 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b d i x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i i a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x x b →
          ¬Concise.NativeIncidencePlane.Origin
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x →
            (∃ t,
                K t t d ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e f t x y) →
              (∀ (P : X → Prop),
                  P y →
                    (∀ (l m : X),
                        P l →
                          (∃ t,
                              K t t d ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  e f t l m) →
                            P m) →
                      P z) →
                have Q :=
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K;
                ∃ s u w k,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquareValue
                      Q e f s ∧
                    ¬Concise.NativeIncidencePlane.Origin Q s ∧
                      Concise.NativeIncidencePlane.Times Q e f a s u ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e z z w ∧
                          Concise.NativeIncidencePlane.Plus Q e f b u k ∧
                            Concise.NativeIncidencePlane.Plus Q e f s w k
```

Local dependencies include `radius_eq`, `radius_step`.

### [return_unit](FibreRadius.lean#L93)

Lean theorem · axioms `[]` · 2,711 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i w x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      ¬Concise.NativeIncidencePlane.Origin
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            x →
        K x x w →
          K z z w →
            (∃ t,
                K t t d ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e f t x y) →
              (∀ (P : X → Prop),
                  P y →
                    (∀ (l m : X),
                        P l →
                          (∃ t,
                              K t t d ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  e f t l m) →
                            P m) →
                      P z) →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e i i e
```

Local dependencies include `radius_eq`, `radius_step`, `telescope`.


## FibreThermal

### [read_equal](FibreThermal.lean#L30)

Lean theorem · axioms `[]` · 3,279 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b w x z : X} {n l : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    1 ≤ n →
      1 ≤ l →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
            K e f x n l w →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
              K e f z n l w →
            K x x a → K z z b → a = b
```

### [return_scale](FibreThermal.lean#L39)

Lean theorem · axioms `[]` · 3,288 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w x y z : X} {n l : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      1 ≤ n →
        1 ≤ l →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
              K e f x n l w →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
                K e f z n l w →
              (∃ t,
                  K t t d ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e f t x y) →
                (∀ (P : X → Prop),
                    P y →
                      (∀ (a b : X),
                          P a →
                            (∃ t,
                                K t t d ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                      K)
                                    e f t a b) →
                              P b) →
                        P z) →
                  K e e d
```

Local dependencies include `radius_eq`, `radius_step`, `read_equal`, `return_unit`, `telescope`.

### [exact_step](FibreThermal.lean#L54)

Lean theorem · axioms `[]` · 2,712 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d t : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K e e d →
      K t t d →
        Concise.NativeIncidencePlane.Radial
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e t →
          have A :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f t;
          (∀ (x : X), ∃ y, A x y) ∧ ∀ (a b c h z : X), A a b → A c h → (K a c z ↔ K b h z)
```

Local dependencies include `radius_eq`.

### [transports_heat](FibreThermal.lean#L71)

Lean theorem · axioms `[]` · 2,714 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w x y : X} {n l : Nat},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K e e d →
      (∃ t,
          K t t d ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f t x y) →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
            K e f x n l w ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
            K e f y n l w)
```

Local dependencies include `exact_step`, `radius_eq`.

### [thermal_iff](FibreThermal.lean#L86)

Lean theorem · axioms `[]` · 3,305 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (d : X),
      have step := fun a b =>
        ∃ t,
          K t t d ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f t a b;
      (∃ x y z w n l,
          ¬Concise.NativeIncidencePlane.Origin
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x ∧
            1 ≤ l ∧
              l ≤ n ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
                    K e f x n l w ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Response
                      K e f z n l w ∧
                    step x y ∧ ∀ (P : X → Prop), P y → (∀ (a b : X), P a → step a b → P b) → P z) ↔
        K e e d
```

Local dependencies include `exact_step`, `radius_eq`, `radius_step`, `read_equal`, `return_scale`, `return_unit`, `telescope`, `transports_heat`.


## FibreEscape

### [escapes](FibreEscape.lean#L29)

Lean theorem · axioms `[]` · 2,724 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d x : X} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬K e e d →
      (∀ (a : X),
          S a →
            ¬Concise.NativeIncidencePlane.Origin
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                a) →
        (∀ (a : X),
            S a →
              ∃ b,
                S b ∧
                  ∃ t,
                    K t t d ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e f t a b) →
          ∀ {B : X → Prop},
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                B →
              (∀ (w : X),
                  B w →
                    Concise.NativeIncidencePlane.Radial
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e w) →
                S x →
                  have step := fun a b =>
                    ∃ t,
                      K t t d ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e f t a b;
                  ∃ y w,
                    S y ∧ K y y w ∧ ¬B w ∧ ∀ (P : X → Prop), P x → (∀ (a b : X), P a → step a b → P b) → P y
```

Local dependencies include `radius_eq`, `radius_step`, `return_unit`, `telescope`.

### [visible_unit](FibreEscape.lean#L68)

Lean theorem · axioms `[]` · 2,922 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w x : X} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e w →
      S x →
        (∀ (a : X),
            S a →
              ¬Concise.NativeIncidencePlane.Origin
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  a) →
          (∀ (a k : X),
              S a →
                K a a k →
                  (∃ j,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                        K j k) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                      K e f w k) →
            (∀ (a : X),
                S a →
                  ∃ b,
                    S b ∧
                      ∃ t,
                        K t t d ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            e f t a b) →
              K e e d
```

Local dependencies include `escapes`, `radius_eq`, `radius_step`, `return_unit`, `telescope`.

### [visible_iff](FibreEscape.lean#L89)

Lean theorem · axioms `[]` · 2,941 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (d : X),
      (∃ w S,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e w ∧
            (∃ a, S a) ∧
              (∀ (a : X),
                  S a →
                    ¬Concise.NativeIncidencePlane.Origin
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        a) ∧
                (∀ (a k : X),
                    S a →
                      K a a k →
                        (∃ j,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                              K j k) ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                            K e f w k) ∧
                  ∀ (a : X),
                    S a →
                      ∃ b,
                        S b ∧
                          ∃ t,
                            K t t d ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K)
                                e f t a b) ↔
        K e e d
```

Local dependencies include `escapes`, `exact_step`, `radius_eq`, `radius_step`, `return_unit`, `telescope`, `visible_unit`.


## FibreScaleSelection

### [selected_scale](FibreScaleSelection.lean#L29)

Lean theorem · axioms `[]` · 2,943 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    have Q :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K;
    have persistent := fun d =>
      ∃ w S,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark Q e w ∧
          (∃ a, S a) ∧
            (∀ (a : X), S a → ¬Concise.NativeIncidencePlane.Origin Q a) ∧
              (∀ (a k : X),
                  S a →
                    K a a k →
                      (∃ j,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                            K j k) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                          K e f w k) ∧
                ∀ (a : X),
                  S a →
                    ∃ b,
                      S b ∧
                        ∃ t,
                          K t t d ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                              Q e f t a b;
    ∃ d h k,
      K o o e ∧
        K e e d ∧
          Concise.NativeIncidencePlane.Plus Q e f e e h ∧
            Concise.NativeIncidencePlane.Plus Q e f h h k ∧
              Concise.NativeIncidencePlane.Plus Q e f k k d ∧
                (∀ (z : X), persistent z ↔ z = d) ∧
                  (∀ (n : Nat) (w : X),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.Weight
                          K e f e n w ↔
                        ∃ v,
                          Concise.NativeIncidencePlane.Power Q e f d n v ∧
                            Concise.NativeIncidencePlane.Times Q e f v w e) ∧
                    ∀ (t : X),
                      K t t d →
                        Concise.NativeIncidencePlane.Radial Q e t →
                          (∀ (x : X),
                              ∃ y,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                  Q e f t x y) ∧
                            ∀ (a b c u z : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                  Q e f t a b →
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                    Q e f t c u →
                                  (K a c z ↔ K b u z)
```

Local dependencies include `escapes`, `exact_step`, `radius_eq`, `radius_step`, `return_unit`, `telescope`, `visible_iff`, `visible_unit`.

### [sign_at_unit](FibreScaleSelection.lean#L51)

Lean theorem · axioms `[]` · 3,184 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K i i d →
      K e e d →
        (∀ (D : X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                D K K →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                  K D →
                ∀ (z : X), D i z → j = z) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              i j →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
              K i j
```

Local dependencies include `radius_eq`, `reversal_iff`.

### [persistence_iff](FibreScaleSelection.lean#L64)

Lean theorem · axioms `[]` · 3,757 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (i j : X),
      have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      ((∀ (D : X → X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                D K K →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                  K D →
                ∀ (z : X), D i z → j = z) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
              Q i j ∧
            ∃ w S,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark Q e w ∧
                (∃ a, S a) ∧
                  (∀ (a : X), S a → ¬Concise.NativeIncidencePlane.Origin Q a) ∧
                    (∀ (a k : X),
                        S a →
                          K a a k →
                            (∃ n,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                                  K n k) ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                                K e f w k) ∧
                      ∀ (a : X),
                        S a →
                          ∃ b,
                            S b ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                                Q e f i a b) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
          K i j
```

Local dependencies include `escapes`, `radius_eq`, `radius_step`, `return_unit`, `reversal_iff`, `sign_at_unit`, `telescope`, `visible_unit`.

### [recovered_cycle](FibreScaleSelection.lean#L104)

Lean theorem · axioms `[]` · 4,922 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j w x : X} {S : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (D : X → X → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
            D K K →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
              K D →
            ∀ (z : X), D i z → j = z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          i j →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e w →
          S x →
            (∀ (a : X),
                S a →
                  ¬Concise.NativeIncidencePlane.Origin
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      a) →
              (∀ (a k : X),
                  S a →
                    K a a k →
                      (∃ n,
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                            K n k) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                          K e f w k) →
                (∀ (a : X),
                    S a →
                      ∃ b,
                        S b ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            e f i a b) →
                  have Q :=
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K;
                  have A :=
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell.TurnExchange
                      Q e f i;
                  i ≠ j ∧
                    K i j o ∧
                      (∀ (a : X), ∃ b, A a b) ∧
                        (∀ (a b c d t : X), A a b → A c d → (K a c t ↔ K b d t)) ∧
                          (∀ (a b c d u v : X),
                              A a b →
                                A c d →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b c
                                      u →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a
                                        d v →
                                      Concise.NativeIncidencePlane.Plus Q e f u v o) ∧
                            (∀ (a z : X),
                                (∃ b, A a b ∧ A b z) ↔
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a z o) ∧
                              (∀ (a z : X),
                                  (∃ b c d, A a b ∧ A b c ∧ A c d ∧ A d z) ↔
                                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q a z) ∧
                                ∀ (L : X → X → X → Prop),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitMeasure
                                      K L →
                                    (∀ (t : X),
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.TablePhase
                                            L t ↔
                                          t = i ∨ t = j) ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawFormulas
                                          L i ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.DrawFormulas
                                          L j
```

Local dependencies include `escapes`, `persistence_iff`, `radius_eq`, `radius_step`, `return_unit`, `reversal_iff`, `sign_at_unit`, `telescope`, `visible_unit`.


## FibreModels

### [one_fibre](FibreModels.lean#L25)

Lean theorem · axioms `[]` · 3,804 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  (∃ i j b d,
      K i i d ∧
        K b b d ∧
          (∀ (D : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  D K K →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                    K D →
                  ∀ (z : Concise.ClaudeModel.Pt F), D i z → j = z) ∧
            (∀ (D : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                    D K K →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                      K D →
                    ∀ (z : Concise.ClaudeModel.Pt F), D b z → b = z) ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    i j ∧
                ∃ H,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                      K H ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                        K H Eq ∧
                      H i j) ↔
    ∃ d, Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `diagonal_iff`, `match_iff`, `reversal_iff`, `sign_iff`, `single_iff`.

### [fixed_label_without_lift](FibreModels.lean#L40)

Lean theorem · axioms `[]` · 5,551 declarations in closure.

```lean
∃ F x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FieldModel.Separation F ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
          K K ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
            K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
          ∃ i j d,
            K i i d ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    i j ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    i j ∧
                  (∀ (D : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                          D K K →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                            K D →
                          ∀ (z : Concise.ClaudeModel.Pt F), D i z → j = z) ∧
                    (∀ (D : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                            D K K →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                              K D →
                            ∀ (z : Concise.ClaudeModel.Pt F), D d z → d = z) ∧
                      (∀ (D : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop),
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                              K D →
                            ∀ (a b : Concise.ClaudeModel.Pt F), D a b → (K a a d ↔ K b b d)) ∧
                        (¬∃ b,
                              K b b d ∧
                                ∀ (D : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop),
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                                      D K K →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                                        K D →
                                      ∀ (z : Concise.ClaudeModel.Pt F), D b z → b = z) ∧
                          ¬K Concise.ClaudeModel.pe Concise.ClaudeModel.pe d
```

Local dependencies include `antipode_data`, `antipode_unit`, `axis_list`, `cells_growth`, `detect`, `diagonal_iff`, `dual_iff`, `escape`, `escape_site`, `fibre_invariant`, `fresh_scalar`, `grows_iff`, `growth_iff`, `half_iff`, `halves_of_chord`, `label_fixed`, `match_1_1`, `mirror_row`, `mirrors_iff`, `mixed_iff`, `mixed_probe`, `model_growth`, `normalize_chord`, `norms_of_halves`, `opposite_target`, `other_half`, `phase_of_halves`, `pole_test`, `radius_eq`, `ratio_at`, `ratio_injective`, `reversal_iff`, `row_dec`, `scalar_dec`, `selection_iff`, `shift`, `sign_at_unit`, `sign_iff`, `single_iff`, `steps_iff`, `steps_mirrors`, `steps_selection`, `thermal_escape`, `third`, `transverse_edge`, `unbounded_without_cycle`, `unit_quotient`.

### [recorded_match](FibreModels.lean#L68)

Lean theorem · axioms `[]` · 5,098 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
have P :=
  ∃ i j b d,
    K i i d ∧
      K b b d ∧
        (∀
            (D :
              Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex →
                Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                D K K →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                  K D →
                ∀ (z : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex), D i z → j = z) ∧
          (∀
              (D :
                Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex →
                  Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Corresponds
                  D K K →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Crosses
                    K D →
                  ∀ (z : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex), D b z → b = z) ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  i j ∧
              ∃ H,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentralMotion
                    K H ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquaresTo
                      K H Eq ∧
                    H i j;
P ∧
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.VerifiedBit
      K P ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Early
      K P
```

Local dependencies include `diagonal_iff`, `match_iff`, `one_fibre`, `reversal_iff`, `sign_iff`, `single_iff`.


## AngularReadMoments

### [Sampled](AngularReadMoments.lean#L14)

Lean def · axioms `[]` · 35 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → (F → Prop) → ((F → F) → F) → Prop
```

### [separate](AngularReadMoments.lean#L20)

Lean theorem · axioms `[]` · 45 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → ∀ (f g : F → F), L f ≠ L g → ∃ z, S z ∧ f z ≠ g z
```

Local dependencies include `Sampled`.

### [agree](AngularReadMoments.lean#L31)

Lean theorem · axioms `[]` · 52 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → ∀ (f g : F → F), (∀ (z : F), S z → f z = g z) → L f = L g
```

Local dependencies include `Sampled`, `separate`.

### [plus](AngularReadMoments.lean#L38)

Lean theorem · axioms `[]` · 83 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → ∀ (f g : F → F), (L fun z => f z + g z) = L f + L g
```

Local dependencies include `Sampled`.

### [scale](AngularReadMoments.lean#L50)

Lean theorem · axioms `[]` · 83 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → ∀ (a : F) (f : F → F), (L fun z => a * f z) = a * L f
```

Local dependencies include `Sampled`.

### [star](AngularReadMoments.lean#L62)

Lean theorem · axioms `[]` · 46 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → ∀ (f : F → F), (L fun z => (f z)†) = (L f)†
```

Local dependencies include `Sampled`.

### [moments](AngularReadMoments.lean#L73)

Lean theorem · axioms `[]` · 141 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (t : F), (L fun x => t) = t * Concise.ClaudeModel.four) ∧
        (L fun z => z) = 𝟘 ∧ (L fun z => z * z) = 𝟘 ∧ L Concise.ClaudeModel.cu = 𝟘
```

Local dependencies include `Sampled`, `agree`, `plus`, `scale`, `separate`.


## AngularReadQuartic

### [middle](AngularReadQuartic.lean#L13)

Lean theorem · axioms `[]` · 146 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ∀ {k : F},
          (∀ (z : F),
              S z → k * (z * z * (z * z)) + a * Concise.ClaudeModel.cu z + b * (z * z) + c * z + d = 𝟘) →
            c = 𝟘 ∧ b = 𝟘 ∧ a = 𝟘
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`, `star`.


## AngularReadTest

### [isolated](AngularReadTest.lean#L12)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        S x →
          a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x ≠ 𝟘 →
            (∀ (z : F), S z → z ≠ x → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘) →
              ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [product](AngularReadTest.lean#L41)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (z : F),
            S z → z * Concise.ClaudeModel.cu z = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
          ∀ (x : F), S x → ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [inhabited](AngularReadTest.lean#L57)

Lean theorem · axioms `[]` · 142 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → Concise.ClaudeModel.SixPhase.Angular L → ∃ x, S x
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`.

### [relative](AngularReadTest.lean#L66)

Lean theorem · axioms `[]` · 149 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        S x →
          (∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)) →
            ∃ y, S y ∧ y * x† * (y * x†) = -𝟙 ∧ (y * x†)† = -(y * x†)
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`.


## AngularReadAll

### [diagonal](AngularReadAll.lean#L13)

Lean theorem · axioms `[]` · 110 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {y z : F},
  y * y† = 𝟙 →
    z * z * (z * z) = y * y * (y * y) →
      ∀ {v w : F},
        (y = z → v = w) →
          v * (𝟙 + z * y† + z * z * (y† * y†) + Concise.ClaudeModel.cu z * Concise.ClaudeModel.cu y†) =
            w * (𝟙 + z * y† + z * z * (y† * y†) + Concise.ClaudeModel.cu z * Concise.ClaudeModel.cu y†)
```

### [mass](AngularReadAll.lean#L32)

Lean theorem · axioms `[]` · 146 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      ∀ (z : F),
        (L fun y => 𝟙 + z * y† + z * z * (y† * y†) + Concise.ClaudeModel.cu z * Concise.ClaudeModel.cu y†) =
          Concise.ClaudeModel.four
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`, `star`.

### [full](AngularReadAll.lean#L52)

Lean theorem · axioms `[]` · 152 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)) →
          ∀ (z : F), S z ↔ z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `diagonal`, `mass`, `moments`, `plus`, `scale`, `separate`, `star`.

### [interpolate](AngularReadAll.lean#L67)

Lean theorem · axioms `[]` · 150 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)) →
          ∀ (f : F → F),
            ∃ a b c d, ∀ (z : F), S z → f z = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z
```

Local dependencies include `Sampled`, `agree`, `diagonal`, `mass`, `moments`, `plus`, `scale`, `separate`, `star`.


## AngularReadLogic

### [relation](AngularReadLogic.lean#L13)

Lean theorem · axioms `[]` · 154 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)) →
          ∀ (R : F → F → Prop),
            (∀ (y : F), S y → ∃ v, ∀ (w : F), R y w ↔ w = v) →
              ∃ a b c d, ∀ (z : F), S z → R z (a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `agree`, `diagonal`, `mass`, `moments`, `plus`, `scale`, `separate`, `star`.

### [predicates](AngularReadLogic.lean#L63)

Lean theorem · axioms `[]` · 155 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)) →
          ∀ (P : F → Prop),
            (∀ (z : F), S z → P z ∨ ¬P z) →
              ∃ a b c d,
                ∀ (z : F),
                  S z →
                    (P z → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) ∧
                      (¬P z → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘)
```

Local dependencies include `Sampled`, `agree`, `diagonal`, `mass`, `moments`, `plus`, `relation`, `scale`, `separate`, `star`.


## AngularReadAdjoint

### [adjoint_common](AngularReadAdjoint.lean#L13)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
          ∀ (x : F), S x → ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [adjoint_iff_product](AngularReadAdjoint.lean#L31)

Lean theorem · axioms `[]` · 157 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) ↔
          ∃ a b c d,
            ∀ (z : F),
              S z → z * Concise.ClaudeModel.cu z = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `diagonal`, `inhabited`, `interpolate`, `mass`, `middle`, `moments`, `plus`, `product`, `scale`, `separate`, `star`.

### [adjoint_iff_single](AngularReadAdjoint.lean#L41)

Lean theorem · axioms `[]` · 161 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) ↔
          ∃ x,
            S x ∧
              ∃ a b c d,
                a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x = 𝟙 ∧
                  ∀ (z : F), S z → z ≠ x → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘)
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `diagonal`, `inhabited`, `interpolate`, `isolated`, `mass`, `middle`, `moments`, `plus`, `predicates`, `relation`, `scale`, `separate`, `star`.

### [adjoint_iff_all](AngularReadAdjoint.lean#L55)

Lean theorem · axioms `[]` · 157 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) ↔
          ∀ (f : F → F),
            ∃ a b c d, ∀ (z : F), S z → f z = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `diagonal`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [adjoint_iff_logic](AngularReadAdjoint.lean#L62)

Lean theorem · axioms `[]` · 162 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) ↔
          ∀ (P : F → Prop),
            (∀ (z : F), S z → P z ∨ ¬P z) →
              ∃ a b c d,
                ∀ (z : F),
                  S z →
                    (P z → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) ∧
                      (¬P z → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘))
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_single`, `agree`, `diagonal`, `inhabited`, `interpolate`, `isolated`, `mass`, `middle`, `moments`, `plus`, `predicates`, `relation`, `scale`, `separate`, `star`.


## AngularReadPair

### [skew_sample](AngularReadPair.lean#L15)

Lean theorem · axioms `[]` · 165 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ∃ z,
          S z ∧
            z + -z† ≠ 𝟘 ∧
              (z + -z†)† = -(z + -z†) ∧
                (∀ (v : Concise.ClaudeModel.Pt F) (t : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (z + -z†) v) t =
                      Concise.ClaudeModel.CycleForms.act (z + -z†)
                        (Concise.ClaudeModel.CycleForms.boost v t)) ∧
                  ∀ (v w : Concise.ClaudeModel.Pt F) (t : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (z + -z†) v)
                        (Concise.ClaudeModel.CycleForms.boost w t) =
                      Concise.ClaudeModel.CycleForms.boost v
                        (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (z + -z†) w) t)
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`.

### [paired](AngularReadPair.lean#L33)

Lean theorem · axioms `[]` · 211 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
          S x →
            ∃ y,
              S y ∧
                have i := y * x†;
                i * i = -𝟙 ∧
                  i† = -i ∧
                    i * x = y ∧
                      i * y = -x ∧
                        i * -x = -y ∧
                          i * -y = x ∧
                            (∀ (z : F), S z ↔ z = x ∨ z = y ∨ z = -x ∨ z = -y) ∧
                              (∀ (v : Concise.ClaudeModel.Pt F) (t w : Concise.ClaudeModel.P3 F),
                                  Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.boost v t) w =
                                      Concise.ClaudeModel.hh t (Concise.ClaudeModel.CycleForms.boost v w) ∧
                                    Concise.ClaudeModel.hh
                                          (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm i v)
                                            t)
                                          w =
                                        -Concise.ClaudeModel.hh t
                                            (Concise.ClaudeModel.CycleForms.compact
                                              (Concise.ClaudeModel.sm i v) w) ∧
                                      Concise.ClaudeModel.CycleForms.hhMinus
                                            (Concise.ClaudeModel.CycleForms.boost v t) w =
                                          -Concise.ClaudeModel.CycleForms.hhMinus t
                                              (Concise.ClaudeModel.CycleForms.boost v w) ∧
                                        Concise.ClaudeModel.CycleForms.hhMinus
                                            (Concise.ClaudeModel.CycleForms.compact
                                              (Concise.ClaudeModel.sm i v) t)
                                            w =
                                          Concise.ClaudeModel.CycleForms.hhMinus t
                                            (Concise.ClaudeModel.CycleForms.compact
                                              (Concise.ClaudeModel.sm i v) w)) ∧
                                (∀ (v : Concise.ClaudeModel.Pt F) (t : Concise.ClaudeModel.P3 F),
                                    Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm i v) t =
                                      Concise.ClaudeModel.CycleForms.act i
                                        (Concise.ClaudeModel.CycleForms.boost v t)) ∧
                                  (∀ (v w : Concise.ClaudeModel.Pt F) (t : Concise.ClaudeModel.P3 F),
                                      Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm i v)
                                          (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm i w)
                                            t) =
                                        Concise.ClaudeModel.CycleForms.act (-𝟙)
                                          (Concise.ClaudeModel.CycleForms.boost v
                                            (Concise.ClaudeModel.CycleForms.boost w t))) ∧
                                    Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm i) ∧
                                      ∀ (v w : Concise.ClaudeModel.Pt F),
                                        Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm i v)
                                              (Concise.ClaudeModel.sm i w) =
                                            Concise.FieldModel.compactPoint v w ∧
                                          Concise.FieldModel.chartInv
                                              (Concise.ClaudeModel.CycleForms.kkMinus
                                                (Concise.ClaudeModel.up (Concise.ClaudeModel.sm i v))
                                                (Concise.ClaudeModel.up (Concise.ClaudeModel.sm i w))) =
                                            Concise.FieldModel.chartInv
                                              (Concise.ClaudeModel.CycleForms.kkMinus
                                                (Concise.ClaudeModel.up v) (Concise.ClaudeModel.up w))
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `diagonal`, `full`, `mass`, `middle`, `moments`, `plus`, `relative`, `scale`, `separate`, `star`.

### [writable_iff](AngularReadPair.lean#L67)

Lean theorem · axioms `[]` · 205 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ S L,
      Concise.FieldModel.AngularRead.Sampled S L ∧
        Concise.ClaudeModel.SixPhase.Angular L ∧
          (∀ (z : F), S z → z * z† = 𝟙) ∧
            ∃ x,
              S x ∧
                ∃ a b c d,
                  a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x = 𝟙 ∧
                    ∀ (z : F), S z → z ≠ x → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘) ↔
    ∃ d, Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_single`, `agree`, `diagonal`, `inhabited`, `interpolate`, `isolated`, `mass`, `middle`, `moments`, `plus`, `predicates`, `relation`, `relative`, `scale`, `separate`, `star`.


## AngularReadCases

### [constructed_reading](AngularReadCases.lean#L13)

Lean theorem · axioms `[]` · 1,109 declarations in closure.

```lean
∃ S L,
  Concise.FieldModel.AngularRead.Sampled S L ∧
    Concise.ClaudeModel.SixPhase.Angular L ∧
      (∀ (z : Concise.FieldModel.Euclid.Complex), S z → z * z† = 𝟙) ∧
        ∀ (P : Concise.FieldModel.Euclid.Complex → Prop),
          (∀ (z : Concise.FieldModel.Euclid.Complex), S z → P z ∨ ¬P z) →
            ∃ a b c d,
              ∀ (z : Concise.FieldModel.Euclid.Complex),
                S z →
                  (P z → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) ∧
                    (¬P z → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘)
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_logic`, `adjoint_iff_single`, `agree`, `diagonal`, `inhabited`, `interpolate`, `isolated`, `mass`, `middle`, `moments`, `plus`, `predicates`, `relation`, `relative`, `scale`, `separate`, `star`, `writable_iff`.

### [real_excluded](AngularReadCases.lean#L25)

Lean theorem · axioms `[]` · 166 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  (∀ (z : F), z† = z) →
    Concise.FieldModel.AngularRead.Sampled S L →
      (∀ (z : F), S z → z * z† = 𝟙) → ¬Concise.ClaudeModel.SixPhase.Angular L
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`, `skew_sample`.

### [six_obstruction](AngularReadCases.lean#L33)

Lean theorem · axioms `[]` · 5,129 declarations in closure.

```lean
∃ D x S L,
  Concise.FieldModel.Separation D ∧
    Concise.FieldModel.AngularRead.Sampled S L ∧
      Concise.ClaudeModel.SixPhase.Angular L ∧
        (∀ (t : D), S t → t * t† = 𝟙) ∧
          (∃ z, S z ∧ z + -z† ≠ 𝟘 ∧ (z + -z†)† = -(z + -z†)) ∧
            (¬∃ a b c d, ∀ (z : D), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) ∧
              ¬∃ x_1,
                  S x_1 ∧
                    ∃ a b c d,
                      a + b * x_1 + c * (x_1 * x_1) + d * Concise.ClaudeModel.cu x_1 = 𝟙 ∧
                        ∀ (z : D), S z → z ≠ x_1 → a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_single`, `agree`, `diagonal`, `inhabited`, `interpolate`, `isolated`, `mass`, `middle`, `moments`, `plus`, `predicates`, `relation`, `relative`, `scale`, `separate`, `skew_sample`, `star`.


## AngularPairMoment

### [pair_moment](AngularPairMoment.lean#L12)

Lean theorem · axioms `[]` · 146 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ∀ (a b c d r s t v : F),
          (L fun z =>
              (a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) *
                (r + s * z† + t * (z† * z†) + v * Concise.ClaudeModel.cu z†)) =
            (a * r + b * s + c * t + d * v) * Concise.ClaudeModel.four
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`, `star`.

### [pair_coefficients](AngularPairMoment.lean#L48)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (z : F),
            S z →
              a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘 ∨
                a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) →
          a * a† + b * b† + c * c† + d * d† = a ∧ a * d + b * c + c * b + d * a = d
```

Local dependencies include `Sampled`, `agree`, `moments`, `pair_moment`, `plus`, `scale`, `separate`, `star`.


## AngularPairBit

### [pair_unit_peak](AngularPairBit.lean#L13)

Lean theorem · axioms `[]` · 121 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y : F},
  x * x† = 𝟙 → y * y† = 𝟙 → (𝟙 + x) * (𝟙 + y) = Concise.ClaudeModel.four → y = 𝟙
```

### [pair_zero_coeff](AngularPairBit.lean#L32)

Lean theorem · axioms `[]` · 117 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b c d x : F},
  x * x† = 𝟙 →
    a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x = 𝟘 →
      a + b * -x + c * (-x * -x) + d * Concise.ClaudeModel.cu (-x) = 𝟘 → c * (x * x) = -a ∧ b = -(d * (x * x))
```

### [pair_peak_scale](AngularPairBit.lean#L53)

Lean theorem · axioms `[]` · 120 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b c d x : F},
  x * x† = 𝟙 →
    c * (x * x) = -a →
      b = -(d * (x * x)) →
        d ≠ 𝟘 →
          a * a† + b * b† + c * c† + d * d† = a →
            a * d + b * c + c * b + d * a = d →
              Concise.ClaudeModel.four * a = 𝟙 ∧
                Concise.ClaudeModel.four * b * (Concise.ClaudeModel.four * b)† = 𝟙 ∧
                  Concise.ClaudeModel.four * c * (Concise.ClaudeModel.four * c)† = 𝟙 ∧ b * c = a * d
```

### [pair_bit_zero](AngularPairBit.lean#L97)

Lean theorem · axioms `[]` · 155 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (z : F),
            S z →
              a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘 ∨
                a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) →
          S x →
            S y →
              a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x = 𝟘 →
                a + b * -x + c * (-x * -x) + d * Concise.ClaudeModel.cu (-x) = 𝟘 →
                  a + b * y + c * (y * y) + d * Concise.ClaudeModel.cu y = 𝟙 →
                    ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `isolated`, `middle`, `moments`, `pair_coefficients`, `pair_moment`, `pair_peak_scale`, `pair_unit_peak`, `pair_zero_coeff`, `plus`, `scale`, `separate`, `star`.

### [pair_bit](AngularPairBit.lean#L162)

Lean theorem · axioms `[]` · 156 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (z : F),
            S z →
              a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘 ∨
                a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) →
          S x →
            S y →
              a + b * -x + c * (-x * -x) + d * Concise.ClaudeModel.cu (-x) =
                  a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x →
                a + b * y + c * (y * y) + d * Concise.ClaudeModel.cu y ≠
                    a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x →
                  ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `isolated`, `middle`, `moments`, `pair_bit_zero`, `pair_coefficients`, `pair_moment`, `pair_peak_scale`, `pair_unit_peak`, `pair_zero_coeff`, `plus`, `scale`, `separate`, `star`.


## AngularSpread

### [projectionSquare](AngularSpread.lean#L13)

Lean def · axioms `[]` · 35 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F
```

### [projection_expand](AngularSpread.lean#L15)

Lean theorem · axioms `[]` · 93 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x z : F},
  x * x† = 𝟙 →
    z * z† = 𝟙 →
      Concise.FieldModel.AngularRead.projectionSquare x z =
        Concise.ClaudeModel.two + (x * x)† * (z * z) + x * x * (z * z)†
```

Local dependencies include `projectionSquare`.

### [projection_axis](AngularSpread.lean#L22)

Lean theorem · axioms `[]` · 99 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x z : F},
  x * x† = 𝟙 →
    z * z† = 𝟙 →
      Concise.FieldModel.AngularRead.projectionSquare x z = (𝟙 + x * x * (z * z)†) * (𝟙 + x * x * (z * z)†)†
```

Local dependencies include `projectionSquare`, `projection_expand`.

### [projection_diag](AngularSpread.lean#L31)

Lean theorem · axioms `[]` · 80 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x : F},
  x * x† = 𝟙 → Concise.FieldModel.AngularRead.projectionSquare x x = Concise.ClaudeModel.four
```

Local dependencies include `projectionSquare`.

### [projection_mass](AngularSpread.lean#L36)

Lean theorem · axioms `[]` · 148 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        S x →
          (L fun z => Concise.FieldModel.AngularRead.projectionSquare x z) =
            Concise.ClaudeModel.two * Concise.ClaudeModel.four
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `projectionSquare`, `projection_expand`, `scale`, `separate`, `star`.

### [projection_error](AngularSpread.lean#L46)

Lean theorem · axioms `[]` · 103 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x z : F},
  x * x† = 𝟙 →
    z * z† = 𝟙 →
      Concise.FieldModel.AngularRead.projectionSquare x z *
            Concise.FieldModel.AngularRead.projectionSquare z x +
          Concise.ClaudeModel.two =
        Concise.ClaudeModel.four * Concise.FieldModel.AngularRead.projectionSquare x z +
          ((x * x * (x * x))† * (z * z * (z * z)) + x * x * (x * x) * (z * z * (z * z))†)
```

Local dependencies include `projectionSquare`, `projection_expand`.

### [projection_fourth](AngularSpread.lean#L64)

Lean theorem · axioms `[]` · 151 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (x : F),
            S x →
              (L fun z =>
                  Concise.FieldModel.AngularRead.projectionSquare x z *
                    Concise.FieldModel.AngularRead.projectionSquare z x) =
                Concise.FieldModel.AngularRead.projectionSquare x x *
                  L fun z => Concise.FieldModel.AngularRead.projectionSquare x z) →
          ∀ (x : F), S x → ∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `projectionSquare`, `projection_diag`, `projection_error`, `projection_expand`, `scale`, `separate`, `star`.

### [projection_collapse](AngularSpread.lean#L107)

Lean theorem · axioms `[]` · 94 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x z : F},
  x * x† = 𝟙 →
    z * z† = 𝟙 →
      z * z * (z * z) = x * x * (x * x) →
        Concise.FieldModel.AngularRead.projectionSquare x z =
          Concise.ClaudeModel.two + Concise.ClaudeModel.two * ((x * x)† * (z * z))
```

Local dependencies include `projectionSquare`, `projection_expand`.

### [projection_reproduce](AngularSpread.lean#L123)

Lean theorem · axioms `[]` · 150 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (x : F), S x → ∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)) →
          ∀ (x : F),
            S x →
              ∀ (y : F),
                S y →
                  (L fun z =>
                      Concise.FieldModel.AngularRead.projectionSquare x z *
                        Concise.FieldModel.AngularRead.projectionSquare z y) =
                    Concise.FieldModel.AngularRead.projectionSquare x y *
                      L fun z => Concise.FieldModel.AngularRead.projectionSquare x z
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `projectionSquare`, `projection_collapse`, `projection_expand`, `projection_mass`, `scale`, `separate`, `star`.

### [projection_iff](AngularSpread.lean#L147)

Lean theorem · axioms `[]` · 158 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∀ (x : F),
            S x →
              (L fun z =>
                  Concise.FieldModel.AngularRead.projectionSquare x z *
                    Concise.FieldModel.AngularRead.projectionSquare z x) =
                Concise.FieldModel.AngularRead.projectionSquare x x *
                  L fun z => Concise.FieldModel.AngularRead.projectionSquare x z) ↔
          ∀ (x : F), S x → ∀ (y : F), S y → y * y * (y * y) = x * x * (x * x))
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `projectionSquare`, `projection_collapse`, `projection_diag`, `projection_error`, `projection_expand`, `projection_fourth`, `projection_mass`, `projection_reproduce`, `scale`, `separate`, `star`.

### [projection_return_iff](AngularSpread.lean#L155)

Lean theorem · axioms `[]` · 158 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∀ (x : F),
            S x →
              (L fun z =>
                  Concise.FieldModel.AngularRead.projectionSquare x z *
                    Concise.FieldModel.AngularRead.projectionSquare z x) =
                Concise.FieldModel.AngularRead.projectionSquare x x *
                  L fun z => Concise.FieldModel.AngularRead.projectionSquare x z) ↔
          ∀ (x : F),
            S x →
              ∀ (y : F),
                S y →
                  (L fun z =>
                      Concise.FieldModel.AngularRead.projectionSquare x z *
                        Concise.FieldModel.AngularRead.projectionSquare z y) =
                    Concise.FieldModel.AngularRead.projectionSquare x y *
                      L fun z => Concise.FieldModel.AngularRead.projectionSquare x z)
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `projectionSquare`, `projection_collapse`, `projection_diag`, `projection_error`, `projection_expand`, `projection_fourth`, `projection_mass`, `projection_reproduce`, `scale`, `separate`, `star`.


## AngularMetric

### [axial_factor](AngularMetric.lean#L17)

Lean theorem · axioms `[]` · 2,238 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a b : F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NearForm
    Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po (a, 𝟘) (b, 𝟘)
    (𝟙 + a * b†, 𝟘)
```

### [axial_readings](AngularMetric.lean#L24)

Lean theorem · axioms `[]` · 2,244 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y : F},
  x * x† = 𝟙 →
    y * y† = 𝟙 →
      ∀ {v : F},
        (𝟙 + x * y†) * (𝟙 + y * x†) = v * Concise.ClaudeModel.four →
          (∀ (r : Concise.ClaudeModel.Pt F),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  (x, 𝟘) (y, 𝟘) r ↔
                r = (v, 𝟘)) ∧
            ∀ (r : Concise.ClaudeModel.Pt F),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowQuadrance
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  (x, 𝟘) (y, 𝟘) r ↔
                r = (𝟙 + -v, 𝟘)
```

Local dependencies include `axial_factor`.

### [axial_projective](AngularMetric.lean#L61)

Lean theorem · axioms `[]` · 2,252 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y : F},
  x * x† = 𝟙 →
    y * y† = 𝟙 →
      have v :=
        Concise.FieldModel.AngularRead.projectionSquare x y *
          Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.four;
      (∀ (r : Concise.ClaudeModel.Pt F),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
              (x * x, 𝟘) (y * y, 𝟘) r ↔
            r = (v, 𝟘)) ∧
        ∀ (r : Concise.ClaudeModel.Pt F),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowQuadrance
              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
              (x * x, 𝟘) (y * y, 𝟘) r ↔
            r = (𝟙 + -v, 𝟘)
```

Local dependencies include `axial_factor`, `axial_readings`, `projectionSquare`, `projection_axis`, `projection_expand`.

### [spread_graph](AngularMetric.lean#L75)

Lean theorem · axioms `[]` · 2,253 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y : F},
  x * x† = 𝟙 →
    y * y† = 𝟙 →
      ∀ (v : F),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
            Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
            (x * x, 𝟘) (y * y, 𝟘) (v, 𝟘) ↔
          Concise.FieldModel.AngularRead.projectionSquare x y = Concise.ClaudeModel.four * v
```

Local dependencies include `axial_factor`, `axial_projective`, `axial_readings`, `projectionSquare`, `projection_axis`, `projection_expand`.


## AngularRowReturn

### [row_compose](AngularRowReturn.lean#L17)

Lean theorem · axioms `[]` · 2,258 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x y : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    (∀ (z : F), S z → z * z† = 𝟙) →
      ∀ {T : F → F → F},
        (∀ (x : F),
            S x →
              ∀ (y : F),
                S y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                    Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                    (x * x, 𝟘) (y * y, 𝟘) (T x y, 𝟘)) →
          S x →
            S y →
              (((L fun z => T x z * T z y) = T x y * L fun z => T x z) ↔
                (L fun z =>
                    Concise.FieldModel.AngularRead.projectionSquare x z *
                      Concise.FieldModel.AngularRead.projectionSquare z y) =
                  Concise.FieldModel.AngularRead.projectionSquare x y *
                    L fun z => Concise.FieldModel.AngularRead.projectionSquare x z)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `projectionSquare`, `projection_axis`, `projection_expand`, `scale`, `separate`, `spread_graph`.

### [all_fourth_iff](AngularRowReturn.lean#L40)

Lean theorem · axioms `[]` · 157 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∀ (x : F), S x → ∀ (y : F), S y → y * y * (y * y) = x * x * (x * x)) ↔
          ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `diagonal`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [row_diagonal_iff](AngularRowReturn.lean#L47)

Lean theorem · axioms `[]` · 2,284 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∃ T,
            (∀ (x : F),
                S x →
                  ∀ (y : F),
                    S y →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                        Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                        Concise.ClaudeModel.po (x * x, 𝟘) (y * y, 𝟘) (T x y, 𝟘)) ∧
              ∀ (x : F), S x → (L fun z => T x z * T z x) = T x x * L fun z => T x z) ↔
          ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `all_fourth_iff`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `plus`, `projectionSquare`, `projection_axis`, `projection_collapse`, `projection_diag`, `projection_error`, `projection_expand`, `projection_fourth`, `projection_iff`, `projection_mass`, `projection_reproduce`, `row_compose`, `scale`, `separate`, `spread_graph`, `star`.


## AngularRetain

### [fourth_relation](AngularRetain.lean#L14)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ∀ {k : F},
          k ≠ 𝟘 →
            (∀ (z : F),
                S z → k * (z * z * (z * z)) + a * Concise.ClaudeModel.cu z + b * (z * z) + c * z + d = 𝟘) →
              ∀ (x : F), S x → ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [retained_coordinate](AngularRetain.lean#L27)

Lean theorem · axioms `[]` · 148 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ∀ {f : F → F},
          (∀ (z : F), S z → f z = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
            (∀ (z : F), S z → (f z)† = f z) →
              (∃ x y, S x ∧ S y ∧ f x ≠ f y) →
                (∃ r s t v,
                    ∀ (z : F), S z → z * f z = r + s * z + t * (z * z) + v * Concise.ClaudeModel.cu z) →
                  ∀ (x : F), S x → ∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)
```

Local dependencies include `Sampled`, `agree`, `fourth_relation`, `middle`, `moments`, `plus`, `scale`, `separate`, `star`.

### [split_iff_adjoint](AngularRetain.lean#L65)

Lean theorem · axioms `[]` · 169 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ∀ (P : F → Prop),
          (∀ (z : F), S z → P z ∨ ¬P z) →
            (∃ x, S x ∧ P x) →
              (∃ y, S y ∧ ¬P y) →
                ((∃ a b c d r s t v,
                    ∀ (z : F),
                      S z →
                        (P z →
                            a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙 ∧
                              r + s * z + t * (z * z) + v * Concise.ClaudeModel.cu z = z) ∧
                          (¬P z →
                            a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘 ∧
                              r + s * z + t * (z * z) + v * Concise.ClaudeModel.cu z = 𝟘)) ↔
                  ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_all`, `adjoint_iff_logic`, `adjoint_iff_single`, `agree`, `all_fourth_iff`, `diagonal`, `fourth_relation`, `inhabited`, `interpolate`, `isolated`, `mass`, `match_1_1`, `match_1_1`, `middle`, `moments`, `plus`, `predicates`, `relation`, `retained_coordinate`, `scale`, `separate`, `star`.

### [opposite_bit_iff](AngularRetain.lean#L107)

Lean theorem · axioms `[]` · 172 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        ((∃ a b c d,
            (∀ (z : F),
                S z →
                  a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟘 ∨
                    a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z = 𝟙) ∧
              ∃ x y,
                S x ∧
                  S y ∧
                    a + b * -x + c * (-x * -x) + d * Concise.ClaudeModel.cu (-x) =
                        a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x ∧
                      a + b * y + c * (y * y) + d * Concise.ClaudeModel.cu y ≠
                        a + b * x + c * (x * x) + d * Concise.ClaudeModel.cu x) ↔
          ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `agree`, `all_fourth_iff`, `diagonal`, `full`, `inhabited`, `interpolate`, `isolated`, `mass`, `match_1_1`, `middle`, `moments`, `pair_bit`, `pair_bit_zero`, `pair_coefficients`, `pair_moment`, `pair_peak_scale`, `pair_unit_peak`, `pair_zero_coeff`, `plus`, `predicates`, `relation`, `scale`, `separate`, `star`.


## AngularProbes

### [reversed_axis](AngularProbes.lean#L13)

Lean theorem · axioms `[]` · 75 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x z : F),
  Concise.FieldModel.compactPoint (x, 𝟘) (z, 𝟘) = (Concise.ClaudeModel.cu (𝟙 + x * z†), 𝟘)
```

### [square_constant](AngularProbes.lean#L24)

Lean theorem · axioms `[]` · 146 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      ∀ {k : F},
        (∀ (z : F), S z → k * (z† * z†) = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) → a = 𝟘
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`, `star`.

### [reverse_cube](AngularProbes.lean#L41)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        (∀ (z : F),
            S z →
              Concise.ClaudeModel.six * (x * x) * (z† * z†) =
                a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
          ∀ (z : F),
            S z → Concise.ClaudeModel.six * Concise.ClaudeModel.cu (x * z†) = x * (b + c * z + d * (z * z))
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `scale`, `separate`, `square_constant`, `star`.

### [opposite_probes](AngularProbes.lean#L55)

Lean theorem · axioms `[]` · 148 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        x ≠ 𝟘 →
          (∃ a b c d,
              ∀ (z : F),
                S z →
                  Concise.ClaudeModel.cu (𝟙 + x * z†) =
                    a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
            (∃ a b c d,
                ∀ (z : F),
                  S z →
                    Concise.ClaudeModel.cu (𝟙 + -x * z†) =
                      a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z) →
              ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z
```

Local dependencies include `Sampled`, `agree`, `moments`, `plus`, `reverse_cube`, `scale`, `separate`, `square_constant`, `star`.

### [probe_read](AngularProbes.lean#L87)

Lean theorem · axioms `[]` · 80 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} (x : F),
  (∃ a b c d,
      ∀ (z : F),
        S z →
          Concise.FieldModel.compactPoint (x, 𝟘) (z, 𝟘) =
            (a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z, 𝟘)) ↔
    ∃ a b c d,
      ∀ (z : F),
        S z → Concise.ClaudeModel.cu (𝟙 + x * z†) = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z
```

Local dependencies include `reversed_axis`.

### [probes_iff](AngularProbes.lean#L100)

Lean theorem · axioms `[]` · 172 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        x ≠ 𝟘 →
          ((∀ (v : F),
              v = x ∨ v = -x →
                ∃ a b c d,
                  ∀ (z : F),
                    S z →
                      Concise.FieldModel.compactPoint (v, 𝟘) (z, 𝟘) =
                        (a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z, 𝟘)) ↔
            ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_all`, `agree`, `diagonal`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `opposite_probes`, `plus`, `probe_read`, `reverse_cube`, `reversed_axis`, `scale`, `separate`, `square_constant`, `star`.

### [probe_iff](AngularProbes.lean#L114)

Lean theorem · axioms `[]` · 174 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        x ≠ 𝟘 →
          (∀ (z : F), S z → S (-z)) →
            ((∃ a b c d,
                ∀ (z : F),
                  S z →
                    Concise.FieldModel.compactPoint (x, 𝟘) (z, 𝟘) =
                      (a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z, 𝟘)) ↔
              ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_all`, `agree`, `diagonal`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `opposite_probes`, `plus`, `probe_read`, `probes_iff`, `reverse_cube`, `reversed_axis`, `scale`, `separate`, `square_constant`, `star`.


## AngularProbesForward

### [forward_column](AngularProbesForward.lean#L13)

Lean theorem · axioms `[]` · 94 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F),
  ∃ a b c d,
    ∀ (z : F),
      (Concise.FieldModel.compactPoint (z, 𝟘) v).fst = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z
```

### [forward_sum](AngularProbesForward.lean#L21)

Lean theorem · axioms `[]` · 97 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (r s t u : Concise.ClaudeModel.Pt F) (a b c d : F),
  ∃ A B C D,
    ∀ (z : F),
      a * (Concise.FieldModel.compactPoint (z, 𝟘) r).fst +
              b * (Concise.FieldModel.compactPoint (z, 𝟘) s).fst +
            c * (Concise.FieldModel.compactPoint (z, 𝟘) t).fst +
          d * (Concise.FieldModel.compactPoint (z, 𝟘) u).fst =
        A + B * z + C * (z * z) + D * Concise.ClaudeModel.cu z
```

Local dependencies include `forward_column`.

### [forward_differences](AngularProbesForward.lean#L39)

Lean theorem · axioms `[]` · 117 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (z : F),
  have k := fun v => (Concise.FieldModel.compactPoint (z, 𝟘) (v, 𝟘)).fst;
  have n := Concise.ClaudeModel.three * Concise.ClaudeModel.six;
  n * z =
      Concise.ClaudeModel.six * k 𝟙 + -(Concise.ClaudeModel.two * k (-𝟙)) + -k Concise.ClaudeModel.two +
        -(Concise.ClaudeModel.three * k 𝟘) ∧
    n * (z * z) =
        Concise.ClaudeModel.three * k 𝟙 + Concise.ClaudeModel.three * k (-𝟙) +
          -(Concise.ClaudeModel.six * k 𝟘) ∧
      n * Concise.ClaudeModel.cu z =
        Concise.ClaudeModel.three * k Concise.ClaudeModel.two + -(Concise.ClaudeModel.nine * k 𝟙) +
            -(Concise.ClaudeModel.three * k (-𝟙)) +
          Concise.ClaudeModel.nine * k 𝟘
```

### [forward_span](AngularProbesForward.lean#L56)

Lean theorem · axioms `[]` · 142 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a b c d : F),
  ∃ A B C D,
    ∀ (z : F),
      a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z =
        A * (Concise.FieldModel.compactPoint (z, 𝟘) (𝟘, 𝟘)).fst +
              B * (Concise.FieldModel.compactPoint (z, 𝟘) (𝟙, 𝟘)).fst +
            C * (Concise.FieldModel.compactPoint (z, 𝟘) (-𝟙, 𝟘)).fst +
          D * (Concise.FieldModel.compactPoint (z, 𝟘) (Concise.ClaudeModel.two, 𝟘)).fst
```

Local dependencies include `forward_differences`.

### [columns_iff](AngularProbesForward.lean#L88)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} (v : F),
  (∃ a b c d,
      ∀ (z : F),
        S z →
          Concise.FieldModel.compactPoint (v, 𝟘) (z, 𝟘) =
            (a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z, 𝟘)) ↔
    ∃ A B C D,
      ∀ (z : F),
        S z →
          Concise.FieldModel.compactPoint (v, 𝟘) (z, 𝟘) =
            (A * (Concise.FieldModel.compactPoint (z, 𝟘) (𝟘, 𝟘)).fst +
                    B * (Concise.FieldModel.compactPoint (z, 𝟘) (𝟙, 𝟘)).fst +
                  C * (Concise.FieldModel.compactPoint (z, 𝟘) (-𝟙, 𝟘)).fst +
                D * (Concise.FieldModel.compactPoint (z, 𝟘) (Concise.ClaudeModel.two, 𝟘)).fst,
              𝟘)
```

Local dependencies include `forward_column`, `forward_differences`, `forward_span`, `forward_sum`.

### [forward_iff](AngularProbesForward.lean#L105)

Lean theorem · axioms `[]` · 181 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        x ≠ 𝟘 →
          ((∀ (v : F),
              v = x ∨ v = -x →
                ∃ A B C D,
                  ∀ (z : F),
                    S z →
                      Concise.FieldModel.compactPoint (v, 𝟘) (z, 𝟘) =
                        (A * (Concise.FieldModel.compactPoint (z, 𝟘) (𝟘, 𝟘)).fst +
                                B * (Concise.FieldModel.compactPoint (z, 𝟘) (𝟙, 𝟘)).fst +
                              C * (Concise.FieldModel.compactPoint (z, 𝟘) (-𝟙, 𝟘)).fst +
                            D * (Concise.FieldModel.compactPoint (z, 𝟘) (Concise.ClaudeModel.two, 𝟘)).fst,
                          𝟘)) ↔
            ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_all`, `agree`, `columns_iff`, `diagonal`, `forward_column`, `forward_differences`, `forward_span`, `forward_sum`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `opposite_probes`, `plus`, `probe_read`, `probes_iff`, `reverse_cube`, `reversed_axis`, `scale`, `separate`, `square_constant`, `star`.

### [free_columns_iff](AngularProbesForward.lean#L118)

Lean theorem · axioms `[]` · 182 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        x ≠ 𝟘 →
          ((∃ r s t w,
              ∀ (v : F),
                v = x ∨ v = -x →
                  ∃ A B C D,
                    ∀ (z : F),
                      S z →
                        Concise.FieldModel.compactPoint (v, 𝟘) (z, 𝟘) =
                          (A * (Concise.FieldModel.compactPoint (z, 𝟘) r).fst +
                                  B * (Concise.FieldModel.compactPoint (z, 𝟘) s).fst +
                                C * (Concise.FieldModel.compactPoint (z, 𝟘) t).fst +
                              D * (Concise.FieldModel.compactPoint (z, 𝟘) w).fst,
                            𝟘)) ↔
            ∃ a b c d, ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z)
```

Local dependencies include `Sampled`, `adjoint_common`, `adjoint_iff_all`, `agree`, `columns_iff`, `diagonal`, `forward_column`, `forward_differences`, `forward_iff`, `forward_span`, `forward_sum`, `inhabited`, `interpolate`, `mass`, `match_1_1`, `middle`, `moments`, `opposite_probes`, `plus`, `probe_read`, `probes_iff`, `reverse_cube`, `reversed_axis`, `scale`, `separate`, `square_constant`, `star`.


## AngularSupport

### [enlarge](AngularSupport.lean#L13)

Lean theorem · axioms `[]` · 36 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {R : F → Prop},
  Concise.FieldModel.AngularRead.Sampled S L →
    (∀ (z : F), S z → R z) → Concise.FieldModel.AngularRead.Sampled R L
```

Local dependencies include `Sampled`.

### [live_support](AngularSupport.lean#L20)

Lean theorem · axioms `[]` · 107 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (∀ (f : F → F), (A fun v => f (U v)) = 𝟘) ∨
        ∃ S M,
          Concise.FieldModel.AngularRead.Sampled S M ∧
            (∀ (f : F → F), M f = A fun v => f (U v)) ∧
              ∀ (g : F → F), ∃ a, (M fun z => g z * (g z)†) = a * a† ∧ (a = 𝟘 → ∀ (z : F), S z → g z = 𝟘)
```

Local dependencies include `Sampled`, `enlarge`.

### [positive_sample](AngularSupport.lean#L98)

Lean theorem · axioms `[]` · 124 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        ∃ S M,
          Concise.FieldModel.AngularRead.Sampled S M ∧
            Concise.ClaudeModel.SixPhase.Angular M ∧
              (∀ (f : F → F), M f = A fun v => f (U v)) ∧
                ∀ (g : F → F), (M fun z => g z * (g z)†) = 𝟘 → ∀ (z : F), S z → g z = 𝟘
```

Local dependencies include `Sampled`, `enlarge`, `live_support`.


## AngularUnit

### [linear_mixed](AngularUnit.lean#L13)

Lean theorem · axioms `[]` · 141 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      ∀ (B v : F),
        (L fun z => z† * Concise.ClaudeModel.cu (B + z * v)) =
          Concise.ClaudeModel.four * (Concise.ClaudeModel.three * (B * B * v))
```

Local dependencies include `Sampled`, `agree`, `plus`, `scale`, `separate`.

### [quadratic_mixed](AngularUnit.lean#L32)

Lean theorem · axioms `[]` · 141 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      ∀ (B v : F),
        (L fun z => z† * z† * Concise.ClaudeModel.cu (B + z * v)) =
          Concise.ClaudeModel.four * (Concise.ClaudeModel.three * (B * (v * v)))
```

Local dependencies include `Sampled`, `agree`, `plus`, `scale`, `separate`.

### [norm_moment](AngularUnit.lean#L50)

Lean theorem · axioms `[]` · 142 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L → (L fun z => z† * z) = Concise.ClaudeModel.four
```

Local dependencies include `Sampled`, `agree`, `linear_mixed`, `plus`, `scale`, `separate`.

### [norm_square_moment](AngularUnit.lean#L64)

Lean theorem · axioms `[]` · 142 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L → (L fun z => z† * z† * (z * z)) = Concise.ClaudeModel.four
```

Local dependencies include `Sampled`, `agree`, `plus`, `quadratic_mixed`, `scale`, `separate`.

### [unit_error](AngularUnit.lean#L81)

Lean theorem · axioms `[]` · 151 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L → (L fun z => (z * z† + -𝟙) * (z * z† + -𝟙)†) = 𝟘
```

Local dependencies include `Sampled`, `agree`, `linear_mixed`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `quadratic_mixed`, `scale`, `separate`.


## AngularDefect

### [projection_defect](AngularDefect.lean#L13)

Lean theorem · axioms `[]` · 127 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    (∀ (z : F), S z → z * z† = 𝟙) →
      x * x† = 𝟙 →
        ((L fun z =>
              Concise.FieldModel.AngularRead.projectionSquare x z *
                Concise.FieldModel.AngularRead.projectionSquare z x) =
            Concise.FieldModel.AngularRead.projectionSquare x x *
              L fun z => Concise.FieldModel.AngularRead.projectionSquare x z) →
          (L fun z => (z * z * (z * z) + -(x * x * (x * x))) * (z * z * (z * z) + -(x * x * (x * x)))†) = 𝟘
```

Local dependencies include `Sampled`, `agree`, `plus`, `projectionSquare`, `projection_diag`, `projection_error`, `projection_expand`, `scale`, `separate`.


## AngularOne

### [unit_support](AngularOne.lean#L24)

Lean theorem · axioms `[]` · 163 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        ∃ S M,
          Concise.FieldModel.AngularRead.Sampled S M ∧
            Concise.ClaudeModel.SixPhase.Angular M ∧
              (∀ (f : F → F), M f = A fun v => f (U v)) ∧
                (∀ (z : F), S z → z * z† = 𝟙) ∧
                  ∀ (g : F → F), (M fun z => g z * (g z)†) = 𝟘 → ∀ (z : F), S z → g z = 𝟘
```

Local dependencies include `Sampled`, `agree`, `enlarge`, `linear_mixed`, `live_support`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `positive_sample`, `quadratic_mixed`, `scale`, `separate`, `unit_error`.

### [one_diagonal](AngularOne.lean#L35)

Lean theorem · axioms `[]` · 178 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x : F} {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        x * x† = 𝟙 →
          ((A fun v =>
                Concise.FieldModel.AngularRead.projectionSquare x (U v) *
                  Concise.FieldModel.AngularRead.projectionSquare (U v) x) =
              Concise.FieldModel.AngularRead.projectionSquare x x *
                A fun v => Concise.FieldModel.AngularRead.projectionSquare x (U v)) →
            ∃ S M,
              Concise.FieldModel.AngularRead.Sampled S M ∧
                Concise.ClaudeModel.SixPhase.Angular M ∧
                  (∀ (f : F → F), M f = A fun v => f (U v)) ∧
                    (∀ (z : F), S z → z * z† = 𝟙) ∧
                      S x ∧
                        (∀ (z : F), S z ↔ z * z * (z * z) = x * x * (x * x)) ∧
                          ∃ a b c d,
                            ∀ (z : F), S z → z† = a + b * z + c * (z * z) + d * Concise.ClaudeModel.cu z
```

Local dependencies include `Sampled`, `agree`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `positive_sample`, `projectionSquare`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `scale`, `separate`, `star`, `unit_error`, `unit_support`.

### [whole_average](AngularOne.lean#L56)

Lean theorem · axioms `[]` · 155 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F} {x y : F},
  Concise.FieldModel.AngularRead.Sampled S L →
    Concise.ClaudeModel.SixPhase.Angular L →
      (∀ (z : F), S z → z * z† = 𝟙) →
        S x →
          S y →
            y * y = -(x * x) →
              (∀ (z : F), S z → z * z * (z * z) = x * x * (x * x)) →
                ∀ (g : F → F), L g = g x + g (-x) + g y + g (-y)
```

Local dependencies include `Sampled`, `agree`, `diagonal`, `full`, `interpolate`, `mass`, `moments`, `plus`, `scale`, `separate`, `star`.


## AngularMark

### [mark_spread](AngularMark.lean#L20)

Lean theorem · axioms `[]` · 2,254 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z : F},
  z * z† = 𝟙 →
    ∀ (t : F),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
          Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
          Concise.ClaudeModel.pe (z * z, 𝟘) (t, 𝟘) ↔
        Concise.FieldModel.AngularRead.projectionSquare 𝟙 z = Concise.ClaudeModel.four * t
```

Local dependencies include `axial_factor`, `axial_projective`, `axial_readings`, `projectionSquare`, `projection_axis`, `projection_expand`, `spread_graph`.

### [mark_return](AngularMark.lean#L28)

Lean theorem · axioms `[]` · 2,260 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    (∀ (z : F), S z → z * z† = 𝟙) →
      ∀ (t : F → F),
        (∀ (z : F),
            z * z† = 𝟙 →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
          ((L fun z => t z * t z) = L t ↔
            (L fun z =>
                Concise.FieldModel.AngularRead.projectionSquare 𝟙 z *
                  Concise.FieldModel.AngularRead.projectionSquare z 𝟙) =
              Concise.FieldModel.AngularRead.projectionSquare 𝟙 𝟙 *
                L fun z => Concise.FieldModel.AngularRead.projectionSquare 𝟙 z)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `mark_spread`, `projectionSquare`, `projection_axis`, `projection_diag`, `projection_expand`, `scale`, `separate`, `spread_graph`.

### [mark_rule](AngularMark.lean#L48)

Lean theorem · axioms `[]` · 2,311 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        ∀ (t : F → F),
          (∀ (z : F),
              z * z† = 𝟙 →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
            (((A fun v => t (U v) * t (U v)) = A fun v => t (U v)) ↔
              ∃ i,
                i * i = -𝟙 ∧
                  i† = -i ∧
                    Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm i) ∧
                      ∀ (f : F → F), (A fun v => f (U v)) = f 𝟙 + f (-𝟙) + f i + f (-i))
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_return`, `mark_spread`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.


## AngularSelection

### [mark_reading](AngularSelection.lean#L17)

Lean theorem · axioms `[]` · 2,255 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  ∃ t,
    ∀ (z : F),
      z * z† = 𝟙 →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
          Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
          Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)
```

Local dependencies include `axial_factor`, `axial_projective`, `axial_readings`, `mark_spread`, `projectionSquare`, `projection_axis`, `projection_expand`, `spread_graph`.

### [mark_unique](AngularSelection.lean#L24)

Lean theorem · axioms `[]` · 2,313 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A B : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.Positive B →
      ∀ (U V : Concise.ClaudeModel.Pt F → F),
        (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
          (Concise.ClaudeModel.SixPhase.Angular fun f => B fun v => f (V v)) →
            ∀ (r t : F → F),
              (∀ (z : F),
                  z * z† = 𝟙 →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                      Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                      Concise.ClaudeModel.po Concise.ClaudeModel.pe (z * z, 𝟘) (r z, 𝟘)) →
                (∀ (z : F),
                    z * z† = 𝟙 →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                        Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                        Concise.ClaudeModel.po Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
                  ((A fun v => r (U v) * r (U v)) = A fun v => r (U v)) →
                    ((B fun v => t (V v) * t (V v)) = B fun v => t (V v)) →
                      ∀ (f : F → F), (A fun v => f (U v)) = B fun v => f (V v)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.

### [mark_selection](AngularSelection.lean#L43)

Lean theorem · axioms `[]` · 2,317 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ A U t,
      Concise.ClaudeModel.Design.Positive A ∧
        (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) ∧
          (∀ (z : F),
              z * z† = 𝟙 →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) ∧
            (A fun v => t (U v) * t (U v)) = A fun v => t (U v)) ↔
    ∃ d, Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_reading`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.

### [mark_model](AngularSelection.lean#L70)

Lean theorem · axioms `[]` · 3,184 declarations in closure.

```lean
∃ A U t,
  Concise.ClaudeModel.Design.Positive A ∧
    (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) ∧
      (∀ (z : Concise.FieldModel.Euclid.Complex),
          z * z† = 𝟙 →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
              Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) ∧
        (A fun v => t (U v) * t (U v)) = A fun v => t (U v)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_reading`, `mark_return`, `mark_rule`, `mark_selection`, `mark_spread`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.

### [mark_fails](AngularSelection.lean#L80)

Lean theorem · axioms `[]` · 5,147 declarations in closure.

```lean
∃ D x A U,
  Concise.FieldModel.Separation D ∧
    Concise.ClaudeModel.Design.Positive A ∧
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) ∧
        ∀ (t : D → D),
          (∀ (z : D),
              z * z† = 𝟙 →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
            (A fun v => t (U v) * t (U v)) ≠ A fun v => t (U v)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.


## AngularOrder

### [spread_gap](AngularOrder.lean#L20)

Lean theorem · axioms `[]` · 2,255 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z : F},
  z * z† = 𝟙 →
    ∀ {t : F},
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
          Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
          Concise.ClaudeModel.pe (z * z, 𝟘) (t, 𝟘) →
        have r := (z * z + -(z† * z†)) * Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.four;
        t * t + r * r† = t
```

Local dependencies include `axial_factor`, `axial_projective`, `axial_readings`, `mark_spread`, `projectionSquare`, `projection_axis`, `projection_expand`, `spread_graph`.

### [mark_bound](AngularOrder.lean#L42)

Lean theorem · axioms `[]` · 2,285 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        ∀ (t : F → F),
          (∀ (z : F),
              z * z† = 𝟙 →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
              (A fun v => t (U v) * t (U v), 𝟘) (A fun v => t (U v), 𝟘)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `enlarge`, `linear_mixed`, `live_support`, `mark_spread`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_expand`, `quadratic_mixed`, `scale`, `separate`, `spread_gap`, `spread_graph`, `unit_error`, `unit_support`.

### [mark_mass](AngularOrder.lean#L63)

Lean theorem · axioms `[]` · 2,280 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        ∀ (t : F → F),
          (∀ (z : F),
              z * z† = 𝟙 →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
            (A fun v => t (U v)) = Concise.ClaudeModel.two
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `enlarge`, `linear_mixed`, `live_support`, `mark_spread`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_expand`, `quadratic_mixed`, `scale`, `separate`, `spread_graph`, `star`, `unit_error`, `unit_support`.

### [no_decrease_iff](AngularOrder.lean#L82)

Lean theorem · axioms `[]` · 2,321 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (U : Concise.ClaudeModel.Pt F → F),
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) →
        ∀ (t : F → F),
          (∀ (z : F),
              z * z† = 𝟙 →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                  Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                  Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf (A fun v => t (U v), 𝟘)
                (A fun v => t (U v) * t (U v), 𝟘) ↔
              ∃ i,
                i * i = -𝟙 ∧
                  i† = -i ∧
                    Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm i) ∧
                      ∀ (f : F → F), (A fun v => f (U v)) = f 𝟙 + f (-𝟙) + f i + f (-i))
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_bound`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_gap`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.

### [strict_loss](AngularOrder.lean#L99)

Lean theorem · axioms `[]` · 5,154 declarations in closure.

```lean
∃ D x A U t,
  Concise.FieldModel.Separation D ∧
    Concise.ClaudeModel.Design.Positive A ∧
      (Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)) ∧
        (∀ (z : D),
            z * z† = 𝟙 →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
              (A fun v => t (U v) * t (U v), 𝟘) (Concise.ClaudeModel.two, 𝟘) ∧
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                (Concise.ClaudeModel.two, 𝟘) (A fun v => t (U v) * t (U v), 𝟘)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `interpolate`, `linear_mixed`, `live_support`, `mark_bound`, `mark_fails`, `mark_mass`, `mark_reading`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `no_decrease_iff`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_gap`, `spread_graph`, `star`, `unit_error`, `unit_support`, `whole_average`.


## GaugeMass

### [gauge_chart_mass](GaugeMass.lean#L18)

Lean theorem · axioms `[]` · 130 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A → ∀ (c : F), (A fun x => c) = c
```

### [gauge_mass_mismatch](GaugeMass.lean#L36)

Lean theorem · axioms `[]` · 197 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (U : Concise.ClaudeModel.Pt F → F), ¬Concise.ClaudeModel.SixPhase.Angular fun f => A fun v => f (U v)
```

Local dependencies include `Sampled`, `agree`, `enlarge`, `gauge_chart_mass`, `linear_mixed`, `live_support`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `positive_sample`, `quadratic_mixed`, `scale`, `separate`, `unit_error`, `unit_support`.

### [gauge_normalize](GaugeMass.lean#L50)

Lean theorem · axioms `[]` · 87 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z : F},
  z * z† = 𝟙 →
    ∀ (v : Concise.ClaudeModel.Pt F),
      Concise.ClaudeModel.Design.normalize (Concise.ClaudeModel.CycleForms.act z (Concise.ClaudeModel.up v)) =
        v
```

### [gauge_cancel](GaugeMass.lean#L58)

Lean theorem · axioms `[]` · 96 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z : F},
  z * z† = 𝟙 →
    ∀ (x y w : Concise.ClaudeModel.P3 F),
      Concise.ClaudeModel.kk x (Concise.ClaudeModel.CycleForms.act z w) *
          Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.act z w) y =
        Concise.ClaudeModel.kk x w * Concise.ClaudeModel.kk w y
```


## GaugeLift

### [gauge_lift](GaugeLift.lean#L21)

Lean theorem · axioms `[]` · 205 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A H : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (∀ (x y : Concise.ClaudeModel.P3 F),
          (A fun v =>
              Concise.ClaudeModel.kk x (Concise.ClaudeModel.up v) *
                Concise.ClaudeModel.kk (Concise.ClaudeModel.up v) y) =
            Concise.ClaudeModel.kk x y) →
        Concise.ClaudeModel.Design.Positive H →
          ∀ (U : Concise.ClaudeModel.Pt F → F),
            (Concise.ClaudeModel.SixPhase.Angular fun f => H fun v => f (U v)) →
              ∃ B,
                Concise.ClaudeModel.PosComb B ∧
                  Concise.ClaudeModel.Reproduces B ∧
                    (∀ (f : Concise.ClaudeModel.Pt F → F),
                        (B fun w => f (Concise.ClaudeModel.Design.normalize w)) = A f) ∧
                      (∀ (g : F → F), (Concise.ClaudeModel.four * B fun w => g w.fst) = H fun v => g (U v)) ∧
                        ∀ (f : Concise.ClaudeModel.P3 F → F),
                          Concise.ClaudeModel.four * B f =
                            H fun v =>
                              A fun a =>
                                f (Concise.ClaudeModel.CycleForms.act (U v) (Concise.ClaudeModel.up a))
```

Local dependencies include `Sampled`, `agree`, `enlarge`, `gauge_cancel`, `gauge_chart_mass`, `gauge_normalize`, `linear_mixed`, `live_support`, `moments`, `norm_moment`, `norm_square_moment`, `plus`, `positive_sample`, `quadratic_mixed`, `scale`, `separate`, `unit_error`, `unit_support`.


## GaugeLoss

### [gauge_strict_loss](GaugeLoss.lean#L21)

Lean theorem · axioms `[]` · 5,265 declarations in closure.

```lean
∃ D x A B t,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
        K K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
        Concise.ClaudeModel.Design.Positive A ∧
          Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
            Concise.ClaudeModel.PosComb B ∧
              Concise.ClaudeModel.Reproduces B ∧
                (∀ (f : Concise.ClaudeModel.Pt D → D),
                    (B fun w => f (Concise.ClaudeModel.Design.normalize w)) = A f) ∧
                  (Concise.ClaudeModel.SixPhase.Angular fun g =>
                      Concise.ClaudeModel.four * B fun w => g w.fst) ∧
                    (∀ (z : D),
                        z * z† = 𝟙 →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                            Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                            Concise.ClaudeModel.po Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) ∧
                      (Concise.ClaudeModel.four * B fun w => t w.fst) = Concise.ClaudeModel.two ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                            Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                            (Concise.ClaudeModel.four * B fun w => t w.fst * t w.fst, 𝟘)
                            (Concise.ClaudeModel.two, 𝟘) ∧
                          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                              (Concise.ClaudeModel.two, 𝟘)
                              (Concise.ClaudeModel.four * B fun w => t w.fst * t w.fst, 𝟘)
```

Local dependencies include `Sampled`, `agree`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `full`, `gauge_cancel`, `gauge_chart_mass`, `gauge_lift`, `gauge_normalize`, `interpolate`, `linear_mixed`, `live_support`, `mark_bound`, `mark_fails`, `mark_mass`, `mark_reading`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `no_decrease_iff`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `scale`, `separate`, `spread_gap`, `spread_graph`, `star`, `strict_loss`, `unit_error`, `unit_support`, `whole_average`.


## LiftCubic

### [lift_cubic_identity](LiftCubic.lean#L13)

Lean theorem · axioms `[]` · 101 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (t a b : F),
  Concise.ClaudeModel.six * Concise.ClaudeModel.cu (t * a + b) =
    (𝟙 + t) * (𝟙 + -t) * Concise.ClaudeModel.cu (a + Concise.ClaudeModel.two * b) +
      (-Concise.ClaudeModel.three * (𝟙 + t) * (𝟙 + -(Concise.ClaudeModel.two * t)) *
          Concise.ClaudeModel.cu (a + b) +
        (Concise.ClaudeModel.three * (𝟙 + t) * (𝟙 + -t) * (𝟙 + -(Concise.ClaudeModel.two * t)) *
            Concise.ClaudeModel.cu a +
          -((𝟙 + -t) * (𝟙 + -(Concise.ClaudeModel.two * t))) * Concise.ClaudeModel.cu (a + -b)))
```

### [lift_rows](LiftCubic.lean#L23)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.ClaudeModel.P3 F),
  ∃ i j k l a b c d,
    ∀ (z : Concise.ClaudeModel.P3 F),
      Concise.ClaudeModel.six * Concise.ClaudeModel.kk x z =
        a * Concise.ClaudeModel.kk (Concise.ClaudeModel.up i) z +
          (b * Concise.ClaudeModel.kk (Concise.ClaudeModel.up j) z +
            (c * Concise.ClaudeModel.kk (Concise.ClaudeModel.up k) z +
              d * Concise.ClaudeModel.kk (Concise.ClaudeModel.up l) z))
```

Local dependencies include `lift_cubic_identity`.

### [lift_columns](LiftCubic.lean#L42)

Lean theorem · axioms `[]` · 123 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.ClaudeModel.P3 F),
  ∃ i j k l a b c d,
    ∀ (z : Concise.ClaudeModel.P3 F),
      Concise.ClaudeModel.six * Concise.ClaudeModel.kk z x =
        a * Concise.ClaudeModel.kk z (Concise.ClaudeModel.up i) +
          (b * Concise.ClaudeModel.kk z (Concise.ClaudeModel.up j) +
            (c * Concise.ClaudeModel.kk z (Concise.ClaudeModel.up k) +
              d * Concise.ClaudeModel.kk z (Concise.ClaudeModel.up l)))
```

Local dependencies include `lift_cubic_identity`, `lift_rows`.

### [lift_slot](LiftCubic.lean#L57)

Lean theorem · axioms `[]` · 120 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {L : (Concise.ClaudeModel.P3 F → F) → F},
  Concise.ClaudeModel.Linear L →
    ∀ (K : Concise.ClaudeModel.P3 F → Concise.ClaudeModel.P3 F → F) (x y : Concise.ClaudeModel.P3 F)
      (w : Concise.ClaudeModel.P3 F → F),
      (∃ i j k l a b c d,
          ∀ (z : Concise.ClaudeModel.P3 F),
            Concise.ClaudeModel.six * K x z =
              a * K (Concise.ClaudeModel.up i) z +
                (b * K (Concise.ClaudeModel.up j) z +
                  (c * K (Concise.ClaudeModel.up k) z + d * K (Concise.ClaudeModel.up l) z))) →
        (∀ (i : Concise.ClaudeModel.Pt F),
            (L fun z => K (Concise.ClaudeModel.up i) z * w z) = K (Concise.ClaudeModel.up i) y) →
          (L fun z => K x z * w z) = K x y
```

### [lift_chart_iff](LiftCubic.lean#L75)

Lean theorem · axioms `[]` · 150 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {L : (Concise.ClaudeModel.P3 F → F) → F},
  Concise.ClaudeModel.Linear L → (Concise.ClaudeModel.ChartReproduces L ↔ Concise.ClaudeModel.Reproduces L)
```

Local dependencies include `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`.

### [homogeneous](LiftCubic.lean#L88)

Lean theorem · axioms `[]` · 169 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (x y : Concise.ClaudeModel.P3 F),
        (A fun v =>
            Concise.ClaudeModel.kk x (Concise.ClaudeModel.up v) *
              Concise.ClaudeModel.kk (Concise.ClaudeModel.up v) y) =
          Concise.ClaudeModel.kk x y
```

Local dependencies include `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`.


## SliceBase

### [sliceRatio](SliceBase.lean#L12)

Lean def · axioms `[]` · 53 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.ClaudeModel.Pt F → F
```

### [sliceWeight](SliceBase.lean#L18)

Lean def · axioms `[]` · 53 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.ClaudeModel.Pt F → F
```

### [slice](SliceBase.lean#L23)

Lean def · axioms `[]` · 56 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → ((Concise.ClaudeModel.Pt F → F) → F) → (F → F) → F
```

Local dependencies include `sliceRatio`, `sliceWeight`.


## SliceNodes

### [slice_coordinates](SliceNodes.lean#L13)

Lean theorem · axioms `[]` · 147 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.P3 F),
  Concise.ClaudeModel.Design.first v ≠ 𝟘 →
    have t := (Concise.ClaudeModel.Design.rotate v).fst;
    have w :=
      Concise.ClaudeModel.Design.rotate
        (Concise.ClaudeModel.up (Concise.ClaudeModel.Design.normalize (Concise.ClaudeModel.Design.rotate v)));
    t * w.fst = v.fst ∧ t * w.snd.fst = v.snd.fst
```

### [slice_pull](SliceNodes.lean#L31)

Lean theorem · axioms `[]` · 156 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (f : F → F) (v : Concise.ClaudeModel.P3 F),
  Concise.ClaudeModel.Design.first v ≠ 𝟘 →
    have x := Concise.ClaudeModel.Design.normalize (Concise.ClaudeModel.Design.rotate v);
    Concise.ClaudeModel.cu (Concise.ClaudeModel.Design.rotate v).fst *
          (Concise.ClaudeModel.cu (Concise.ClaudeModel.Design.rotate v).fst)† *
        (Concise.FieldModel.AngularRead.sliceWeight x * (Concise.FieldModel.AngularRead.sliceWeight x)† *
          f (Concise.FieldModel.AngularRead.sliceRatio x)) =
      v.fst * v.fst * v.snd.fst * (v.fst * v.fst * v.snd.fst)† *
        f (Concise.ClaudeModel.Fld.inv v.fst * v.snd.fst)
```

Local dependencies include `sliceRatio`, `sliceWeight`, `slice_coordinates`.

### [slice_factor](SliceNodes.lean#L62)

Lean theorem · axioms `[]` · 119 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (M : (Concise.ClaudeModel.P3 F → F) → F)
  (g : Concise.ClaudeModel.P3 F → F) (B : F),
  M g =
      Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.two *
            (Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.two)† *
          B +
        Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.two *
            (Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.two)† *
          (Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.two *
              (Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.two)† *
            (Concise.ClaudeModel.four * B)) →
    Concise.ClaudeModel.two * Concise.ClaudeModel.six *
        Concise.ClaudeModel.D6
          (Concise.ClaudeModel.fsc (Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.six) M) g =
      B
```

### [slice_strata](SliceNodes.lean#L86)

Lean theorem · axioms `[]` · 98 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (f : F → F),
  have g := fun v =>
    v.fst * v.fst * v.snd.fst * (v.fst * v.fst * v.snd.fst)† *
      f (Concise.ClaudeModel.Fld.inv v.fst * v.snd.fst);
  Concise.ClaudeModel.E1 g = 𝟘 ∧
    (∀ (y : F), g (𝟙, 𝟘, y) = 𝟘) ∧ (∀ (y : F), g (𝟘, 𝟙, y) = 𝟘) ∧ ∀ (x y : F), x * x† = 𝟙 → g (𝟙, x, y) = f x
```


## SliceFour

### [slice_four](SliceFour.lean#L14)

Lean theorem · axioms `[]` · 185 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {i : F},
  i * i = -𝟙 →
    i† = -i →
      ∀ (f : F → F),
        Concise.FieldModel.AngularRead.slice (Concise.ClaudeModel.Design.average i) f =
          f 𝟙 + f (-𝟙) + f i + f (-i)
```

Local dependencies include `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_pull`, `slice_strata`.


## SliceSix

### [slice_six](SliceSix.lean#L14)

Lean theorem · axioms `[]` · 189 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z r s : F},
  z * z† = 𝟙 →
    r * r† + (s * s† + s * s†) = Concise.ClaudeModel.two →
      ∀ (f : F → F),
        Concise.FieldModel.AngularRead.slice (Concise.ClaudeModel.SixPhase.average z r s) f =
          Concise.ClaudeModel.SixPhase.avg z r s f
```

Local dependencies include `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_pull`, `slice_strata`.


## PencilAngular

### [angular_moments](PencilAngular.lean#L14)

Lean theorem · axioms `[]` · 111 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    (∀ (z : F), S z → z * z† = 𝟙) →
      (L fun x => 𝟙) = Concise.ClaudeModel.four →
        (L fun z => z) = 𝟘 →
          (L fun z => z * z) = 𝟘 → L Concise.ClaudeModel.cu = 𝟘 → Concise.ClaudeModel.SixPhase.Angular L
```

Local dependencies include `Sampled`, `agree`, `plus`, `scale`, `separate`, `star`.

### [fourth_angular](PencilAngular.lean#L60)

Lean theorem · axioms `[]` · 144 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L →
    (∀ (z : F), S z → z * z * (z * z) = 𝟙) →
      (L fun x => 𝟙) = Concise.ClaudeModel.four →
        (L fun z => z) = 𝟘 →
          (L fun z => z * z) = 𝟘 → Concise.ClaudeModel.SixPhase.Angular L ∧ ∀ (z : F), S z → z * z† = 𝟙
```

Local dependencies include `Sampled`, `agree`, `angular_moments`, `plus`, `scale`, `separate`, `star`.


## PencilMoments

### [pencil_image](PencilMoments.lean#L19)

Lean theorem · axioms `[]` · 139 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {B : (Concise.ClaudeModel.P3 F → F) → F},
  Concise.ClaudeModel.Linear B →
    Concise.ClaudeModel.Reproduces B →
      ∀ (s t : F),
        (B fun z => (z.fst * z.fst * z.snd.fst)† * Concise.ClaudeModel.cu (z.fst * s + z.snd.fst * t)) =
          s * s * t
```

### [pencil_moments](PencilMoments.lean#L40)

Lean theorem · axioms `[]` · 140 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {B : (Concise.ClaudeModel.P3 F → F) → F},
  Concise.ClaudeModel.Linear B →
    Concise.ClaudeModel.Reproduces B →
      (Concise.ClaudeModel.six * B fun z => (z.fst * z.fst * z.snd.fst)† * (z.fst * z.fst * z.snd.fst)) =
          Concise.ClaudeModel.two ∧
        (B fun z => (z.fst * z.fst * z.snd.fst)† * (z.fst * z.snd.fst * z.snd.fst)) = 𝟘 ∧
          (B fun z => (z.fst * z.fst * z.snd.fst)† * Concise.ClaudeModel.cu z.snd.fst) = 𝟘
```

Local dependencies include `pencil_image`.


## PencilLift

### [rotated_reproduction](PencilLift.lean#L20)

Lean theorem · axioms `[]` · 187 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      have B := fun f => A fun v => f (Concise.ClaudeModel.Design.rotate (Concise.ClaudeModel.up v));
      Concise.ClaudeModel.PosComb B ∧ Concise.ClaudeModel.Reproduces B
```

Local dependencies include `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`.

### [pencil_weights](PencilLift.lean#L36)

Lean theorem · axioms `[]` · 94 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a b : F),
  have w := a * a * b;
  have t := Concise.ClaudeModel.Fld.inv a * b;
  w * w† * 𝟙 = w† * w ∧ w * w† * t = w† * (a * b * b) ∧ w * w† * (t * t) = w† * Concise.ClaudeModel.cu b
```

### [slice_moments](PencilLift.lean#L53)

Lean theorem · axioms `[]` · 201 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (Concise.FieldModel.AngularRead.slice A fun x => 𝟙) = Concise.ClaudeModel.four ∧
        (Concise.FieldModel.AngularRead.slice A fun z => z) = 𝟘 ∧
          (Concise.FieldModel.AngularRead.slice A fun z => z * z) = 𝟘
```

Local dependencies include `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `pencil_image`, `pencil_moments`, `pencil_weights`, `rotated_reproduction`, `slice`, `sliceRatio`, `sliceWeight`.


## PencilLive

### [weighted_chart](PencilLive.lean#L18)

Lean theorem · axioms `[]` · 102 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.Positive fun f =>
      Concise.ClaudeModel.two * Concise.ClaudeModel.six *
        A fun v =>
          Concise.FieldModel.AngularRead.sliceWeight v * (Concise.FieldModel.AngularRead.sliceWeight v)† * f v
```

Local dependencies include `sliceWeight`.

### [slice_live](PencilLive.lean#L33)

Lean theorem · axioms `[]` · 210 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∃ S M,
        Concise.FieldModel.AngularRead.Sampled S M ∧
          (∀ (f : F → F), M f = Concise.FieldModel.AngularRead.slice A f) ∧
            ∀ (g : F → F), (M fun z => g z * (g z)†) = 𝟘 → ∀ (z : F), S z → g z = 𝟘
```

Local dependencies include `Sampled`, `enlarge`, `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `pencil_image`, `pencil_moments`, `pencil_weights`, `rotated_reproduction`, `slice`, `sliceRatio`, `sliceWeight`, `slice_moments`, `weighted_chart`.


## PencilPath

### [across](PencilPath.lean#L19)

Lean def · axioms `[]` · 50 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F
```

### [opposed](PencilPath.lean#L22)

Lean theorem · axioms `[]` · 106 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.compactPoint Concise.ClaudeModel.pe (-𝟙, 𝟘) = Concise.ClaudeModel.po
```

Local dependencies include `reversed_axis`.

### [across_eq](PencilPath.lean#L28)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (z : F),
  Concise.FieldModel.AngularRead.across z =
    Concise.ClaudeModel.cu (𝟙 + (z * z)†) * Concise.ClaudeModel.cu (𝟙 + -(z * z))
```

Local dependencies include `across`, `reversed_axis`.

### [across_iff](PencilPath.lean#L35)

Lean theorem · axioms `[]` · 139 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (z : F),
  Concise.FieldModel.AngularRead.across z = 𝟘 ↔ z * z * (z * z) = 𝟙
```

Local dependencies include `across`, `across_eq`, `reversed_axis`.

### [across_unit](PencilPath.lean#L56)

Lean theorem · axioms `[]` · 118 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z : F},
  z * z† = 𝟙 → Concise.FieldModel.AngularRead.across z = Concise.ClaudeModel.cu ((z * z)† + -(z * z))
```

Local dependencies include `across`, `across_eq`, `reversed_axis`.


## PencilRule

### [pencil_rule](PencilRule.lean#L22)

Lean theorem · axioms `[]` · 262 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ((Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘 ↔
        ∃ i,
          i * i = -𝟙 ∧
            i† = -i ∧
              Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm i) ∧
                ∀ (f : F → F), Concise.FieldModel.AngularRead.slice A f = f 𝟙 + f (-𝟙) + f i + f (-i))
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.

### [pencil_angular](PencilRule.lean#L53)

Lean theorem · axioms `[]` · 268 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘 →
        Concise.ClaudeModel.SixPhase.Angular (Concise.FieldModel.AngularRead.slice A) ∧
          Concise.FieldModel.AngularRead.slice A Concise.FieldModel.AngularRead.across = 𝟘
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.


## PencilCancel

### [across_neg](PencilCancel.lean#L19)

Lean theorem · axioms `[]` · 110 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (z : F),
  Concise.FieldModel.AngularRead.across (-z) = Concise.FieldModel.AngularRead.across z
```

Local dependencies include `across`, `across_eq`, `reversed_axis`.

### [across_reverse](PencilCancel.lean#L22)

Lean theorem · axioms `[]` · 119 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z : F},
  z * z† = 𝟙 → Concise.FieldModel.AngularRead.across z† = -Concise.FieldModel.AngularRead.across z
```

Local dependencies include `across`, `across_eq`, `across_unit`, `reversed_axis`.

### [slice_cancel](PencilCancel.lean#L29)

Lean theorem · axioms `[]` · 212 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {z r s : F},
  z * z† = 𝟙 →
    r * r† + (s * s† + s * s†) = Concise.ClaudeModel.two →
      Concise.FieldModel.AngularRead.slice (Concise.ClaudeModel.SixPhase.average z r s)
          Concise.FieldModel.AngularRead.across =
        𝟘
```

Local dependencies include `across`, `across_eq`, `across_iff`, `across_neg`, `across_reverse`, `across_unit`, `reversed_axis`, `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_pull`, `slice_six`, `slice_strata`.


## PencilSelection

### [pencil_selection](PencilSelection.lean#L22)

Lean theorem · axioms `[]` · 319 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ A,
      Concise.ClaudeModel.Design.Positive A ∧
        Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
          (Concise.FieldModel.AngularRead.slice A fun z =>
              Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
            𝟘) ↔
    ∃ d, Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_four`, `slice_live`, `slice_moments`, `slice_pull`, `slice_strata`, `star`, `weighted_chart`, `whole_average`.

### [pencil_orthogonal](PencilSelection.lean#L36)

Lean theorem · axioms `[]` · 3,428 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ A,
      Concise.ClaudeModel.Design.Positive A ∧
        Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
          (Concise.FieldModel.AngularRead.slice A fun z =>
              Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
            𝟘) ↔
    ∃ u v,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          Concise.FieldModel.compactPoint)
        u v
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_selection`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_four`, `slice_live`, `slice_moments`, `slice_pull`, `slice_strata`, `star`, `weighted_chart`, `whole_average`.

### [pencil_dual](PencilSelection.lean#L44)

Lean theorem · axioms `[]` · 332 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ A,
      Concise.ClaudeModel.Design.Positive A ∧
        Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
          (Concise.FieldModel.AngularRead.slice A fun z =>
              Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
            𝟘) ↔
    ∃ J d,
      (∀ (x : Concise.ClaudeModel.P3 F), J (J x) = Concise.ClaudeModel.CycleForms.act (-𝟙) x) ∧
        (∀ (x y : Concise.ClaudeModel.P3 F),
            Concise.ClaudeModel.hh (J x) y = -Concise.ClaudeModel.hh x (J y)) ∧
          (∀ (v : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
              J (Concise.ClaudeModel.CycleForms.boost v x) = Concise.ClaudeModel.CycleForms.boost v (J x)) ∧
            (∀ (v : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
                Concise.ClaudeModel.CycleForms.compact (d v) x =
                  J (Concise.ClaudeModel.CycleForms.boost v x)) ∧
              (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
                  Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.boost v x) y =
                    Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.boost v y)) ∧
                (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.compact v x) y =
                      -Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.compact v y)) ∧
                  (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
                      Concise.ClaudeModel.CycleForms.hhMinus (Concise.ClaudeModel.CycleForms.boost v x) y =
                        -Concise.ClaudeModel.CycleForms.hhMinus x
                            (Concise.ClaudeModel.CycleForms.boost v y)) ∧
                    (∀ (v : Concise.ClaudeModel.Pt F) (x y : Concise.ClaudeModel.P3 F),
                        Concise.ClaudeModel.CycleForms.hhMinus (Concise.ClaudeModel.CycleForms.compact v x)
                            y =
                          Concise.ClaudeModel.CycleForms.hhMinus x
                            (Concise.ClaudeModel.CycleForms.compact v y)) ∧
                      Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_selection`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_four`, `slice_live`, `slice_moments`, `slice_pull`, `slice_strata`, `star`, `weighted_chart`, `whole_average`.

### [pencil_model](PencilSelection.lean#L67)

Lean theorem · axioms `[]` · 1,215 declarations in closure.

```lean
∃ A,
  Concise.ClaudeModel.Design.Positive A ∧
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
      (Concise.FieldModel.AngularRead.slice A fun z =>
          Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
        𝟘
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_selection`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_coordinates`, `slice_factor`, `slice_four`, `slice_live`, `slice_moments`, `slice_pull`, `slice_strata`, `star`, `weighted_chart`, `whole_average`.


## PencilSpread

### [pencil_spread](PencilSpread.lean#L20)

Lean theorem · axioms `[]` · 2,386 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (t : F → F),
        (∀ (z : F),
            z * z† = 𝟙 →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) →
          ((Concise.FieldModel.AngularRead.slice A fun z =>
                Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
              𝟘 ↔
            Concise.ClaudeModel.SixPhase.Angular (Concise.FieldModel.AngularRead.slice A) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                (Concise.FieldModel.AngularRead.slice A t, 𝟘)
                (Concise.FieldModel.AngularRead.slice A fun z => t z * t z, 𝟘))
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `linear_mixed`, `live_support`, `mark_bound`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `no_decrease_iff`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `pencil_angular`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `spread_gap`, `spread_graph`, `star`, `unit_error`, `unit_support`, `weighted_chart`, `whole_average`.


## PencilLoss

### [pencil_loss](PencilLoss.lean#L24)

Lean theorem · axioms `[]` · 5,272 declarations in closure.

```lean
∃ D x A t,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
        K K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
        Concise.ClaudeModel.Design.Positive A ∧
          Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
            (∀ (x_1 y : Concise.ClaudeModel.P3 D),
                (A fun w =>
                    Concise.ClaudeModel.kk x_1 (Concise.ClaudeModel.up w) *
                      Concise.ClaudeModel.kk (Concise.ClaudeModel.up w) y) =
                  Concise.ClaudeModel.kk x_1 y) ∧
              Concise.ClaudeModel.SixPhase.Angular (Concise.FieldModel.AngularRead.slice A) ∧
                Concise.FieldModel.AngularRead.slice A Concise.FieldModel.AngularRead.across = 𝟘 ∧
                  (Concise.FieldModel.AngularRead.slice A fun z =>
                        Concise.FieldModel.AngularRead.across z *
                          (Concise.FieldModel.AngularRead.across z)†) ≠
                      𝟘 ∧
                    (∀ (z : D),
                        z * z† = 𝟙 →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowSpread
                            Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                            Concise.ClaudeModel.po Concise.ClaudeModel.pe (z * z, 𝟘) (t z, 𝟘)) ∧
                      Concise.FieldModel.AngularRead.slice A t = Concise.ClaudeModel.two ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                            Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                            (Concise.FieldModel.AngularRead.slice A fun z => t z * t z, 𝟘)
                            (Concise.ClaudeModel.two, 𝟘) ∧
                          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.NormBelow
                              Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                              (Concise.ClaudeModel.two, 𝟘)
                              (Concise.FieldModel.AngularRead.slice A fun z => t z * t z, 𝟘)
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `across_neg`, `across_reverse`, `across_unit`, `agree`, `angular_moments`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `linear_mixed`, `live_support`, `mark_bound`, `mark_mass`, `mark_reading`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `no_decrease_iff`, `norm_moment`, `norm_square_moment`, `one_diagonal`, `pencil_angular`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_spread`, `pencil_weights`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_cancel`, `slice_coordinates`, `slice_factor`, `slice_live`, `slice_moments`, `slice_pull`, `slice_six`, `slice_strata`, `spread_gap`, `spread_graph`, `star`, `unit_error`, `unit_support`, `weighted_chart`, `whole_average`.


## PencilPair

### [negative_zero](PencilPair.lean#L22)

Lean theorem · axioms `[]` · 83 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : F), Concise.FieldModel.chartInv x = 𝟘 ↔ x = 𝟘
```

### [across_dual](PencilPair.lean#L36)

Lean theorem · axioms `[]` · 2,259 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (z : F),
  Concise.FieldModel.AngularRead.across z = 𝟘 ↔
    ∀ (u : Concise.ClaudeModel.Pt F),
      Concise.NativeIncidencePlane.Times Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
          (z, 𝟘) (z, 𝟘) u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
            Concise.ClaudeModel.pe true Concise.ClaudeModel.pe u Concise.ClaudeModel.po ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
            Concise.ClaudeModel.pe false u Concise.ClaudeModel.pe Concise.ClaudeModel.po
```

Local dependencies include `across`, `negative_zero`, `reversed_axis`.


## PencilSupport

### [atRatio](PencilSupport.lean#L19)

Lean def · axioms `[]` · 41 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F
```

### [atRatio_self](PencilSupport.lean#L21)

Lean theorem · axioms `[]` · 74 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : F), Concise.FieldModel.AngularRead.atRatio x x = 𝟙
```

Local dependencies include `atRatio`.

### [atRatio_other](PencilSupport.lean#L26)

Lean theorem · axioms `[]` · 77 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x z : F},
  z ≠ x → Concise.FieldModel.AngularRead.atRatio x z = 𝟘
```

Local dependencies include `atRatio`.

### [null_sample](PencilSupport.lean#L30)

Lean theorem · axioms `[]` · 64 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {S : F → Prop} {L : (F → F) → F},
  Concise.FieldModel.AngularRead.Sampled S L → (L fun x => 𝟘) = 𝟘
```

Local dependencies include `Sampled`.

### [slice_atoms](PencilSupport.lean#L38)

Lean theorem · axioms `[]` · 219 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∃ M,
        Concise.FieldModel.AngularRead.Sampled
            (fun z => Concise.FieldModel.AngularRead.slice A (Concise.FieldModel.AngularRead.atRatio z) ≠ 𝟘)
            M ∧
          (∀ (f : F → F), M f = Concise.FieldModel.AngularRead.slice A f) ∧
            ∀ (g : F → F),
              (Concise.FieldModel.AngularRead.slice A fun z => g z * (g z)†) = 𝟘 ↔
                ∀ (z : F),
                  Concise.FieldModel.AngularRead.slice A (Concise.FieldModel.AngularRead.atRatio z) ≠ 𝟘 →
                    g z = 𝟘
```

Local dependencies include `Sampled`, `agree`, `atRatio`, `atRatio_other`, `atRatio_self`, `enlarge`, `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `null_sample`, `pencil_image`, `pencil_moments`, `pencil_weights`, `rotated_reproduction`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `weighted_chart`.


## PencilSigned

### [signed_test](PencilSigned.lean#L27)

Lean theorem · axioms `[]` · 2,333 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ((∀ (z : F),
          Concise.FieldModel.AngularRead.slice A (Concise.FieldModel.AngularRead.atRatio z) ≠ 𝟘 →
            ∀ (u : Concise.ClaudeModel.Pt F),
              Concise.NativeIncidencePlane.Times Concise.ClaudeModel.Q Concise.ClaudeModel.pe
                  Concise.ClaudeModel.pf (z, 𝟘) (z, 𝟘) u →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
                    Concise.ClaudeModel.pe true Concise.ClaudeModel.pe u Concise.ClaudeModel.po ∨
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
                    Concise.ClaudeModel.pe false u Concise.ClaudeModel.pe Concise.ClaudeModel.po) ↔
        (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘)
```

Local dependencies include `Sampled`, `across`, `across_dual`, `agree`, `atRatio`, `atRatio_other`, `atRatio_self`, `enlarge`, `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `negative_zero`, `null_sample`, `pencil_image`, `pencil_moments`, `pencil_weights`, `reversed_axis`, `rotated_reproduction`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_live`, `slice_moments`, `weighted_chart`.

### [signed_selection](PencilSigned.lean#L36)

Lean theorem · axioms `[]` · 2,427 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ A,
      Concise.ClaudeModel.Design.Positive A ∧
        Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
          ∀ (z : F),
            Concise.FieldModel.AngularRead.slice A (Concise.FieldModel.AngularRead.atRatio z) ≠ 𝟘 →
              ∀ (u : Concise.ClaudeModel.Pt F),
                Concise.NativeIncidencePlane.Times Concise.ClaudeModel.Q Concise.ClaudeModel.pe
                    Concise.ClaudeModel.pf (z, 𝟘) (z, 𝟘) u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
                      Concise.ClaudeModel.pe true Concise.ClaudeModel.pe u Concise.ClaudeModel.po ∨
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
                      Concise.ClaudeModel.pe false u Concise.ClaudeModel.pe Concise.ClaudeModel.po) ↔
    ∃ d, Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `Sampled`, `across`, `across_dual`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `atRatio`, `atRatio_other`, `atRatio_self`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `negative_zero`, `null_sample`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_selection`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `signed_test`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_coordinates`, `slice_factor`, `slice_four`, `slice_live`, `slice_moments`, `slice_pull`, `slice_strata`, `star`, `weighted_chart`, `whole_average`.

### [signed_failure](PencilSigned.lean#L51)

Lean theorem · axioms `[]` · 5,280 declarations in closure.

```lean
∃ D x A z u,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
        K K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
        Concise.ClaudeModel.Design.Positive A ∧
          Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
            Concise.ClaudeModel.SixPhase.Angular (Concise.FieldModel.AngularRead.slice A) ∧
              Concise.FieldModel.AngularRead.slice A Concise.FieldModel.AngularRead.across = 𝟘 ∧
                Concise.FieldModel.AngularRead.slice A (Concise.FieldModel.AngularRead.atRatio z) ≠ 𝟘 ∧
                  Concise.NativeIncidencePlane.Times Concise.ClaudeModel.Q Concise.ClaudeModel.pe
                      Concise.ClaudeModel.pf (z, 𝟘) (z, 𝟘) u ∧
                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
                          Concise.ClaudeModel.pe true Concise.ClaudeModel.pe u Concise.ClaudeModel.po ∧
                      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Concise.ClaudeModel.Q
                          Concise.ClaudeModel.pe false u Concise.ClaudeModel.pe Concise.ClaudeModel.po
```

Local dependencies include `Sampled`, `across`, `across_dual`, `across_eq`, `across_iff`, `across_neg`, `across_reverse`, `across_unit`, `agree`, `angular_moments`, `atRatio`, `atRatio_other`, `atRatio_self`, `axial_factor`, `axial_projective`, `axial_readings`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `linear_mixed`, `live_support`, `mark_bound`, `mark_mass`, `mark_reading`, `mark_return`, `mark_rule`, `mark_spread`, `mass`, `moments`, `negative_zero`, `no_decrease_iff`, `norm_moment`, `norm_square_moment`, `null_sample`, `one_diagonal`, `pencil_angular`, `pencil_image`, `pencil_loss`, `pencil_moments`, `pencil_rule`, `pencil_spread`, `pencil_weights`, `plus`, `positive_sample`, `projectionSquare`, `projection_axis`, `projection_defect`, `projection_diag`, `projection_error`, `projection_expand`, `quadratic_mixed`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_cancel`, `slice_coordinates`, `slice_factor`, `slice_live`, `slice_moments`, `slice_pull`, `slice_six`, `slice_strata`, `spread_gap`, `spread_graph`, `star`, `unit_error`, `unit_support`, `weighted_chart`, `whole_average`.


## PencilCycle

### [compact_reverse](PencilCycle.lean#L18)

Lean theorem · axioms `[]` · 100 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : Concise.ClaudeModel.Pt F),
  (Concise.FieldModel.compactPoint y x).fst = (Concise.FieldModel.compactPoint x y).fst†
```

### [pencil_cycle](PencilCycle.lean#L28)

Lean theorem · axioms `[]` · 223 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ((∀ (x y : Concise.ClaudeModel.Pt F),
          (Concise.FieldModel.AngularRead.slice A fun z =>
              Concise.FieldModel.AngularRead.across z *
                ((Concise.FieldModel.compactPoint x (z * z, 𝟘)).fst *
                  (Concise.FieldModel.compactPoint (z * z, 𝟘) y).fst)) =
            𝟘) ↔
        (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘)
```

Local dependencies include `Sampled`, `across`, `agree`, `atRatio`, `atRatio_other`, `atRatio_self`, `compact_reverse`, `enlarge`, `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `null_sample`, `pencil_image`, `pencil_moments`, `pencil_weights`, `rotated_reproduction`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_live`, `slice_moments`, `weighted_chart`.

### [pencil_unique](PencilCycle.lean#L48)

Lean theorem · axioms `[]` · 263 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A C : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      Concise.ClaudeModel.Design.Positive C →
        Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint C →
          (Concise.FieldModel.AngularRead.slice A fun z =>
                Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
              𝟘 →
            (Concise.FieldModel.AngularRead.slice C fun z =>
                  Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
                𝟘 →
              ∀ (f : F → F),
                Concise.FieldModel.AngularRead.slice A f = Concise.FieldModel.AngularRead.slice C f
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.


## PencilEdge

### [pointOn](PencilEdge.lean#L19)

Lean def · axioms `[]` · 49 declarations in closure.

```lean
{F : Type} →
  [Concise.ClaudeModel.Fld F] →
    Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → F → Concise.ClaudeModel.Pt F
```

### [edge_ends](PencilEdge.lean#L22)

Lean theorem · axioms `[]` · 114 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x y : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.AngularRead.pointOn x y 𝟙 = x ∧ Concise.FieldModel.AngularRead.pointOn x y (-𝟙) = y
```

Local dependencies include `pointOn`.

### [edge_affine](PencilEdge.lean#L34)

Lean theorem · axioms `[]` · 120 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (u v : Concise.ClaudeModel.Pt F) (t : F),
  Concise.FieldModel.AngularRead.pointOn (Concise.ClaudeModel.ad u v)
      (Concise.ClaudeModel.ad u (Concise.ClaudeModel.sm (-𝟙) v)) t =
    Concise.ClaudeModel.ad u (Concise.ClaudeModel.sm t v)
```

Local dependencies include `pointOn`.

### [edge_axis](PencilEdge.lean#L44)

Lean theorem · axioms `[]` · 123 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (t : F),
  Concise.FieldModel.AngularRead.pointOn Concise.ClaudeModel.pe (-𝟙, 𝟘) t = (t, 𝟘)
```

Local dependencies include `edge_affine`, `pointOn`.

### [edge_eval](PencilEdge.lean#L53)

Lean theorem · axioms `[]` · 266 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘 →
        ∀ (x y : Concise.ClaudeModel.Pt F) (f : Concise.ClaudeModel.Pt F → F),
          (Concise.FieldModel.AngularRead.slice A fun z =>
              f (Concise.FieldModel.AngularRead.pointOn x y (z * z))) =
            Concise.ClaudeModel.two * (f x + f y)
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `edge_ends`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `pointOn`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.


## PencilTable

### [edge_compose](PencilTable.lean#L20)

Lean theorem · axioms `[]` · 267 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘 →
        ∀ (G : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → F) (x y : Concise.ClaudeModel.Pt F),
          (Concise.FieldModel.AngularRead.slice A fun z =>
              have m := Concise.FieldModel.AngularRead.pointOn x y (z * z);
              G x m * G m y) =
            Concise.ClaudeModel.two * (G x x + G y y) * G x y
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `diagonal`, `edge_ends`, `edge_eval`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `pointOn`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.

### [edge_zeros](PencilTable.lean#L31)

Lean theorem · axioms `[]` · 277 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ((have W := fun x y =>
          (Concise.FieldModel.compactPoint x y).fst * (Concise.FieldModel.compactPoint y x).fst;
        ∀ (x y : Concise.ClaudeModel.Pt F),
          W x y = 𝟘 →
            (Concise.FieldModel.AngularRead.slice A fun z =>
                have m := Concise.FieldModel.AngularRead.pointOn x y (z * z);
                W x m * W m y) =
              𝟘) ↔
        (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘)
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `atRatio`, `atRatio_other`, `atRatio_self`, `compact_reverse`, `diagonal`, `edge_affine`, `edge_axis`, `edge_compose`, `edge_ends`, `edge_eval`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `null_sample`, `opposed`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `pointOn`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.

### [edge_table](PencilTable.lean#L51)

Lean theorem · axioms `[]` · 278 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ((have W := fun x y =>
          (Concise.FieldModel.compactPoint x y).fst * (Concise.FieldModel.compactPoint y x).fst;
        ∀ (x y : Concise.ClaudeModel.Pt F),
          (Concise.FieldModel.AngularRead.slice A fun z =>
              have m := Concise.FieldModel.AngularRead.pointOn x y (z * z);
              W x m * W m y) =
            Concise.ClaudeModel.two * (W x x + W y y) * W x y) ↔
        (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘)
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `atRatio`, `atRatio_other`, `atRatio_self`, `compact_reverse`, `diagonal`, `edge_affine`, `edge_axis`, `edge_compose`, `edge_ends`, `edge_eval`, `edge_zeros`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `null_sample`, `opposed`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_weights`, `plus`, `pointOn`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_live`, `slice_moments`, `star`, `weighted_chart`, `whole_average`.

### [edge_support](PencilTable.lean#L67)

Lean theorem · axioms `[]` · 236 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (Concise.FieldModel.AngularRead.slice A fun z =>
            Concise.FieldModel.AngularRead.across z * (Concise.FieldModel.AngularRead.across z)†) =
          𝟘 →
        ∀ (x y : Concise.ClaudeModel.Pt F) (z : F),
          Concise.FieldModel.AngularRead.slice A (Concise.FieldModel.AngularRead.atRatio z) ≠ 𝟘 →
            Concise.FieldModel.AngularRead.pointOn x y (z * z) = x ∨
              Concise.FieldModel.AngularRead.pointOn x y (z * z) = y
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `atRatio`, `atRatio_other`, `atRatio_self`, `edge_ends`, `enlarge`, `homogeneous`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `null_sample`, `pencil_image`, `pencil_moments`, `pencil_weights`, `pointOn`, `reversed_axis`, `rotated_reproduction`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_live`, `slice_moments`, `weighted_chart`.

### [table_selection](PencilTable.lean#L81)

Lean theorem · axioms `[]` · 338 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ A,
      Concise.ClaudeModel.Design.Positive A ∧
        Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A ∧
          have W := fun x y =>
            (Concise.FieldModel.compactPoint x y).fst * (Concise.FieldModel.compactPoint y x).fst;
          ∀ (x y : Concise.ClaudeModel.Pt F),
            (Concise.FieldModel.AngularRead.slice A fun z =>
                have m := Concise.FieldModel.AngularRead.pointOn x y (z * z);
                W x m * W m y) =
              Concise.ClaudeModel.two * (W x x + W y y) * W x y) ↔
    ∃ d, Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `Sampled`, `across`, `across_eq`, `across_iff`, `agree`, `angular_moments`, `atRatio`, `atRatio_other`, `atRatio_self`, `compact_reverse`, `diagonal`, `edge_affine`, `edge_axis`, `edge_compose`, `edge_ends`, `edge_eval`, `edge_table`, `edge_zeros`, `enlarge`, `fourth_angular`, `full`, `homogeneous`, `interpolate`, `lift_chart_iff`, `lift_columns`, `lift_cubic_identity`, `lift_rows`, `lift_slot`, `live_support`, `mass`, `moments`, `null_sample`, `opposed`, `pencil_image`, `pencil_moments`, `pencil_rule`, `pencil_selection`, `pencil_weights`, `plus`, `pointOn`, `relative`, `reversed_axis`, `rotated_reproduction`, `scale`, `separate`, `slice`, `sliceRatio`, `sliceWeight`, `slice_atoms`, `slice_coordinates`, `slice_factor`, `slice_four`, `slice_live`, `slice_moments`, `slice_pull`, `slice_strata`, `star`, `weighted_chart`, `whole_average`.


## RayBuild

### [ray_of_outputs](RayBuild.lean#L24)

Lean theorem · axioms `[]` · 2,627 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      ∃ x y,
        ¬Concise.NativeIncidencePlane.Origin
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f o x y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e i x y
```

### [ray_line](RayBuild.lean#L42)

Lean theorem · axioms `[]` · 2,627 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        ∀ (x : X),
          (∃ y,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f o x y ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e i x y) ↔
            ∃ a,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e a u x
```


## RayIncidence

### [plane_separates](RayIncidence.lean#L27)

Lean theorem · axioms `[]` · 452 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          Q e f o x y →
        ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [gap_iff](RayIncidence.lean#L41)

Lean theorem · axioms `[]` · 751 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o x y →
        ((¬∃ z,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K x z ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K y z) ↔
          ∃ i,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e i x y)
```

Local dependencies include `plane_separates`.


## RayScalar

### [scalar_of_ray](RayScalar.lean#L24)

Lean theorem · axioms `[]` · 2,627 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e i x y →
          ∃ j,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
              K i j
```


## RayPerp

### [ray_polarity](RayPerp.lean#L24)

Lean theorem · axioms `[]` · 2,628 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f e i v →
          ∀ (x : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e x u o ↔
              ∃ a,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e a v x
```

### [ray_orthogonal](RayPerp.lean#L51)

Lean theorem · axioms `[]` · 2,629 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b i j u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f e i v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e a u x →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e b v y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e x y o
```

Local dependencies include `ray_polarity`.


## RayQuadrance

### [turn_quadrance](RayQuadrance.lean#L24)

Lean theorem · axioms `[]` · 780 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f o x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e x x a →
        Concise.NativeIncidencePlane.Plus
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f a a b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SideQuadrance
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x y b
```


## RayCriteria

### [ray_test](RayCriteria.lean#L31)

Lean theorem · axioms `[]` · 2,632 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∃ x y,
        ¬Concise.NativeIncidencePlane.Origin
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f o x y ∧
            ¬∃ z,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K x z ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K y z) ↔
      ∃ i j,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
          K i j)
```

Local dependencies include `gap_iff`, `plane_separates`, `ray_of_outputs`, `scalar_of_ray`.

### [disjoint_iff_aligned](RayCriteria.lean#L43)

Lean theorem · axioms `[]` · 454 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          Q e f o x y →
        ((¬∃ z, Q x z ∧ Q y z) ↔ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y)
```

Local dependencies include `match_1_1`, `plane_separates`.

### [disjoint_iff_silent](RayCriteria.lean#L52)

Lean theorem · axioms `[]` · 455 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          Q e f o x y →
        ((¬∃ z, Q x z ∧ Q y z) ↔
          ∃ k,
            ¬Concise.NativeIncidencePlane.Origin Q k ∧
              Concise.NativeIncidencePlane.Same Q k o x ∧ Concise.NativeIncidencePlane.Same Q k o y)
```

Local dependencies include `disjoint_iff_aligned`, `match_1_1`, `plane_separates`.

### [disjoint_iff_spread](RayCriteria.lean#L63)

Lean theorem · axioms `[]` · 2,639 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o x y →
        ((¬∃ z,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K x z ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K y z) ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RaySpread
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e y x o)
```

Local dependencies include `disjoint_iff_aligned`, `match_1_1`, `plane_separates`.


## RaySplit

### [reversed](RaySplit.lean#L28)

Lean theorem · axioms `[]` · 403 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K j i
```

### [live_axis](RaySplit.lean#L32)

Lean theorem · axioms `[]` · 293 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {j u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Grid Q e f e j u → ¬Concise.NativeIncidencePlane.Origin Q u
```

### [project_split](RaySplit.lean#L41)

Lean theorem · axioms `[]` · 440 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q u →
      ∀ (x : X),
        ∃ a y z,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a u y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y z x ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e z u o ∧
                ∀ (b w t : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e b u w →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q w t x →
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e t u o → b = a
```

### [ray_split](RaySplit.lean#L65)

Lean theorem · axioms `[]` · 2,635 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f e i v →
          ∀ (x : X),
            have Q :=
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K;
            ∃ a b y z,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a u y ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e b v z ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y z x ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y z o ∧
                      ∀ (c d w t : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e c u w →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e d v t →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q w t x →
                              c = a ∧ d = b
```

Local dependencies include `live_axis`, `project_split`, `ray_orthogonal`, `ray_polarity`, `reversed`.


## RayUnit

### [self_cube_one](RayUnit.lean#L29)

Lean theorem · axioms `[]` · 574 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube Q e a e → a = e
```

### [unit_iff_perp](RayUnit.lean#L47)

Lean theorem · axioms `[]` · 2,707 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (a : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e y x a) →
      (K x y e ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e x y o)
```

Local dependencies include `self_cube_one`.


## RayMirror

### [exchange_line](RayMirror.lean#L28)

Lean theorem · axioms `[]` · 2,628 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a i j u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f e i v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e a u x →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f x y →
              ∃ b,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e b v y
```

### [eigen_perp](RayMirror.lean#L40)

Lean theorem · axioms `[]` · 2,636 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o x y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e i x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f x z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e x z o ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e y z o
```

Local dependencies include `exchange_line`, `ray_line`, `ray_orthogonal`, `ray_polarity`, `scalar_of_ray`.


## RayCells

### [mixed_self](RayCells.lean#L29)

Lean theorem · axioms `[]` · 426 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        Q e f x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          Q e f o x y →
        ∀ (a : X),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y z a ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e z y a
```

### [two_cells](RayCells.lean#L41)

Lean theorem · axioms `[]` · 2,744 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f x z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o x y →
          (K x z e ∧ K y z e ↔
            ¬∃ w,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K x w ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K y w)
```

Local dependencies include `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `exchange_line`, `gap_iff`, `match_1_1`, `mixed_self`, `plane_separates`, `ray_line`, `ray_orthogonal`, `ray_polarity`, `scalar_of_ray`, `self_cube_one`, `unit_iff_perp`.

### [cell_selection](RayCells.lean#L66)

Lean theorem · axioms `[]` · 3,079 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((∃ x y z,
        ¬Concise.NativeIncidencePlane.Origin
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f x z ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f o x y ∧
              K x z e ∧ K y z e) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K)
```

Local dependencies include `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `exchange_line`, `gap_iff`, `match_1_1`, `mixed_self`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `scalar_of_ray`, `self_cube_one`, `two_cells`, `unit_iff_perp`.


## RayRadius

### [move_radius](RayRadius.lean#L29)

Lean theorem · axioms `[]` · 2,626 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      K w w d →
        ∃ b y,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e b x y ∧
            K y y d
```

### [scaled_perp](RayRadius.lean#L45)

Lean theorem · axioms `[]` · 426 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e b y v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v o
```

### [separate_cells](RayRadius.lean#L53)

Lean theorem · axioms `[]` · 2,643 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K w w d →
      (∃ x z,
          K x x d ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f x z ∧
              K x z e) ∧
        ∃ x y z,
          K x x d ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f x z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f o x y ∧
                K y z e
```

Local dependencies include `live_axis`, `move_radius`, `scaled_perp`.


## RayNegative

### [negative_iff_perp](RayNegative.lean#L29)

Lean theorem · axioms `[]` · 2,706 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (a : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e y x a) →
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e false x y e ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e x y o)
```

Local dependencies include `self_cube_one`.

### [scale_back](RayNegative.lean#L61)

Lean theorem · axioms `[]` · 320 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y →
        ∃ b, Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e b y x
```


## RayTransport

### [along_scale](RayTransport.lean#L27)

Lean theorem · axioms `[]` · 318 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ¬Concise.NativeIncidencePlane.Origin Q x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y →
        ∃ b, Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e b x y
```

### [along_exchange](RayTransport.lean#L33)

Lean theorem · axioms `[]` · 2,715 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f y v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e a x y →
          K x u e → K y v e
```

Local dependencies include `scaled_perp`, `self_cube_one`, `unit_iff_perp`.

### [along_product](RayTransport.lean#L42)

Lean theorem · axioms `[]` · 2,720 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a u v w x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f y v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o x z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f o y w →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e a x y →
              K z u e → K w v e
```

Local dependencies include `mixed_self`, `scaled_perp`, `self_cube_one`, `unit_iff_perp`.

### [joint_radius](RayTransport.lean#L51)

Lean theorem · axioms `[]` · 3,089 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K →
      K w w d →
        ∃ x y z,
          K x x d ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f x z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f o x y ∧
                K x z e ∧ K y z e
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `exchange_line`, `gap_iff`, `match_1_1`, `mixed_self`, `move_radius`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `two_cells`, `unit_iff_perp`.

### [signed_product](RayTransport.lean#L60)

Lean theorem · axioms `[]` · 2,718 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o x y →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false y u e ↔
          K y u e)
```

Local dependencies include `mixed_self`, `negative_iff_perp`, `self_cube_one`, `unit_iff_perp`.


## RayCubic

### [fixed_cubic](RayCubic.lean#L29)

Lean theorem · axioms `[]` · 575 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b d : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube Q e a d →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube Q e b d → a = b
```

### [read_self](RayCubic.lean#L63)

Lean theorem · axioms `[]` · 2,706 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b d u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K x y d →
      K u v d →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x y a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e y x a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e u v b →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e v u b →
                a = b
```

Local dependencies include `fixed_cubic`.


## RayRetain

### [retain_half](RayRetain.lean#L29)

Lean theorem · axioms `[]` · 2,713 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d u x z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x z →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x u →
        K x z d → K u z d → d = e
```

Local dependencies include `fixed_cubic`, `read_self`.

### [half_perp](RayRetain.lean#L49)

Lean theorem · axioms `[]` · 451 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {u x z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
        Q x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x z o →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u z o
```

### [retain_two](RayRetain.lean#L60)

Lean theorem · axioms `[]` · 2,767 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f x z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o x y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e f o y u →
            ((∃ d, K x z d ∧ K y z d ∧ K u z d) ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RaySpread
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e y x o)
```

Local dependencies include `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `match_1_1`, `mixed_self`, `plane_separates`, `ray_line`, `ray_orthogonal`, `ray_polarity`, `read_self`, `retain_half`, `scalar_of_ray`, `self_cube_one`, `two_cells`, `unit_iff_perp`.


## RaySigned

### [partner_from_return](RaySigned.lean#L29)

Lean theorem · axioms `[]` · 2,563 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Partners K
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e false)
      e f o
```

### [signed_retention](RaySigned.lean#L37)

Lean theorem · axioms `[]` · 3,116 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K w w d →
      d ≠ e →
        ((have Q :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K;
          ∃ x y z u v t a,
            K x x d ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.UnitInterior
                  Q y ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false y y d ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q x y ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                        Q e f x z ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.HalfTurn
                          Q x u ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                            Q e f y v ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                              Q e f o y t ∧
                            K x z a ∧
                              K u z a ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false t v a) ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
            K)
```

Local dependencies include `along_exchange`, `along_product`, `along_scale`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `joint_radius`, `match_1_1`, `mixed_self`, `move_radius`, `negative_iff_perp`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `signed_product`, `two_cells`, `unit_iff_perp`.


## RayClassify

### [old_entry](RayClassify.lean#L29)

Lean theorem · axioms `[]` · 3,115 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d w : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K w w d →
      d ≠ e →
        ((have Q :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K;
          ∃ x z y u a,
            K x x d ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                  Q e f x z ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                    Q e f o x y ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                      Q e f o y u ∧
                    K x z a ∧ K y z a ∧ K u z a) ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
            K)
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `joint_radius`, `match_1_1`, `mixed_self`, `move_radius`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `two_cells`, `unit_iff_perp`.

### [two_lines](RayClassify.lean#L49)

Lean theorem · axioms `[]` · 2,786 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i j u v x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f e i v →
          ¬Concise.NativeIncidencePlane.Origin
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x →
            have Q :=
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K;
            (∃ z y w a,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                    Q e f x z ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                      Q e f o x y ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                        Q e f o y w ∧
                      K x z a ∧ K y z a ∧ K w z a) ↔
              (∃ b, Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e b u x) ∨
                ∃ c, Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e c v x
```

Local dependencies include `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `match_1_1`, `mixed_self`, `plane_separates`, `ray_line`, `ray_orthogonal`, `ray_polarity`, `read_self`, `retain_half`, `retain_two`, `reversed`, `scalar_of_ray`, `self_cube_one`, `two_cells`, `unit_iff_perp`.

### [lines_disjoint](RayClassify.lean#L79)

Lean theorem · axioms `[]` · 2,630 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b i j u v x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
        K i j →
      Concise.NativeIncidencePlane.Grid
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f e j u →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f e i v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e a u x →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e b v x →
              Concise.NativeIncidencePlane.Origin
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x
```

Local dependencies include `ray_orthogonal`, `ray_polarity`.

### [motion_measure](RayClassify.lean#L87)

Lean theorem · axioms `[]` · 793 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f o x y →
      ¬Concise.NativeIncidencePlane.Origin
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            x →
        have Q :=
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K;
        ∃ a b,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x a ∧
            Concise.NativeIncidencePlane.Plus Q e f a a b ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SideQuadrance
                  Q e x y b ∧
                ¬Concise.NativeIncidencePlane.Origin Q b ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

Local dependencies include `plane_separates`, `turn_quadrance`.


## RayInside

### [inside](RayInside.lean#L29)

Lean theorem · axioms `[]` · 3,282 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K e e d →
      K x x d →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Hull
            K
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
              K 1)
            x ∧
          ∀ (S : X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Fixed
                K S →
              S x
```

### [individual_inside](RayInside.lean#L39)

Lean theorem · axioms `[]` · 3,305 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    have Q :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K;
    have U :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Hull
        K
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
          K 1);
    ∃ d,
      K e e d ∧
        d ≠ e ∧
          (∃ x z,
              K x x d ∧
                U x ∧
                  U z ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                        Q e f x z ∧
                      K x z e) ∧
            ∃ x y z,
              K x x d ∧
                U x ∧
                  U y ∧
                    U z ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                          Q e f x z ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                            Q e f o x y ∧
                          K y z e
```

Local dependencies include `inside`, `live_axis`, `move_radius`, `scaled_perp`, `separate_cells`.

### [inside_iff](RayInside.lean#L56)

Lean theorem · axioms `[]` · 3,676 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have U :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Hull
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
            K 1);
      ∃ x z y u a,
        U x ∧
          U z ∧
            U y ∧
              U u ∧
                U a ∧
                  ¬Concise.NativeIncidencePlane.Origin Q x ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                        Q e f x z ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                          Q e f o x y ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                            Q e f o y u ∧
                          K x z a ∧ K y z a ∧ K u z a) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K)
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `joint_radius`, `live_axis`, `match_1_1`, `mixed_self`, `move_radius`, `old_entry`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `separate_cells`, `two_cells`, `unit_iff_perp`.

### [fixed_states](RayInside.lean#L76)

Lean theorem · axioms `[]` · 3,677 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      ∃ x z y u a,
        (∀ (S : X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Fixed
                K S →
              S x ∧ S z ∧ S y ∧ S u ∧ S a) ∧
          ¬Concise.NativeIncidencePlane.Origin Q x ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                Q e f x z ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                  Q e f o x y ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                    Q e f o y u ∧
                  K x z a ∧ K y z a ∧ K u z a) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K)
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `inside_iff`, `joint_radius`, `live_axis`, `match_1_1`, `mixed_self`, `move_radius`, `old_entry`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `separate_cells`, `two_cells`, `unit_iff_perp`.


## RayTranspose

### [compact_link](RayTranspose.lean#L29)

Lean theorem · axioms `[]` · 2,637 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (K x y o ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K x y)
```

### [cancel_offset](RayTranspose.lean#L40)

Lean theorem · axioms `[]` · 370 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b c d : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f a b o →
      Concise.NativeIncidencePlane.Plus Q e f b c d → Concise.NativeIncidencePlane.Plus Q e f a d c
```

### [transpose_forms](RayTranspose.lean#L51)

Lean theorem · axioms `[]` · 483 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {c u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
        Q e f o x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          Q e f o y v →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e true u y c ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e false x v c)
```

Local dependencies include `cancel_offset`.

### [transpose_labels](RayTranspose.lean#L71)

Lean theorem · axioms `[]` · 2,620 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o b u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f o x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o y v →
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false x v b ↔
          ∃ a,
            K u y a ∧
              (Concise.NativeIncidencePlane.Origin
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    a ∧
                  Concise.NativeIncidencePlane.Origin
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    b ∨
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e a b))
```

Local dependencies include `cancel_offset`, `transpose_forms`.

### [transpose_pole](RayTranspose.lean#L83)

Lean theorem · axioms `[]` · 2,621 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f o x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o y v →
        (K u y o ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false x v o)
```

Local dependencies include `cancel_offset`, `transpose_forms`, `transpose_labels`.


## RayAxes

### [axes_determine](RayAxes.lean#L29)

Lean theorem · axioms `[]` · 2,638 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (a b : X),
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o a b →
          (K u a o ↔ K v a o) ∧ (K u b o ↔ K v b o)) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        u v
```

Local dependencies include `compact_link`.

### [paired_axes](RayAxes.lean#L45)

Lean theorem · axioms `[]` · 2,627 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b u v x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e f o x v →
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o a b →
          (∀ (d : X), (K u a d ↔ K x b d) ∧ (K u b d ↔ K x a d) ∧ (K v b d ↔ K x a d)) ∧
            (K v a o ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e false x b o)
```

Local dependencies include `cancel_offset`, `transpose_forms`, `transpose_labels`, `transpose_pole`.

### [self_axes](RayAxes.lean#L61)

Lean theorem · axioms `[]` · 2,655 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f x u ↔
      ∀ (a b : X),
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o a b →
          (K u a o ↔ K x b o) ∧ (K u b o ↔ K x a o))
```

Local dependencies include `axes_determine`, `cancel_offset`, `compact_link`, `paired_axes`, `transpose_forms`, `transpose_labels`, `transpose_pole`.

### [skew_axes](RayAxes.lean#L82)

Lean theorem · axioms `[]` · 2,655 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o v x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e f o x v ↔
      ∀ (a b : X),
        Concise.NativeIncidencePlane.Grid
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f o a b →
          (K v a o ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e false x b o) ∧
            (K v b o ↔ K x a o))
```

Local dependencies include `axes_determine`, `cancel_offset`, `compact_link`, `paired_axes`, `transpose_forms`, `transpose_labels`, `transpose_pole`.


## RayProbe

### [probe_roots](RayProbe.lean#L30)

Lean theorem · axioms `[]` · 3,005 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have M := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
      ∃ x y,
        x ≠ o ∧
          (∀ (a b : X),
              Concise.NativeIncidencePlane.Grid Q e f o a b → (K y a o ↔ M x b o) ∧ (K y b o ↔ K x a o)) ∧
            ¬∃ z, K x z o ∧ K y z o) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K)
```

Local dependencies include `axes_determine`, `cancel_offset`, `compact_link`, `gap_iff`, `paired_axes`, `plane_separates`, `ray_of_outputs`, `ray_test`, `scalar_of_ray`, `skew_axes`, `transpose_forms`, `transpose_labels`, `transpose_pole`.

### [probe_return](RayProbe.lean#L50)

Lean theorem · axioms `[]` · 3,687 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ((have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      have M := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
      have U :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Hull
          K
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
            K 1);
      ∃ x z y u d,
        x ≠ o ∧
          U x ∧
            U z ∧
              U y ∧
                U u ∧
                  U d ∧
                    (∀ (a b : X),
                        Concise.NativeIncidencePlane.Grid Q e f o a b →
                          (K z a o ↔ K x b o) ∧
                            (K z b o ↔ K x a o) ∧
                              (K y a o ↔ M x b o) ∧
                                (K y b o ↔ K x a o) ∧ (K u a o ↔ M y b o) ∧ (K u b o ↔ K y a o)) ∧
                      K x z d ∧ K y z d ∧ K u z d) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K)
```

Local dependencies include `along_exchange`, `along_product`, `axes_determine`, `cancel_offset`, `cell_selection`, `compact_link`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `inside_iff`, `joint_radius`, `live_axis`, `match_1_1`, `mixed_self`, `move_radius`, `old_entry`, `paired_axes`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `scalar_of_ray`, `scaled_perp`, `self_axes`, `self_cube_one`, `separate_cells`, `skew_axes`, `transpose_forms`, `transpose_labels`, `transpose_pole`, `two_cells`, `unit_iff_perp`.


## RayModels

### [retained_operator](RayModels.lean#L25)

Lean theorem · axioms `[]` · 3,990 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    have Q :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K;
    ∃ x z y u a,
      ¬Concise.NativeIncidencePlane.Origin Q x ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
            Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf x z ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
              Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po x y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po y u ∧
              K x z a ∧ K y z a ∧ K u z a) ↔
    ∃ J,
      (∀ (v : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
          J (Concise.ClaudeModel.CycleForms.boost v x) = Concise.ClaudeModel.CycleForms.boost v (J x)) ∧
        ∀ (x : Concise.ClaudeModel.P3 F), J (J x) = Concise.ClaudeModel.CycleForms.act (-𝟙) x
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `fixed_states`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `inside_iff`, `joint_radius`, `live_axis`, `match_1_1`, `mixed_self`, `move_radius`, `old_entry`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `separate_cells`, `two_cells`, `unit_iff_perp`.

### [retained_complex](RayModels.lean#L45)

Lean theorem · axioms `[]` · 5,132 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
have Q :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
    K;
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
    K ∧
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      K ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
        K K ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
        ∃ x z y u a,
          (∀ (S : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Fixed
                  K S →
                S x ∧ S z ∧ S y ∧ S u ∧ S a) ∧
            ¬Concise.NativeIncidencePlane.Origin Q x ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                  Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf x z ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                    Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po x y ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                      Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po y u ∧
                    K x z a ∧ K y z a ∧ K u z a
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `fixed_states`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `inside_iff`, `joint_radius`, `live_axis`, `match_1_1`, `mixed_self`, `move_radius`, `old_entry`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `separate_cells`, `two_cells`, `unit_iff_perp`.

### [unique_without_retention](RayModels.lean#L60)

Lean theorem · axioms `[]` · 5,273 declarations in closure.

```lean
∃ D x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  have Q :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
      K;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K ∧
      (∀ (x : Concise.ClaudeModel.Pt D),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Generated
            K x) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
            K K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
            ¬∃ x_1 z y u a,
                ¬Concise.NativeIncidencePlane.Origin Q x_1 ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                      Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf x_1 z ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                        Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po x_1 y ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                          Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po y u ∧
                        K x_1 z a ∧ K y z a ∧ K u z a
```

Local dependencies include `along_exchange`, `along_product`, `cell_selection`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `eigen_perp`, `exchange_line`, `fixed_cubic`, `fixed_states`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `inside_iff`, `joint_radius`, `live_axis`, `match_1_1`, `mixed_self`, `move_radius`, `old_entry`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `retain_half`, `retain_two`, `retained_operator`, `scalar_of_ray`, `scaled_perp`, `self_cube_one`, `separate_cells`, `two_cells`, `unit_iff_perp`.


## BalanceGram

### [secGram](BalanceGram.lean#L13)

Lean def · axioms `[]` · 40 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → F
```

### [stepSum](BalanceGram.lean#L18)

Lean def · axioms `[]` · 39 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F
```

### [stepShift](BalanceGram.lean#L21)

Lean def · axioms `[]` · 30 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F
```

### [section_projections](BalanceGram.lean#L25)

Lean theorem · axioms `[]` · 117 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d * q = 𝟙 →
    ∀ (v : Concise.ClaudeModel.Pt F),
      have x := Concise.FieldModel.SectionGram.secGram d v Concise.ClaudeModel.pe;
      have y := q * Concise.FieldModel.SectionGram.secGram d v Concise.ClaudeModel.pf;
      Concise.FieldModel.SectionGram.stepSum q v = (x, y) ∧
        Concise.FieldModel.SectionGram.secGram d (v.fst + -x, v.snd) Concise.ClaudeModel.pe = 𝟘 ∧
          Concise.FieldModel.SectionGram.secGram d (v.fst, v.snd + -y) Concise.ClaudeModel.pf = 𝟘
```

Local dependencies include `secGram`, `stepSum`.

### [section_swap](BalanceGram.lean#L43)

Lean theorem · axioms `[]` · 96 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d : F},
  d† = d →
    ∀ (v w : Concise.ClaudeModel.Pt F),
      (Concise.FieldModel.SectionGram.secGram d v w)† = Concise.FieldModel.SectionGram.secGram d w v
```

Local dependencies include `secGram`.

### [section_shifted](BalanceGram.lean#L49)

Lean theorem · axioms `[]` · 57 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d * q = 𝟙 →
    ∀ (v w : Concise.ClaudeModel.Pt F),
      Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) w =
        (v.snd + q * v.fst) * w.fst† + (v.snd + v.fst) * w.snd†
```

Local dependencies include `secGram`, `stepShift`.

### [section_adjoint](BalanceGram.lean#L54)

Lean theorem · axioms `[]` · 101 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d† = d →
    d * q = 𝟙 →
      ∀ (v w : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) w =
          Concise.FieldModel.SectionGram.secGram d v (Concise.FieldModel.SectionGram.stepShift q w)
```

Local dependencies include `secGram`, `section_shifted`, `section_swap`, `stepShift`.

### [section_square](BalanceGram.lean#L60)

Lean theorem · axioms `[]` · 33 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F) (v : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionGram.stepShift q (Concise.FieldModel.SectionGram.stepShift q v) =
    Concise.ClaudeModel.sm q v
```

Local dependencies include `stepShift`.

### [section_twice](BalanceGram.lean#L63)

Lean theorem · axioms `[]` · 104 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d† = d →
    d * q = 𝟙 →
      ∀ (v w : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v)
            (Concise.FieldModel.SectionGram.stepShift q w) =
          q * Concise.FieldModel.SectionGram.secGram d v w
```

Local dependencies include `secGram`, `section_adjoint`, `section_shifted`, `section_square`, `section_swap`, `stepShift`.

### [section_add_left](BalanceGram.lean#L68)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d q : F) (v w : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v) w =
    Concise.FieldModel.SectionGram.secGram d v w +
      Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) w
```

Local dependencies include `secGram`, `stepShift`, `stepSum`.

### [section_add_right](BalanceGram.lean#L72)

Lean theorem · axioms `[]` · 96 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d q : F) (v w : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionGram.secGram d v (Concise.FieldModel.SectionGram.stepSum q w) =
    Concise.FieldModel.SectionGram.secGram d v w +
      Concise.FieldModel.SectionGram.secGram d v (Concise.FieldModel.SectionGram.stepShift q w)
```

Local dependencies include `secGram`, `stepShift`, `stepSum`.

### [section_norm_update](BalanceGram.lean#L76)

Lean theorem · axioms `[]` · 110 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d† = d →
    d * q = 𝟙 →
      ∀ (v : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v)
            (Concise.FieldModel.SectionGram.stepSum q v) =
          (𝟙 + q) * Concise.FieldModel.SectionGram.secGram d v v +
            Concise.ClaudeModel.two *
              Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) v
```

Local dependencies include `secGram`, `section_add_left`, `section_add_right`, `section_adjoint`, `section_shifted`, `section_square`, `section_swap`, `section_twice`, `stepShift`, `stepSum`.

### [section_moment_update](BalanceGram.lean#L83)

Lean theorem · axioms `[]` · 110 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d† = d →
    d * q = 𝟙 →
      ∀ (v : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.SectionGram.secGram d
            (Concise.FieldModel.SectionGram.stepShift q (Concise.FieldModel.SectionGram.stepSum q v))
            (Concise.FieldModel.SectionGram.stepSum q v) =
          (𝟙 + q) *
              Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) v +
            Concise.ClaudeModel.two * q * Concise.FieldModel.SectionGram.secGram d v v
```

Local dependencies include `secGram`, `section_add_left`, `section_add_right`, `section_adjoint`, `section_shifted`, `section_square`, `section_swap`, `section_twice`, `stepShift`, `stepSum`.


## BalanceResponse

### [section_table](BalanceResponse.lean#L13)

Lean theorem · axioms `[]` · 97 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (z v w : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionGram.secGram (Concise.FieldModel.compactPoint z z).fst v w =
    (v.fst * (Concise.FieldModel.compactPoint Concise.ClaudeModel.po Concise.ClaudeModel.po).fst +
          v.snd * (Concise.FieldModel.compactPoint z Concise.ClaudeModel.po).fst) *
        w.fst† +
      (v.fst * (Concise.FieldModel.compactPoint Concise.ClaudeModel.po z).fst +
          v.snd * (Concise.FieldModel.compactPoint z z).fst) *
        w.snd†
```

Local dependencies include `secGram`.

### [section_read_fixed](BalanceResponse.lean#L25)

Lean theorem · axioms `[]` · 107 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q p : F},
  d† = d →
    d * q = 𝟙 →
      ∀ {v : Concise.ClaudeModel.Pt F},
        Concise.FieldModel.SectionGram.secGram d v v ≠ 𝟘 →
          Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) v =
              p * Concise.FieldModel.SectionGram.secGram d v v →
            p† = p
```

Local dependencies include `secGram`, `section_adjoint`, `section_shifted`, `section_swap`, `stepShift`.

### [section_read_law](BalanceResponse.lean#L32)

Lean theorem · axioms `[]` · 123 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q p : F},
  d† = d →
    d * q = 𝟙 →
      ∀ {v : Concise.ClaudeModel.Pt F},
        Concise.FieldModel.SectionGram.secGram d v v ≠ 𝟘 →
          Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) v =
              p * Concise.FieldModel.SectionGram.secGram d v v →
            (Concise.FieldModel.SectionGram.secGram d
                  (Concise.FieldModel.SectionGram.stepShift q (Concise.FieldModel.SectionGram.stepSum q v))
                  (Concise.FieldModel.SectionGram.stepSum q v) =
                p *
                  Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v)
                    (Concise.FieldModel.SectionGram.stepSum q v) ↔
              p * p = q)
```

Local dependencies include `secGram`, `section_add_left`, `section_add_right`, `section_adjoint`, `section_moment_update`, `section_norm_update`, `section_shifted`, `section_square`, `section_swap`, `section_twice`, `stepShift`, `stepSum`.

### [section_root_choice](BalanceResponse.lean#L51)

Lean theorem · axioms `[]` · 104 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  (∃ p, p† = p ∧ p * p = q) → ∃ p, p† = p ∧ p * p = q ∧ 𝟙 + p ≠ 𝟘
```

### [section_response_iff](BalanceResponse.lean#L62)

Lean theorem · axioms `[]` · 150 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d q : F},
  d† = d →
    d * q = 𝟙 →
      ((∃ v p,
          Concise.FieldModel.SectionGram.secGram d v v ≠ 𝟘 ∧
            Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v)
                  (Concise.FieldModel.SectionGram.stepSum q v) ≠
                𝟘 ∧
              Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) v =
                  p * Concise.FieldModel.SectionGram.secGram d v v ∧
                Concise.FieldModel.SectionGram.secGram d
                    (Concise.FieldModel.SectionGram.stepShift q (Concise.FieldModel.SectionGram.stepSum q v))
                    (Concise.FieldModel.SectionGram.stepSum q v) =
                  p *
                    Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v)
                      (Concise.FieldModel.SectionGram.stepSum q v)) ↔
        ∃ p, p† = p ∧ p * p = q)
```

Local dependencies include `secGram`, `section_add_left`, `section_add_right`, `section_adjoint`, `section_moment_update`, `section_norm_update`, `section_read_fixed`, `section_read_law`, `section_root_choice`, `section_shifted`, `section_square`, `section_swap`, `section_twice`, `stepShift`, `stepSum`.


## BalancePower

### [stepIter](BalancePower.lean#L14)

Lean def · axioms `[]` · 44 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Nat → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F
```

Local dependencies include `stepSum`.

### [coeffs](BalancePower.lean#L18)

Lean def · axioms `[]` · 44 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Nat → Concise.ClaudeModel.Pt F
```

### [coeffs_start](BalancePower.lean#L24)

Lean theorem · axioms `[]` · 50 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F), Concise.FieldModel.SectionPower.coeffs q 0 = (𝟙, 𝟙)
```

Local dependencies include `coeffs`.

### [coeffs_next](BalancePower.lean#L26)

Lean theorem · axioms `[]` · 61 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F) (n : Nat),
  Concise.FieldModel.SectionPower.coeffs q (n + 1) =
    ((Concise.FieldModel.SectionPower.coeffs q n).fst * (Concise.FieldModel.SectionPower.coeffs q n).fst +
        q *
          ((Concise.FieldModel.SectionPower.coeffs q n).snd *
            (Concise.FieldModel.SectionPower.coeffs q n).snd),
      (Concise.FieldModel.SectionPower.coeffs q n).fst * (Concise.FieldModel.SectionPower.coeffs q n).snd +
        (Concise.FieldModel.SectionPower.coeffs q n).fst * (Concise.FieldModel.SectionPower.coeffs q n).snd)
```

Local dependencies include `coeffs`.

### [stepIter_add](BalancePower.lean#L31)

Lean theorem · axioms `[]` · 64 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F) (m n : Nat) (v : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionPower.stepIter q (m + n) v =
    Concise.FieldModel.SectionPower.stepIter q n (Concise.FieldModel.SectionPower.stepIter q m v)
```

Local dependencies include `stepIter`, `stepSum`.

### [section_power](BalancePower.lean#L39)

Lean theorem · axioms `[]` · 134 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F) (n : Nat) (v : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionPower.stepIter q (2 ^ n) v =
    ((Concise.FieldModel.SectionPower.coeffs q n).fst * v.fst +
        (Concise.FieldModel.SectionPower.coeffs q n).snd * v.snd,
      q * (Concise.FieldModel.SectionPower.coeffs q n).snd * v.fst +
        (Concise.FieldModel.SectionPower.coeffs q n).fst * v.snd)
```

Local dependencies include `coeffs`, `coeffs_next`, `stepIter`, `stepIter_add`, `stepSum`.

### [section_columns](BalancePower.lean#L56)

Lean theorem · axioms `[]` · 138 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F) (n : Nat),
  Concise.FieldModel.SectionPower.stepIter q (2 ^ n) Concise.ClaudeModel.pe =
      ((Concise.FieldModel.SectionPower.coeffs q n).fst,
        q * (Concise.FieldModel.SectionPower.coeffs q n).snd) ∧
    Concise.FieldModel.SectionPower.stepIter q (2 ^ n) Concise.ClaudeModel.pf =
      ((Concise.FieldModel.SectionPower.coeffs q n).snd, (Concise.FieldModel.SectionPower.coeffs q n).fst)
```

Local dependencies include `coeffs`, `coeffs_next`, `section_power`, `stepIter`, `stepIter_add`, `stepSum`.


## BalanceCone

### [Cone](BalanceCone.lean#L19)

Lean def · axioms `[]` · 26 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Prop
```

### [cone_from_axis](BalanceCone.lean#L21)

Lean theorem · axioms `[]` · 2,241 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a : F),
  Concise.FieldModel.SectionBalance.Cone a ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SquareValue
      Concise.ClaudeModel.Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf (a, 𝟘)
```

Local dependencies include `Cone`.

### [cone_one](BalanceCone.lean#L24)

Lean theorem · axioms `[]` · 46 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FieldModel.SectionBalance.Cone 𝟙
```

Local dependencies include `Cone`.

### [cone_zero](BalanceCone.lean#L26)

Lean theorem · axioms `[]` · 67 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FieldModel.SectionBalance.Cone 𝟘
```

Local dependencies include `Cone`.

### [cone_diff](BalanceCone.lean#L28)

Lean theorem · axioms `[]` · 68 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a : F), Concise.FieldModel.SectionBalance.Cone (a + -a)
```

Local dependencies include `Cone`, `cone_zero`.

### [cone_fixed](BalanceCone.lean#L30)

Lean theorem · axioms `[]` · 42 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F}, Concise.FieldModel.SectionBalance.Cone a → a† = a
```

Local dependencies include `Cone`.

### [cone_join](BalanceCone.lean#L34)

Lean theorem · axioms `[]` · 41 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a →
    Concise.FieldModel.SectionBalance.Cone b → Concise.FieldModel.SectionBalance.Cone (a + b)
```

Local dependencies include `Cone`.

### [cone_prod](BalanceCone.lean#L39)

Lean theorem · axioms `[]` · 87 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a →
    Concise.FieldModel.SectionBalance.Cone b → Concise.FieldModel.SectionBalance.Cone (a * b)
```

Local dependencies include `Cone`.

### [cone_sq](BalanceCone.lean#L44)

Lean theorem · axioms `[]` · 33 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F},
  a† = a → Concise.FieldModel.SectionBalance.Cone (a * a)
```

Local dependencies include `Cone`.

### [cone_two](BalanceCone.lean#L46)

Lean theorem · axioms `[]` · 62 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.SectionBalance.Cone Concise.ClaudeModel.two
```

Local dependencies include `Cone`, `cone_join`, `cone_one`.

### [cone_strict](BalanceCone.lean#L48)

Lean theorem · axioms `[]` · 72 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a → Concise.FieldModel.SectionBalance.Cone b → a ≠ 𝟘 → a + b ≠ 𝟘
```

Local dependencies include `Cone`.

### [cone_inv](BalanceCone.lean#L55)

Lean theorem · axioms `[]` · 94 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a → a * b = 𝟙 → Concise.FieldModel.SectionBalance.Cone b
```

Local dependencies include `Cone`, `cone_fixed`, `cone_prod`, `cone_sq`.

### [cone_divide](BalanceCone.lean#L60)

Lean theorem · axioms `[]` · 99 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a →
    a ≠ 𝟘 → Concise.FieldModel.SectionBalance.Cone (a * b) → Concise.FieldModel.SectionBalance.Cone b
```

Local dependencies include `Cone`, `cone_fixed`, `cone_inv`, `cone_prod`, `cone_sq`.

### [cone_chain](BalanceCone.lean#L63)

Lean theorem · axioms `[]` · 80 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b c : F},
  Concise.FieldModel.SectionBalance.Cone (a + -b) →
    Concise.FieldModel.SectionBalance.Cone (b + -c) → Concise.FieldModel.SectionBalance.Cone (a + -c)
```

Local dependencies include `Cone`, `cone_join`.

### [cone_up](BalanceCone.lean#L67)

Lean theorem · axioms `[]` · 79 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone (a + -b) →
    Concise.FieldModel.SectionBalance.Cone b → Concise.FieldModel.SectionBalance.Cone a
```

Local dependencies include `Cone`, `cone_join`.

### [cone_complement](BalanceCone.lean#L71)

Lean theorem · axioms `[]` · 72 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a → Concise.FieldModel.SectionBalance.Cone b → a + b = 𝟘 → a = 𝟘
```

Local dependencies include `Cone`.

### [cone_forces](BalanceCone.lean#L76)

Lean theorem · axioms `[]` · 100 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a →
    Concise.FieldModel.SectionBalance.Cone b → a ≠ 𝟘 → a * a = b * b → a = b
```

Local dependencies include `Cone`, `cone_strict`.


## BalanceArch

### [mark](BalanceArch.lean#L19)

Lean def · axioms `[]` · 31 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Nat → F
```

### [mark_zero](BalanceArch.lean#L22)

Lean theorem · axioms `[]` · 37 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F], Concise.FieldModel.SectionArch.mark 0 = 𝟘
```

Local dependencies include `mark`.

### [mark_succ](BalanceArch.lean#L24)

Lean theorem · axioms `[]` · 33 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] (n : Nat),
  Concise.FieldModel.SectionArch.mark n.succ = Concise.FieldModel.SectionArch.mark n + 𝟙
```

Local dependencies include `mark`.

### [mark_norm](BalanceArch.lean#L27)

Lean theorem · axioms `[]` · 100 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] (n : Nat), ∃ b, b * b† = Concise.FieldModel.SectionArch.mark n
```

Local dependencies include `mark`, `mark_succ`.

### [mark_recovered](BalanceArch.lean#L38)

Lean theorem · axioms `[]` · 2,929 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.ClaudeModel.Pt F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.Mark
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          Concise.FieldModel.compactPoint))
      Concise.ClaudeModel.pe x ↔
    ∃ n, x = (Concise.FieldModel.SectionArch.mark n, 𝟘)
```

Local dependencies include `mark`.

### [mark_bound_norm](BalanceArch.lean#L58)

Lean theorem · axioms `[]` · 3,619 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (a : F), ∃ n b, a * a† + b * b† = Concise.FieldModel.SectionArch.mark n
```

Local dependencies include `mark`, `mark_recovered`.

### [mark_arch](BalanceArch.lean#L76)

Lean theorem · axioms `[]` · 3,621 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {w : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    (∃ a, a * a† = w) → (∀ (n : Nat), ∃ b, b * b† = 𝟙 + -(Concise.FieldModel.SectionArch.mark n * w)) → w = 𝟘
```

Local dependencies include `mark`, `mark_bound_norm`, `mark_recovered`, `mark_succ`.


## BalanceColumns

### [limitsAt](BalanceColumns.lean#L23)

Lean def · axioms `[]` · 46 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Nat → Concise.ClaudeModel.Pt F
```

Local dependencies include `coeffs`.

### [col_live](BalanceColumns.lean#L28)

Lean theorem · axioms `[]` · 132 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    ∀ (n : Nat),
      have w := Concise.FieldModel.SectionPower.coeffs q n;
      Concise.FieldModel.SectionBalance.Cone w.fst ∧
        Concise.FieldModel.SectionBalance.Cone w.snd ∧ w.fst ≠ 𝟘 ∧ w.snd ≠ 𝟘
```

Local dependencies include `Cone`, `coeffs`, `cone_join`, `cone_one`, `cone_prod`, `cone_strict`.

### [slope_facts](BalanceColumns.lean#L41)

Lean theorem · axioms `[]` · 138 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    ∀ (n : Nat),
      have w := Concise.FieldModel.SectionPower.coeffs q n;
      have r := Concise.FieldModel.SectionBalance.limitsAt q n;
      Concise.FieldModel.SectionBalance.Cone r.fst ∧
        Concise.FieldModel.SectionBalance.Cone r.snd ∧
          r.fst ≠ 𝟘 ∧ w.snd * r.fst = w.fst ∧ w.fst * r.snd = q * w.snd ∧ r.fst * r.snd = q
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `limitsAt`.

### [start_slopes](BalanceColumns.lean#L62)

Lean theorem · axioms `[]` · 67 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (q : F),
  Concise.FieldModel.SectionBalance.limitsAt q 0 = (𝟙, q)
```

Local dependencies include `coeffs`, `limitsAt`.

### [dyadic_slopes](BalanceColumns.lean#L67)

Lean theorem · axioms `[]` · 172 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    ∀ (n : Nat),
      have A := Concise.FieldModel.SectionPower.stepIter q (2 ^ n) Concise.ClaudeModel.pe;
      have B := Concise.FieldModel.SectionPower.stepIter q (2 ^ n) Concise.ClaudeModel.pf;
      A.fst ≠ 𝟘 ∧
        B.fst ≠ 𝟘 ∧
          B.fst * (Concise.FieldModel.SectionBalance.limitsAt q n).fst = B.snd ∧
            A.fst * (Concise.FieldModel.SectionBalance.limitsAt q n).snd = A.snd
```

Local dependencies include `Cone`, `coeffs`, `coeffs_next`, `col_live`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `limitsAt`, `section_columns`, `section_power`, `slope_facts`, `stepIter`, `stepIter_add`, `stepSum`.

### [next_slope](BalanceColumns.lean#L79)

Lean theorem · axioms `[]` · 145 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    ∀ (n : Nat),
      (Concise.FieldModel.SectionBalance.limitsAt q (n + 1)).fst +
          (Concise.FieldModel.SectionBalance.limitsAt q (n + 1)).fst =
        (Concise.FieldModel.SectionBalance.limitsAt q n).fst +
          (Concise.FieldModel.SectionBalance.limitsAt q n).snd
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `limitsAt`, `slope_facts`.


## BalanceNesting

### [nested_step](BalanceNesting.lean#L23)

Lean theorem · axioms `[]` · 133 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {u l m t : F},
  Concise.FieldModel.SectionBalance.Cone m →
    Concise.FieldModel.SectionBalance.Cone l →
      m ≠ 𝟘 →
        m + m = u + l →
          m * t = u * l →
            Concise.FieldModel.SectionBalance.Cone (u + -l) →
              Concise.FieldModel.SectionBalance.Cone (u + -m) ∧
                Concise.FieldModel.SectionBalance.Cone (t + -l) ∧
                  Concise.FieldModel.SectionBalance.Cone (m + -t) ∧
                    Concise.FieldModel.SectionBalance.Cone (u + -l + -(m + -t + (m + -t)))
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`.

### [slope_order](BalanceNesting.lean#L47)

Lean theorem · axioms `[]` · 175 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      ∀ (n : Nat),
        have s := Concise.FieldModel.SectionBalance.limitsAt q n;
        Concise.FieldModel.SectionBalance.Cone (s.fst + -s.snd) ∧
          Concise.FieldModel.SectionBalance.Cone (𝟙 + -s.fst)
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `limitsAt`, `nested_step`, `next_slope`, `slope_facts`, `start_slopes`.

### [slope_contract](BalanceNesting.lean#L60)

Lean theorem · axioms `[]` · 176 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      ∀ (n : Nat),
        have s := Concise.FieldModel.SectionBalance.limitsAt q n;
        have t := Concise.FieldModel.SectionBalance.limitsAt q (n + 1);
        Concise.FieldModel.SectionBalance.Cone (s.fst + -t.fst) ∧
          Concise.FieldModel.SectionBalance.Cone (t.snd + -s.snd) ∧
            Concise.FieldModel.SectionBalance.Cone (s.fst + -s.snd + -(t.fst + -t.snd + (t.fst + -t.snd)))
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `limitsAt`, `nested_step`, `next_slope`, `slope_facts`, `slope_order`, `start_slopes`.

### [gap_advances](BalanceNesting.lean#L71)

Lean theorem · axioms `[]` · 106 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b c : F},
  Concise.FieldModel.SectionBalance.Cone (𝟙 + -((a + 𝟙) * b)) →
    Concise.FieldModel.SectionBalance.Cone a →
      Concise.FieldModel.SectionBalance.Cone (b + -(c + c)) →
        Concise.FieldModel.SectionBalance.Cone c →
          Concise.FieldModel.SectionBalance.Cone (𝟙 + -((a + 𝟙 + 𝟙) * c))
```

Local dependencies include `Cone`, `cone_join`, `cone_one`, `cone_prod`.

### [slope_rate](BalanceNesting.lean#L79)

Lean theorem · axioms `[]` · 182 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      ∀ (n : Nat),
        have s := Concise.FieldModel.SectionBalance.limitsAt q n;
        Concise.FieldModel.SectionBalance.Cone
          (𝟙 + -((Concise.FieldModel.SectionArch.mark n + 𝟙) * (s.fst + -s.snd)))
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `gap_advances`, `limitsAt`, `mark`, `mark_norm`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_order`, `start_slopes`.


## BalanceError

### [enclosed_error](BalanceError.lean#L22)

Lean theorem · axioms `[]` · 116 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p q u l : F},
  Concise.FieldModel.SectionBalance.Cone u →
    Concise.FieldModel.SectionBalance.Cone l →
      Concise.FieldModel.SectionBalance.Cone (𝟙 + -u) →
        Concise.FieldModel.SectionBalance.Cone (p + -l) →
          Concise.FieldModel.SectionBalance.Cone (u + -p) →
            u * l = q → Concise.FieldModel.SectionBalance.Cone (u + -l + -((p * p + -q) * (p * p + -q)†))
```

Local dependencies include `Cone`, `cone_chain`, `cone_fixed`, `cone_join`, `cone_prod`, `cone_up`.

### [error_rate](BalanceError.lean#L50)

Lean theorem · axioms `[]` · 128 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} (n : Nat),
  Concise.FieldModel.SectionBalance.Cone (𝟙 + -((Concise.FieldModel.SectionArch.mark n + 𝟙) * a)) →
    Concise.FieldModel.SectionBalance.Cone (a + -b) →
      Concise.FieldModel.SectionBalance.Cone a →
        Concise.FieldModel.SectionBalance.Cone (𝟙 + -(Concise.FieldModel.SectionArch.mark n * b))
```

Local dependencies include `Cone`, `cone_join`, `cone_prod`, `mark`, `mark_norm`, `mark_succ`.

### [column_accuracy](BalanceError.lean#L59)

Lean theorem · axioms `[]` · 186 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      ∀ (n : Nat),
        Concise.FieldModel.SectionBalance.Cone (p + -(Concise.FieldModel.SectionBalance.limitsAt q n).snd) →
          Concise.FieldModel.SectionBalance.Cone ((Concise.FieldModel.SectionBalance.limitsAt q n).fst + -p) →
            Concise.FieldModel.SectionBalance.Cone
              (𝟙 + -(Concise.FieldModel.SectionArch.mark n * ((p * p + -q) * (p * p + -q)†)))
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `enclosed_error`, `error_rate`, `gap_advances`, `limitsAt`, `mark`, `mark_norm`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.

### [Between](BalanceError.lean#L67)

Lean def · axioms `[]` · 54 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → Prop
```

Local dependencies include `Cone`, `coeffs`, `limitsAt`.

### [meeting_root](BalanceError.lean#L69)

Lean theorem · axioms `[]` · 3,661 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p q : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.SectionBalance.Cone q →
      Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
        Concise.FieldModel.SectionBalance.Between q p → Concise.FieldModel.SectionBalance.Cone p ∧ p * p = q
```

Local dependencies include `Between`, `Cone`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `enclosed_error`, `error_rate`, `gap_advances`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.


## BalanceMeeting

### [root_enclosed](BalanceMeeting.lean#L19)

Lean theorem · axioms `[]` · 177 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      q ≠ 𝟘 →
        Concise.FieldModel.SectionBalance.Cone p → p * p = q → Concise.FieldModel.SectionBalance.Between q p
```

Local dependencies include `Between`, `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `limitsAt`, `nested_step`, `next_slope`, `slope_facts`, `slope_order`, `start_slopes`.

### [meeting_unique](BalanceMeeting.lean#L40)

Lean theorem · axioms `[]` · 3,663 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p q t : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.SectionBalance.Cone q →
      Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
        q ≠ 𝟘 →
          Concise.FieldModel.SectionBalance.Between q p →
            Concise.FieldModel.SectionBalance.Between q t → p = t
```

Local dependencies include `Between`, `Cone`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `enclosed_error`, `error_rate`, `gap_advances`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.

### [slope_later](BalanceMeeting.lean#L47)

Lean theorem · axioms `[]` · 185 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      ∀ {i j : Nat},
        i ≤ j →
          Concise.FieldModel.SectionBalance.Cone
              ((Concise.FieldModel.SectionBalance.limitsAt q j).snd +
                -(Concise.FieldModel.SectionBalance.limitsAt q i).snd) ∧
            Concise.FieldModel.SectionBalance.Cone
              ((Concise.FieldModel.SectionBalance.limitsAt q i).fst +
                -(Concise.FieldModel.SectionBalance.limitsAt q j).fst)
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `limitsAt`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_order`, `start_slopes`.

### [finite_meeting](BalanceMeeting.lean#L58)

Lean theorem · axioms `[]` · 186 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F},
  Concise.FieldModel.SectionBalance.Cone q →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
      ∀ (j : Nat),
        ∃ p,
          Concise.FieldModel.SectionBalance.Cone p ∧
            ∀ (i : Nat),
              i ≤ j →
                Concise.FieldModel.SectionBalance.Cone
                    (p + -(Concise.FieldModel.SectionBalance.limitsAt q i).snd) ∧
                  Concise.FieldModel.SectionBalance.Cone
                    ((Concise.FieldModel.SectionBalance.limitsAt q i).fst + -p)
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `limitsAt`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `start_slopes`.


## BalanceChart

### [invDiag](BalanceChart.lean#L22)

Lean def · axioms `[]` · 45 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.ClaudeModel.Pt F → F
```

### [diag_live](BalanceChart.lean#L24)

Lean theorem · axioms `[]` · 106 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F),
  (Concise.FieldModel.compactPoint v v).fst ≠ 𝟘
```

### [diag_order](BalanceChart.lean#L27)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionBalance.Cone (Concise.FieldModel.compactPoint v v).fst ∧
    Concise.FieldModel.SectionBalance.Cone ((Concise.FieldModel.compactPoint v v).fst + -𝟙)
```

Local dependencies include `Cone`, `cone_join`, `cone_one`, `cone_prod`.

### [inv_data](BalanceChart.lean#L37)

Lean theorem · axioms `[]` · 133 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionBalance.Cone (Concise.FieldModel.SectionBalance.invDiag v) ∧
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -Concise.FieldModel.SectionBalance.invDiag v) ∧
      Concise.FieldModel.SectionBalance.invDiag v ≠ 𝟘 ∧
        (Concise.FieldModel.compactPoint v v).fst * Concise.FieldModel.SectionBalance.invDiag v = 𝟙
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `diag_live`, `diag_order`, `invDiag`.

### [finite_table](BalanceChart.lean#L50)

Lean theorem · axioms `[]` · 195 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F) (j : Nat),
  ∃ p,
    Concise.FieldModel.SectionBalance.Cone p ∧
      ∀ (i : Nat),
        i ≤ j →
          Concise.FieldModel.SectionBalance.Cone
              (p +
                -(Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                      i).snd) ∧
            Concise.FieldModel.SectionBalance.Cone
              ((Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                    i).fst +
                -p)
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `diag_live`, `diag_order`, `finite_meeting`, `invDiag`, `inv_data`, `limitsAt`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `start_slopes`.

### [chart_meet](BalanceChart.lean#L56)

Lean theorem · axioms `[]` · 3,669 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (v : Concise.ClaudeModel.Pt F) (p : F),
      Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p ↔
        Concise.FieldModel.SectionBalance.Cone p ∧ (Concise.FieldModel.compactPoint v v).fst * (p * p) = 𝟙
```

Local dependencies include `Between`, `Cone`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `root_enclosed`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.

### [unique_normalizer](BalanceChart.lean#L66)

Lean theorem · axioms `[]` · 3,670 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p t : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (v : Concise.ClaudeModel.Pt F),
      Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p →
        Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) t → p = t
```

Local dependencies include `Between`, `Cone`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `meeting_unique`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.


## BalanceProbe

### [norm_probe](BalanceProbe.lean#L20)

Lean theorem · axioms `[]` · 142 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {w : F},
  Concise.FieldModel.SectionBalance.Cone w →
    w ≠ 𝟘 →
      ∃ v a, Concise.FieldModel.SectionBalance.Cone a ∧ a * a = w * (Concise.FieldModel.compactPoint v v).fst
```

Local dependencies include `Cone`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`.

### [table_balance_iff](BalanceProbe.lean#L58)

Lean theorem · axioms `[]` · 3,671 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ((∀ (v : Concise.ClaudeModel.Pt F),
        ∃ p, Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p) ↔
      ∀ (w : F),
        Concise.FieldModel.SectionBalance.Cone w → ∃ r, Concise.FieldModel.SectionBalance.Cone r ∧ r * r = w)
```

Local dependencies include `Between`, `Cone`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `norm_probe`, `root_enclosed`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.


## BalanceSelection

### [fixed_readout](BalanceSelection.lean#L20)

Lean theorem · axioms `[]` · 217 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.PhaseGrowth.StableReturn Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint ↔
    ∀ (v : Concise.ClaudeModel.Pt F), ∃ p, p† = p ∧ p * p = Concise.FieldModel.SectionBalance.invDiag v
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `norm_probe`.

### [projection_selection](BalanceSelection.lean#L42)

Lean theorem · axioms `[]` · 478 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.PhaseGrowth.ComplexOverFixed F ↔
    Concise.FieldModel.PhaseGrowth.Reproducing F ∧
      ∀ (x : Concise.ClaudeModel.Pt F),
        have d := (Concise.FieldModel.compactPoint x x).fst;
        have q := Concise.FieldModel.SectionBalance.invDiag x;
        ∃ v p,
          Concise.FieldModel.SectionGram.secGram d v v ≠ 𝟘 ∧
            Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v)
                  (Concise.FieldModel.SectionGram.stepSum q v) ≠
                𝟘 ∧
              Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepShift q v) v =
                  p * Concise.FieldModel.SectionGram.secGram d v v ∧
                Concise.FieldModel.SectionGram.secGram d
                    (Concise.FieldModel.SectionGram.stepShift q (Concise.FieldModel.SectionGram.stepSum q v))
                    (Concise.FieldModel.SectionGram.stepSum q v) =
                  p *
                    Concise.FieldModel.SectionGram.secGram d (Concise.FieldModel.SectionGram.stepSum q v)
                      (Concise.FieldModel.SectionGram.stepSum q v)
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `diag_live`, `diag_order`, `fixed_readout`, `invDiag`, `inv_data`, `norm_probe`, `secGram`, `section_add_left`, `section_add_right`, `section_adjoint`, `section_moment_update`, `section_norm_update`, `section_read_fixed`, `section_read_law`, `section_response_iff`, `section_root_choice`, `section_shifted`, `section_square`, `section_swap`, `section_twice`, `stepShift`, `stepSum`.

### [balance_complex](BalanceSelection.lean#L61)

Lean theorem · axioms `[]` · 3,946 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      (∀ (v : Concise.ClaudeModel.Pt F),
          ∃ p, Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p) →
        Concise.FieldModel.PhaseGrowth.ComplexOverFixed F
```

Local dependencies include `Between`, `Cone`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `norm_probe`, `root_enclosed`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`, `table_balance_iff`.


## BalanceSkew

### [skew_diagonal](BalanceSkew.lean#L23)

Lean theorem · axioms `[]` · 210 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.PhaseGrowth.Reproducing F →
    ∃ v k, k† = -k ∧ k * k† = (Concise.FieldModel.compactPoint v v).fst
```

Local dependencies include `Cone`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `norm_probe`.

### [weighted_shift](BalanceSkew.lean#L47)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p d k : F},
  k† = -k →
    k * k† = d →
      Concise.FieldModel.SectionBalance.Cone p →
        (k * p)† = -(k * p) ∧
          k * p * (k * p)† = d * (p * p) ∧
            ∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
              Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (k * p) v)
                  (Concise.ClaudeModel.CycleForms.boost w y) =
                Concise.ClaudeModel.CycleForms.boost v
                  (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (k * p) w) y)
```

Local dependencies include `Cone`, `cone_fixed`.

### [one_meeting](BalanceSkew.lean#L56)

Lean theorem · axioms `[]` · 4,021 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p k : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ {v : Concise.ClaudeModel.Pt F},
      k† = -k →
        k * k† = (Concise.FieldModel.compactPoint v v).fst →
          Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p →
            have i := k * p;
            i * i = -𝟙 ∧
              i† = -i ∧
                Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm i) ∧
                  ∃ x y,
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.OrthogonalOutputs
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                        Concise.FieldModel.compactPoint)
                      x y
```

Local dependencies include `Between`, `Cone`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `root_enclosed`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`, `weighted_shift`.


## BalanceTurn

### [cubic_grid](BalanceTurn.lean#L21)

Lean theorem · axioms `[]` · 2,909 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a b : F),
  Concise.NativeIncidencePlane.Grid
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint))
    Concise.ClaudeModel.pe Concise.ClaudeModel.pf (a, 𝟘) (b, 𝟘) (a, b)
```

### [skew_cells](BalanceTurn.lean#L31)

Lean theorem · axioms `[]` · 2,915 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {k : F},
  k† = -k →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    have Q :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K;
    have x := (𝟙, -k);
    have z := (-k, 𝟙);
    have y := (k, 𝟙);
    have u := (-𝟙, k);
    x ≠ Concise.ClaudeModel.po ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
          Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf x z ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
            Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po x y ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
              Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po y u ∧
            K x z Concise.ClaudeModel.pe ∧
              K u z Concise.ClaudeModel.pe ∧ K y z (Concise.ClaudeModel.cu (𝟙 + (𝟙 + -(k * k†))), 𝟘)
```

Local dependencies include `cubic_grid`.


## BalanceRate

### [choose_resolution](BalanceRate.lean#L22)

Lean theorem · axioms `[]` · 3,628 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t c : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.SectionBalance.Cone c →
      Concise.FieldModel.SectionBalance.Cone t →
        t ≠ 𝟘 →
          ∃ n, Concise.FieldModel.SectionBalance.Cone (t * (Concise.FieldModel.SectionArch.mark n + 𝟙) + -c)
```

Local dependencies include `Cone`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `mark`, `mark_bound_norm`, `mark_recovered`.

### [eventual_gap](BalanceRate.lean#L33)

Lean theorem · axioms `[]` · 3,657 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q t c : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.SectionBalance.Cone q →
      Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
        Concise.FieldModel.SectionBalance.Cone c →
          Concise.FieldModel.SectionBalance.Cone t →
            t ≠ 𝟘 →
              ∃ n,
                ∀ (j : Nat),
                  n ≤ j →
                    Concise.FieldModel.SectionBalance.Cone
                      (t +
                        -(c *
                            ((Concise.FieldModel.SectionBalance.limitsAt q j).fst +
                              -(Concise.FieldModel.SectionBalance.limitsAt q j).snd)))
```

Local dependencies include `Cone`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `gap_advances`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `start_slopes`.


## BalanceDifference

### [slope_unit_error](BalanceDifference.lean#L21)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {u l d : F},
  Concise.FieldModel.SectionBalance.Cone d →
    Concise.FieldModel.SectionBalance.Cone l →
      Concise.FieldModel.SectionBalance.Cone (u + -l) →
        Concise.FieldModel.SectionBalance.Cone (𝟙 + -u) →
          d * (u * l) = 𝟙 →
            Concise.FieldModel.SectionBalance.Cone (𝟙 + -(d * (l * l))) ∧
              Concise.FieldModel.SectionBalance.Cone (𝟙 + -(𝟙 + -(d * (l * l)))) ∧
                Concise.FieldModel.SectionBalance.Cone (d * (u + -l) + -(𝟙 + -(d * (l * l))))
```

Local dependencies include `Cone`, `cone_chain`, `cone_join`, `cone_prod`.

### [cubic_error](BalanceDifference.lean#L37)

Lean theorem · axioms `[]` · 115 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -a) →
      Concise.FieldModel.SectionBalance.Cone (b + -a) →
        Concise.FieldModel.SectionBalance.Cone (Concise.ClaudeModel.cu (𝟙 + a) + -𝟙) ∧
          Concise.FieldModel.SectionBalance.Cone
            ((Concise.ClaudeModel.cu Concise.ClaudeModel.two + -𝟙) * b +
              -(Concise.ClaudeModel.cu (𝟙 + a) + -𝟙))
```

Local dependencies include `Cone`, `cone_chain`, `cone_join`, `cone_one`, `cone_prod`, `cone_two`.


## BalanceApprox

### [middle_error](BalanceApprox.lean#L23)

Lean theorem · axioms `[]` · 200 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {k : F} {v : Concise.ClaudeModel.Pt F},
  k† = -k →
    k * k† = (Concise.FieldModel.compactPoint v v).fst →
      ∀ (n : Nat),
        have s := Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n;
        have i := k * s.snd;
        have e := Concise.ClaudeModel.cu (𝟙 + (𝟙 + -(i * i†))) + -𝟙;
        Concise.FieldModel.SectionBalance.Cone e ∧
          Concise.FieldModel.SectionBalance.Cone
            ((Concise.ClaudeModel.cu Concise.ClaudeModel.two + -𝟙) *
                  (Concise.FieldModel.compactPoint v v).fst *
                (s.fst + -s.snd) +
              -e)
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `nested_step`, `next_slope`, `slope_facts`, `slope_order`, `slope_unit_error`, `start_slopes`, `weighted_shift`.

### [eventual_middle](BalanceApprox.lean#L41)

Lean theorem · axioms `[]` · 3,677 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t k : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ {v : Concise.ClaudeModel.Pt F},
      k† = -k →
        k * k† = (Concise.FieldModel.compactPoint v v).fst →
          Concise.FieldModel.SectionBalance.Cone t →
            t ≠ 𝟘 →
              ∃ n,
                ∀ (j : Nat),
                  n ≤ j →
                    have i :=
                      k *
                        (Concise.FieldModel.SectionBalance.limitsAt
                            (Concise.FieldModel.SectionBalance.invDiag v) j).snd;
                    have e := Concise.ClaudeModel.cu (𝟙 + (𝟙 + -(i * i†))) + -𝟙;
                    Concise.FieldModel.SectionBalance.Cone e ∧ Concise.FieldModel.SectionBalance.Cone (t + -e)
```

Local dependencies include `Cone`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `middle_error`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `start_slopes`, `weighted_shift`.

### [approach_return](BalanceApprox.lean#L60)

Lean theorem · axioms `[]` · 3,738 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      have K :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          Concise.FieldModel.compactPoint;
      have Q :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K;
      ∃ v k,
        k† = -k ∧
          k * k† = (Concise.FieldModel.compactPoint v v).fst ∧
            ∀ (t : F),
              Concise.FieldModel.SectionBalance.Cone t →
                t ≠ 𝟘 →
                  ∃ n,
                    ∀ (j : Nat),
                      n ≤ j →
                        have i :=
                          k *
                            (Concise.FieldModel.SectionBalance.limitsAt
                                (Concise.FieldModel.SectionBalance.invDiag v) j).snd;
                        i† = -i ∧
                          (∀ (a b : Concise.ClaudeModel.Pt F) (w : Concise.ClaudeModel.P3 F),
                              Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm i a)
                                  (Concise.ClaudeModel.CycleForms.boost b w) =
                                Concise.ClaudeModel.CycleForms.boost a
                                  (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm i b) w)) ∧
                            ∃ x z y u b,
                              x ≠ Concise.ClaudeModel.po ∧
                                x.fst = 𝟙 ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
                                      Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf x z ∧
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                                        Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po
                                        x y ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                                          Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf
                                          Concise.ClaudeModel.po y u ∧
                                        K x z Concise.ClaudeModel.pe ∧
                                          K u z Concise.ClaudeModel.pe ∧
                                            K y z (b, 𝟘) ∧
                                              Concise.FieldModel.SectionBalance.Cone (b + -𝟙) ∧
                                                Concise.FieldModel.SectionBalance.Cone (t + -(b + -𝟙))
```

Local dependencies include `Cone`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `eventual_gap`, `eventual_middle`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `middle_error`, `nested_step`, `next_slope`, `norm_probe`, `skew_cells`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `start_slopes`, `weighted_shift`.


## BalanceAttain

### [Replies](BalanceAttain.lean#L22)

Lean def · axioms `[]` · 66 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Prop
```

Local dependencies include `Cone`.

### [unit_reply](BalanceAttain.lean#L29)

Lean theorem · axioms `[]` · 3,382 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.SectionBalance.Replies 𝟙 ↔
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint)
```

Local dependencies include `Cone`, `Replies`, `cell_selection`, `cone_diff`, `cone_zero`, `cubic_grid`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `exchange_line`, `gap_iff`, `match_1_1`, `mixed_self`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `scalar_of_ray`, `self_cube_one`, `skew_cells`, `two_cells`, `unit_iff_perp`.

### [near_reply](BalanceAttain.lean#L44)

Lean theorem · axioms `[]` · 3,740 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      Concise.FieldModel.SectionBalance.Cone t →
        t ≠ 𝟘 →
          ∃ b,
            Concise.FieldModel.SectionBalance.Replies b ∧
              Concise.FieldModel.SectionBalance.Cone (t + -(b + -𝟙))
```

Local dependencies include `Cone`, `Replies`, `approach_return`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `eventual_gap`, `eventual_middle`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `middle_error`, `nested_step`, `next_slope`, `norm_probe`, `skew_cells`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `start_slopes`, `weighted_shift`.

### [strict_improvement](BalanceAttain.lean#L52)

Lean theorem · axioms `[]` · 3,742 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {b : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      Concise.FieldModel.SectionBalance.Replies b →
        b ≠ 𝟙 →
          ∃ a,
            Concise.FieldModel.SectionBalance.Replies a ∧
              Concise.FieldModel.SectionBalance.Cone (b + -a) ∧ b ≠ a
```

Local dependencies include `Cone`, `Replies`, `approach_return`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `eventual_gap`, `eventual_middle`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `middle_error`, `near_reply`, `nested_step`, `next_slope`, `norm_probe`, `skew_cells`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `start_slopes`, `weighted_shift`.

### [attained_iff](BalanceAttain.lean#L76)

Lean theorem · axioms `[]` · 4,100 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      ((∃ b,
          Concise.FieldModel.SectionBalance.Replies b ∧
            ∀ (a : F),
              Concise.FieldModel.SectionBalance.Replies a →
                Concise.FieldModel.SectionBalance.Cone (b + -a) → b = a) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
            Concise.FieldModel.compactPoint))
```

Local dependencies include `Cone`, `Replies`, `approach_return`, `cell_selection`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `eventual_gap`, `eventual_middle`, `exchange_line`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `middle_error`, `mixed_self`, `near_reply`, `nested_step`, `next_slope`, `norm_probe`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `scalar_of_ray`, `self_cube_one`, `skew_cells`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `start_slopes`, `strict_improvement`, `two_cells`, `unit_iff_perp`, `unit_reply`, `weighted_shift`.


## BalanceDesign

### [column_product](BalanceDesign.lean#L23)

Lean theorem · axioms `[]` · 164 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x v y : Concise.ClaudeModel.Pt F) (n : Nat),
  have K := Concise.FieldModel.compactPoint;
  have s := Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n;
  (K v v).fst * ((K x v).fst * s.fst) * (s.snd * (K v y).fst) = (K x v).fst * (K v y).fst
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `slope_facts`.

### [section_reproduction](BalanceDesign.lean#L37)

Lean theorem · axioms `[]` · 169 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (stages : Concise.ClaudeModel.Pt F → Nat) (x y : Concise.ClaudeModel.Pt F),
        have K := Concise.FieldModel.compactPoint;
        K x y =
          (A fun v =>
              have s :=
                Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                  (stages v);
              (K v v).fst * ((K x v).fst * s.fst) * (s.snd * (K v y).fst),
            𝟘)
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `column_product`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `slope_facts`.

### [folded_product](BalanceDesign.lean#L48)

Lean theorem · axioms `[]` · 3,670 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (x v y : Concise.ClaudeModel.Pt F),
      Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p →
        have K := Concise.FieldModel.compactPoint;
        (K v v).fst * ((K x v).fst * p) * (p * (K v y).fst) = (K x v).fst * (K v y).fst ∧
          (K v v).fst * (p * p†) = 𝟙
```

Local dependencies include `Between`, `Cone`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `root_enclosed`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`.


## BalanceEuclid

### [euclid_normal](BalanceEuclid.lean#L13)

Lean theorem · axioms `[]` · 1,049 declarations in closure.

```lean
∀ (x : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
  ∃ p y, y * y† = p ∧ Concise.ClaudeModel.cu (𝟙 + Concise.ClaudeModel.h x x) * (p * p) = 𝟙
```


## BalanceGround

### [ground_fourth_from_norm](BalanceGround.lean#L17)

Lean theorem · axioms `[]` · 175 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] (real : ∀ (a : F), a† = a),
  (∃ p y,
      y * y† = p ∧
        Concise.ClaudeModel.cu (𝟙 + Concise.ClaudeModel.h Concise.ClaudeModel.pe Concise.ClaudeModel.pe) *
            (p * p) =
          𝟙) →
    ∃ t, t * t * (t * t) = 𝟙 + 𝟙
```

### [ground_obstruction](BalanceGround.lean#L44)

Lean theorem · axioms `[]` · 4,418 declarations in closure.

```lean
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint) ∧
  Concise.FieldModel.PhaseGrowth.ComplexOverFixed (Concise.ClaudeModel.Cplx Concise.FieldModel.Ground) ∧
    ¬∃ p y,
        y * y† = p ∧
          Concise.ClaudeModel.cu (𝟙 + Concise.ClaudeModel.h Concise.ClaudeModel.pe Concise.ClaudeModel.pe) *
              (p * p) =
            𝟙
```

Local dependencies include `ground_fourth_from_norm`.


## BalanceModels

### [all_columns](BalanceModels.lean#L25)

Lean theorem · axioms `[]` · 5,373 declarations in closure.

```lean
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
    K ∧
  Concise.FieldModel.PhaseGrowth.Reproducing Concise.FieldModel.Euclid.Complex ∧
    Concise.FieldModel.SectionBalance.Replies 𝟙 ∧
      ∀ (v : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
        ∃ p,
          Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p ∧
            ∀ (b : Concise.FieldModel.Euclid.Complex),
              Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) b →
                p = b
```

Local dependencies include `Between`, `Cone`, `Replies`, `cell_selection`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `enclosed_error`, `error_rate`, `euclid_normal`, `exchange_line`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `meeting_root`, `meeting_unique`, `mixed_self`, `nested_step`, `next_slope`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `root_enclosed`, `scalar_of_ray`, `self_cube_one`, `skew_cells`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`, `two_cells`, `unique_normalizer`, `unit_iff_perp`, `unit_reply`.

### [phase_without_meeting](BalanceModels.lean#L42)

Lean theorem · axioms `[]` · 5,054 declarations in closure.

```lean
∃ D x,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) ∧
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed D ∧
      Concise.FieldModel.PhaseGrowth.Reproducing D ∧
        Concise.FieldModel.SectionBalance.Replies 𝟙 ∧
          ¬∃ p,
              Concise.FieldModel.SectionBalance.Between
                (Concise.FieldModel.SectionBalance.invDiag Concise.ClaudeModel.pe) p
```

Local dependencies include `Between`, `Cone`, `Replies`, `cell_selection`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `enclosed_error`, `error_rate`, `exchange_line`, `gap_advances`, `gap_iff`, `ground_fourth_from_norm`, `ground_obstruction`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `meeting_root`, `mixed_self`, `nested_step`, `next_slope`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `root_enclosed`, `scalar_of_ray`, `self_cube_one`, `skew_cells`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`, `two_cells`, `unit_iff_perp`, `unit_reply`.

### [approximation_without_phase](BalanceModels.lean#L60)

Lean theorem · axioms `[]` · 5,300 declarations in closure.

```lean
∃ D x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K ∧
      (∀ (x : Concise.ClaudeModel.Pt D),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Generated
            K x) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
            K K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
            (∀ (t : D),
                Concise.FieldModel.SectionBalance.Cone t →
                  t ≠ 𝟘 →
                    ∃ b,
                      Concise.FieldModel.SectionBalance.Replies b ∧
                        Concise.FieldModel.SectionBalance.Cone (t + -(b + -𝟙))) ∧
              (∀ (b : D),
                  Concise.FieldModel.SectionBalance.Replies b →
                    ∃ a,
                      Concise.FieldModel.SectionBalance.Replies a ∧
                        Concise.FieldModel.SectionBalance.Cone (b + -a) ∧ b ≠ a) ∧
                ¬Concise.FieldModel.SectionBalance.Replies 𝟙
```

Local dependencies include `Cone`, `Replies`, `approach_return`, `cell_selection`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `eventual_gap`, `eventual_middle`, `exchange_line`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `middle_error`, `mixed_self`, `near_reply`, `nested_step`, `next_slope`, `norm_probe`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `scalar_of_ray`, `self_cube_one`, `skew_cells`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `start_slopes`, `strict_improvement`, `two_cells`, `unit_iff_perp`, `unit_reply`, `weighted_shift`.


## StreamBase

### [NearSq](StreamBase.lean#L21)

Lean def · axioms `[]` · 41 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F → Prop
```

Local dependencies include `Cone`.

### [JointTail](StreamBase.lean#L25)

Lean def · axioms `[]` · 53 declarations in closure.

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → (Nat → F) → (Nat → F) → Prop
```

Local dependencies include `Cone`, `NearSq`.

### [zero_gap](StreamBase.lean#L28)

Lean theorem · axioms `[]` · 70 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F} (a : F),
  Concise.FieldModel.SectionBalance.Cone t → Concise.FieldModel.SectionLimit.NearSq a a t
```

Local dependencies include `Cone`, `NearSq`.

### [tail_const](StreamBase.lean#L33)

Lean theorem · axioms `[]` · 86 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a : F),
  Concise.FieldModel.SectionLimit.JointTail (fun x => a) fun x => a
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `zero_gap`.

### [near_swap](StreamBase.lean#L36)

Lean theorem · axioms `[]` · 99 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t a b : F},
  Concise.FieldModel.SectionLimit.NearSq a b t → Concise.FieldModel.SectionLimit.NearSq b a t
```

Local dependencies include `Cone`, `NearSq`.

### [tail_flip](StreamBase.lean#L41)

Lean theorem · axioms `[]` · 113 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g → Concise.FieldModel.SectionLimit.JointTail g f
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `near_swap`.

### [tail_replace](StreamBase.lean#L46)

Lean theorem · axioms `[]` · 57 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    (∀ (n : Nat), f n = r n) → (∀ (n : Nat), g n = s n) → Concise.FieldModel.SectionLimit.JointTail r s
```

Local dependencies include `Cone`, `JointTail`, `NearSq`.

### [tail_eq_const](StreamBase.lean#L52)

Lean theorem · axioms `[]` · 142 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  (Concise.FieldModel.SectionLimit.JointTail (fun x => a) fun x => b) → a = b
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `cone_complement`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`.


## StreamDescent

### [norm_tail_closed](StreamDescent.lean#L23)

Lean theorem · axioms `[]` · 154 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p : F} {f : Nat → F},
  p† = p →
    (∀ (n : Nat), Concise.FieldModel.SectionBalance.Cone (f n)) →
      (Concise.FieldModel.SectionLimit.JointTail f fun x => p) → Concise.FieldModel.SectionBalance.Cone p
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cone_zero`.

### [lower_cone](StreamDescent.lean#L55)

Lean theorem · axioms `[]` · 160 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F) (n : Nat),
  Concise.FieldModel.SectionBalance.Cone
    (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `slope_facts`.

### [upper_cone](StreamDescent.lean#L59)

Lean theorem · axioms `[]` · 159 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F) (n : Nat),
  Concise.FieldModel.SectionBalance.Cone
    (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).fst
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `slope_facts`.

### [lower_live](StreamDescent.lean#L63)

Lean theorem · axioms `[]` · 160 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F) (n : Nat),
  (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd ≠ 𝟘
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `slope_facts`.

### [tail_pointwise](StreamDescent.lean#L68)

Lean theorem · axioms `[]` · 59 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f f →
    (∀ (n : Nat), f n = g n) → Concise.FieldModel.SectionLimit.JointTail f g
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `tail_replace`.


## StreamSum

### [bound_quotient](StreamSum.lean#L20)

Lean theorem · axioms `[]` · 98 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t a : F},
  Concise.FieldModel.SectionBalance.Cone t →
    t ≠ 𝟘 →
      Concise.FieldModel.SectionBalance.Cone a →
        a ≠ 𝟘 → ∃ u, Concise.FieldModel.SectionBalance.Cone u ∧ u ≠ 𝟘 ∧ a * u = t
```

Local dependencies include `Cone`, `cone_fixed`, `cone_inv`, `cone_prod`, `cone_sq`.

### [split_tolerance](StreamSum.lean#L26)

Lean theorem · axioms `[]` · 115 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F},
  Concise.FieldModel.SectionBalance.Cone t →
    t ≠ 𝟘 → ∃ u, Concise.FieldModel.SectionBalance.Cone u ∧ u ≠ 𝟘 ∧ Concise.ClaudeModel.two * (u + u) = t
```

Local dependencies include `Cone`, `bound_quotient`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`.

### [sum_slack](StreamSum.lean#L34)

Lean theorem · axioms `[]` · 116 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {u v a b : F},
  Concise.FieldModel.SectionBalance.Cone (u + -(a * a†)) →
    Concise.FieldModel.SectionBalance.Cone (v + -(b * b†)) →
      Concise.FieldModel.SectionBalance.Cone (Concise.ClaudeModel.two * (u + v) + -((a + b) * (a + b)†))
```

Local dependencies include `Cone`, `cone_join`, `cone_one`, `cone_prod`, `cone_two`.

### [add_separations](StreamSum.lean#L40)

Lean theorem · axioms `[]` · 118 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {u t a b c d x y : F},
  Concise.FieldModel.SectionLimit.NearSq a b u →
    Concise.FieldModel.SectionLimit.NearSq c d u →
      x + -y = a + -b + (c + -d) →
        Concise.ClaudeModel.two * (u + u) = t → Concise.FieldModel.SectionLimit.NearSq x y t
```

Local dependencies include `Cone`, `NearSq`, `cone_join`, `cone_one`, `cone_prod`, `cone_two`, `sum_slack`.

### [tail_chain](StreamSum.lean#L47)

Lean theorem · axioms `[]` · 191 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail g r → Concise.FieldModel.SectionLimit.JointTail f r
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `split_tolerance`, `sum_slack`.

### [tail_add](StreamSum.lean#L59)

Lean theorem · axioms `[]` · 191 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail r s →
      Concise.FieldModel.SectionLimit.JointTail (fun n => f n + r n) fun n => g n + s n
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `split_tolerance`, `sum_slack`.

### [tail_neg](StreamSum.lean#L73)

Lean theorem · axioms `[]` · 113 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail (fun n => -f n) fun n => -g n
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `near_swap`.

### [tail_star](StreamSum.lean#L84)

Lean theorem · axioms `[]` · 116 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail (fun n => (f n)†) fun n => (g n)†
```

Local dependencies include `Cone`, `JointTail`, `NearSq`.


## StreamProduct

### [tail_bound](StreamProduct.lean#L21)

Lean theorem · axioms `[]` · 133 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    ∃ m a,
      Concise.FieldModel.SectionBalance.Cone a ∧
        ∀ (i : Nat), m ≤ i → Concise.FieldModel.SectionBalance.Cone (a + -(f i * (f i)†))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `cone_diff`, `cone_join`, `cone_one`, `cone_prod`, `cone_two`, `cone_zero`, `sum_slack`.

### [both_bounds](StreamProduct.lean#L33)

Lean theorem · axioms `[]` · 185 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail r s →
      ∃ m a,
        Concise.FieldModel.SectionBalance.Cone a ∧
          a ≠ 𝟘 ∧
            ∀ (i j : Nat),
              m ≤ i →
                m ≤ j →
                  Concise.FieldModel.SectionBalance.Cone (a + -(f i * (f i)†)) ∧
                    Concise.FieldModel.SectionBalance.Cone (a + -(s j * (s j)†))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `cone_chain`, `cone_diff`, `cone_join`, `cone_one`, `cone_prod`, `cone_strict`, `cone_two`, `cone_zero`, `near_swap`, `sum_slack`, `tail_bound`, `tail_flip`.

### [scaled_slack](StreamProduct.lean#L50)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t a b x y z : F},
  Concise.FieldModel.SectionBalance.Cone (a + -(x * x†)) →
    Concise.FieldModel.SectionLimit.NearSq y z b →
      a * b = t → Concise.FieldModel.SectionBalance.Cone (t + -(x * (y + -z) * (x * (y + -z))†))
```

Local dependencies include `Cone`, `NearSq`, `cone_join`, `cone_prod`, `cone_up`.

### [tail_mul](StreamProduct.lean#L56)

Lean theorem · axioms `[]` · 201 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail r s →
      Concise.FieldModel.SectionLimit.JointTail (fun n => f n * r n) fun n => g n * s n
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_flip`.


## StreamInverse

### [inv_live](StreamInverse.lean#L12)

Lean theorem · axioms `[]` · 73 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a t : F},
  Concise.FieldModel.SectionBalance.Cone t →
    t ≠ 𝟘 → Concise.FieldModel.SectionBalance.Cone (a * a† + -t) → a ≠ 𝟘
```

Local dependencies include `Cone`, `cone_complement`.

### [inv_separation](StreamInverse.lean#L19)

Lean theorem · axioms `[]` · 108 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a ≠ 𝟘 →
    b ≠ 𝟘 →
      a * a† * (b * b†) *
          ((Concise.ClaudeModel.Fld.inv a + -Concise.ClaudeModel.Fld.inv b) *
            (Concise.ClaudeModel.Fld.inv a + -Concise.ClaudeModel.Fld.inv b)†) =
        (a + -b) * (a + -b)†
```

### [near_inverse](StreamInverse.lean#L30)

Lean theorem · axioms `[]` · 135 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b t s : F},
  Concise.FieldModel.SectionBalance.Cone t →
    t ≠ 𝟘 →
      Concise.FieldModel.SectionBalance.Cone s →
        Concise.FieldModel.SectionBalance.Cone (a * a† + -t) →
          Concise.FieldModel.SectionBalance.Cone (b * b† + -t) →
            Concise.FieldModel.SectionLimit.NearSq a b (s * t * t) →
              Concise.FieldModel.SectionLimit.NearSq (Concise.ClaudeModel.Fld.inv a)
                (Concise.ClaudeModel.Fld.inv b) s
```

Local dependencies include `Cone`, `NearSq`, `cone_chain`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_prod`, `cone_sq`, `inv_live`, `inv_separation`.

### [tail_inverse](StreamInverse.lean#L48)

Lean theorem · axioms `[]` · 192 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F} {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionBalance.Cone t →
      t ≠ 𝟘 →
        (∃ m,
            ∀ (i : Nat),
              m ≤ i →
                Concise.FieldModel.SectionBalance.Cone (f i * (f i)† + -t) ∧
                  Concise.FieldModel.SectionBalance.Cone (g i * (g i)† + -t)) →
          (Concise.FieldModel.SectionLimit.JointTail (fun n => Concise.ClaudeModel.Fld.inv (f n)) fun n =>
              Concise.ClaudeModel.Fld.inv (g n)) ∧
            Concise.FieldModel.SectionLimit.JointTail (fun n => f n * Concise.ClaudeModel.Fld.inv (f n))
              fun x => 𝟙
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `cone_chain`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_prod`, `cone_sq`, `inv_live`, `inv_separation`, `near_inverse`, `zero_gap`.


## StreamSlope

### [bracket_near](StreamSlope.lean#L21)

Lean theorem · axioms `[]` · 117 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {u l t x y : F},
  Concise.FieldModel.SectionBalance.Cone l →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + -u) →
      Concise.FieldModel.SectionBalance.Cone (t + -(u + -l)) →
        Concise.FieldModel.SectionBalance.Cone (x + -l) →
          Concise.FieldModel.SectionBalance.Cone (u + -x) →
            Concise.FieldModel.SectionBalance.Cone (y + -l) →
              Concise.FieldModel.SectionBalance.Cone (u + -y) → Concise.FieldModel.SectionLimit.NearSq x y t
```

Local dependencies include `Cone`, `NearSq`, `cone_chain`, `cone_fixed`, `cone_join`, `cone_prod`, `cone_up`.

### [tail_enclosed](StreamSlope.lean#L34)

Lean theorem · axioms `[]` · 3,662 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q : F} {f g : Nat → F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.SectionBalance.Cone q →
      Concise.FieldModel.SectionBalance.Cone (𝟙 + -q) →
        (∀ (i : Nat),
            Concise.FieldModel.SectionBalance.Cone
                (f i + -(Concise.FieldModel.SectionBalance.limitsAt q i).snd) ∧
              Concise.FieldModel.SectionBalance.Cone
                ((Concise.FieldModel.SectionBalance.limitsAt q i).fst + -f i)) →
          (∀ (j : Nat),
              Concise.FieldModel.SectionBalance.Cone
                  (g j + -(Concise.FieldModel.SectionBalance.limitsAt q j).snd) ∧
                Concise.FieldModel.SectionBalance.Cone
                  ((Concise.FieldModel.SectionBalance.limitsAt q j).fst + -g j)) →
            Concise.FieldModel.SectionLimit.JointTail f g
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `eventual_gap`, `gap_advances`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `start_slopes`.

### [tail_columns](StreamSlope.lean#L51)

Lean theorem · axioms `[]` · 3,669 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (v : Concise.ClaudeModel.Pt F),
      Concise.FieldModel.SectionLimit.JointTail
        (fun n =>
          (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd)
        fun n =>
        (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).fst
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `start_slopes`, `tail_enclosed`.

### [tail_between](StreamSlope.lean#L58)

Lean theorem · axioms `[]` · 3,670 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ {v : Concise.ClaudeModel.Pt F},
      Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p →
        Concise.FieldModel.SectionLimit.JointTail
          (fun n =>
            (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd)
          fun x => p
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `nested_step`, `next_slope`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `start_slopes`, `tail_enclosed`.


## StreamSquare

### [tail_left](StreamSquare.lean#L22)

Lean theorem · axioms `[]` · 194 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g → Concise.FieldModel.SectionLimit.JointTail f f
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `near_swap`, `split_tolerance`, `sum_slack`, `tail_chain`, `tail_flip`.

### [tail_const_product](StreamSquare.lean#L24)

Lean theorem · axioms `[]` · 217 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail f fun x => a) →
    (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * f n) fun x => b) → a * a = b
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_chain`, `tail_eq_const`, `tail_flip`, `tail_mul`.

### [tail_positive](StreamSquare.lean#L28)

Lean theorem · axioms `[]` · 213 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p : F} {f : Nat → F},
  (∀ (n : Nat), Concise.FieldModel.SectionBalance.Cone (f n)) →
    (Concise.FieldModel.SectionLimit.JointTail f fun x => p) → Concise.FieldModel.SectionBalance.Cone p
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cone_zero`, `near_swap`, `norm_tail_closed`, `split_tolerance`, `sum_slack`, `tail_chain`, `tail_eq_const`, `tail_flip`, `tail_replace`, `tail_star`.

### [lower_square](StreamSquare.lean#L36)

Lean theorem · axioms `[]` · 3,685 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (v : Concise.ClaudeModel.Pt F),
      Concise.FieldModel.SectionLimit.JointTail
        (fun n =>
          (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd *
            (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd)
        fun x => Concise.FieldModel.SectionBalance.invDiag v
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `scaled_slack`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_enclosed`, `tail_flip`, `tail_left`, `tail_mul`, `tail_replace`.

### [lower_descends](StreamSquare.lean#L43)

Lean theorem · axioms `[]` · 3,696 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ (v : Concise.ClaudeModel.Pt F) (p : F),
      (Concise.FieldModel.SectionLimit.JointTail
          (fun n =>
            (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd)
          fun x => p) ↔
        Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `norm_tail_closed`, `root_enclosed`, `scaled_slack`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`.

### [scaled_square](StreamSquare.lean#L50)

Lean theorem · axioms `[]` · 3,688 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {w a : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ {v : Concise.ClaudeModel.Pt F},
      a * a = w * (Concise.FieldModel.compactPoint v v).fst →
        Concise.FieldModel.SectionLimit.JointTail
          (fun n =>
            a *
                (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                    n).snd *
              (a *
                (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                    n).snd))
          fun x => w
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `scaled_slack`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_enclosed`, `tail_flip`, `tail_left`, `tail_mul`, `tail_replace`, `zero_gap`.


## StreamSigns

### [fixed_signs](StreamSigns.lean#L23)

Lean theorem · axioms `[]` · 3,672 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    (∀ (v : Concise.ClaudeModel.Pt F),
        ∃ p, Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p) →
      ∀ (x : F),
        x† = x → Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x)
```

Local dependencies include `Between`, `Cone`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `nested_step`, `next_slope`, `norm_probe`, `root_enclosed`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `start_slopes`, `table_balance_iff`.

### [signed_meeting](StreamSigns.lean#L39)

Lean theorem · axioms `[]` · 188 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p : F} {v : Concise.ClaudeModel.Pt F},
  p * p = Concise.FieldModel.SectionBalance.invDiag v →
    Concise.FieldModel.SectionBalance.Cone p ∨ Concise.FieldModel.SectionBalance.Cone (-p) →
      ∃ q, Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) q
```

Local dependencies include `Between`, `Cone`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `nested_step`, `next_slope`, `root_enclosed`, `slope_facts`, `slope_order`, `start_slopes`.

### [descent_selection](StreamSigns.lean#L48)

Lean theorem · axioms `[]` · 3,983 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      ((∀ (v : Concise.ClaudeModel.Pt F),
          ∃ p,
            Concise.FieldModel.SectionLimit.JointTail
              (fun n =>
                (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                    n).snd)
              fun x => p) ↔
        Concise.FieldModel.PhaseGrowth.ComplexOverFixed F ∧
          ∀ (x : F),
            x† = x → Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x))
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `add_separations`, `balance_complex`, `both_bounds`, `bound_quotient`, `bracket_near`, `chart_meet`, `choose_resolution`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `enclosed_error`, `error_rate`, `eventual_gap`, `fixed_readout`, `fixed_signs`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `meeting_root`, `near_swap`, `nested_step`, `next_slope`, `norm_probe`, `norm_tail_closed`, `root_enclosed`, `scaled_slack`, `signed_meeting`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `table_balance_iff`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`.

### [column_descent](StreamSigns.lean#L64)

Lean theorem · axioms `[]` · 5,412 declarations in closure.

```lean
(∀ (v : Concise.ClaudeModel.Pt Concise.FieldModel.Euclid.Complex),
    ∃ p,
      Concise.FieldModel.SectionLimit.JointTail
        (fun n =>
          (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd)
        fun x => p) ∧
  Concise.FieldModel.PhaseGrowth.ComplexOverFixed Concise.FieldModel.Euclid.Complex ∧
    ∀ (x : Concise.FieldModel.Euclid.Complex),
      x† = x → Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x)
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `Replies`, `add_separations`, `all_columns`, `balance_complex`, `both_bounds`, `bound_quotient`, `bracket_near`, `cell_selection`, `chart_meet`, `choose_resolution`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `descent_selection`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `enclosed_error`, `error_rate`, `euclid_normal`, `eventual_gap`, `exchange_line`, `fixed_readout`, `fixed_signs`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `meeting_root`, `meeting_unique`, `mixed_self`, `near_swap`, `nested_step`, `next_slope`, `norm_probe`, `norm_tail_closed`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `root_enclosed`, `scalar_of_ray`, `scaled_slack`, `self_cube_one`, `signed_meeting`, `skew_cells`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `table_balance_iff`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `two_cells`, `unique_normalizer`, `unit_iff_perp`, `unit_reply`.

### [phase_without_totality](StreamSigns.lean#L79)

Lean theorem · axioms `[]` · 5,089 declarations in closure.

```lean
∃ D x,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) ∧
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed D ∧
      Concise.FieldModel.PhaseGrowth.Reproducing D ∧
        Concise.FieldModel.SectionBalance.Replies 𝟙 ∧
          (¬∃ p,
                Concise.FieldModel.SectionLimit.JointTail
                  (fun n =>
                    (Concise.FieldModel.SectionBalance.limitsAt
                        (Concise.FieldModel.SectionBalance.invDiag Concise.ClaudeModel.pe) n).snd)
                  fun x => p) ∧
            ∃ x_1,
              x_1† = x_1 ∧
                x_1 * x_1 = Concise.FieldModel.SectionBalance.invDiag Concise.ClaudeModel.pe ∧
                  ¬Concise.FieldModel.SectionBalance.Cone x_1 ∧ ¬Concise.FieldModel.SectionBalance.Cone (-x_1)
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `Replies`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `cell_selection`, `chart_meet`, `choose_resolution`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `enclosed_error`, `error_rate`, `eventual_gap`, `exchange_line`, `fixed_readout`, `gap_advances`, `gap_iff`, `ground_fourth_from_norm`, `ground_obstruction`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `meeting_root`, `mixed_self`, `near_swap`, `nested_step`, `next_slope`, `norm_probe`, `norm_tail_closed`, `phase_without_meeting`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `root_enclosed`, `scalar_of_ray`, `scaled_slack`, `self_cube_one`, `signed_meeting`, `skew_cells`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `two_cells`, `unit_iff_perp`, `unit_reply`.


## StreamSplit

### [nonzero_translate](StreamSplit.lean#L19)

Lean theorem · axioms `[]` · 195 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F},
  (∀ (a : F), ¬Concise.FieldModel.SectionLimit.JointTail f fun x => a) →
    ∀ (p : F), ¬Concise.FieldModel.SectionLimit.JointTail (fun n => f n + p) fun x => 𝟘
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_const`, `tail_replace`, `zero_gap`.

### [split_square_tail](StreamSplit.lean#L30)

Lean theorem · axioms `[]` · 195 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p q : F} {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * f n) fun x => q) →
    p * p = q → Concise.FieldModel.SectionLimit.JointTail (fun n => (f n + p) * (f n + -p)) fun x => 𝟘
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_const`, `tail_replace`, `zero_gap`.

### [split_missing_column](StreamSplit.lean#L43)

Lean theorem · axioms `[]` · 3,978 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed F →
      ∀ (v : Concise.ClaudeModel.Pt F),
        (¬∃ a, Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) a) →
          ∃ f g,
            Concise.FieldModel.SectionLimit.JointTail f f ∧
              Concise.FieldModel.SectionLimit.JointTail g g ∧
                (¬Concise.FieldModel.SectionLimit.JointTail f fun x => 𝟘) ∧
                  (¬Concise.FieldModel.SectionLimit.JointTail g fun x => 𝟘) ∧
                    (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * g n) fun x => 𝟘) ∧
                      ∀ (n : Nat), (f n)† = f n ∧ (g n)† = g n
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `fixed_readout`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `nonzero_translate`, `norm_probe`, `norm_tail_closed`, `root_enclosed`, `scaled_slack`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_square_tail`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_add`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `zero_gap`.

### [phase_with_zero_divisors](StreamSplit.lean#L65)

Lean theorem · axioms `[]` · 5,094 declarations in closure.

```lean
∃ D x,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) ∧
    Concise.FieldModel.PhaseGrowth.ComplexOverFixed D ∧
      Concise.FieldModel.PhaseGrowth.Reproducing D ∧
        Concise.FieldModel.SectionBalance.Replies 𝟙 ∧
          (¬∃ p,
                Concise.FieldModel.SectionBalance.Between
                  (Concise.FieldModel.SectionBalance.invDiag Concise.ClaudeModel.pe) p) ∧
            ∃ f g,
              Concise.FieldModel.SectionLimit.JointTail f f ∧
                Concise.FieldModel.SectionLimit.JointTail g g ∧
                  (¬Concise.FieldModel.SectionLimit.JointTail f fun x_1 => 𝟘) ∧
                    (¬Concise.FieldModel.SectionLimit.JointTail g fun x_1 => 𝟘) ∧
                      (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * g n) fun x_1 => 𝟘) ∧
                        ∀ (n : Nat), (f n)† = f n ∧ (g n)† = g n
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `Replies`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `cell_selection`, `chart_meet`, `choose_resolution`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `enclosed_error`, `error_rate`, `eventual_gap`, `exchange_line`, `fixed_readout`, `gap_advances`, `gap_iff`, `ground_fourth_from_norm`, `ground_obstruction`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `meeting_root`, `mixed_self`, `near_swap`, `nested_step`, `next_slope`, `nonzero_translate`, `norm_probe`, `norm_tail_closed`, `phase_without_meeting`, `plane_separates`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `root_enclosed`, `scalar_of_ray`, `scaled_slack`, `self_cube_one`, `skew_cells`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_missing_column`, `split_square_tail`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_add`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `two_cells`, `unit_iff_perp`, `unit_reply`, `zero_gap`.


## StreamCancel

### [near_cutoff](StreamCancel.lean#L14)

Lean theorem · axioms `[]` · 135 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b u v : F},
  Concise.FieldModel.SectionBalance.Cone (a * a† + -u) →
    Concise.ClaudeModel.two * (v + v) = u →
      Concise.FieldModel.SectionLimit.NearSq a b v → Concise.FieldModel.SectionBalance.Cone (b * b† + -v)
```

Local dependencies include `Cone`, `NearSq`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cone_zero`, `sum_slack`.

### [tail_dichotomy](StreamCancel.lean#L24)

Lean theorem · axioms `[]` · 157 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F} {g : Nat → F},
  (∀ (x : F),
      x† = x → Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x)) →
    Concise.FieldModel.SectionLimit.JointTail g g →
      Concise.FieldModel.SectionBalance.Cone t →
        t ≠ 𝟘 →
          (∃ n, ∀ (i : Nat), n ≤ i → Concise.FieldModel.SectionLimit.NearSq (g i) 𝟘 t) ∨
            ∃ v n,
              Concise.FieldModel.SectionBalance.Cone v ∧
                v ≠ 𝟘 ∧ ∀ (i : Nat), n ≤ i → Concise.FieldModel.SectionBalance.Cone (g i * (g i)† + -v)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cone_zero`, `near_cutoff`, `split_tolerance`, `sum_slack`.

### [tail_guarded](StreamCancel.lean#L50)

Lean theorem · axioms `[]` · 171 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {v : F} {f g : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * g n) fun x => 𝟘) →
    Concise.FieldModel.SectionBalance.Cone v →
      v ≠ 𝟘 →
        ∀ {n : Nat},
          (∀ (i : Nat), n ≤ i → Concise.FieldModel.SectionBalance.Cone (g i * (g i)† + -v)) →
            Concise.FieldModel.SectionLimit.JointTail f fun x => 𝟘
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `cone_chain`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_prod`, `cone_sq`.

### [tail_cancel](StreamCancel.lean#L71)

Lean theorem · axioms `[]` · 203 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  (∀ (x : F),
      x† = x → Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x)) →
    Concise.FieldModel.SectionLimit.JointTail g g →
      (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * g n) fun x => 𝟘) →
        (¬Concise.FieldModel.SectionLimit.JointTail f fun x => 𝟘) →
          Concise.FieldModel.SectionLimit.JointTail g fun x => 𝟘
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cone_zero`, `near_cutoff`, `split_tolerance`, `sum_slack`, `tail_dichotomy`, `tail_guarded`.


## StreamDichotomy

### [near_negative](StreamDichotomy.lean#L21)

Lean theorem · axioms `[]` · 127 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x u : F},
  x† = x →
    Concise.FieldModel.SectionBalance.Cone u →
      u ≠ 𝟘 →
        Concise.FieldModel.SectionLimit.NearSq (u + x) 𝟘 (x * x) → Concise.FieldModel.SectionBalance.Cone (-x)
```

Local dependencies include `Cone`, `NearSq`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`.

### [square_test_sign](StreamDichotomy.lean#L31)

Lean theorem · axioms `[]` · 221 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x : F} {f : Nat → F},
  x† = x →
    (∀ (n : Nat), Concise.FieldModel.SectionBalance.Cone (f n)) →
      (∀ (n : Nat), f n ≠ 𝟘) →
        (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * f n) fun x_1 => x * x) →
          ((∃ n, ∀ (i : Nat), n ≤ i → Concise.FieldModel.SectionLimit.NearSq (f i + x) 𝟘 (x * x)) ∨
              ∃ v n,
                Concise.FieldModel.SectionBalance.Cone v ∧
                  v ≠ 𝟘 ∧
                    ∀ (i : Nat),
                      n ≤ i → Concise.FieldModel.SectionBalance.Cone ((f i + x) * (f i + x)† + -v)) →
            Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cone_zero`, `near_negative`, `near_swap`, `norm_tail_closed`, `split_square_tail`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_chain`, `tail_const`, `tail_eq_const`, `tail_flip`, `tail_guarded`, `tail_positive`, `tail_replace`, `tail_star`, `zero_gap`.

### [tail_dichotomy_iff](StreamDichotomy.lean#L52)

Lean theorem · axioms `[]` · 3,704 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ((∀ (g : Nat → F),
        Concise.FieldModel.SectionLimit.JointTail g g →
          ∀ (t : F),
            Concise.FieldModel.SectionBalance.Cone t →
              t ≠ 𝟘 →
                (∃ n, ∀ (i : Nat), n ≤ i → Concise.FieldModel.SectionLimit.NearSq (g i) 𝟘 t) ∨
                  ∃ v n,
                    Concise.FieldModel.SectionBalance.Cone v ∧
                      v ≠ 𝟘 ∧
                        ∀ (i : Nat), n ≤ i → Concise.FieldModel.SectionBalance.Cone (g i * (g i)† + -v)) ↔
      ∀ (x : F),
        x† = x → Concise.FieldModel.SectionBalance.Cone x ∨ Concise.FieldModel.SectionBalance.Cone (-x))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_live`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_cutoff`, `near_negative`, `near_swap`, `nested_step`, `next_slope`, `norm_probe`, `norm_tail_closed`, `scaled_slack`, `scaled_square`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_square_tail`, `split_tolerance`, `square_test_sign`, `start_slopes`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_dichotomy`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_guarded`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `zero_gap`.


## StreamStrict

### [strict_mean_step](StreamStrict.lean#L23)

Lean theorem · axioms `[]` · 108 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {q u l a b : F},
  l ≠ u → u * l = q → a * b = q → a + a = u + l → b ≠ a
```

### [strict_columns](StreamStrict.lean#L35)

Lean theorem · axioms `[]` · 174 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {v : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionBalance.invDiag v ≠ 𝟙 →
    ∀ (n : Nat),
      (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd ≠
        (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).fst
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `next_slope`, `slope_facts`, `start_slopes`, `strict_mean_step`.

### [mark_nontrivial](StreamStrict.lean#L46)

Lean theorem · axioms `[]` · 144 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.SectionBalance.invDiag Concise.ClaudeModel.pe ≠ 𝟙
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `diag_live`, `diag_order`, `invDiag`, `inv_data`.


## StreamUnit

### [tail_unit](StreamUnit.lean#L22)

Lean theorem · axioms `[]` · 115 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F},
  (∀ (n : Nat), (f n)† = -f n) →
    (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * f n) fun x => -𝟙) →
      Concise.FieldModel.SectionLimit.JointTail (fun n => f n * (f n)†) fun x => 𝟙
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `near_swap`, `tail_neg`, `tail_replace`.

### [skew_columns](StreamUnit.lean#L33)

Lean theorem · axioms `[]` · 3,700 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {k : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ {v : Concise.ClaudeModel.Pt F},
      k† = -k →
        k * k† = (Concise.FieldModel.compactPoint v v).fst →
          have A := fun n =>
            k *
              (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                  n).snd;
          have B := fun n =>
            k *
              (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                  n).fst;
          Concise.FieldModel.SectionLimit.JointTail A B ∧
            (∀ (n : Nat), (A n)† = -A n ∧ (B n)† = -B n ∧ A n * B n = -𝟙) ∧
              Concise.FieldModel.SectionLimit.JointTail (fun n => A n * A n) fun x => -𝟙
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `scaled_slack`, `scaled_square`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_enclosed`, `tail_flip`, `tail_left`, `tail_mul`, `tail_replace`, `upper_cone`, `weighted_shift`, `zero_gap`.

### [phase_descends](StreamUnit.lean#L51)

Lean theorem · axioms `[]` · 3,699 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {k : F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    ∀ {v : Concise.ClaudeModel.Pt F},
      k * k† = (Concise.FieldModel.compactPoint v v).fst →
        ((∃ a,
            Concise.FieldModel.SectionLimit.JointTail
              (fun n =>
                k *
                  (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v)
                      n).snd)
              fun x => a) ↔
          ∃ p, Concise.FieldModel.SectionBalance.Between (Concise.FieldModel.SectionBalance.invDiag v) p)
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `norm_tail_closed`, `root_enclosed`, `scaled_slack`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `zero_gap`.


## StreamPair

### [adjoints_by_form](StreamPair.lean#L24)

Lean theorem · axioms `[]` · 117 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (v : Concise.ClaudeModel.Pt F)
  (x y : Concise.ClaudeModel.P3 F),
  Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.boost v x) y =
      Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.boost v y) ∧
    Concise.ClaudeModel.hh (Concise.ClaudeModel.CycleForms.compact v x) y =
        -Concise.ClaudeModel.hh x (Concise.ClaudeModel.CycleForms.compact v y) ∧
      Concise.ClaudeModel.CycleForms.hhMinus (Concise.ClaudeModel.CycleForms.boost v x) y =
          -Concise.ClaudeModel.CycleForms.hhMinus x (Concise.ClaudeModel.CycleForms.boost v y) ∧
        Concise.ClaudeModel.CycleForms.hhMinus (Concise.ClaudeModel.CycleForms.compact v x) y =
          Concise.ClaudeModel.CycleForms.hhMinus x (Concise.ClaudeModel.CycleForms.compact v y)
```

### [paired_product](StreamPair.lean#L31)

Lean theorem · axioms `[]` · 104 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† = -a →
    b† = -b →
      a * b = -𝟙 →
        ∀ (v w : Concise.ClaudeModel.Pt F) (x : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm a v)
              (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm b w) x) =
            Concise.ClaudeModel.CycleForms.act (-𝟙)
              (Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.boost w x))
```

### [paired_tables](StreamPair.lean#L41)

Lean theorem · axioms `[]` · 115 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  b† = -b →
    a * b = -𝟙 →
      ∀ (v w : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm a v) (Concise.ClaudeModel.sm b w) =
            Concise.FieldModel.compactPoint v w ∧
          Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm a v) (Concise.ClaudeModel.sm b w) =
            Concise.FieldModel.PhaseGrowth.negPoint v w
```

### [paired_iff](StreamPair.lean#L51)

Lean theorem · axioms `[]` · 149 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† = -a →
    ((∀ (v w : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm a v) (Concise.ClaudeModel.sm b w) =
          Concise.FieldModel.compactPoint v w) ↔
      a * b = -𝟙)
```

Local dependencies include `paired_tables`.


## StreamTransport

### [paired_directions](StreamTransport.lean#L25)

Lean theorem · axioms `[]` · 168 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d e : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  ((∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
        Concise.ClaudeModel.CycleForms.compact (d v) (Concise.ClaudeModel.CycleForms.boost w y) =
          Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (d w) y)) ∧
      (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.CycleForms.compact (e v) (Concise.ClaudeModel.CycleForms.boost w y) =
            Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (e w) y)) ∧
        ∀ (v w : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (d v) (e w) = Concise.FieldModel.compactPoint v w) ↔
    ∃ a b,
      a† = -a ∧
        b† = -b ∧
          a * b = -𝟙 ∧
            (∀ (v : Concise.ClaudeModel.Pt F), d v = Concise.ClaudeModel.sm a v) ∧
              ∀ (v : Concise.ClaudeModel.Pt F), e v = Concise.ClaudeModel.sm b v
```

Local dependencies include `paired_iff`, `paired_tables`.

### [finite_partners](StreamTransport.lean#L46)

Lean theorem · axioms `[]` · 236 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.PhaseGrowth.Reproducing F →
    ∃ a b,
      a† = -a ∧
        b† = -b ∧
          a * b = -𝟙 ∧
            (∀ (v w : Concise.ClaudeModel.Pt F),
                Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm a v) (Concise.ClaudeModel.sm b w) =
                    Concise.FieldModel.compactPoint v w ∧
                  Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm a v)
                      (Concise.ClaudeModel.sm b w) =
                    Concise.FieldModel.PhaseGrowth.negPoint v w) ∧
              ∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
                Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm a v)
                    (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm b w) y) =
                  Concise.ClaudeModel.CycleForms.act (-𝟙)
                    (Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.boost w y))
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `norm_probe`, `paired_product`, `paired_tables`, `skew_diagonal`, `weighted_shift`.

### [transport_columns](StreamTransport.lean#L62)

Lean theorem · axioms `[]` · 3,766 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      ∃ A B,
        Concise.FieldModel.SectionLimit.JointTail A B ∧
          (∀ (n : Nat),
              (A n)† = -A n ∧
                (B n)† = -B n ∧
                  A n * B n = -𝟙 ∧
                    (∀ (v w : Concise.ClaudeModel.Pt F),
                        Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm (A n) v)
                              (Concise.ClaudeModel.sm (B n) w) =
                            Concise.FieldModel.compactPoint v w ∧
                          Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (A n) v)
                              (Concise.ClaudeModel.sm (B n) w) =
                            Concise.FieldModel.PhaseGrowth.negPoint v w) ∧
                      (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
                          Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (A n) v)
                              (Concise.ClaudeModel.CycleForms.boost w y) =
                            Concise.ClaudeModel.CycleForms.boost v
                              (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (A n) w) y)) ∧
                        ∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
                          Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (A n) v)
                              (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (B n) w) y) =
                            Concise.ClaudeModel.CycleForms.act (-𝟙)
                              (Concise.ClaudeModel.CycleForms.boost v
                                (Concise.ClaudeModel.CycleForms.boost w y))) ∧
            (Concise.FieldModel.SectionLimit.JointTail (fun n => A n * A n) fun x => -𝟙) ∧
              Concise.FieldModel.SectionLimit.JointTail (fun n => A n * (A n)†) fun x => 𝟙
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_swap`, `nested_step`, `next_slope`, `norm_probe`, `paired_product`, `paired_tables`, `scaled_slack`, `scaled_square`, `skew_columns`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_enclosed`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `upper_cone`, `weighted_shift`, `zero_gap`.


## StreamPlane

### [PlaneTail](StreamPlane.lean#L25)

Lean def · axioms `[]` · 59 declarations in closure.

```lean
{F : Type} →
  [Concise.ClaudeModel.Fld F] → (Nat → Concise.ClaudeModel.Pt F) → (Nat → Concise.ClaudeModel.Pt F) → Prop
```

Local dependencies include `Cone`, `JointTail`, `NearSq`.

### [tail_scaled](StreamPlane.lean#L29)

Lean theorem · axioms `[]` · 210 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F} {X Y : Nat → Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.PlaneTail X Y →
      Concise.FieldModel.SectionLimit.PlaneTail (fun n => Concise.ClaudeModel.sm (f n) (X n)) fun n =>
        Concise.ClaudeModel.sm (g n) (Y n)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_flip`, `tail_mul`.

### [pair_tail](StreamPlane.lean#L33)

Lean theorem · axioms `[]` · 213 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y Z W : Nat → Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionLimit.PlaneTail X Y →
    Concise.FieldModel.SectionLimit.PlaneTail Z W →
      Concise.FieldModel.SectionLimit.JointTail (fun n => Concise.ClaudeModel.h (X n) (Z n)) fun n =>
        Concise.ClaudeModel.h (Y n) (W n)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_flip`, `tail_mul`, `tail_star`.

### [tail_cubic](StreamPlane.lean#L37)

Lean theorem · axioms `[]` · 203 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionLimit.JointTail (fun n => Concise.ClaudeModel.cu (f n)) fun n =>
      Concise.ClaudeModel.cu (g n)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_flip`, `tail_mul`.

### [tail_half_turn](StreamPlane.lean#L41)

Lean theorem · axioms `[]` · 211 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F} {X Y : Nat → Concise.ClaudeModel.Pt F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * f n) fun x => -𝟙) →
    Concise.FieldModel.SectionLimit.PlaneTail X Y →
      Concise.FieldModel.SectionLimit.PlaneTail
        (fun n => Concise.ClaudeModel.sm (f n) (Concise.ClaudeModel.sm (f n) (X n))) fun n =>
        Concise.ClaudeModel.sm (-𝟙) (Y n)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_flip`, `tail_mul`, `tail_replace`.

### [tail_isometry](StreamPlane.lean#L48)

Lean theorem · axioms `[]` · 218 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F} {X Y Z W : Nat → Concise.ClaudeModel.Pt F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * (f n)†) fun x => 𝟙) →
    Concise.FieldModel.SectionLimit.PlaneTail X Y →
      Concise.FieldModel.SectionLimit.PlaneTail Z W →
        Concise.FieldModel.SectionLimit.JointTail
          (fun n =>
            Concise.ClaudeModel.h (Concise.ClaudeModel.sm (f n) (X n)) (Concise.ClaudeModel.sm (f n) (Z n)))
          fun n => Concise.ClaudeModel.h (Y n) (W n)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `pair_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_flip`, `tail_mul`, `tail_replace`, `tail_star`.

### [tail_both_cubics](StreamPlane.lean#L58)

Lean theorem · axioms `[]` · 230 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F} {X Y Z W : Nat → Concise.ClaudeModel.Pt F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * (f n)†) fun x => 𝟙) →
    Concise.FieldModel.SectionLimit.PlaneTail X Y →
      Concise.FieldModel.SectionLimit.PlaneTail Z W →
        (Concise.FieldModel.SectionLimit.PlaneTail
            (fun n =>
              Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm (f n) (X n))
                (Concise.ClaudeModel.sm (f n) (Z n)))
            fun n => Concise.FieldModel.compactPoint (Y n) (W n)) ∧
          Concise.FieldModel.SectionLimit.JointTail
            (fun n =>
              Concise.ClaudeModel.CycleForms.kkMinus
                (Concise.ClaudeModel.up (Concise.ClaudeModel.sm (f n) (X n)))
                (Concise.ClaudeModel.up (Concise.ClaudeModel.sm (f n) (Z n))))
            fun n =>
            Concise.ClaudeModel.CycleForms.kkMinus (Concise.ClaudeModel.up (Y n))
              (Concise.ClaudeModel.up (W n))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `pair_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_isometry`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_star`, `zero_gap`.

### [tail_chart](StreamPlane.lean#L76)

Lean theorem · axioms `[]` · 216 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F} {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    Concise.FieldModel.SectionBalance.Cone t →
      t ≠ 𝟘 →
        (∃ m,
            ∀ (i : Nat),
              m ≤ i →
                Concise.FieldModel.SectionBalance.Cone (f i * (f i)† + -t) ∧
                  Concise.FieldModel.SectionBalance.Cone (g i * (g i)† + -t)) →
          Concise.FieldModel.SectionLimit.JointTail (fun n => Concise.FieldModel.chartInv (f n)) fun n =>
            Concise.FieldModel.chartInv (g n)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `inv_live`, `inv_separation`, `near_inverse`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_flip`, `tail_inverse`, `tail_mul`, `zero_gap`.


## StreamPole

### [tail_chart_live](StreamPole.lean#L23)

Lean theorem · axioms `[]` · 218 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F} {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail f fun x => a) →
    a ≠ 𝟘 →
      Concise.FieldModel.SectionLimit.JointTail (fun n => Concise.FieldModel.chartInv (f n)) fun x =>
        Concise.FieldModel.chartInv a
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `inv_live`, `inv_separation`, `near_cutoff`, `near_inverse`, `near_swap`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_chart`, `tail_flip`, `tail_inverse`, `tail_mul`, `zero_gap`.

### [no_unit_near](StreamPole.lean#L33)

Lean theorem · axioms `[]` · 105 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {t : F},
  Concise.FieldModel.SectionBalance.Cone t →
    t ≠ 𝟘 → Concise.ClaudeModel.two * (t + t) = 𝟙 → ¬Concise.FieldModel.SectionLimit.NearSq 𝟙 𝟘 t
```

Local dependencies include `Cone`, `NearSq`, `cone_complement`, `cone_join`.

### [chart_at_zero](StreamPole.lean#L46)

Lean theorem · axioms `[]` · 219 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail f fun x => 𝟘) →
    ((Concise.FieldModel.SectionLimit.JointTail (fun n => Concise.FieldModel.chartInv (f n)) fun n =>
        Concise.FieldModel.chartInv (f n)) ↔
      ∃ m, ∀ (i : Nat), m ≤ i → f i = 𝟘)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `no_unit_near`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_bound`, `tail_flip`, `tail_mul`, `tail_replace`, `zero_gap`.

### [pole_at_mark](StreamPole.lean#L69)

Lean theorem · axioms `[]` · 114 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a : F),
  Concise.ClaudeModel.CycleForms.kkMinus
      (Concise.ClaudeModel.up (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe))
      (Concise.ClaudeModel.up (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe)) =
    Concise.ClaudeModel.cu (𝟙 + -(a * a†))
```

### [pole_iff_square](StreamPole.lean#L76)

Lean theorem · axioms `[]` · 131 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F},
  a† = -a →
    (Concise.ClaudeModel.CycleForms.kkMinus
          (Concise.ClaudeModel.up (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe))
          (Concise.ClaudeModel.up (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe)) =
        𝟘 ↔
      a * a = -𝟙)
```

Local dependencies include `pole_at_mark`.


## StreamCap

### [pole_ceiling](StreamCap.lean#L24)

Lean theorem · axioms `[]` · 166 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {c : F} {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail f fun x => 𝟘) →
    Concise.FieldModel.SectionBalance.Cone c →
      ∃ m,
        ∀ (i : Nat),
          m ≤ i →
            (Concise.FieldModel.SectionBalance.Cone
                (c + -(Concise.FieldModel.chartInv (f i) * (Concise.FieldModel.chartInv (f i))†)) ↔
              f i = 𝟘)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `bound_quotient`, `cone_complement`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `no_unit_near`, `scaled_slack`, `split_tolerance`.

### [pole_zero_tail](StreamCap.lean#L51)

Lean theorem · axioms `[]` · 228 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * (f n)†) fun x => 𝟙) →
    Concise.FieldModel.SectionLimit.JointTail
      (fun n =>
        Concise.ClaudeModel.CycleForms.kkMinus
          (Concise.ClaudeModel.up (Concise.ClaudeModel.sm (f n) Concise.ClaudeModel.pe))
          (Concise.ClaudeModel.up (Concise.ClaudeModel.sm (f n) Concise.ClaudeModel.pe)))
      fun x => 𝟘
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `pole_at_mark`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_mul`, `tail_neg`, `tail_replace`, `zero_gap`.

### [paired_equal](StreamCap.lean#L59)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F}, a * b = -𝟙 → (a * a = -𝟙 ↔ a = b)
```

### [pole_selects](StreamCap.lean#L68)

Lean theorem · axioms `[]` · 257 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {c : F} {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    (∀ (n : Nat), (f n)† = -f n) →
      (∀ (n : Nat), f n * g n = -𝟙) →
        Concise.FieldModel.SectionBalance.Cone c →
          have L := fun i =>
            (Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)
                (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)).fst;
          ∃ m, ∀ (i : Nat), m ≤ i → (Concise.FieldModel.SectionBalance.Cone (c + -(L i * (L i)†)) ↔ f i = g i)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `no_unit_near`, `paired_equal`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_zero_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `zero_gap`.

### [pole_compatible](StreamCap.lean#L78)

Lean theorem · axioms `[]` · 280 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {c : F} {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    (∀ (n : Nat), (f n)† = -f n) →
      (∀ (n : Nat), f n * g n = -𝟙) →
        Concise.FieldModel.SectionBalance.Cone c →
          (∀ (m : Nat),
              ∃ i,
                m ≤ i ∧
                  have z :=
                    (Concise.FieldModel.PhaseGrowth.negPoint
                        (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)
                        (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)).fst;
                  Concise.FieldModel.SectionBalance.Cone (c + -(z * z†))) →
            ∃ i,
              f i = g i ∧
                Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm (f i)) ∧
                  ∀ (x y : Concise.ClaudeModel.Pt F),
                    Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm (f i) x)
                          (Concise.ClaudeModel.sm (f i) y) =
                        Concise.FieldModel.compactPoint x y ∧
                      Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (f i) x)
                          (Concise.ClaudeModel.sm (f i) y) =
                        Concise.FieldModel.PhaseGrowth.negPoint x y
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `no_unit_near`, `paired_equal`, `paired_tables`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `zero_gap`.


## StreamReturn

### [tail_fixed_pair](StreamReturn.lean#L23)

Lean theorem · axioms `[]` · 247 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f : Nat → F},
  (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * (f n)†) fun x => 𝟙) →
    ∀ (x y : Concise.ClaudeModel.Pt F),
      Concise.ClaudeModel.CycleForms.kkMinus (Concise.ClaudeModel.up x) (Concise.ClaudeModel.up y) ≠ 𝟘 →
        Concise.FieldModel.SectionLimit.PlaneTail
          (fun n =>
            Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (f n) x)
              (Concise.ClaudeModel.sm (f n) y))
          fun x_1 => Concise.FieldModel.PhaseGrowth.negPoint x y
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `inv_live`, `inv_separation`, `near_cutoff`, `near_inverse`, `near_swap`, `pair_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_both_cubics`, `tail_bound`, `tail_chart`, `tail_chart_live`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_inverse`, `tail_isometry`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_star`, `zero_gap`.

### [common_turn](StreamReturn.lean#L32)

Lean theorem · axioms `[]` · 3,785 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) →
    Concise.FieldModel.PhaseGrowth.Reproducing F →
      ∃ f,
        Concise.FieldModel.SectionLimit.JointTail f f ∧
          (∀ (n : Nat), (f n)† = -f n) ∧
            (Concise.FieldModel.SectionLimit.JointTail (fun n => f n * f n) fun x => -𝟙) ∧
              (∀ (n : Nat) (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
                  Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (f n) v)
                      (Concise.ClaudeModel.CycleForms.boost w y) =
                    Concise.ClaudeModel.CycleForms.boost v
                      (Concise.ClaudeModel.CycleForms.compact (Concise.ClaudeModel.sm (f n) w) y)) ∧
                (∀ (X Y : Nat → Concise.ClaudeModel.Pt F),
                    Concise.FieldModel.SectionLimit.PlaneTail X Y →
                      (Concise.FieldModel.SectionLimit.PlaneTail (fun n => Concise.ClaudeModel.sm (f n) (X n))
                          fun n => Concise.ClaudeModel.sm (f n) (Y n)) ∧
                        Concise.FieldModel.SectionLimit.PlaneTail
                          (fun n => Concise.ClaudeModel.sm (f n) (Concise.ClaudeModel.sm (f n) (X n)))
                          fun n => Concise.ClaudeModel.sm (-𝟙) (Y n)) ∧
                  (∀ (X Y Z W : Nat → Concise.ClaudeModel.Pt F),
                      Concise.FieldModel.SectionLimit.PlaneTail X Y →
                        Concise.FieldModel.SectionLimit.PlaneTail Z W →
                          (Concise.FieldModel.SectionLimit.PlaneTail
                              (fun n =>
                                Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm (f n) (X n))
                                  (Concise.ClaudeModel.sm (f n) (Z n)))
                              fun n => Concise.FieldModel.compactPoint (Y n) (W n)) ∧
                            Concise.FieldModel.SectionLimit.JointTail
                              (fun n =>
                                Concise.ClaudeModel.CycleForms.kkMinus
                                  (Concise.ClaudeModel.up (Concise.ClaudeModel.sm (f n) (X n)))
                                  (Concise.ClaudeModel.up (Concise.ClaudeModel.sm (f n) (Z n))))
                              fun n =>
                              Concise.ClaudeModel.CycleForms.kkMinus (Concise.ClaudeModel.up (Y n))
                                (Concise.ClaudeModel.up (W n))) ∧
                    ∀ (x y : Concise.ClaudeModel.Pt F),
                      Concise.ClaudeModel.CycleForms.kkMinus (Concise.ClaudeModel.up x)
                            (Concise.ClaudeModel.up y) ≠
                          𝟘 →
                        Concise.FieldModel.SectionLimit.PlaneTail
                          (fun n =>
                            Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (f n) x)
                              (Concise.ClaudeModel.sm (f n) y))
                          fun x_1 => Concise.FieldModel.PhaseGrowth.negPoint x y
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `PlaneTail`, `add_separations`, `both_bounds`, `bound_quotient`, `bracket_near`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `diag_live`, `diag_order`, `eventual_gap`, `gap_advances`, `invDiag`, `inv_data`, `inv_live`, `inv_separation`, `limitsAt`, `lower_cone`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `near_cutoff`, `near_inverse`, `near_swap`, `nested_step`, `next_slope`, `norm_probe`, `pair_tail`, `paired_product`, `paired_tables`, `scaled_slack`, `scaled_square`, `skew_columns`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `sum_slack`, `tail_add`, `tail_both_cubics`, `tail_bound`, `tail_chain`, `tail_chart`, `tail_chart_live`, `tail_columns`, `tail_const`, `tail_cubic`, `tail_enclosed`, `tail_fixed_pair`, `tail_flip`, `tail_half_turn`, `tail_inverse`, `tail_isometry`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_scaled`, `tail_star`, `tail_unit`, `transport_columns`, `upper_cone`, `weighted_shift`, `zero_gap`.

### [strict_skew](StreamReturn.lean#L52)

Lean theorem · axioms `[]` · 175 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {k : F} {v : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionBalance.invDiag v ≠ 𝟙 →
    k * k† = (Concise.FieldModel.compactPoint v v).fst →
      ∀ (n : Nat),
        k * (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).snd ≠
          k * (Concise.FieldModel.SectionBalance.limitsAt (Concise.FieldModel.SectionBalance.invDiag v) n).fst
```

Local dependencies include `Cone`, `coeffs`, `col_live`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `diag_live`, `diag_order`, `invDiag`, `inv_data`, `limitsAt`, `next_slope`, `slope_facts`, `start_slopes`, `strict_columns`, `strict_mean_step`.

### [pole_escape](StreamReturn.lean#L57)

Lean theorem · axioms `[]` · 258 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    (∀ (n : Nat), (f n)† = -f n) →
      (∀ (n : Nat), f n * g n = -𝟙) →
        (∀ (n : Nat), f n ≠ g n) →
          have L := fun i =>
            (Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)
                (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)).fst;
          (∀ (c : F),
              Concise.FieldModel.SectionBalance.Cone c →
                ∃ m, ∀ (i : Nat), m ≤ i → ¬Concise.FieldModel.SectionBalance.Cone (c + -(L i * (L i)†))) ∧
            ¬Concise.FieldModel.SectionLimit.JointTail L L
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `near_swap`, `no_unit_near`, `paired_equal`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `zero_gap`.


## StreamThermal

### [visible_cap](StreamThermal.lean#L24)

Lean theorem · axioms `[]` · 3,015 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (m : Concise.ClaudeModel.Pt F) (z : F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint)
      Concise.ClaudeModel.pe Concise.ClaudeModel.pf m (z, 𝟘) →
    Concise.FieldModel.SectionBalance.Cone (𝟙 + m.fst * m.fst† + -(z * z†))
```

Local dependencies include `Cone`, `cone_chain`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_up`.

### [exact_pole](StreamThermal.lean#L53)

Lean theorem · axioms `[]` · 137 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F},
  a† = -a →
    a * a = -𝟙 →
      Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe)
          (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe) =
        Concise.ClaudeModel.po
```

Local dependencies include `pole_at_mark`, `pole_iff_square`.

### [thermal_pole](StreamThermal.lean#L62)

Lean theorem · axioms `[]` · 3,090 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    (∀ (n : Nat), (f n)† = -f n) →
      (∀ (n : Nat), f n * g n = -𝟙) →
        ∀ (m : Concise.ClaudeModel.Pt F),
          have K :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
              Concise.FieldModel.compactPoint;
          ∃ r,
            ∀ (i : Nat),
              r ≤ i →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                    K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m
                    (Concise.FieldModel.PhaseGrowth.negPoint
                      (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)
                      (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)) ↔
                  f i = g i ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                      K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m Concise.ClaudeModel.po)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `exact_pole`, `near_swap`, `no_unit_near`, `paired_equal`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `visible_cap`, `zero_gap`.


## StreamSelection

### [visible_self](StreamSelection.lean#L22)

Lean theorem · axioms `[]` · 3,003 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : Concise.ClaudeModel.Pt F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint)
    Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint x x) x
```

### [read_maps](StreamSelection.lean#L31)

Lean theorem · axioms `[]` · 169 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d e : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  ((∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
        Concise.ClaudeModel.CycleForms.compact (d v) (Concise.ClaudeModel.CycleForms.boost w y) =
          Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (d w) y)) ∧
      (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.CycleForms.compact (e v) (Concise.ClaudeModel.CycleForms.boost w y) =
            Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (e w) y)) ∧
        ∀ (v w : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (d v) (e w) = Concise.FieldModel.compactPoint v w) →
    have a := (d Concise.ClaudeModel.pe).fst;
    have b := (e Concise.ClaudeModel.pe).fst;
    a† = -a ∧
      a * b = -𝟙 ∧
        (∀ (v : Concise.ClaudeModel.Pt F), d v = Concise.ClaudeModel.sm a v) ∧
          ∀ (v : Concise.ClaudeModel.Pt F), e v = Concise.ClaudeModel.sm b v
```

Local dependencies include `paired_directions`, `paired_iff`, `paired_tables`.

### [thermal_selection](StreamSelection.lean#L47)

Lean theorem · axioms `[]` · 3,116 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  (d e : Nat → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  (∀ (n : Nat),
      (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.CycleForms.compact (d n v) (Concise.ClaudeModel.CycleForms.boost w y) =
            Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (d n w) y)) ∧
        (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
            Concise.ClaudeModel.CycleForms.compact (e n v) (Concise.ClaudeModel.CycleForms.boost w y) =
              Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (e n w) y)) ∧
          ∀ (v w : Concise.ClaudeModel.Pt F),
            Concise.FieldModel.compactPoint (d n v) (e n w) = Concise.FieldModel.compactPoint v w) →
    (Concise.FieldModel.SectionLimit.JointTail (fun n => (d n Concise.ClaudeModel.pe).fst) fun n =>
        (e n Concise.ClaudeModel.pe).fst) →
      ∀ (scale : Concise.ClaudeModel.Pt F),
        (∀ (r : Nat),
            ∃ i,
              r ≤ i ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                    Concise.FieldModel.compactPoint)
                  Concise.ClaudeModel.pe Concise.ClaudeModel.pf scale
                  (Concise.FieldModel.PhaseGrowth.negPoint (d i Concise.ClaudeModel.pe)
                    (d i Concise.ClaudeModel.pe))) →
          ∃ i,
            (∀ (v : Concise.ClaudeModel.Pt F), d i v = e i v) ∧
              Concise.ClaudeModel.CycleForms.Compatible (d i) ∧
                (∀ (x y : Concise.ClaudeModel.Pt F),
                    Concise.FieldModel.compactPoint (d i x) (d i y) = Concise.FieldModel.compactPoint x y ∧
                      Concise.FieldModel.PhaseGrowth.negPoint (d i x) (d i y) =
                        Concise.FieldModel.PhaseGrowth.negPoint x y) ∧
                  ∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.CycleForms.compact (d i v)
                        (Concise.ClaudeModel.CycleForms.compact (d i w) y) =
                      Concise.ClaudeModel.CycleForms.act (-𝟙)
                        (Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.boost w y))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `exact_pole`, `near_swap`, `no_unit_near`, `paired_directions`, `paired_equal`, `paired_iff`, `paired_tables`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `read_maps`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `thermal_pole`, `visible_cap`, `zero_gap`.

### [thermal_reply_iff](StreamSelection.lean#L76)

Lean theorem · axioms `[]` · 3,511 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.SectionBalance.Replies 𝟙 ↔
    ∃ d e scale,
      (∀ (n : Nat),
          (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
              Concise.ClaudeModel.CycleForms.compact (d n v) (Concise.ClaudeModel.CycleForms.boost w y) =
                Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (d n w) y)) ∧
            (∀ (v w : Concise.ClaudeModel.Pt F) (y : Concise.ClaudeModel.P3 F),
                Concise.ClaudeModel.CycleForms.compact (e n v) (Concise.ClaudeModel.CycleForms.boost w y) =
                  Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (e n w) y)) ∧
              ∀ (v w : Concise.ClaudeModel.Pt F),
                Concise.FieldModel.compactPoint (d n v) (e n w) = Concise.FieldModel.compactPoint v w) ∧
        (Concise.FieldModel.SectionLimit.JointTail (fun n => (d n Concise.ClaudeModel.pe).fst) fun n =>
            (e n Concise.ClaudeModel.pe).fst) ∧
          ∀ (r : Nat),
            ∃ i,
              r ≤ i ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                    Concise.FieldModel.compactPoint)
                  Concise.ClaudeModel.pe Concise.ClaudeModel.pf scale
                  (Concise.FieldModel.PhaseGrowth.negPoint (d i Concise.ClaudeModel.pe)
                    (d i Concise.ClaudeModel.pe))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `Replies`, `add_separations`, `both_bounds`, `bound_quotient`, `cell_selection`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `exact_pole`, `exchange_line`, `gap_iff`, `match_1_1`, `mixed_self`, `near_swap`, `no_unit_near`, `paired_directions`, `paired_equal`, `paired_iff`, `paired_tables`, `plane_separates`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_maps`, `scalar_of_ray`, `scaled_slack`, `self_cube_one`, `skew_cells`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `thermal_pole`, `thermal_selection`, `two_cells`, `unit_iff_perp`, `unit_reply`, `visible_cap`, `visible_self`, `zero_gap`.


## StreamModels

### [changing_scale](StreamModels.lean#L26)

Lean theorem · axioms `[]` · 3,092 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {f g : Nat → F},
  Concise.FieldModel.SectionLimit.JointTail f g →
    (∀ (n : Nat), (f n)† = -f n) →
      (∀ (n : Nat), f n * g n = -𝟙) →
        (∀ (n : Nat), f n ≠ g n) →
          have K :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
              Concise.FieldModel.compactPoint;
          have P := fun i =>
            Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe)
              (Concise.ClaudeModel.sm (f i) Concise.ClaudeModel.pe);
          (∀ (i : Nat),
              ∃ m,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                  K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m (P i)) ∧
            ∀ (m : Concise.ClaudeModel.Pt F),
              ∃ r,
                ∀ (i : Nat),
                  r ≤ i →
                    ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                        K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m (P i)
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `add_separations`, `both_bounds`, `bound_quotient`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `exact_pole`, `near_swap`, `no_unit_near`, `paired_equal`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `scaled_slack`, `split_tolerance`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_const`, `tail_cubic`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `thermal_pole`, `visible_cap`, `visible_self`, `zero_gap`.

### [growth_without_descent](StreamModels.lean#L41)

Lean theorem · axioms `[]` · 5,350 declarations in closure.

```lean
∃ D x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      K ∧
    Concise.FieldModel.PhaseGrowth.Reproducing D ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
          K K ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
            K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
          ¬Concise.FieldModel.SectionBalance.Replies 𝟙 ∧
            ∃ A B,
              Concise.FieldModel.SectionLimit.JointTail A B ∧
                (Concise.FieldModel.SectionLimit.JointTail (fun n => A n * A n) fun x_1 => -𝟙) ∧
                  (∀ (a : D), ¬Concise.FieldModel.SectionLimit.JointTail A fun x => a) ∧
                    (∀ (n : Nat) (v w : Concise.ClaudeModel.Pt D),
                        Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm (A n) v)
                              (Concise.ClaudeModel.sm (B n) w) =
                            Concise.FieldModel.compactPoint v w ∧
                          Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (A n) v)
                              (Concise.ClaudeModel.sm (B n) w) =
                            Concise.FieldModel.PhaseGrowth.negPoint v w) ∧
                      (∀ (i : Nat),
                          ∃ m,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m
                              (Concise.FieldModel.PhaseGrowth.negPoint
                                (Concise.ClaudeModel.sm (A i) Concise.ClaudeModel.pe)
                                (Concise.ClaudeModel.sm (A i) Concise.ClaudeModel.pe))) ∧
                        ∀ (m : Concise.ClaudeModel.Pt D),
                          ∃ r,
                            ∀ (i : Nat),
                              r ≤ i →
                                ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                                    K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m
                                    (Concise.FieldModel.PhaseGrowth.negPoint
                                      (Concise.ClaudeModel.sm (A i) Concise.ClaudeModel.pe)
                                      (Concise.ClaudeModel.sm (A i) Concise.ClaudeModel.pe))
```

Local dependencies include `Cone`, `JointTail`, `NearSq`, `Replies`, `add_separations`, `approach_return`, `approximation_without_phase`, `both_bounds`, `bound_quotient`, `bracket_near`, `cell_selection`, `changing_scale`, `choose_resolution`, `coeffs`, `col_live`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `eventual_gap`, `eventual_middle`, `exact_pole`, `exchange_line`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_square`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `middle_error`, `mixed_self`, `near_reply`, `near_swap`, `nested_step`, `next_slope`, `no_unit_near`, `norm_probe`, `paired_equal`, `paired_product`, `paired_tables`, `plane_separates`, `pole_at_mark`, `pole_ceiling`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `scalar_of_ray`, `scaled_slack`, `scaled_square`, `self_cube_one`, `skew_cells`, `skew_columns`, `skew_diagonal`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `split_tolerance`, `start_slopes`, `strict_improvement`, `sum_slack`, `tail_add`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_const_product`, `tail_cubic`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_replace`, `tail_unit`, `thermal_pole`, `transport_columns`, `two_cells`, `unit_iff_perp`, `unit_reply`, `upper_cone`, `visible_cap`, `visible_self`, `weighted_shift`, `zero_gap`.

### [amplify_phase](StreamModels.lean#L64)

Lean theorem · axioms `[]` · 140 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {p k : F} {v : Concise.ClaudeModel.Pt F},
  k * k = -𝟙 →
    Concise.FieldModel.SectionBalance.Cone p →
      (Concise.FieldModel.compactPoint v v).fst * (p * p) = 𝟙 →
        ∃ a, a† = -a ∧ a * a† = (Concise.FieldModel.compactPoint v v).fst
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `diag_order`.

### [descent_without_pole_continuity](StreamModels.lean#L80)

Lean theorem · axioms `[]` · 5,435 declarations in closure.

```lean
let D := Concise.FieldModel.Euclid.Complex;
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
∃ A B a,
  Concise.FieldModel.SectionLimit.JointTail A B ∧
    (Concise.FieldModel.SectionLimit.JointTail A fun x => a) ∧
      a * a = -𝟙 ∧
        Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe)
              (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe) =
            Concise.ClaudeModel.po ∧
          (∀ (n : Nat),
              Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm (A n) Concise.ClaudeModel.pe)
                  (Concise.ClaudeModel.sm (B n) Concise.ClaudeModel.pe) =
                Concise.ClaudeModel.po) ∧
            (¬Concise.FieldModel.SectionLimit.JointTail
                  (fun n =>
                    (Concise.FieldModel.PhaseGrowth.negPoint
                        (Concise.ClaudeModel.sm (A n) Concise.ClaudeModel.pe)
                        (Concise.ClaudeModel.sm (A n) Concise.ClaudeModel.pe)).fst)
                  fun n =>
                  (Concise.FieldModel.PhaseGrowth.negPoint
                      (Concise.ClaudeModel.sm (A n) Concise.ClaudeModel.pe)
                      (Concise.ClaudeModel.sm (A n) Concise.ClaudeModel.pe)).fst) ∧
              ∀ (m : Concise.ClaudeModel.Pt D),
                ∃ r,
                  ∀ (i : Nat),
                    r ≤ i →
                      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m
                          (Concise.FieldModel.PhaseGrowth.negPoint
                            (Concise.ClaudeModel.sm (A i) Concise.ClaudeModel.pe)
                            (Concise.ClaudeModel.sm (A i) Concise.ClaudeModel.pe))
```

Local dependencies include `Between`, `Cone`, `JointTail`, `NearSq`, `Replies`, `add_separations`, `all_columns`, `amplify_phase`, `both_bounds`, `bound_quotient`, `bracket_near`, `cell_selection`, `changing_scale`, `chart_meet`, `choose_resolution`, `coeffs`, `col_live`, `column_accuracy`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `eigen_perp`, `enclosed_error`, `error_rate`, `euclid_normal`, `eventual_gap`, `exact_pole`, `exchange_line`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_nontrivial`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `meeting_root`, `meeting_unique`, `mixed_self`, `near_swap`, `nested_step`, `next_slope`, `no_unit_near`, `norm_tail_closed`, `paired_equal`, `paired_tables`, `phase_descends`, `plane_separates`, `pole_at_mark`, `pole_ceiling`, `pole_escape`, `pole_iff_square`, `pole_selects`, `pole_zero_tail`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `root_enclosed`, `scalar_of_ray`, `scaled_slack`, `scaled_square`, `self_cube_one`, `skew_cells`, `skew_columns`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `split_tolerance`, `start_slopes`, `strict_columns`, `strict_mean_step`, `strict_skew`, `sum_slack`, `tail_add`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const`, `tail_const_product`, `tail_cubic`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_neg`, `tail_positive`, `tail_replace`, `tail_star`, `tail_unit`, `thermal_pole`, `two_cells`, `unique_normalizer`, `unit_iff_perp`, `unit_reply`, `upper_cone`, `visible_cap`, `visible_self`, `weighted_shift`, `zero_gap`.


## GlueNative

### [crossed_links](GlueNative.lean#L20)

Lean theorem · axioms `[]` · 2,638 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y a : X), K x y a ↔ K (d x) (h y) a) →
      ∀ (x y : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K x y ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K (d x) (h y)
```

Local dependencies include `compact_link`.

### [unseparated_rows](GlueNative.lean#L27)

Lean theorem · axioms `[]` · 668 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬x ≠ y →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        x y
```

### [route_pin](GlueNative.lean#L52)

Lean theorem · axioms `[]` · 2,821 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o z u : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K x y ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K (d x) (h y)) →
      ¬Concise.NativeIncidencePlane.Origin
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            z →
        (∀ (y : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K z y →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K u (h y)) →
          Concise.NativeIncidenceDiagram.LocalBook.SameRow
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            (d z) u
```

Local dependencies include `unseparated_rows`.

### [live_middle](GlueNative.lean#L75)

Lean theorem · axioms `[]` · 2,850 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o z u : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y a : X), K x y a ↔ K (d x) (h y) a) →
      ¬Concise.NativeIncidencePlane.Origin
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            z →
        (∀ (x : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K x z →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K (d x) u) →
          (∀ (y : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K z y →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K u (h y)) →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                (d z) u ∧
              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                (h z) u
```

Local dependencies include `compact_link`, `crossed_links`, `route_pin`, `unseparated_rows`.

### [axes_pin_origin](GlueNative.lean#L89)

Lean theorem · axioms `[]` · 2,639 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y a : X), K x y a ↔ K (d x) (h y) a) →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e a ∨
              Concise.NativeIncidencePlane.Radial
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                f a →
            ∃ x,
              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                a (d x)) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e a ∨
                Concise.NativeIncidencePlane.Radial
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  f a →
              ∃ x,
                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  a (h x)) →
          d o = o ∧ h o = o
```

Local dependencies include `compact_link`, `crossed_links`.

### [middle_iff_row](GlueNative.lean#L111)

Lean theorem · axioms `[]` · 2,851 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y a : X), K x y a ↔ K (d x) (h y) a) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          (d o) (h o) →
        ∀ (z : X),
          (∃ u,
              (∀ (x : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K x z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K (d x) u) ∧
                ∀ (y : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K z y ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K u (h y)) ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              (d z) (h z)
```

Local dependencies include `compact_link`, `crossed_links`, `live_middle`, `route_pin`, `unseparated_rows`.

### [middle_iff_return](GlueNative.lean#L128)

Lean theorem · axioms `[]` · 2,852 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y a : X), K x y a ↔ K (d x) (h y) a) →
      ((Concise.NativeIncidenceDiagram.LocalBook.SameRow
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            (d o) (h o) ∧
          ∃ t,
            ∀ (z : X),
              (∀ (x : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K x z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K (d x) (t z)) ∧
                ∀ (y : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K z y ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K (t z) (h y)) ↔
        (∀ (x y a : X), K x y a ↔ K (d x) (d y) a) ∧ ∀ (x y a : X), K x y a ↔ K (h x) (h y) a)
```

Local dependencies include `compact_link`, `crossed_links`, `live_middle`, `middle_iff_row`, `route_pin`, `unseparated_rows`.

### [middle_from_axes](GlueNative.lean#L149)

Lean theorem · axioms `[]` · 2,852 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o z u : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y a : X), K x y a ↔ K (d x) (h y) a) →
      (∀ (a : X),
          Concise.NativeIncidencePlane.Radial
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e a ∨
              Concise.NativeIncidencePlane.Radial
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                f a →
            ∃ x,
              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                a (d x)) →
        (∀ (a : X),
            Concise.NativeIncidencePlane.Radial
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e a ∨
                Concise.NativeIncidencePlane.Radial
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  f a →
              ∃ x,
                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  a (h x)) →
          (∀ (x : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K x z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K (d x) u) →
            (∀ (y : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K z y →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K u (h y)) →
              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                (d z) (h z)
```

Local dependencies include `axes_pin_origin`, `compact_link`, `crossed_links`, `live_middle`, `route_pin`, `unseparated_rows`.


## GlueHistory

### [two_link_pin](GlueHistory.lean#L18)

Lean theorem · axioms `[]` · 673 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b z u : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K x y ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K (d x) (h y)) →
      a ≠ b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K z a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K z b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K u (h a) →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K u (h b) →
                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  (d z) u
```

Local dependencies include `unseparated_rows`.

### [fork_rows](GlueHistory.lean#L37)

Lean theorem · axioms `[]` · 2,850 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y c : X), K x y c ↔ K (d x) (h y) c) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          (d o) (h o) →
        ∀ (z : X),
          (∀ (a b : X),
              a ≠ b →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K z a →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K z b →
                    ∃ u,
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K (d a) u ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K u (h a)) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K (d b) u ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K u (h b)) ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              (d z) (h z)
```

Local dependencies include `compact_link`, `crossed_links`, `two_link_pin`, `unseparated_rows`.

### [batch_middle](GlueHistory.lean#L67)

Lean theorem · axioms `[]` · 2,857 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y c : X), K x y c ↔ K (d x) (h y) c) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          (d o) (h o) →
        ∀ (z : X),
          (∀ (S : X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                  S →
                S z →
                  ∃ u,
                    ∀ (x : X),
                      S x →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K z x →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K (d x) u ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K u (h x)) ↔
            Concise.NativeIncidenceDiagram.LocalBook.SameRow
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              (d z) (h z)
```

Local dependencies include `compact_link`, `crossed_links`, `fork_rows`, `live_middle`, `middle_iff_row`, `route_pin`, `two_link_pin`, `unseparated_rows`.

### [batch_return](GlueHistory.lean#L85)

Lean theorem · axioms `[]` · 2,859 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y c : X), K x y c ↔ K (d x) (h y) c) →
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          (d o) (h o) →
        ((∀ (S : X → Prop),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
                S →
              ∀ (z : X),
                S z →
                  ∃ u,
                    ∀ (x : X),
                      S x →
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K z x →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K (d x) u ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K u (h x)) ↔
          (∀ (x y c : X), K x y c ↔ K (d x) (d y) c) ∧ ∀ (x y c : X), K x y c ↔ K (h x) (h y) c)
```

Local dependencies include `batch_middle`, `compact_link`, `crossed_links`, `fork_rows`, `live_middle`, `middle_iff_return`, `middle_iff_row`, `route_pin`, `two_link_pin`, `unseparated_rows`.

### [batch_visible](GlueHistory.lean#L104)

Lean theorem · axioms `[]` · 3,513 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K →
      ∀ {S : X → Prop},
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Batch
            S →
          ∃ n m,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                K n m ∧
              ∀ (x : X),
                S x →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                    K e f m x
```

### [visible_middle](GlueHistory.lean#L117)

Lean theorem · axioms `[]` · 3,717 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {d h : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K →
      (∀ (x y c : X), K x y c ↔ K (d x) (h y) c) →
        Concise.NativeIncidenceDiagram.LocalBook.SameRow
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            (d o) (h o) →
          ((∀ (n : Nat) (m : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                  K n m →
                ∀ (z : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                      K e f m z →
                    ∃ u,
                      ∀ (x : X),
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                            K e f m x →
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K z x →
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                K (d x) u ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                K u (h x)) ↔
            (∀ (x y c : X), K x y c ↔ K (d x) (d y) c) ∧ ∀ (x y c : X), K x y c ↔ K (h x) (h y) c)
```

Local dependencies include `batch_middle`, `batch_return`, `batch_visible`, `compact_link`, `crossed_links`, `fork_rows`, `live_middle`, `middle_iff_return`, `middle_iff_row`, `route_pin`, `two_link_pin`, `unseparated_rows`.


## GlueAverage

### [route](GlueAverage.lean#L13)

Lean def · axioms `[]` · 44 declarations in closure.

```lean
{F : Type} →
  [Concise.ClaudeModel.Fld F] →
    ((Concise.ClaudeModel.Pt F → F) → F) →
      (Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F) →
        (Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F) →
          Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → F
```

### [route_positive](GlueAverage.lean#L16)

Lean theorem · axioms `[]` · 39 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    ∀ (d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
      Concise.ClaudeModel.Design.Positive fun f => A fun z => f (d z)
```

### [route_formula](GlueAverage.lean#L24)

Lean theorem · axioms `[]` · 101 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (a b : F) (x y : Concise.ClaudeModel.Pt F),
        Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a) (Concise.ClaudeModel.sm b) x y =
          Concise.ClaudeModel.cu (𝟙 + a† * b * Concise.ClaudeModel.h x y)
```

Local dependencies include `route`.

### [route_reproduces](GlueAverage.lean#L39)

Lean theorem · axioms `[]` · 128 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (a b : F),
        (∀ (x y : Concise.ClaudeModel.Pt F),
            Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a) (Concise.ClaudeModel.sm b) x y =
              (Concise.FieldModel.compactPoint x y).fst) ↔
          a† * b = 𝟙
```

Local dependencies include `route`, `route_formula`.

### [route_single_iff](GlueAverage.lean#L60)

Lean theorem · axioms `[]` · 134 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      ∀ (a : F),
        (Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint fun f =>
            A fun z => f (Concise.ClaudeModel.sm a z)) ↔
          a† * a = 𝟙
```

Local dependencies include `route`, `route_formula`, `route_reproduces`.


## GlueCubic

### [twin_gap](GlueCubic.lean#L21)

Lean theorem · axioms `[]` · 132 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s : F},
  Concise.FieldModel.SectionBalance.Cone r →
    Concise.FieldModel.SectionBalance.Cone s →
      r * s = 𝟙 →
        Concise.FieldModel.SectionBalance.Cone (r + s + -Concise.ClaudeModel.two) ∧
          (r + s + -Concise.ClaudeModel.two = 𝟘 ↔ r = 𝟙)
```

Local dependencies include `Cone`, `cone_fixed`, `cone_prod`, `cone_sq`.

### [twin_trace](GlueCubic.lean#L40)

Lean theorem · axioms `[]` · 99 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s : F},
  r * s = 𝟙 →
    Concise.ClaudeModel.cu (𝟙 + r) + Concise.ClaudeModel.cu (𝟙 + s) =
      (Concise.ClaudeModel.two + (r + s)) * (Concise.ClaudeModel.two + (r + s)) * (r + s + -𝟙)
```

### [twin_zero](GlueCubic.lean#L55)

Lean theorem · axioms `[]` · 148 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s : F},
  Concise.FieldModel.SectionBalance.Cone r →
    Concise.FieldModel.SectionBalance.Cone s →
      r * s = 𝟙 → (Concise.ClaudeModel.cu (𝟙 + -r) + Concise.ClaudeModel.cu (𝟙 + -s) = 𝟘 ↔ r = 𝟙)
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `twin_gap`, `twin_trace`.

### [twin_excess_eq](GlueCubic.lean#L72)

Lean theorem · axioms `[]` · 102 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s : F},
  r * s = 𝟙 →
    Concise.ClaudeModel.cu (𝟙 + r) + Concise.ClaudeModel.cu (𝟙 + s) +
        -(Concise.ClaudeModel.cu Concise.ClaudeModel.two + Concise.ClaudeModel.cu Concise.ClaudeModel.two) =
      (r + s + -Concise.ClaudeModel.two) *
        (Concise.ClaudeModel.two * Concise.ClaudeModel.two +
          (Concise.ClaudeModel.two + (r + s) +
            (Concise.ClaudeModel.two + (r + s)) * (Concise.ClaudeModel.two + (r + s))))
```

Local dependencies include `twin_trace`.

### [twin_excess](GlueCubic.lean#L79)

Lean theorem · axioms `[]` · 143 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s : F},
  Concise.FieldModel.SectionBalance.Cone r →
    Concise.FieldModel.SectionBalance.Cone s →
      r * s = 𝟙 →
        Concise.FieldModel.SectionBalance.Cone
          (Concise.ClaudeModel.cu (𝟙 + r) + Concise.ClaudeModel.cu (𝟙 + s) +
            -(Concise.ClaudeModel.cu Concise.ClaudeModel.two +
                Concise.ClaudeModel.cu Concise.ClaudeModel.two))
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `twin_excess_eq`, `twin_gap`, `twin_trace`.

### [twin_mass](GlueCubic.lean#L86)

Lean theorem · axioms `[]` · 151 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r s : F},
  Concise.FieldModel.SectionBalance.Cone r →
    Concise.FieldModel.SectionBalance.Cone s →
      r * s = 𝟙 →
        (Concise.ClaudeModel.cu (𝟙 + r) + Concise.ClaudeModel.cu (𝟙 + s) =
            Concise.ClaudeModel.cu Concise.ClaudeModel.two + Concise.ClaudeModel.cu Concise.ClaudeModel.two ↔
          r = 𝟙)
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `twin_excess_eq`, `twin_gap`, `twin_trace`.


## GlueMoment

### [cross_reverse](GlueMoment.lean#L13)

Lean theorem · axioms `[]` · 45 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F}, a† * b = 𝟙 → b† * a = 𝟙
```

### [crossed_norms](GlueMoment.lean#L18)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† * b = 𝟙 →
    Concise.FieldModel.SectionBalance.Cone (a† * a) ∧
      Concise.FieldModel.SectionBalance.Cone (b† * b) ∧ a† * a * (b† * b) = 𝟙
```

Local dependencies include `Cone`, `cross_reverse`.

### [crossed_unit](GlueMoment.lean#L25)

Lean theorem · axioms `[]` · 89 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F}, a† * b = 𝟙 → (a† * a = 𝟙 ↔ a = b)
```

### [route_reverse](GlueMoment.lean#L30)

Lean theorem · axioms `[]` · 132 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F} {a b : F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      (∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a) (Concise.ClaudeModel.sm b) x y =
            (Concise.FieldModel.compactPoint x y).fst) →
        ∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b) (Concise.ClaudeModel.sm a) x y =
            (Concise.FieldModel.compactPoint x y).fst
```

Local dependencies include `cross_reverse`, `route`, `route_formula`, `route_reproduces`.

### [route_excess](GlueMoment.lean#L37)

Lean theorem · axioms `[]` · 165 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F} {a b : F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      a† * b = 𝟙 →
        Concise.FieldModel.SectionBalance.Cone
          (Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a) (Concise.ClaudeModel.sm a)
                Concise.ClaudeModel.pe Concise.ClaudeModel.pe +
              Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b) (Concise.ClaudeModel.sm b)
                Concise.ClaudeModel.pe Concise.ClaudeModel.pe +
            -(Concise.ClaudeModel.cu Concise.ClaudeModel.two +
                Concise.ClaudeModel.cu Concise.ClaudeModel.two))
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `cross_reverse`, `crossed_norms`, `route`, `route_formula`, `twin_excess`, `twin_excess_eq`, `twin_gap`, `twin_trace`.

### [route_mass](GlueMoment.lean#L44)

Lean theorem · axioms `[]` · 174 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F} {a b : F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      a† * b = 𝟙 →
        (Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a) (Concise.ClaudeModel.sm a)
                Concise.ClaudeModel.pe Concise.ClaudeModel.pe +
              Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b) (Concise.ClaudeModel.sm b)
                Concise.ClaudeModel.pe Concise.ClaudeModel.pe =
            Concise.ClaudeModel.cu Concise.ClaudeModel.two + Concise.ClaudeModel.cu Concise.ClaudeModel.two ↔
          a = b)
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `route`, `route_formula`, `twin_excess_eq`, `twin_gap`, `twin_mass`, `twin_trace`.

### [route_zero](GlueMoment.lean#L53)

Lean theorem · axioms `[]` · 171 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {A : (Concise.ClaudeModel.Pt F → F) → F} {a b : F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      a† * b = 𝟙 →
        (Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a) (Concise.ClaudeModel.sm a)
                Concise.ClaudeModel.pe (Concise.ClaudeModel.sm (-𝟙) Concise.ClaudeModel.pe) +
              Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b) (Concise.ClaudeModel.sm b)
                Concise.ClaudeModel.pe (Concise.ClaudeModel.sm (-𝟙) Concise.ClaudeModel.pe) =
            𝟘 ↔
          a = b)
```

Local dependencies include `Cone`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `route`, `route_formula`, `twin_gap`, `twin_trace`, `twin_zero`.


## GlueLocal

### [zero_cell](GlueLocal.lean#L20)

Lean theorem · axioms `[]` · 122 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (X Y : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po ↔ Concise.ClaudeModel.Q X Y
```

### [scalar_on_live](GlueLocal.lean#L32)

Lean theorem · axioms `[]` · 101 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po → Concise.ClaudeModel.sm a X = Concise.ClaudeModel.sm b X → a = b
```

### [self_probe](GlueLocal.lean#L40)

Lean theorem · axioms `[]` · 124 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po →
    ((Concise.ClaudeModel.CycleForms.compact U (Concise.ClaudeModel.CycleForms.boost X (𝟘, X))).snd =
        (Concise.ClaudeModel.CycleForms.boost X (Concise.ClaudeModel.CycleForms.compact U (𝟘, X))).snd ↔
      ∃ a, a† = -a ∧ U = Concise.ClaudeModel.sm a X)
```

Local dependencies include `scalar_on_live`.

### [adjacent_scales](GlueLocal.lean#L66)

Lean theorem · axioms `[]` · 100 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X Y : Concise.ClaudeModel.Pt F},
  Concise.ClaudeModel.Q X Y →
    (Concise.ClaudeModel.Q (Concise.ClaudeModel.sm a X) (Concise.ClaudeModel.sm b Y) ↔ a * b† = 𝟙)
```

### [skew_edge](GlueLocal.lean#L72)

Lean theorem · axioms `[]` · 105 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X Y : Concise.ClaudeModel.Pt F},
  Concise.ClaudeModel.Q X Y →
    b† = -b → (Concise.ClaudeModel.Q (Concise.ClaudeModel.sm a X) (Concise.ClaudeModel.sm b Y) ↔ a * b = -𝟙)
```

Local dependencies include `adjacent_scales`.

### [mixed_single_edge](GlueLocal.lean#L78)

Lean theorem · axioms `[]` · 134 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y U V : Concise.ClaudeModel.Pt F},
  Concise.ClaudeModel.Q X Y →
    Concise.ClaudeModel.Q U V →
      (Concise.ClaudeModel.CycleForms.compact U (Concise.ClaudeModel.CycleForms.boost Y (𝟘, X))).snd =
          (Concise.ClaudeModel.CycleForms.boost X (Concise.ClaudeModel.CycleForms.compact V (𝟘, X))).snd →
        have a := Concise.ClaudeModel.h X V;
        U = Concise.ClaudeModel.sm a X ∧ a * a = -𝟙 ∧ a† = -a
```


## GlueSigned

### [negative_cell](GlueSigned.lean#L20)

Lean theorem · axioms `[]` · 130 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (X Y : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.PhaseGrowth.negPoint X Y = Concise.ClaudeModel.po ↔ Concise.ClaudeModel.h X Y = 𝟙
```

Local dependencies include `negative_zero`.

### [mirror_cube](GlueSigned.lean#L33)

Lean theorem · axioms `[]` · 143 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (x : F),
  (Concise.ClaudeModel.cu (𝟙 + x))† = Concise.ClaudeModel.cu (𝟙 + -x) ↔ x† = -x
```

### [nested_pole](GlueSigned.lean#L54)

Lean theorem · axioms `[]` · 174 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (X Y : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.PhaseGrowth.negPoint (Concise.FieldModel.compactPoint X Y)
        (Concise.FieldModel.PhaseGrowth.negPoint X Y) =
      Concise.ClaudeModel.po ↔
    (Concise.ClaudeModel.h X Y)† = -Concise.ClaudeModel.h X Y
```

Local dependencies include `mirror_cube`, `negative_cell`, `negative_zero`.

### [pole_on_ray](GlueSigned.lean#L86)

Lean theorem · axioms `[]` · 180 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F} {X : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po →
    (Concise.FieldModel.PhaseGrowth.negPoint (Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm a X) X)
          (Concise.FieldModel.PhaseGrowth.negPoint (Concise.ClaudeModel.sm a X) X) =
        Concise.ClaudeModel.po ↔
      a† = -a)
```

Local dependencies include `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`.


## GluePropagation

### [overlap_scale](GluePropagation.lean#L22)

Lean theorem · axioms `[]` · 138 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X Y : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (Z : Concise.ClaudeModel.Pt F), Z ≠ Concise.ClaudeModel.po → ∃ W, M Z W) →
    (∀ (Z W : Concise.ClaudeModel.Pt F),
        Z ≠ Concise.ClaudeModel.po → M Z W → ∃ c, W = Concise.ClaudeModel.sm c Z) →
      (∀ (X Y U V : Concise.ClaudeModel.Pt F),
          M X U → M Y V → Concise.ClaudeModel.Q X Y → Concise.ClaudeModel.Q U V) →
        M X (Concise.ClaudeModel.sm a X) →
          M Y (Concise.ClaudeModel.sm b Y) → Concise.ClaudeModel.det X Y ≠ 𝟘 → a = b
```

Local dependencies include `adjacent_scales`.

### [radial_closure](GluePropagation.lean#L38)

Lean theorem · axioms `[]` · 153 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X : Concise.ClaudeModel.Pt F), X ≠ Concise.ClaudeModel.po → ∃ U, M X U) →
    (∀ (X U : Concise.ClaudeModel.Pt F),
        X ≠ Concise.ClaudeModel.po → M X U → ∃ c, U = Concise.ClaudeModel.sm c X) →
      (∀ (X Y U V : Concise.ClaudeModel.Pt F),
          M X U → M Y V → Concise.ClaudeModel.Q X Y → Concise.ClaudeModel.Q U V) →
        ∃ a,
          a * a† = 𝟙 ∧
            ∀ (X U : Concise.ClaudeModel.Pt F),
              X ≠ Concise.ClaudeModel.po → M X U → U = Concise.ClaudeModel.sm a X
```

Local dependencies include `adjacent_scales`, `overlap_scale`.

### [local_rigidity](GluePropagation.lean#L70)

Lean theorem · axioms `[]` · 188 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X : Concise.ClaudeModel.Pt F), X ≠ Concise.ClaudeModel.po → ∃ U, M X U) →
    (∀ (X U : Concise.ClaudeModel.Pt F),
        X ≠ Concise.ClaudeModel.po →
          M X U →
            (Concise.ClaudeModel.CycleForms.compact U (Concise.ClaudeModel.CycleForms.boost X (𝟘, X))).snd =
              (Concise.ClaudeModel.CycleForms.boost X
                  (Concise.ClaudeModel.CycleForms.compact U (𝟘, X))).snd) →
      (∀ (X Y U V : Concise.ClaudeModel.Pt F),
          M X U →
            M Y V →
              Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po →
                Concise.FieldModel.compactPoint U V = Concise.ClaudeModel.po) →
        ∃ a,
          a * a = -𝟙 ∧
            a† = -a ∧
              Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm a) ∧
                ∀ (X U : Concise.ClaudeModel.Pt F),
                  X ≠ Concise.ClaudeModel.po → M X U → U = Concise.ClaudeModel.sm a X
```

Local dependencies include `adjacent_scales`, `overlap_scale`, `radial_closure`, `scalar_on_live`, `self_probe`, `zero_cell`.


## GlueTriangle

### [compact_triangle](GlueTriangle.lean#L23)

Lean theorem · axioms `[]` · 140 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  ∃ X Y Z,
    Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po ∧
      Concise.FieldModel.compactPoint Y Z = Concise.ClaudeModel.po ∧
        Concise.FieldModel.compactPoint Z X = Concise.ClaudeModel.po
```

Local dependencies include `zero_cell`.

### [triangle_unit](GlueTriangle.lean#L30)

Lean theorem · axioms `[]` · 163 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y Z U V W : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po ∧
      Concise.FieldModel.compactPoint Y Z = Concise.ClaudeModel.po ∧
        Concise.FieldModel.compactPoint Z X = Concise.ClaudeModel.po →
    Concise.FieldModel.compactPoint U V = Concise.ClaudeModel.po ∧
        Concise.FieldModel.compactPoint V W = Concise.ClaudeModel.po ∧
          Concise.FieldModel.compactPoint W U = Concise.ClaudeModel.po →
      Concise.NativeIncidencePlane.Radial
          (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) X U →
        Concise.NativeIncidencePlane.Radial
            (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) Y V →
          Concise.NativeIncidencePlane.Radial
              (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) Z W →
            ∃ a,
              a * a† = 𝟙 ∧
                U = Concise.ClaudeModel.sm a X ∧
                  V = Concise.ClaudeModel.sm a Y ∧ W = Concise.ClaudeModel.sm a Z
```

Local dependencies include `adjacent_scales`, `match_1_1`, `zero_cell`.

### [triangle_rigidity](GlueTriangle.lean#L66)

Lean theorem · axioms `[]` · 216 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y Z U V W : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po ∧
      Concise.FieldModel.compactPoint Y Z = Concise.ClaudeModel.po ∧
        Concise.FieldModel.compactPoint Z X = Concise.ClaudeModel.po →
    Concise.FieldModel.compactPoint U V = Concise.ClaudeModel.po ∧
        Concise.FieldModel.compactPoint V W = Concise.ClaudeModel.po ∧
          Concise.FieldModel.compactPoint W U = Concise.ClaudeModel.po →
      Concise.NativeIncidencePlane.Radial
          (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) X U →
        Concise.NativeIncidencePlane.Radial
            (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) Y V →
          Concise.NativeIncidencePlane.Radial
              (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) Z W →
            Concise.FieldModel.PhaseGrowth.negPoint (Concise.FieldModel.compactPoint U X)
                  (Concise.FieldModel.PhaseGrowth.negPoint U X) =
                Concise.ClaudeModel.po →
              ∃ i,
                i * i = -𝟙 ∧
                  i† = -i ∧
                    U = Concise.ClaudeModel.sm i X ∧
                      V = Concise.ClaudeModel.sm i Y ∧
                        W = Concise.ClaudeModel.sm i Z ∧
                          Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm i)
```

Local dependencies include `adjacent_scales`, `match_1_1`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `triangle_unit`, `zero_cell`.


## GlueCandidate

### [Candidate](GlueCandidate.lean#L23)

Lean def · axioms `[]` · 14 declarations in closure.

```lean
{T : Type} → (T → T → T) → (T → T → T) → T → T → T → Prop
```

### [radial_cell](GlueCandidate.lean#L27)

Lean theorem · axioms `[]` · 131 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.NativeIncidencePlane.Radial
      (fun x y => Concise.FieldModel.compactPoint x y = Concise.ClaudeModel.po) X U ↔
    Concise.NativeIncidencePlane.Radial Concise.ClaudeModel.Q X U
```

Local dependencies include `match_1_1`, `match_1_3`, `zero_cell`.

### [sm_live](GlueCandidate.lean#L38)

Lean theorem · axioms `[]` · 102 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F} {X : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po → a ≠ 𝟘 → Concise.ClaudeModel.sm a X ≠ Concise.ClaudeModel.po
```

Local dependencies include `scalar_on_live`.

### [candidate_read](GlueCandidate.lean#L43)

Lean theorem · axioms `[]` · 202 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    X ≠ Concise.ClaudeModel.po ∧ ∃ a, a ≠ 𝟘 ∧ a† = -a ∧ U = Concise.ClaudeModel.sm a X
```

Local dependencies include `Candidate`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `sm_live`, `zero_cell`.

### [candidate_iff_self](GlueCandidate.lean#L54)

Lean theorem · axioms `[]` · 213 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po →
    U ≠ Concise.ClaudeModel.po →
      (Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
        (Concise.ClaudeModel.CycleForms.compact U (Concise.ClaudeModel.CycleForms.boost X (𝟘, X))).snd =
          (Concise.ClaudeModel.CycleForms.boost X (Concise.ClaudeModel.CycleForms.compact U (𝟘, X))).snd)
```

Local dependencies include `Candidate`, `candidate_read`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `self_probe`, `sm_live`, `zero_cell`.

### [skew_partner](GlueCandidate.lean#L63)

Lean theorem · axioms `[]` · 103 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F}, a ≠ 𝟘 → a† = -a → ∃ b, b ≠ 𝟘 ∧ b† = -b ∧ a * b = -𝟙
```

### [candidate_supply](GlueCandidate.lean#L74)

Lean theorem · axioms `[]` · 262 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.FieldModel.PhaseGrowth.Reproducing F →
    ∀ (X : Concise.ClaudeModel.Pt F),
      X ≠ Concise.ClaudeModel.po →
        ∃ U,
          Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U
```

Local dependencies include `Candidate`, `Cone`, `candidate_read`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_two`, `diag_live`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `norm_probe`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_diagonal`, `sm_live`, `zero_cell`.


## GlueSymmetry

### [reverse_pole](GlueSymmetry.lean#L22)

Lean theorem · axioms `[]` · 176 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.PhaseGrowth.negPoint (Concise.FieldModel.compactPoint U X)
        (Concise.FieldModel.PhaseGrowth.negPoint U X) =
      Concise.ClaudeModel.po →
    Concise.FieldModel.PhaseGrowth.negPoint (Concise.FieldModel.compactPoint X U)
        (Concise.FieldModel.PhaseGrowth.negPoint X U) =
      Concise.ClaudeModel.po
```

Local dependencies include `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`.

### [candidate_invariant](GlueSymmetry.lean#L30)

Lean theorem · axioms `[]` · 198 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {g : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F},
  (∀ (z : Concise.ClaudeModel.Pt F), ∃ w, g w = z) →
    ((∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint x y ∧
            Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) =
              Concise.FieldModel.PhaseGrowth.negPoint x y) ∨
        ∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint y x ∧
            Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) =
              Concise.FieldModel.PhaseGrowth.negPoint y x) →
      ∀ {X U : Concise.ClaudeModel.Pt F},
        Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U →
          Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po (g X) (g U)
```

Local dependencies include `Candidate`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `radial_cell`, `reverse_pole`, `zero_cell`.

### [conjugate_tables](GlueSymmetry.lean#L61)

Lean theorem · axioms `[]` · 111 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have g := fun x => (x.fst†, x.snd†);
  (∀ (z : F × F), ∃ w, g w = z) ∧
    ∀ (x y : Concise.ClaudeModel.Pt F),
      Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint y x ∧
        Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) = Concise.FieldModel.PhaseGrowth.negPoint y x
```

### [candidate_unstable](GlueSymmetry.lean#L77)

Lean theorem · axioms `[]` · 206 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Concise.ClaudeModel.pe U →
    ¬Concise.FieldModel.PhaseGrowth.StableAt Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.pe U
```

Local dependencies include `Candidate`, `candidate_read`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `sm_live`, `zero_cell`.


## GlueStep

### [Update](GlueStep.lean#L22)

Lean def · axioms `[]` · 15 declarations in closure.

```lean
{T : Type} → (T → T → T) → (T → T → T) → T → (T → T → Prop) → T → T → Prop
```

Local dependencies include `Candidate`.

### [edge_swap](GlueStep.lean#L25)

Lean theorem · axioms `[]` · 129 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po →
    Concise.FieldModel.compactPoint Y X = Concise.ClaudeModel.po
```

Local dependencies include `zero_cell`.

### [edge_live](GlueStep.lean#L28)

Lean theorem · axioms `[]` · 131 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po → X ≠ Concise.ClaudeModel.po
```

Local dependencies include `zero_cell`.

### [step_unique](GlueStep.lean#L31)

Lean theorem · axioms `[]` · 213 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po →
    Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U →
      ∃ V,
        Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Y V ∧
          Concise.FieldModel.compactPoint U V = Concise.ClaudeModel.po ∧
            ∀ (W : Concise.ClaudeModel.Pt F),
              Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
                  Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Y W →
                Concise.FieldModel.compactPoint U W = Concise.ClaudeModel.po → V = W
```

Local dependencies include `Candidate`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `zero_cell`.

### [greatest_step](GlueStep.lean#L45)

Lean theorem · axioms `[]` · 215 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (X U : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po
      (Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po)
      X U
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `zero_cell`.

### [fixed_from_forward](GlueStep.lean#L55)

Lean theorem · axioms `[]` · 216 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    ∀ (X U : Concise.ClaudeModel.Pt F),
      M X U ↔
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `zero_cell`.

### [force_next](GlueStep.lean#L69)

Lean theorem · axioms `[]` · 208 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X Y : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    M X (Concise.ClaudeModel.sm a X) →
      Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po →
        a * b = -𝟙 → M Y (Concise.ClaudeModel.sm b Y)
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `sm_live`, `zero_cell`.


## GlueOrbit

### [even_transfer](GlueOrbit.lean#L20)

Lean theorem · axioms `[]` · 211 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X Y : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    a * b = -𝟙 →
      Concise.ClaudeModel.det X Y ≠ 𝟘 → (M X (Concise.ClaudeModel.sm a X) ↔ M Y (Concise.ClaudeModel.sm a Y))
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_swap`, `force_next`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `sm_live`, `zero_cell`.

### [transfer_mark](GlueOrbit.lean#L30)

Lean theorem · axioms `[]` · 214 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    a * b = -𝟙 →
      X ≠ Concise.ClaudeModel.po →
        (M Concise.ClaudeModel.pe (Concise.ClaudeModel.sm a Concise.ClaudeModel.pe) ↔
          M X (Concise.ClaudeModel.sm a X))
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_swap`, `even_transfer`, `force_next`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `sm_live`, `zero_cell`.

### [orbit_pair](GlueOrbit.lean#L47)

Lean theorem · axioms `[]` · 220 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    M X U →
      ∃ a b,
        a ≠ 𝟘 ∧
          b ≠ 𝟘 ∧
            a† = -a ∧
              b† = -b ∧
                a * b = -𝟙 ∧
                  U = Concise.ClaudeModel.sm a X ∧
                    ∀ (Y : Concise.ClaudeModel.Pt F),
                      Y ≠ Concise.ClaudeModel.po →
                        M Y (Concise.ClaudeModel.sm a Y) ∧ M Y (Concise.ClaudeModel.sm b Y)
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `even_transfer`, `force_next`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `transfer_mark`, `zero_cell`.

### [pair_fixed](GlueOrbit.lean#L61)

Lean theorem · axioms `[]` · 218 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a ≠ 𝟘 →
    b ≠ 𝟘 →
      a† = -a →
        b† = -b →
          a * b = -𝟙 →
            have R := fun X U =>
              X ≠ Concise.ClaudeModel.po ∧ (U = Concise.ClaudeModel.sm a X ∨ U = Concise.ClaudeModel.sm b X);
            ∀ (X U : Concise.ClaudeModel.Pt F),
              R X U ↔
                Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
                  Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po R X U
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `fixed_from_forward`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `paired_tables`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `zero_cell`.


## GlueResolution

### [visible_cone](GlueResolution.lean#L23)

Lean theorem · axioms `[]` · 3,007 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y : Concise.ClaudeModel.Pt F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint)
      Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint X X) Y →
    Concise.FieldModel.SectionBalance.Cone
      ((Concise.FieldModel.compactPoint X X).fst + -(Concise.FieldModel.compactPoint Y Y).fst)
```

Local dependencies include `Cone`.

### [reflect_cube](GlueResolution.lean#L39)

Lean theorem · axioms `[]` · 118 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FieldModel.SectionBalance.Cone a →
    Concise.FieldModel.SectionBalance.Cone b →
      a ≠ 𝟘 →
        Concise.FieldModel.SectionBalance.Cone (Concise.ClaudeModel.cu a + -Concise.ClaudeModel.cu b) →
          Concise.FieldModel.SectionBalance.Cone (a + -b)
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_prod`, `cone_sq`, `cone_strict`.

### [visible_scale](GlueResolution.lean#L47)

Lean theorem · axioms `[]` · 3,022 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F} {X : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          Concise.FieldModel.compactPoint)
        Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint X X)
        (Concise.ClaudeModel.sm a X) →
      Concise.FieldModel.SectionBalance.Cone (𝟙 + -(a† * a))
```

Local dependencies include `Cone`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `reflect_cube`, `visible_cone`.

### [visible_twins](GlueResolution.lean#L59)

Lean theorem · axioms `[]` · 3,033 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po →
    a† * b = 𝟙 →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
            Concise.FieldModel.compactPoint)
          Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint X X)
          (Concise.ClaudeModel.sm a X) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
              Concise.FieldModel.compactPoint)
            Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint X X)
            (Concise.ClaudeModel.sm b X) →
          a = b
```

Local dependencies include `Cone`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `reflect_cube`, `twin_gap`, `visible_cone`, `visible_scale`.

### [one_resolution](GlueResolution.lean#L70)

Lean theorem · axioms `[]` · 3,096 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Z U : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    Z ≠ Concise.ClaudeModel.po →
      (∀ (W : Concise.ClaudeModel.Pt F),
          M Z W →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                Concise.FieldModel.compactPoint)
              Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint Z Z) W) →
        M X U →
          ∃ a,
            a * a = -𝟙 ∧
              a† = -a ∧
                U = Concise.ClaudeModel.sm a X ∧
                  Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm a) ∧
                    ∀ (Y : Concise.ClaudeModel.Pt F),
                      Y ≠ Concise.ClaudeModel.po → M Y (Concise.ClaudeModel.sm a Y)
```

Local dependencies include `Candidate`, `Cone`, `Update`, `adjacent_scales`, `candidate_read`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `force_next`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `reflect_cube`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `transfer_mark`, `twin_gap`, `visible_cone`, `visible_scale`, `visible_twins`, `zero_cell`.


## GlueReuse

### [Reuse](GlueReuse.lean#L24)

Lean def · axioms `[]` · 15 declarations in closure.

```lean
{T : Type} → (T → T → T) → (T → T → T) → T → (T → T → Prop) → T → T → Prop
```

Local dependencies include `Candidate`.

### [reuse_update](GlueReuse.lean#L28)

Lean theorem · axioms `[]` · 68 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    ∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U
```

Local dependencies include `Candidate`, `Reuse`, `Update`.

### [one_triangle](GlueReuse.lean#L39)

Lean theorem · axioms `[]` · 237 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y Z : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    Concise.FieldModel.compactPoint X Y = Concise.ClaudeModel.po ∧
        Concise.FieldModel.compactPoint Y Z = Concise.ClaudeModel.po ∧
          Concise.FieldModel.compactPoint Z X = Concise.ClaudeModel.po →
      (∀ (U : Concise.ClaudeModel.Pt F),
          M X U →
            ∃ V W,
              M Y V ∧
                M Z W ∧
                  Concise.FieldModel.compactPoint U V = Concise.ClaudeModel.po ∧
                    Concise.FieldModel.compactPoint V W = Concise.ClaudeModel.po ∧
                      Concise.FieldModel.compactPoint W U = Concise.ClaudeModel.po) →
        ∀ {P T : Concise.ClaudeModel.Pt F},
          M P T →
            ∃ a,
              a * a = -𝟙 ∧
                a† = -a ∧
                  T = Concise.ClaudeModel.sm a P ∧
                    Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm a) ∧
                      ∀ (D : Concise.ClaudeModel.Pt F),
                        D ≠ Concise.ClaudeModel.po → M D (Concise.ClaudeModel.sm a D)
```

Local dependencies include `Candidate`, `Update`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `even_transfer`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `zero_cell`.

### [reuse_turn](GlueReuse.lean#L56)

Lean theorem · axioms `[]` · 241 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    M X U →
      ∃ a,
        a * a = -𝟙 ∧
          a† = -a ∧
            U = Concise.ClaudeModel.sm a X ∧
              Concise.ClaudeModel.CycleForms.Compatible (Concise.ClaudeModel.sm a) ∧
                ∀ (Y : Concise.ClaudeModel.Pt F),
                  Y ≠ Concise.ClaudeModel.po → M Y (Concise.ClaudeModel.sm a Y)
```

Local dependencies include `Candidate`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `edge_live`, `edge_swap`, `even_transfer`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `zero_cell`.

### [copy_branch](GlueReuse.lean#L66)

Lean theorem · axioms `[]` · 212 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F} {X : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  X ≠ Concise.ClaudeModel.po →
    a† = -a →
      a * a = -𝟙 →
        (∀ (Y : Concise.ClaudeModel.Pt F), Y ≠ Concise.ClaudeModel.po → M Y (Concise.ClaudeModel.sm a Y)) →
          Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X (Concise.ClaudeModel.sm a X)
```

Local dependencies include `Candidate`, `Reuse`, `candidate_read`, `edge_live`, `edge_swap`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `scalar_on_live`, `sm_live`, `zero_cell`.


## GlueFixed

### [Recurrent](GlueFixed.lean#L22)

Lean def · axioms `[]` · 16 declarations in closure.

```lean
{T : Type} → (T → T → T) → (T → T → T) → T → T → T → Prop
```

Local dependencies include `Candidate`, `Reuse`.

### [reuse_fixed](GlueFixed.lean#L25)

Lean theorem · axioms `[]` · 219 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    ∀ (X U : Concise.ClaudeModel.Pt F),
      M X U ↔
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U
```

Local dependencies include `Candidate`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `edge_live`, `edge_swap`, `fixed_from_forward`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `zero_cell`.

### [turn_graph](GlueFixed.lean#L35)

Lean theorem · axioms `[]` · 222 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F},
  a† = -a →
    a * a = -𝟙 →
      have R := fun X U => X ≠ Concise.ClaudeModel.po ∧ U = Concise.ClaudeModel.sm a X;
      ∀ (X U : Concise.ClaudeModel.Pt F),
        R X U ↔
          Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po R X U
```

Local dependencies include `Candidate`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `copy_branch`, `edge_live`, `edge_swap`, `fixed_from_forward`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `pole_on_ray`, `radial_cell`, `reuse_fixed`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `zero_cell`.

### [recurrent_read](GlueFixed.lean#L43)

Lean theorem · axioms `[]` · 248 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    X ≠ Concise.ClaudeModel.po ∧ ∃ a, a * a = -𝟙 ∧ a† = -a ∧ U = Concise.ClaudeModel.sm a X
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [recurrent_diagonal](GlueFixed.lean#L55)

Lean theorem · axioms `[]` · 249 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ∧
      Concise.FieldModel.compactPoint U U = Concise.FieldModel.compactPoint X X
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [recurrent_fixed](GlueFixed.lean#L74)

Lean theorem · axioms `[]` · 249 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (X U : Concise.ClaudeModel.Pt F),
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po
      (Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po)
      X U
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [old_scale_iff](GlueFixed.lean#L84)

Lean theorem · axioms `[]` · 3,114 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {Z : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    Z ≠ Concise.ClaudeModel.po →
      ((∀ (W : Concise.ClaudeModel.Pt F),
          M Z W →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                Concise.FieldModel.compactPoint)
              Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint Z Z) W) ↔
        ∀ (X U : Concise.ClaudeModel.Pt F),
          M X U →
            Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U)
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `zero_cell`.


## GlueStanding

### [all_history](GlueStanding.lean#L22)

Lean theorem · axioms `[]` · 3,649 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    (∀ (m : Concise.ClaudeModel.Pt F),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
            K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m X ↔
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
            K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m U) ∧
      ∀ (S : Concise.ClaudeModel.Pt F → Prop),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Fixed
            K S →
          (S X ↔ S U)
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [old_resolution](GlueStanding.lean#L38)

Lean theorem · axioms `[]` · 3,006 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
      K 1 Concise.ClaudeModel.pe ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
        K 2 (Concise.FieldModel.compactPoint Concise.ClaudeModel.pe Concise.ClaudeModel.pe) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
        K Concise.ClaudeModel.pe Concise.ClaudeModel.pf
        (Concise.FieldModel.compactPoint Concise.ClaudeModel.pe Concise.ClaudeModel.pe) Concise.ClaudeModel.pe
```

Local dependencies include `visible_self`.

### [stage_two_iff](GlueStanding.lean#L50)

Lean theorem · axioms `[]` · 3,680 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    (∀ (m : Concise.ClaudeModel.Pt F),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
            K 2 m →
          ∀ (X U : Concise.ClaudeModel.Pt F),
            M X U →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                  K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m X →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                  K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m U) ↔
      ∀ (X U : Concise.ClaudeModel.Pt F),
        M X U →
          Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `all_history`, `candidate_read`, `compact_triangle`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `old_resolution`, `old_scale_iff`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `zero_cell`.

### [old_comparisons_iff](GlueStanding.lean#L63)

Lean theorem · axioms `[]` · 3,681 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F]
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    have K :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint;
    (∀ (m X U : Concise.ClaudeModel.Pt F),
        M X U →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m X →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m U) ↔
      ∀ (X U : Concise.ClaudeModel.Pt F),
        M X U →
          Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `all_history`, `candidate_read`, `compact_triangle`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `old_resolution`, `old_scale_iff`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `stage_two_iff`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `zero_cell`.


## GlueUniqueness

### [recurrent_invariant](GlueUniqueness.lean#L21)

Lean theorem · axioms `[]` · 256 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  (g : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  (∀ (Z : Concise.ClaudeModel.Pt F), ∃ W, g W = Z) →
    ((∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint x y ∧
            Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) =
              Concise.FieldModel.PhaseGrowth.negPoint x y) ∨
        ∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint y x ∧
            Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) =
              Concise.FieldModel.PhaseGrowth.negPoint y x) →
      Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U →
        Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po (g X) (g U)
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_invariant`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `reverse_pole`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [opposite_branch](GlueUniqueness.lean#L34)

Lean theorem · axioms `[]` · 108 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F},
  a† = -a → a * a = -𝟙 → (-a)† = - -a ∧ -a * -a = -𝟙 ∧ a ≠ -a
```

### [two_orientations](GlueUniqueness.lean#L43)

Lean theorem · axioms `[]` · 253 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F} {X : Concise.ClaudeModel.Pt F},
  a * a = -𝟙 →
    X ≠ Concise.ClaudeModel.po →
      Concise.ClaudeModel.sm a X ≠ Concise.ClaudeModel.sm (-a) X ∧
        ∀ (U : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
            U = Concise.ClaudeModel.sm a X ∨ U = Concise.ClaudeModel.sm (-a) X
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `opposite_branch`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [reversed_unique](GlueUniqueness.lean#L62)

Lean theorem · axioms `[]` · 255 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    (∀ (U : Concise.ClaudeModel.Pt F),
        M Concise.ClaudeModel.pe U → M Concise.ClaudeModel.pe (U.fst†, U.snd†)) →
      M X U →
        ∀ (Y V : Concise.ClaudeModel.Pt F),
          M Y V ↔
            Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Y V
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `opposite_branch`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_orientations`, `zero_cell`.

### [invariant_unique](GlueUniqueness.lean#L80)

Lean theorem · axioms `[]` · 257 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    (∀ (g : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
        (∀ (Z : Concise.ClaudeModel.Pt F), ∃ W, g W = Z) →
          ((∀ (x y : Concise.ClaudeModel.Pt F),
                Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint x y ∧
                  Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) =
                    Concise.FieldModel.PhaseGrowth.negPoint x y) ∨
              ∀ (x y : Concise.ClaudeModel.Pt F),
                Concise.FieldModel.compactPoint (g x) (g y) = Concise.FieldModel.compactPoint y x ∧
                  Concise.FieldModel.PhaseGrowth.negPoint (g x) (g y) =
                    Concise.FieldModel.PhaseGrowth.negPoint y x) →
            ∀ (x u : Concise.ClaudeModel.Pt F), M x u → M (g x) (g u)) →
      M X U →
        ∀ (Y V : Concise.ClaudeModel.Pt F),
          M Y V ↔
            Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Y V
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `conjugate_tables`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `opposite_branch`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `reversed_unique`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_orientations`, `zero_cell`.


## GlueReturn

### [full_transport](GlueReturn.lean#L24)

Lean theorem · axioms `[]` · 246 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    M X U →
      ∃ d,
        d X = U ∧
          (∀ (Y : Concise.ClaudeModel.Pt F), Y ≠ Concise.ClaudeModel.po → M Y (d Y)) ∧
            (∀ (Y : Concise.ClaudeModel.Pt F), ∃ Z, d Z = Y) ∧
              (∀ (Y : Concise.ClaudeModel.Pt F), d (d Y) = Concise.ClaudeModel.sm (-𝟙) Y) ∧
                (∀ (Y Z : Concise.ClaudeModel.Pt F),
                    Concise.FieldModel.compactPoint (d Y) (d Z) = Concise.FieldModel.compactPoint Y Z ∧
                      Concise.FieldModel.PhaseGrowth.negPoint (d Y) (d Z) =
                        Concise.FieldModel.PhaseGrowth.negPoint Y Z) ∧
                  (∀ (v w : Concise.ClaudeModel.Pt F) (z : Concise.ClaudeModel.P3 F),
                      Concise.ClaudeModel.CycleForms.compact (d v)
                          (Concise.ClaudeModel.CycleForms.boost w z) =
                        Concise.ClaudeModel.CycleForms.boost v
                          (Concise.ClaudeModel.CycleForms.compact (d w) z)) ∧
                    (∀ (v w : Concise.ClaudeModel.Pt F) (z : Concise.ClaudeModel.P3 F),
                        Concise.ClaudeModel.CycleForms.compact (d v)
                            (Concise.ClaudeModel.CycleForms.compact (d w) z) =
                          Concise.ClaudeModel.CycleForms.act (-𝟙)
                            (Concise.ClaudeModel.CycleForms.boost v
                              (Concise.ClaudeModel.CycleForms.boost w z))) ∧
                      ∃ J,
                        (∀ (z : Concise.ClaudeModel.P3 F),
                            J (J z) = Concise.ClaudeModel.CycleForms.act (-𝟙) z) ∧
                          (∀ (v : Concise.ClaudeModel.Pt F) (z : Concise.ClaudeModel.P3 F),
                              J (Concise.ClaudeModel.CycleForms.boost v z) =
                                Concise.ClaudeModel.CycleForms.boost v (J z)) ∧
                            (∀ (v : Concise.ClaudeModel.Pt F) (z : Concise.ClaudeModel.P3 F),
                                Concise.ClaudeModel.CycleForms.compact (d v) z =
                                  J (Concise.ClaudeModel.CycleForms.boost v z)) ∧
                              ∀ (z w : Concise.ClaudeModel.P3 F),
                                Concise.ClaudeModel.hh (J z) w = -Concise.ClaudeModel.hh z (J w)
```

Local dependencies include `Candidate`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `edge_live`, `edge_swap`, `even_transfer`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_tables`, `pole_on_ray`, `radial_cell`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `zero_cell`.

### [recurrent_iff_reply](GlueReturn.lean#L43)

Lean theorem · axioms `[]` · 3,464 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ X U,
      Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U) ↔
    Concise.FieldModel.SectionBalance.Replies 𝟙
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Replies`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `cell_selection`, `compact_triangle`, `cone_diff`, `cone_zero`, `copy_branch`, `cubic_grid`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `edge_live`, `edge_swap`, `eigen_perp`, `even_transfer`, `exchange_line`, `fixed_from_forward`, `force_next`, `gap_iff`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `mixed_self`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_of_ray`, `scalar_on_live`, `self_cube_one`, `skew_cells`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_cells`, `unit_iff_perp`, `unit_reply`, `zero_cell`.

### [recurrent_iff_thermal](GlueReturn.lean#L53)

Lean theorem · axioms `[]` · 3,116 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ X U,
      Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U) ↔
    ∃ M,
      (∃ X U, M X U) ∧
        (∀ (X U : Concise.ClaudeModel.Pt F),
            M X U ↔
              Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
                Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) ∧
          ∃ Z,
            Z ≠ Concise.ClaudeModel.po ∧
              ∀ (W : Concise.ClaudeModel.Pt F),
                M Z W →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                      Concise.FieldModel.compactPoint)
                    Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint Z Z) W
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `old_scale_iff`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_fixed`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `zero_cell`.

### [restricted_fixed_iff](GlueReturn.lean#L71)

Lean theorem · axioms `[]` · 3,115 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {Z : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (X U : Concise.ClaudeModel.Pt F),
      M X U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
    Z ≠ Concise.ClaudeModel.po →
      ((∀ (X U : Concise.ClaudeModel.Pt F),
          M X U ↔
            Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) ↔
        ∀ (W : Concise.ClaudeModel.Pt F),
          M Z W → Concise.FieldModel.compactPoint W W = Concise.FieldModel.compactPoint Z Z)
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_complement`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `old_scale_iff`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `zero_cell`.


## GlueBranches

### [contraction_test](GlueBranches.lean#L26)

Lean theorem · axioms `[]` · 278 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F}
  {A : (Concise.ClaudeModel.Pt F → F) → F},
  Concise.ClaudeModel.Design.Positive A →
    Concise.ClaudeModel.Design.AverageLaw Concise.FieldModel.compactPoint A →
      Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U →
        ∃ a b,
          U = Concise.ClaudeModel.sm a X ∧
            a† = -a ∧
              b† = -b ∧
                a * b = -𝟙 ∧
                  (∀ (Y Z : Concise.ClaudeModel.Pt F),
                      Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a)
                            (Concise.ClaudeModel.sm b) Y Z =
                          (Concise.FieldModel.compactPoint Y Z).fst ∧
                        Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b)
                            (Concise.ClaudeModel.sm a) Y Z =
                          (Concise.FieldModel.compactPoint Y Z).fst) ∧
                    Concise.FieldModel.SectionBalance.Cone
                        (Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a)
                              (Concise.ClaudeModel.sm a) Concise.ClaudeModel.pe Concise.ClaudeModel.pe +
                            Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b)
                              (Concise.ClaudeModel.sm b) Concise.ClaudeModel.pe Concise.ClaudeModel.pe +
                          -(Concise.ClaudeModel.cu Concise.ClaudeModel.two +
                              Concise.ClaudeModel.cu Concise.ClaudeModel.two)) ∧
                      (Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
                          Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a)
                                (Concise.ClaudeModel.sm a) Concise.ClaudeModel.pe
                                (Concise.ClaudeModel.sm (-𝟙) Concise.ClaudeModel.pe) +
                              Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b)
                                (Concise.ClaudeModel.sm b) Concise.ClaudeModel.pe
                                (Concise.ClaudeModel.sm (-𝟙) Concise.ClaudeModel.pe) =
                            𝟘) ∧
                        (Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
                          Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm a)
                                (Concise.ClaudeModel.sm a) Concise.ClaudeModel.pe Concise.ClaudeModel.pe +
                              Concise.FieldModel.SectionGlue.route A (Concise.ClaudeModel.sm b)
                                (Concise.ClaudeModel.sm b) Concise.ClaudeModel.pe Concise.ClaudeModel.pe =
                            Concise.ClaudeModel.cu Concise.ClaudeModel.two +
                              Concise.ClaudeModel.cu Concise.ClaudeModel.two)
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_fixed`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `route`, `route_excess`, `route_formula`, `route_mass`, `route_reproduces`, `route_reverse`, `route_zero`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_excess`, `twin_excess_eq`, `twin_gap`, `twin_mass`, `twin_trace`, `twin_zero`, `zero_cell`.

### [compatible_cell](GlueBranches.lean#L54)

Lean theorem · axioms `[]` · 249 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    X ≠ Concise.ClaudeModel.po ∧ ∃ d, Concise.ClaudeModel.CycleForms.Compatible d ∧ U = d X
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [return_in_states](GlueBranches.lean#L67)

Lean theorem · axioms `[]` · 4,046 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  have Q :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
      K;
  (∃ X U,
      Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U) ↔
    ∃ x z y u a,
      (∀ (S : Concise.ClaudeModel.Pt F → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Fixed
              K S →
            S x ∧ S z ∧ S y ∧ S u ∧ S a) ∧
        ¬Concise.NativeIncidencePlane.Origin Q x ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Exchange
              Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf x z ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po x y ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cycle.Plane
                  Q Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po y u ∧
                K x z a ∧ K y z a ∧ K u z a
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Replies`, `Reuse`, `Update`, `adjacent_scales`, `along_exchange`, `along_product`, `candidate_read`, `cell_selection`, `compact_triangle`, `cone_diff`, `cone_zero`, `copy_branch`, `cubic_grid`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `disjoint_iff_spread`, `edge_live`, `edge_swap`, `eigen_perp`, `even_transfer`, `exchange_line`, `fixed_cubic`, `fixed_from_forward`, `fixed_states`, `force_next`, `gap_iff`, `half_perp`, `individual_inside`, `inside`, `inside_iff`, `joint_radius`, `live_axis`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `mixed_self`, `move_radius`, `negative_cell`, `negative_zero`, `nested_pole`, `old_entry`, `one_triangle`, `orbit_pair`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `read_self`, `recurrent_iff_reply`, `recurrent_read`, `retain_half`, `retain_two`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_of_ray`, `scalar_on_live`, `scaled_perp`, `self_cube_one`, `separate_cells`, `skew_cells`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_cells`, `unit_iff_perp`, `unit_reply`, `zero_cell`.


## GlueModels

### [ordered_recurrence](GlueModels.lean#L22)

Lean theorem · axioms `[]` · 5,419 declarations in closure.

```lean
let D := Concise.FieldModel.Euclid.Complex;
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
have R :=
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
    Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po;
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
    K ∧
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      K ∧
    Concise.FieldModel.PhaseGrowth.Reproducing D ∧
      (∀ (X U : Concise.ClaudeModel.Pt D),
          R X U ↔
            Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po R X U) ∧
        (∀ (X : Concise.ClaudeModel.Pt D),
            X ≠ Concise.ClaudeModel.po →
              ∃ U V, U ≠ V ∧ ∀ (W : Concise.ClaudeModel.Pt D), R X W ↔ W = U ∨ W = V) ∧
          ∀ (X U : Concise.ClaudeModel.Pt D),
            R X U →
              ∀ (S : Concise.ClaudeModel.Pt D → Prop),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Fixed
                    K S →
                  (S X ↔ S U)
```

Local dependencies include `Between`, `Candidate`, `Cone`, `Recurrent`, `Replies`, `Reuse`, `Update`, `adjacent_scales`, `all_columns`, `all_history`, `candidate_read`, `cell_selection`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `compact_triangle`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `copy_branch`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `edge_live`, `edge_swap`, `eigen_perp`, `enclosed_error`, `error_rate`, `euclid_normal`, `even_transfer`, `exchange_line`, `fixed_from_forward`, `force_next`, `gap_advances`, `gap_iff`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `meeting_root`, `meeting_unique`, `mirror_cube`, `mixed_self`, `negative_cell`, `negative_zero`, `nested_pole`, `nested_step`, `next_slope`, `one_triangle`, `opposite_branch`, `orbit_pair`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `recurrent_diagonal`, `recurrent_fixed`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `root_enclosed`, `scalar_of_ray`, `scalar_on_live`, `self_cube_one`, `skew_cells`, `skew_edge`, `skew_partner`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `sm_live`, `start_slopes`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_cells`, `two_orientations`, `unique_normalizer`, `unit_iff_perp`, `unit_reply`, `zero_cell`.

### [individual_without_reuse](GlueModels.lean#L41)

Lean theorem · axioms `[]` · 5,368 declarations in closure.

```lean
∃ D x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  have C :=
    Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po;
  Concise.FieldModel.Separation D ∧
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
        K ∧
      Concise.FieldModel.PhaseGrowth.Reproducing D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
            K K ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
              K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
            (∀ (X : Concise.ClaudeModel.Pt D), X ≠ Concise.ClaudeModel.po → ∃ U, C X U) ∧
              (∀ (X U : Concise.ClaudeModel.Pt D),
                  C X U ↔
                    Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
                      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po C X U) ∧
                (∀ (X U : Concise.ClaudeModel.Pt D),
                    ¬Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U) ∧
                  ∀ (M : Concise.ClaudeModel.Pt D → Concise.ClaudeModel.Pt D → Prop),
                    (∃ X U, M X U) →
                      (∀ (X U : Concise.ClaudeModel.Pt D),
                          M X U →
                            Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
                              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M X U) →
                        ¬∀ (m : Concise.ClaudeModel.Pt D),
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Stage
                                K 2 m →
                              ∀ (X U : Concise.ClaudeModel.Pt D),
                                M X U →
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                                      K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m X →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                                      K Concise.ClaudeModel.pe Concise.ClaudeModel.pf m U
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Replies`, `Reuse`, `Update`, `adjacent_scales`, `all_history`, `approach_return`, `approximation_without_phase`, `candidate_read`, `candidate_supply`, `cell_selection`, `choose_resolution`, `coeffs`, `col_live`, `compact_triangle`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `edge_live`, `edge_swap`, `eigen_perp`, `even_transfer`, `eventual_gap`, `eventual_middle`, `exchange_line`, `fixed_from_forward`, `force_next`, `gap_advances`, `gap_iff`, `greatest_step`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `middle_error`, `mirror_cube`, `mixed_self`, `near_reply`, `negative_cell`, `negative_zero`, `nested_pole`, `nested_step`, `next_slope`, `norm_probe`, `old_resolution`, `old_scale_iff`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `recurrent_diagonal`, `recurrent_iff_reply`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_of_ray`, `scalar_on_live`, `self_cube_one`, `skew_cells`, `skew_diagonal`, `skew_edge`, `skew_partner`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `sm_live`, `stage_two_iff`, `start_slopes`, `step_unique`, `strict_improvement`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `two_cells`, `unit_iff_perp`, `unit_reply`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `weighted_shift`, `zero_cell`.

### [recurrence_without_descent](GlueModels.lean#L65)

Lean theorem · axioms `[]` · 5,130 declarations in closure.

```lean
∃ D x,
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
        Concise.FieldModel.compactPoint) ∧
    Concise.FieldModel.PhaseGrowth.Reproducing D ∧
      Concise.FieldModel.PhaseGrowth.ComplexOverFixed D ∧
        (∃ X U,
            Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U) ∧
          ¬∃ p,
              Concise.FieldModel.SectionLimit.JointTail
                (fun n =>
                  (Concise.FieldModel.SectionBalance.limitsAt
                      (Concise.FieldModel.SectionBalance.invDiag Concise.ClaudeModel.pe) n).snd)
                fun x => p
```

Local dependencies include `Between`, `Candidate`, `Cone`, `JointTail`, `NearSq`, `Recurrent`, `Replies`, `Reuse`, `Update`, `add_separations`, `adjacent_scales`, `both_bounds`, `bound_quotient`, `bracket_near`, `candidate_read`, `cell_selection`, `chart_meet`, `choose_resolution`, `coeffs`, `col_live`, `column_accuracy`, `compact_triangle`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `copy_branch`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `edge_live`, `edge_swap`, `eigen_perp`, `enclosed_error`, `error_rate`, `even_transfer`, `eventual_gap`, `exchange_line`, `fixed_from_forward`, `fixed_readout`, `force_next`, `gap_advances`, `gap_iff`, `ground_fourth_from_norm`, `ground_obstruction`, `invDiag`, `inv_data`, `limitsAt`, `lower_cone`, `lower_descends`, `lower_square`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `meeting_root`, `mirror_cube`, `mixed_self`, `near_swap`, `negative_cell`, `negative_zero`, `nested_pole`, `nested_step`, `next_slope`, `norm_probe`, `norm_tail_closed`, `one_triangle`, `orbit_pair`, `phase_without_meeting`, `phase_without_totality`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `recurrent_iff_reply`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `root_enclosed`, `scalar_of_ray`, `scalar_on_live`, `scaled_slack`, `self_cube_one`, `signed_meeting`, `skew_cells`, `skew_edge`, `skew_partner`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `sm_live`, `split_tolerance`, `start_slopes`, `step_unique`, `sum_slack`, `tail_between`, `tail_bound`, `tail_chain`, `tail_columns`, `tail_const_product`, `tail_enclosed`, `tail_eq_const`, `tail_flip`, `tail_left`, `tail_mul`, `tail_positive`, `tail_replace`, `tail_star`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_cells`, `unit_iff_perp`, `unit_reply`, `zero_cell`.


## FramePair

### [Generated](FramePair.lean#L13)

Lean def · axioms `[]` · 39 declarations in closure.

```lean
{F X : Type} → [Concise.ClaudeModel.Fld F] → (X → X → F) → (X → X) → X → X → Prop
```

### [pair_transpose](FramePair.lean#L17)

Lean theorem · axioms `[]` · 99 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v → ∀ (x y : X), G (q x) y = -G x (q y)
```

Local dependencies include `Generated`.

### [acted_multiple](FramePair.lean#L23)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {t : F},
  Concise.FieldModel.EventFrame.Generated G q u v →
    (∀ (z : X), G x z = t * G y z) → ∀ (w : X), G (q x) w = t * G (q y) w
```

Local dependencies include `Generated`.

### [contact_scalar](FramePair.lean#L28)

Lean theorem · axioms `[]` · 99 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F}, (∀ (t : F), t * a = -𝟙 ↔ t * b = -𝟙) → a = b
```

### [recover_gram](FramePair.lean#L41)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X},
  Concise.FieldModel.EventFrame.Generated G q u v →
    (∀ (x : X) (t : F), ∃ w, ∀ (z : X), G w z = t * G x z) →
      (∀ (x y : X), G (q x) (q y) = -𝟙 ↔ G x y = -𝟙) → ∀ (x y : X), G (q x) (q y) = G x y
```

Local dependencies include `Generated`, `acted_multiple`, `contact_scalar`.

### [event_square](FramePair.lean#L52)

Lean theorem · axioms `[]` · 100 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v →
      (∀ (x y : X), G (q x) (q y) = G x y) → ∀ (x y : X), G (q (q x)) y = -G x y
```

Local dependencies include `Generated`, `pair_transpose`.

### [shift_anchor](FramePair.lean#L56)

Lean theorem · axioms `[]` · 95 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X},
  Concise.FieldModel.EventFrame.Generated G q u v →
    G (q u) u = Concise.ClaudeModel.two * (G u v + -G v u) * G u u
```

Local dependencies include `Generated`.


## FrameBlock

### [block_formula](FrameBlock.lean#L13)

Lean theorem · axioms `[]` · 108 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {t : F},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v →
      G u v + -G v u = t →
        ∀ (x y : X),
          G u u * G (q x) y =
            G x u * G (q u) y + -(G x (q u) * G u y) +
              t * (G u u * G x y + -(Concise.ClaudeModel.three * G x u * G u y))
```

Local dependencies include `Generated`, `pair_transpose`.

### [shift_row](FrameBlock.lean#L24)

Lean theorem · axioms `[]` · 132 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {t : F},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v →
      (∀ (x y : X), G (q x) (q y) = G x y) →
        G u u ≠ 𝟘 → G u v + -G v u = t → t ≠ 𝟘 → ∀ (y : X), G (q u) y = Concise.ClaudeModel.two * t * G u y
```

Local dependencies include `Generated`, `block_formula`, `event_square`, `pair_transpose`, `shift_anchor`.

### [shift_value](FrameBlock.lean#L38)

Lean theorem · axioms `[]` · 133 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {t : F},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v →
      (∀ (x y : X), G (q x) (q y) = G x y) →
        G u u ≠ 𝟘 →
          G u v + -G v u = t → t ≠ 𝟘 → Concise.ClaudeModel.two * t * (Concise.ClaudeModel.two * t) = -𝟙
```

Local dependencies include `Generated`, `block_formula`, `event_square`, `pair_transpose`, `shift_anchor`, `shift_row`.


## FrameLine

### [scalar_collapse](FrameLine.lean#L11)

Lean theorem · axioms `[]` · 120 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a c t : F},
  Concise.ClaudeModel.two * t * (Concise.ClaudeModel.two * t) = -𝟙 →
    -c = t * (Concise.ClaudeModel.two * t * a + t * (a + c)) → c = a
```

### [shifted_line](FrameLine.lean#L22)

Lean theorem · axioms `[]` · 136 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {t : F},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v →
      (∀ (x y : X), G (q x) (q y) = G x y) →
        G u u ≠ 𝟘 → G u v + -G v u = t → t ≠ 𝟘 → ∀ (x y : X), G u u * G x y = G x u * G u y
```

Local dependencies include `Generated`, `block_formula`, `event_square`, `pair_transpose`, `scalar_collapse`, `shift_anchor`, `shift_row`, `shift_value`.

### [coincident_contacts](FrameLine.lean#L42)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {u x : X},
  G u u ≠ 𝟘 →
    (∀ (x y : X), G u u * G x y = G x u * G u y) →
      ∀ {w z : X}, G w x = -𝟙 → G w z = -𝟙 → ∀ (y : X), G y x = G y z
```


## FramePlane

### [return_balance](FramePlane.lean#L19)

Lean theorem · axioms `[]` · 2,964 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {K : X → X → X → Prop}
  {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.Generated G q u v →
          (∀ (x y : X), G (q x) (q y) = G x y) → G u u ≠ 𝟘 → G u v + -G v u = 𝟘
```

Local dependencies include `Generated`, `block_formula`, `coincident_contacts`, `compact_link`, `event_square`, `pair_transpose`, `scalar_collapse`, `shift_anchor`, `shift_row`, `shift_value`, `shifted_line`.

### [balanced_rows](FramePlane.lean#L39)

Lean theorem · axioms `[]` · 113 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.Generated G q u v →
      (∀ (x y : X), G (q x) (q y) = G x y) →
        G u v + -G v u = 𝟘 →
          G (q u) u = 𝟘 ∧
            (∀ (x : X), G (q x) u = -G x (q u)) ∧
              (∀ (x : X), G (q x) (q u) = G x u) ∧
                ∀ (x y : X), G u u * G x y = G x u * G u y + G x (q u) * G (q u) y
```

Local dependencies include `Generated`, `block_formula`, `event_square`, `pair_transpose`, `shift_anchor`.

### [anchor_nonzero](FramePlane.lean#L53)

Lean theorem · axioms `[]` · 2,702 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {K : X → X → X → Prop}
  {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.Generated G q u v →
          (∀ (x y : X), G (q x) (q y) = G x y) → (G u u = 𝟘 → ∀ (y : X), G u y = 𝟘) → G u u ≠ 𝟘
```

Local dependencies include `Generated`, `compact_link`.


## FrameSpan

### [RowSpan](FrameSpan.lean#L19)

Lean def · axioms `[]` · 34 declarations in closure.

```lean
{F X : Type} → [Concise.ClaudeModel.Fld F] → (X → X → F) → Prop
```

### [row_multiples](FrameSpan.lean#L22)

Lean theorem · axioms `[]` · 68 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F},
  Concise.FieldModel.EventFrame.RowSpan G → ∀ (x : X) (t : F), ∃ w, ∀ (z : X), G w z = t * G x z
```

Local dependencies include `RowSpan`.

### [row_target](FrameSpan.lean#L27)

Lean theorem · axioms `[]` · 42 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d : F}, d ≠ 𝟘 → ∀ (s : F), ∃ t, t * d = s
```

### [gram_clean](FrameSpan.lean#L30)

Lean theorem · axioms `[]` · 2,646 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) → ∀ (x : X), G x x ≠ -𝟙
```

Local dependencies include `compact_link`.

### [zero_row](FrameSpan.lean#L36)

Lean theorem · axioms `[]` · 121 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {x : X},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.RowSpan G → (∀ (x : X), G x x ≠ -𝟙) → G x x = 𝟘 → ∀ (y : X), G x y = 𝟘
```

Local dependencies include `RowSpan`, `row_target`.

### [mark_anchor](FrameSpan.lean#L64)

Lean theorem · axioms `[]` · 2,985 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {K : X → X → X → Prop}
  {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.FieldModel.EventFrame.Generated G q u v →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                K fun x y z => K (q x) (q y) z) →
              G u u ≠ 𝟘 ∧
                G u v + -G v u = 𝟘 ∧
                  G (q u) u = 𝟘 ∧
                    (∀ (x y : X), G (q x) (q y) = G x y) ∧
                      ∀ (x y : X), G u u * G x y = G x u * G u y + G x (q u) * G (q u) y
```

Local dependencies include `Generated`, `RowSpan`, `acted_multiple`, `anchor_nonzero`, `balanced_rows`, `block_formula`, `coincident_contacts`, `compact_link`, `contact_scalar`, `event_square`, `gram_clean`, `pair_transpose`, `recover_gram`, `return_balance`, `row_multiples`, `row_target`, `scalar_collapse`, `shift_anchor`, `shift_row`, `shift_value`, `shifted_line`, `zero_row`.


## FramePencil

### [pencil_forward](FramePencil.lean#L21)

Lean theorem · axioms `[]` · 112 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {x y : X} {P : X → X → Prop} {k : X},
  (∀ {x y : X}, P x y → P y x) →
    (∀ (x y : X), P x y ↔ G x y = -𝟙) →
      Concise.FieldModel.EventFrame.RowSpan G → Concise.NativeIncidencePlane.Same P k x y → G k x = G k y
```

Local dependencies include `RowSpan`, `contact_scalar`, `row_multiples`.

### [pencil_backward](FramePencil.lean#L39)

Lean theorem · axioms `[]` · 104 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {x y : X} {P : X → X → Prop} {k : X},
  (∀ {x y : X}, P x y → P y x) →
    (∀ (x y : X), P x y ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          ¬Concise.NativeIncidencePlane.Origin P k → G k x = G k y → Concise.NativeIncidencePlane.Same P k x y
```

Local dependencies include `RowSpan`, `row_target`.


## FrameUnit

### [negative_pencils](FrameUnit.lean#L20)

Lean theorem · axioms `[]` · 130 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {P : X → X → Prop},
  (∀ {x y : X}, P x y → P y x) →
    (∀ (x y : X), P x y ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel P fun x y =>
            ∀ (z : X), G y z = -G x z
```

Local dependencies include `RowSpan`, `contact_scalar`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`.

### [negative_turn_rows](FrameUnit.lean#L41)

Lean theorem · axioms `[]` · 500 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X),
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K x y ↔
          G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Turn
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            fun x y => ∀ (z : X), G y z = -G x z
```

Local dependencies include `RowSpan`, `contact_scalar`, `negative_pencils`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`.

### [intrinsic_length_one](FrameUnit.lean#L70)

Lean theorem · axioms `[]` · 2,735 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) → Concise.FieldModel.EventFrame.RowSpan G → G e e = 𝟙
```

Local dependencies include `RowSpan`, `compact_link`, `contact_scalar`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`.


## FrameChart

### [coordinate_factor](FrameChart.lean#L20)

Lean theorem · axioms `[]` · 96 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {u e w : X},
  (∀ (x y : X), (G x y)† = G y x) →
    G e e = 𝟙 →
      G u u ≠ 𝟘 → (∀ (x y : X), G u u * G x y = G x u * G u y + G x w * G w y) → ∃ c, G u u * (c * c†) = 𝟙
```

### [frame_onto](FrameChart.lean#L36)

Lean theorem · axioms `[]` · 97 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {u : X} {c : F} {w : X},
  (∀ (x y : X), (G x y)† = G y x) →
    Concise.FieldModel.EventFrame.RowSpan G →
      G w u = 𝟘 →
        G w w = G u u →
          G u u * (c * c†) = 𝟙 → ∀ (p : Concise.ClaudeModel.Pt F), ∃ x, (G x u * c, G x w * c) = p
```

Local dependencies include `RowSpan`.

### [frame_gram](FrameChart.lean#L50)

Lean theorem · axioms `[]` · 94 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {u : X} {c : F} {w : X},
  (∀ (x y : X), (G x y)† = G y x) →
    G u u * (c * c†) = 𝟙 →
      (∀ (x y : X), G u u * G x y = G x u * G u y + G x w * G w y) →
        ∀ (x y : X), Concise.ClaudeModel.h (G x u * c, G x w * c) (G y u * c, G y w * c) = G x y
```

### [coordinate_rows](FrameChart.lean#L62)

Lean theorem · axioms `[]` · 2,677 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      ∀ {b : X → Concise.ClaudeModel.Pt F},
        (∀ (x y : X), Concise.ClaudeModel.h (b x) (b y) = G x y) →
          ∀ (x y : X),
            b x = b y ↔
              Concise.NativeIncidenceDiagram.LocalBook.SameRow
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x y
```

Local dependencies include `compact_link`.


## FrameMarks

### [unit_representation](FrameMarks.lean#L20)

Lean theorem · axioms `[]` · 2,735 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          ∀ (x : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ContactUnit
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                x ↔
              G x x = 𝟙
```

Local dependencies include `RowSpan`, `compact_link`, `contact_scalar`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`.

### [marked_gram](FrameMarks.lean#L34)

Lean theorem · axioms `[]` · 2,743 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          G e e = 𝟙 ∧ G f f = 𝟙 ∧ G e f = 𝟘 ∧ G f e = 𝟘 ∧ ∀ (a : X), G a o = 𝟘
```

Local dependencies include `RowSpan`, `compact_link`, `contact_scalar`, `intrinsic_length_one`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`.

### [mark_expansion](FrameMarks.lean#L53)

Lean theorem · axioms `[]` · 2,744 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G → ∀ (x y : X), G x y = G x e * G e y + G x f * G f y
```

Local dependencies include `RowSpan`, `compact_link`, `contact_scalar`, `intrinsic_length_one`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`.


## FrameBridgeCalculate

### [xfer_push_probe](FrameBridgeCalculate.lean#L18)

Lean theorem · axioms `[]` · 49 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {A : X → X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum Q A →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum P fun u v w =>
        ∃ x y z, D x u ∧ D y v ∧ D z w ∧ A x y z
```

### [xfer_push_sum](FrameBridgeCalculate.lean#L37)

Lean theorem · axioms `[]` · 51 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {x y z : X} {u v w : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
    D x u →
      D y v →
        D z w →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q x y z →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum P u v w
```

Local dependencies include `xfer_push_probe`.

### [xfer_push_dilation](FrameBridgeCalculate.lean#L42)

Lean theorem · axioms `[]` · 49 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {T : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation Q T →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation P fun u v =>
        Concise.NativeIncidencePlane.Radial P u v ∧ ∃ x y, D x u ∧ D y v ∧ T x y
```

### [xfer_push_radial](FrameBridgeCalculate.lean#L56)

Lean theorem · axioms `[]` · 123 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e x : X} {g i j u : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
      D e g → D x u → Concise.NativeIncidencePlane.Radial Q e x → Concise.NativeIncidencePlane.Radial P g u
```

### [xfer_push_times](FrameBridgeCalculate.lean#L61)

Lean theorem · axioms `[]` · 132 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e x y z : X} {g i j u v w : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
      D e g →
        D x u →
          D y v →
            D z w →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times Q e x y z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times P g u v w
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`.

### [xfer_push_scale](FrameBridgeCalculate.lean#L72)

Lean theorem · axioms `[]` · 131 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e x y z : X} {g i j u v w : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
      D e g →
        D x u →
          D y v →
            D z w →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e x y z →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale P g u v w
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`.

### [xfer_radial](FrameBridgeCalculate.lean#L86)

Lean theorem · axioms `[]` · 124 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x : X} {g i j u : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          D x u → (Concise.NativeIncidencePlane.Radial Q e x ↔ Concise.NativeIncidencePlane.Radial P g u)
```

Local dependencies include `xfer_push_radial`.

### [xfer_plus](FrameBridgeCalculate.lean#L89)

Lean theorem · axioms `[]` · 137 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus P g u v w)
```

Local dependencies include `xfer_push_probe`, `xfer_push_radial`, `xfer_push_sum`, `xfer_radial`.

### [xfer_times](FrameBridgeCalculate.lean#L96)

Lean theorem · axioms `[]` · 133 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times P g u v w)
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_times`.

### [xfer_scale](FrameBridgeCalculate.lean#L101)

Lean theorem · axioms `[]` · 132 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale P g u v w)
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_scale`.

### [xfer_pairing](FrameBridgeCalculate.lean#L106)

Lean theorem · axioms `[]` · 138 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing P g u v w)
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_scale`, `xfer_radial`, `xfer_scale`.


## FrameBridgeForm

### [xfer_via_exists](FrameBridgeForm.lean#L17)

Lean theorem · axioms `[]` · 13 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
    ∀ {H : X → Prop} {G : Y → Prop}, (∀ {x : X} {u : Y}, D x u → (H x ↔ G u)) → ((∃ x, H x) ↔ ∃ u, G u)
```

### [xfer_via_all](FrameBridgeForm.lean#L27)

Lean theorem · axioms `[]` · 13 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
    ∀ {H : X → Prop} {G : Y → Prop},
      (∀ {x : X} {u : Y}, D x u → (H x ↔ G u)) → ((∀ (x : X), H x) ↔ ∀ (u : Y), G u)
```

### [xfer_push_anchor](FrameBridgeForm.lean#L37)

Lean theorem · axioms `[]` · 53 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e : X} {g : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
    D e g →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor P g
```

Local dependencies include `xfer_push_probe`, `xfer_push_sum`.

### [xfer_star](FrameBridgeForm.lean#L46)

Lean theorem · axioms `[]` · 152 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x y : X} {g i j u v : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          D x u →
            D y v →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star Q e x y ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.star P g u v)
```

Local dependencies include `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.

### [xfer_form](FrameBridgeForm.lean#L59)

Lean theorem · axioms `[]` · 174 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool) {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e sign x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form P g sign u v w)
```

Local dependencies include `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_radial`, `xfer_scale`, `xfer_via_exists`.

### [xfer_cube](FrameBridgeForm.lean#L68)

Lean theorem · axioms `[]` · 138 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x y : X} {g i j u v : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          D x u →
            D y v →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube Q e x y ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube P g u v)
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_times`, `xfer_times`, `xfer_via_exists`.


## FrameBridgeOperations

### [xfer_minus](FrameBridgeOperations.lean#L20)

Lean theorem · axioms `[]` · 139 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus P g u v w)
```

Local dependencies include `xfer_plus`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_sum`, `xfer_radial`.

### [xfer_inverse](FrameBridgeOperations.lean#L25)

Lean theorem · axioms `[]` · 135 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x y : X} {g i j u v : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          D x u →
            D y v →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse Q e x y ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse P g u v)
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_times`, `xfer_times`.

### [xfer_push_exponent](FrameBridgeOperations.lean#L29)

Lean theorem · axioms `[]` · 150 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x y z : X} {g i j u v w : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          D x u →
            D y v →
              D z w →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent Q e x y z →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent P g u v w
```

Local dependencies include `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_times`.

### [xfer_exponent](FrameBridgeOperations.lean#L43)

Lean theorem · axioms `[]` · 151 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent P g u v w)
```

Local dependencies include `xfer_plus`, `xfer_push_dilation`, `xfer_push_exponent`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_times`.

### [xfer_bit](FrameBridgeOperations.lean#L48)

Lean theorem · axioms `[]` · 135 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x : X} {g i j u : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          D x u →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.bit Q e x ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.bit P g u)
```

Local dependencies include `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_times`, `xfer_times`.

### [xfer_both](FrameBridgeOperations.lean#L51)

Lean theorem · axioms `[]` · 139 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.both Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.both P g u v w)
```

Local dependencies include `xfer_bit`, `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_times`, `xfer_times`.

### [xfer_either](FrameBridgeOperations.lean#L57)

Lean theorem · axioms `[]` · 153 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.either Q e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.either P g u v w)
```

Local dependencies include `xfer_bit`, `xfer_minus`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_times`.


## FrameBridgeMetrics

### [xfer_dual](FrameBridgeMetrics.lean#L22)

Lean theorem · axioms `[]` · 185 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool) {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e sign x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P g sign u v w)
```

Local dependencies include `xfer_cube`, `xfer_form`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_times`, `xfer_via_exists`.

### [xfer_denom](FrameBridgeMetrics.lean#L32)

Lean theorem · axioms `[]` · 180 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool) {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.denom Q e sign x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.denom P g sign u v w)
```

Local dependencies include `xfer_form`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_times`, `xfer_via_exists`.

### [xfer_domain](FrameBridgeMetrics.lean#L39)

Lean theorem · axioms `[]` · 184 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x y : X} {g i j u v : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool),
            D x u →
              D y v →
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain Q e sign x y ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain P g sign u v)
```

Local dependencies include `xfer_denom`, `xfer_form`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_times`, `xfer_via_exists`.

### [xfer_metric](FrameBridgeMetrics.lean#L44)

Lean theorem · axioms `[]` · 187 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o x y : X} {g i j u v : Y}
  {q t : X} {a b : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool),
            D x u →
              D y v →
                D q a →
                  D t b →
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric Q e sign x y q t ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric P g sign u v a b)
```

Local dependencies include `xfer_denom`, `xfer_form`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.

### [xfer_quadrance](FrameBridgeMetrics.lean#L53)

Lean theorem · axioms `[]` · 189 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool) {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance Q e sign x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance P g sign u v w)
```

Local dependencies include `xfer_denom`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.

### [xfer_spread](FrameBridgeMetrics.lean#L58)

Lean theorem · axioms `[]` · 189 declarations in closure.

```lean
∀ {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop} {e f o : X} {g i j : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine P g i j →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P D →
        D e g →
          ∀ (sign : Bool) {x y z : X} {u v w : Y},
            D x u →
              D y v →
                D z w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread Q e sign x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread P g sign u v w)
```

Local dependencies include `xfer_denom`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.


## FrameGraphs

### [event_signed_graph](FrameGraphs.lean#L18)

Lean theorem · axioms `[]` · 2,920 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] (x y z : Concise.ClaudeModel.Pt F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          Concise.FieldModel.compactPoint))
      Concise.ClaudeModel.pe false x y z ↔
    Concise.FieldModel.PhaseGrowth.negPoint x y = z
```

### [event_compact_graph](FrameGraphs.lean#L24)

Lean theorem · axioms `[]` · 2,909 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F] (x y z : Concise.ClaudeModel.Pt F),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          Concise.FieldModel.compactPoint))
      Concise.ClaudeModel.pe true x y z ↔
    Concise.FieldModel.compactPoint x y = z
```


## FrameCoordinates

### [marked_chart](FrameCoordinates.lean#L28)

Lean theorem · axioms `[]` · 2,955 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          have B := fun x => (G x e, G x f);
          B e = Concise.ClaudeModel.pe ∧
            B f = Concise.ClaudeModel.pf ∧
              B o = Concise.ClaudeModel.po ∧
                (∀ (p : Concise.ClaudeModel.Pt F), ∃ x, B x = p) ∧
                  (∀ (x y : X), Concise.ClaudeModel.h (B x) (B y) = G x y) ∧
                    (∀ (x y : X),
                        B x = B y ↔
                          Concise.NativeIncidenceDiagram.LocalBook.SameRow
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            x y) ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                            Concise.FieldModel.compactPoint))
                        fun x p => B x = p
```

Local dependencies include `RowSpan`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`.

### [chart_labels](FrameCoordinates.lean#L55)

Lean theorem · axioms `[]` · 2,943 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {K : X → X → X → Prop} {e f o : X}
  {B : X → Concise.ClaudeModel.Pt F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
            Concise.FieldModel.compactPoint))
        fun x p => B x = p) →
      B e = Concise.ClaudeModel.pe →
        (∀ (x y z : X), K x y z ↔ Concise.FieldModel.compactPoint (B x) (B y) = B z) ∧
          (∀ (x y z : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e false x y z ↔
                Concise.FieldModel.PhaseGrowth.negPoint (B x) (B y) = B z) ∧
            (∀ (sign : Bool) (x y : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e sign x y ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.domain
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                        Concise.FieldModel.compactPoint))
                    Concise.ClaudeModel.pe sign (B x) (B y)) ∧
              ∀ (sign : Bool) (x y z w : X),
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e sign x y z w ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                        Concise.FieldModel.compactPoint))
                    Concise.ClaudeModel.pe sign (B x) (B y) (B z) (B w)
```

Local dependencies include `event_compact_graph`, `event_signed_graph`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.


## FrameReturn

### [generated_basis](FrameReturn.lean#L26)

Lean theorem · axioms `[]` · 3,005 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {K : X → X → X → Prop}
  {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.FieldModel.EventFrame.Generated G q u v →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                K fun x y z => K (q x) (q y) z) →
              G u v + -G v u = 𝟘 ∧
                G (q u) u = 𝟘 ∧
                  ∃ c,
                    G u u * (c * c†) = 𝟙 ∧
                      have D := fun x => (G x u * c, G x (q u) * c);
                      (∀ (p : Concise.ClaudeModel.Pt F), ∃ x, D x = p) ∧
                        (∀ (x y : X), Concise.ClaudeModel.h (D x) (D y) = G x y) ∧
                          (∀ (x y : X),
                              D x = D y ↔
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  x y) ∧
                            (∀ (x : X), D (q x) = (-(D x).snd, (D x).fst)) ∧
                              ∀ (x y : X),
                                Concise.ClaudeModel.det (D (q x)) (D (q y)) =
                                  Concise.ClaudeModel.det (D x) (D y)
```

Local dependencies include `Generated`, `RowSpan`, `acted_multiple`, `anchor_nonzero`, `balanced_rows`, `block_formula`, `coincident_contacts`, `compact_link`, `contact_scalar`, `coordinate_factor`, `coordinate_rows`, `event_square`, `frame_gram`, `frame_onto`, `gram_clean`, `intrinsic_length_one`, `mark_anchor`, `negative_pencils`, `negative_turn_rows`, `pair_transpose`, `pencil_backward`, `pencil_forward`, `recover_gram`, `return_balance`, `row_multiples`, `row_target`, `scalar_collapse`, `shift_anchor`, `shift_row`, `shift_value`, `shifted_line`, `zero_row`.

### [coordinate_transport](FrameReturn.lean#L50)

Lean theorem · axioms `[]` · 2,935 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {K : X → X → X → Prop} {e f o : X}
  {B : X → Concise.ClaudeModel.Pt F},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
            Concise.FieldModel.compactPoint))
        fun x p => B x = p) →
      B e = Concise.ClaudeModel.pe →
        ∀ (x y z w : X),
          have D :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                Concise.FieldModel.compactPoint);
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e x y z ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.plus D Concise.ClaudeModel.pe (B x)
                (B y) (B z)) ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e x y z ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.minus D Concise.ClaudeModel.pe
                  (B x) (B y) (B z)) ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e x y z ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.times D Concise.ClaudeModel.pe
                    (B x) (B y) (B z)) ∧
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e x y z ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.exponent D
                      Concise.ClaudeModel.pe (B x) (B y) (B z)) ∧
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e x y ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.inverse D
                        Concise.ClaudeModel.pe (B x) (B y)) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.both
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e x y z ↔
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.both D
                          Concise.ClaudeModel.pe (B x) (B y) (B z)) ∧
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.either
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                              K)
                            e x y z ↔
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.either D
                            Concise.ClaudeModel.pe (B x) (B y) (B z)) ∧
                        ∀ (sign : Bool),
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K)
                                e sign x y z ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance D
                                Concise.ClaudeModel.pe sign (B x) (B y) (B z)) ∧
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread
                                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                  K)
                                e sign x y w ↔
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread D
                                Concise.ClaudeModel.pe sign (B x) (B y) (B w))
```

Local dependencies include `xfer_bit`, `xfer_both`, `xfer_denom`, `xfer_either`, `xfer_exponent`, `xfer_form`, `xfer_inverse`, `xfer_metric`, `xfer_minus`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_exponent`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_quadrance`, `xfer_radial`, `xfer_scale`, `xfer_spread`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.


## FrameNativeNorm

### [signed_regroup](FrameNativeNorm.lean#L22)

Lean theorem · axioms `[]` · 370 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b c x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f x y a →
      Concise.NativeIncidencePlane.Plus Q e f y z b →
        Concise.NativeIncidencePlane.Plus Q e f a z c → Concise.NativeIncidencePlane.Plus Q e f x b c
```

### [signed_trace_zero](FrameNativeNorm.lean#L31)

Lean theorem · axioms `[]` · 392 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b c d v w m : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f e v a →
      Concise.NativeIncidencePlane.Plus Q e f e w b →
        Concise.NativeIncidencePlane.Plus Q e f v c e →
          Concise.NativeIncidencePlane.Plus Q e f w d e →
            Concise.NativeIncidencePlane.Times Q e f a b m →
              Concise.NativeIncidencePlane.Times Q e f c d m → Concise.NativeIncidencePlane.Plus Q e f v w o
```

Local dependencies include `signed_regroup`.

### [signed_cubes_adjoint](FrameNativeNorm.lean#L64)

Lean theorem · axioms `[]` · 584 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a c v w x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f v w →
          Concise.NativeIncidencePlane.Plus Q e f e v a →
            Concise.NativeIncidencePlane.Plus Q e f v c e →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube Q e a x →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Cube Q e c y →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y ↔
                    Concise.NativeIncidencePlane.Plus Q e f v w o)
```

Local dependencies include `cancel_offset`, `fixed_cubic`, `signed_regroup`, `signed_trace_zero`.


## FrameNativePole

### [signed_zero_unit](FrameNativePole.lean#L22)

Lean theorem · axioms `[]` · 413 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false a b o ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a b e)
```

### [signed_unit_swap](FrameNativePole.lean#L36)

Lean theorem · axioms `[]` · 415 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e a b e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e b a e
```

### [signed_inverse_pole](FrameNativePole.lean#L43)

Lean theorem · axioms `[]` · 461 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {a b d : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidencePlane.Radial Q e a →
        Concise.NativeIncidencePlane.Times Q e f d b e →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false a b o ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a d)
```

Local dependencies include `signed_unit_swap`, `signed_zero_unit`.

### [signed_nested_pole](FrameNativePole.lean#L59)

Lean theorem · axioms `[]` · 2,716 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b v w x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K x y a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e false x y b →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e x y v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e y x w →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e false a b o ↔
              Concise.NativeIncidencePlane.Plus
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f v w o)
```

Local dependencies include `cancel_offset`, `fixed_cubic`, `signed_cubes_adjoint`, `signed_inverse_pole`, `signed_regroup`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.


## FrameNativeScale

### [signed_scaled_pair](FrameNativeScale.lean#L23)

Lean theorem · axioms `[]` · 426 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {i j u v w x n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e i x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f i j →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x n →
            Concise.NativeIncidencePlane.Times Q e f i n v →
              Concise.NativeIncidencePlane.Times Q e f j n w →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u x v ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x u w
```

### [signed_scale_pole](FrameNativeScale.lean#L35)

Lean theorem · axioms `[]` · 2,719 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b i j u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f i j →
          K u x a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e false u x b →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e false a b o ↔
                Concise.NativeIncidencePlane.Plus
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e f i j o)
```

Local dependencies include `cancel_offset`, `fixed_cubic`, `signed_cubes_adjoint`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.

### [signed_scale_diagonal](FrameNativeScale.lean#L57)

Lean theorem · axioms `[]` · 2,710 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d i j u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i x u →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e f i j →
          K x x d →
            (K u u d ↔
              Concise.NativeIncidencePlane.Times
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e f i j e)
```

Local dependencies include `fixed_cubic`, `read_self`, `signed_scaled_pair`.

### [signed_scale_selection](FrameNativeScale.lean#L80)

Lean theorem · axioms `[]` · 2,730 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b d i u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i x u →
        K u x a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false u x b →
            K x x d →
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e false a b o ∧
                  K u u d ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseImage
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e i)
```

Local dependencies include `cancel_offset`, `fixed_cubic`, `read_self`, `signed_cubes_adjoint`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.


## FrameNativeReturn

### [signed_different](FrameNativeReturn.lean#L23)

Lean theorem · axioms `[]` · 2,718 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      K u x a →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false u x b →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false a b o →
            x ≠ u
```

Local dependencies include `cancel_offset`, `fixed_cubic`, `signed_cubes_adjoint`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.

### [signed_cell_iff](FrameNativeReturn.lean#L36)

Lean theorem · axioms `[]` · 2,750 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      ((have L :=
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false;
        (¬∃ z, K x z o ∧ K u z o) ∧ ∃ a b d, K u x a ∧ L u x b ∧ L a b o ∧ K x x d ∧ K u u d) ↔
        ∃ i,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseImage
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e i ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e i x u)
```

Local dependencies include `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `read_self`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.

### [signed_row_roots](FrameNativeReturn.lean#L62)

Lean theorem · axioms `[]` · 3,633 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      ((have L :=
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false;
        ∃ u, (¬∃ z, K x z o ∧ K u z o) ∧ ∃ a b d, K u x a ∧ L u x b ∧ L a b o ∧ K x x d ∧ K u u d) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
          K)
```

Local dependencies include `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.

### [signed_whole_transport](FrameNativeReturn.lean#L80)

Lean theorem · axioms `[]` · 3,313 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b d u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      (¬∃ z, K x z o ∧ K u z o) →
        K u x a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false u x b →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e false a b o →
              K x x d →
                K u u d →
                  have Q :=
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K;
                  have L := Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false;
                  ∃ T,
                    T x u ∧
                      (∀ (y : X), ∃ v, T y v) ∧
                        (∀ (v : X), ∃ y, T y v) ∧
                          (∀ (y v z w t : X), T y v → T z w → (K y z t ↔ K v w t) ∧ (L y z t ↔ L v w t)) ∧
                            (∀ (y v z w g h : X),
                                T y v →
                                  T z w →
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e v
                                        z g →
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e
                                          y w h →
                                        Concise.NativeIncidencePlane.Plus Q e f g h o) ∧
                              (∀ (y z : X),
                                  (∃ v, T y v ∧ T v z) ↔
                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q y z o) ∧
                                ∀ (y z : X),
                                  (∃ v w t, T y v ∧ T v w ∧ T w t ∧ T t z) ↔
                                    Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z
```

Local dependencies include `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.


## FrameNativeTriangle

### [signed_old_triangle](FrameNativeTriangle.lean#L24)

Lean theorem · axioms `[]` · 424 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      ¬Concise.NativeIncidencePlane.Origin Q x → ∃ y z, Q x y ∧ Q x z ∧ Q y z
```

### [signed_link_value](FrameNativeTriangle.lean#L52)

Lean theorem · axioms `[]` · 419 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {u v x y n : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Q x y →
        Q u v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y n →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v n
```

### [signed_edge_product](FrameNativeTriangle.lean#L64)

Lean theorem · axioms `[]` · 441 declarations in closure.

```lean
∀ {X : Type} {e f o : X} {Q : X → X → Prop} {i j k u v x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Q x y →
          Q u v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e i x u →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e j y v →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f j k →
                  Concise.NativeIncidencePlane.Times Q e f i k e
```

Local dependencies include `signed_link_value`.

### [signed_triangle_diagonal](FrameNativeTriangle.lean#L84)

Lean theorem · axioms `[]` · 2,714 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d u v w x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
        K x y →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K x z →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K y z →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K u v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K u w →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K v w →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    x u →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      y v →
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        z w →
                      K x x d → K u u d
```

Local dependencies include `along_scale`, `fixed_cubic`, `read_self`, `signed_edge_product`, `signed_link_value`, `signed_scale_diagonal`, `signed_scaled_pair`.


## FrameNativeTest

### [signed_raw_alignment](FrameNativeTest.lean#L22)

Lean theorem · axioms `[]` · 2,639 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    Concise.NativeIncidencePlane.Radial (fun a b => K a b o) x u →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        x u
```

Local dependencies include `compact_link`, `match_1_1`.

### [signed_phase_read](FrameNativeTest.lean#L32)

Lean theorem · axioms `[]` · 2,751 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o i u x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ¬Concise.NativeIncidencePlane.Origin
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseImage
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e i →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e i x u →
          have L :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false;
          (x ≠ o ∧
              u ≠ o ∧
                Concise.NativeIncidencePlane.Radial (fun a b => K a b o) x u ∧
                  ∃ a b, K u x a ∧ L u x b ∧ L a b o) ∧
            ∃ d, K x x d ∧ K u u d
```

Local dependencies include `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_zero_unit`.

### [signed_one_triangle](FrameNativeTest.lean#L47)

Lean theorem · axioms `[]` · 3,317 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a b u x y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    K x y o →
      K x z o →
        K y z o →
          Concise.NativeIncidencePlane.Radial (fun a b => K a b o) x u →
            K u x a →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                    K)
                  e false u x b →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e false a b o →
                  ((∃ v w,
                      Concise.NativeIncidencePlane.Radial (fun a b => K a b o) y v ∧
                        Concise.NativeIncidencePlane.Radial (fun a b => K a b o) z w ∧
                          K u v o ∧ K u w o ∧ K v w o) ↔
                    ∃ i,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseImage
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e i ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                            K)
                          e i x u)
```

Local dependencies include `along_scale`, `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_edge_product`, `signed_inverse_pole`, `signed_link_value`, `signed_nested_pole`, `signed_phase_read`, `signed_raw_alignment`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_triangle_diagonal`, `signed_unit_swap`, `signed_zero_unit`.

### [signed_triangle_roots](FrameNativeTest.lean#L79)

Lean theorem · axioms `[]` · 3,642 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    x ≠ o →
      ((have R := Concise.NativeIncidencePlane.Radial fun a b => K a b o;
        have L :=
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            e false;
        ∃ y z u v w a b,
          K x y o ∧
            K x z o ∧
              K y z o ∧ K u v o ∧ K u w o ∧ K v w o ∧ R x u ∧ R y v ∧ R z w ∧ K u x a ∧ L u x b ∧ L a b o) ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
          K)
```

Local dependencies include `along_scale`, `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_edge_product`, `signed_inverse_pole`, `signed_link_value`, `signed_nested_pole`, `signed_old_triangle`, `signed_one_triangle`, `signed_phase_read`, `signed_raw_alignment`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_triangle_diagonal`, `signed_unit_swap`, `signed_zero_unit`.


## FrameNativeFixed

### [signed_simultaneous_fixed](FrameNativeFixed.lean#L25)

Lean theorem · axioms `[]` · 3,642 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    have R := Concise.NativeIncidencePlane.Radial fun a b => K a b o;
    have L :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e false;
    have C := fun x u => x ≠ o ∧ u ≠ o ∧ R x u ∧ ∃ a b, K u x a ∧ L u x b ∧ L a b o;
    have step := fun M x u =>
      C x u ∧ ∀ (y z : X), K x y o → K x z o → ∃ v w, M y v ∧ M z w ∧ K u v o ∧ K u w o ∧ (K y z o → K v w o);
    have S := fun x u => C x u ∧ ∃ d, K x x d ∧ K u u d;
    (∀ (x u : X), step R x u ↔ S x u) ∧
      (∀ (x u : X), step C x u ↔ S x u) ∧
        (∀ (x u : X), step S x u ↔ S x u) ∧
          (∀ (x u : X), (∃ M, (∀ (y v : X), M y v → step M y v) ∧ M x u) ↔ S x u) ∧
            ∀ (x : X),
              x ≠ o →
                ((∃ u, S x u) ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
                    K)
```

Local dependencies include `along_scale`, `cancel_offset`, `compact_link`, `fixed_cubic`, `match_1_1`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_edge_product`, `signed_inverse_pole`, `signed_link_value`, `signed_nested_pole`, `signed_old_triangle`, `signed_one_triangle`, `signed_phase_read`, `signed_raw_alignment`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_triangle_diagonal`, `signed_unit_swap`, `signed_zero_unit`.


## FrameContact

### [pull_marks](FrameContact.lean#L17)

Lean theorem · axioms `[]` · 2,771 declarations in closure.

```lean
∀ {X : Type} {K T : X → X → X → Prop} {e f o : X} {d : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    d o = o →
      (∀ (x y z : X), T x y z ↔ K (d x) (d y) z) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
            T →
          ∃ g,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
              T e g o
```

### [pull_contact](FrameContact.lean#L34)

Lean theorem · axioms `[]` · 2,835 declarations in closure.

```lean
∀ {X : Type} {K T : X → X → X → Prop} {e f o c : X} {d : X → X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    d o = o →
      (∀ (y : X), ∃ x, d x = y) →
        (∀ (x y z : X), T x y z ↔ K (d x) (d y) z) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
              T →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ContactUnit
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                (d e) ∧
              (K (d e) (d e) c ↔ K e e c)
```

Local dependencies include `compact_link`, `pull_marks`.


## FrameImages

### [images_read](FrameImages.lean#L19)

Lean theorem · axioms `[]` · 2,748 declarations in closure.

```lean
∀ {X : Type} {K T : X → X → X → Prop} {D : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y z : X), T x y z ↔ ∃ a b, D x a ∧ D y b ∧ K a b z) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
          T →
        (∀ (x : X), ∃ y, D x y) ∧ ∀ (x y a b : X), D x a → D y b → ∀ (z : X), T x y z ↔ K a b z
```

### [images_pin](FrameImages.lean#L37)

Lean theorem · axioms `[]` · 2,772 declarations in closure.

```lean
∀ {X : Type} {K T : X → X → X → Prop} {D : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    D o o →
      (∀ (x y z : X), T x y z ↔ ∃ a b, D x a ∧ D y b ∧ K a b z) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
            T →
          ∃ g,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
              T e g o
```

Local dependencies include `images_read`.

### [images_unit](FrameImages.lean#L53)

Lean theorem · axioms `[]` · 2,836 declarations in closure.

```lean
∀ {X : Type} {K T : X → X → X → Prop} {D : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    D o o →
      (∀ (y : X), ∃ x, D x y) →
        (∀ (x y z : X), T x y z ↔ ∃ a b, D x a ∧ D y b ∧ K a b z) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
              T →
            (∀ (x u v : X),
                D x u →
                  D x v →
                    Concise.NativeIncidenceDiagram.LocalBook.SameRow
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      u v) ∧
              ∀ (u : X), D e u → ∀ (c : X), K u u c ↔ K e e c
```

Local dependencies include `compact_link`, `images_pin`, `images_read`.


## FrameRerun

### [collected_motion](FrameRerun.lean#L18)

Lean theorem · axioms `[]` · 2,850 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {D : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x : X), ∃ y, D x y) →
      (∀ (x u y v c : X), D x u → D y v → (K x y c ↔ K u v c)) →
        have T := fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z;
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
            T ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
              K T ∧
            D o o
```

### [images_recover](FrameRerun.lean#L41)

Lean theorem · axioms `[]` · 3,551 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    ∀ (u : X),
      have L :=
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
            K)
          e false;
      (∃ D,
          D o o ∧
            D e u ∧
              (∀ (y : X), ∃ x, D x y) ∧
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
                    fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z) ∧
                  Concise.NativeIncidencePlane.Radial (fun x y => K x y o) e u ∧
                    ∃ a b, K u e a ∧ L u e b ∧ L a b o) ↔
        ∃ i,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PhaseImage
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e i ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e i e u
```

Local dependencies include `cancel_offset`, `collected_motion`, `compact_link`, `fixed_cubic`, `images_pin`, `images_read`, `images_unit`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_whole_transport`, `signed_zero_unit`.

### [rerun_roots](FrameRerun.lean#L61)

Lean theorem · axioms `[]` · 3,872 declarations in closure.

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    have L :=
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
          K)
        e false;
    (∃ u D,
        D o o ∧
          D e u ∧
            (∀ (y : X), ∃ x, D x y) ∧
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
                  fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z) ∧
                Concise.NativeIncidencePlane.Radial (fun x y => K x y o) e u ∧
                  ∃ a b, K u e a ∧ L u e b ∧ L a b o) ↔
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
        K
```

Local dependencies include `cancel_offset`, `collected_motion`, `compact_link`, `fixed_cubic`, `images_pin`, `images_read`, `images_recover`, `images_unit`, `match_1_1`, `read_self`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_row_roots`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_whole_transport`, `signed_zero_unit`.


## FrameEvent

### [shared_event](FrameEvent.lean#L27)

Lean theorem · axioms `[]` · 3,094 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          have D := fun x y => G y e = -G x f ∧ G y f = G x e;
          have T := fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z;
          have L :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false;
          (∀ (x : X), ∃ y, D x y) ∧
            (∀ (y : X), ∃ x, D x y) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
                  T ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                    K T ∧
                  (∀ (x u y v z : X), D x u → D y v → (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)) ∧
                    (∀ (x u y : X), D x u → D u y → ∀ (z : X), G y z = -G x z) ∧
                      (∀ (x u y v : X),
                          D x u →
                            D y v →
                              Concise.ClaudeModel.det (G u e, G u f) (G v e, G v f) =
                                Concise.ClaudeModel.det (G x e, G x f) (G y e, G y f)) ∧
                        ∀ (x y z : X),
                          D x y → G y z = G x e * G f z + -(G x f * G e z) + (G f e + -G e f) * G x z
```

Local dependencies include `RowSpan`, `chart_labels`, `collected_motion`, `compact_link`, `contact_scalar`, `coordinate_rows`, `event_compact_graph`, `event_signed_graph`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.


## FrameArithmetic

### [axis_bridge](FrameArithmetic.lean#L26)

Lean theorem · axioms `[]` · 2,956 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
              K)
            Concise.ClaudeModel.Q fun x p => (G x e, G x f) = p
```

Local dependencies include `RowSpan`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`.

### [axis_code](FrameArithmetic.lean#L37)

Lean theorem · axioms `[]` · 2,960 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          (∀ (a : F),
              ∃ x,
                Concise.NativeIncidencePlane.Radial
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e x ∧
                  G x e = a) ∧
            (∀ (x : X),
                Concise.NativeIncidencePlane.Radial
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e x ↔
                  G x f = 𝟘) ∧
              ∀ (x y : X),
                Concise.NativeIncidencePlane.Radial
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                      K)
                    e x →
                  Concise.NativeIncidencePlane.Radial
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e y →
                    G x e = G y e → x = y
```

Local dependencies include `RowSpan`, `axis_bridge`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `match_1_1`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_push_radial`, `xfer_radial`.

### [pairing_readback](FrameArithmetic.lean#L59)

Lean theorem · axioms `[]` · 2,963 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          ∀ (x y z : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e x y z ↔
              (G z e, G z f) = (G x y, 𝟘)
```

Local dependencies include `RowSpan`, `axis_bridge`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_pairing`, `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_scale`, `xfer_radial`, `xfer_scale`.

### [scalar_readback](FrameArithmetic.lean#L75)

Lean theorem · axioms `[]` · 2,971 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {x y : X} {K : X → X → X → Prop}
  {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.NativeIncidencePlane.Radial
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e x →
            Concise.NativeIncidencePlane.Radial
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                  K)
                e y →
              ∀ (z : X),
                (Concise.NativeIncidencePlane.Plus
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                        K)
                      e f x y z ↔
                    (G z e, G z f) = (G x e + G y e, 𝟘)) ∧
                  (Concise.NativeIncidencePlane.Times
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e f x y z ↔
                      (G z e, G z f) = (G x e * G y e, 𝟘)) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e f x z ↔
                      (G z e, G z f) = ((G x e)†, 𝟘))
```

Local dependencies include `RowSpan`, `axis_bridge`, `axis_code`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `match_1_1`, `negative_pencils`, `negative_turn_rows`, `pairing_readback`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_times`.


## FrameUnique

### [align_pairings](FrameUnique.lean#L30)

Lean theorem · axioms `[]` · 2,966 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X}
  {A : Type} [inst_1 : Concise.ClaudeModel.Fld A] {H : X → X → A},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          (∀ (x y : X), K x y o ↔ H x y = -𝟙) →
            (∀ (x y : X), (H x y)† = H y x) →
              Concise.FieldModel.EventFrame.RowSpan H →
                have I := fun a b =>
                  ∃ x,
                    Concise.NativeIncidencePlane.Radial
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e x ∧
                      G x e = a ∧ H x e = b;
                (∀ (a : F), ∃ b, I a b) ∧
                  (∀ (b : A), ∃ a, I a b) ∧
                    (∀ (a : F) (b c : A), I a b → I a c → b = c) ∧
                      (∀ (a b : F) (c : A), I a c → I b c → a = b) ∧
                        (∀ (x y : X), I (G x y) (H x y)) ∧ I 𝟘 𝟘 ∧ I 𝟙 𝟙
```

Local dependencies include `RowSpan`, `axis_bridge`, `axis_code`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `match_1_1`, `negative_pencils`, `negative_turn_rows`, `pairing_readback`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_pairing`, `xfer_push_dilation`, `xfer_push_radial`, `xfer_push_scale`, `xfer_radial`, `xfer_scale`.

### [align_laws](FrameUnique.lean#L64)

Lean theorem · axioms `[]` · 2,973 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X}
  {A : Type} [inst_1 : Concise.ClaudeModel.Fld A] {H : X → X → A},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          (∀ (x y : X), K x y o ↔ H x y = -𝟙) →
            (∀ (x y : X), (H x y)† = H y x) →
              Concise.FieldModel.EventFrame.RowSpan H →
                have I := fun a b =>
                  ∃ x,
                    Concise.NativeIncidencePlane.Radial
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                          K)
                        e x ∧
                      G x e = a ∧ H x e = b;
                (∀ (a : F) (b : A) (c : F) (d : A),
                    I a b → I c d → I (a + c) (b + d) ∧ I (a * c) (b * d) ∧ I a† b†) ∧
                  ∀ (J : F → A → Prop),
                    (∀ (x y : X), J (G x y) (H x y)) →
                      (∀ (a : F) (b c : A), J a b → J a c → b = c) → ∀ (a : F) (b : A), J a b ↔ I a b
```

Local dependencies include `RowSpan`, `align_pairings`, `axis_bridge`, `axis_code`, `compact_link`, `contact_scalar`, `coordinate_rows`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `match_1_1`, `negative_pencils`, `negative_turn_rows`, `pairing_readback`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `scalar_readback`, `unit_representation`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_times`.


## FrameBoost

### [frame_height](FrameBoost.lean#L13)

Lean theorem · axioms `[]` · 90 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F}, b ≠ 𝟘 → a * a + -(b * b) = 𝟙 → a ≠ 𝟙
```

### [frame_axis](FrameBoost.lean#L20)

Lean theorem · axioms `[]` · 135 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b x y : F},
  a† = a →
    a ≠ 𝟙 →
      Concise.ClaudeModel.kk (𝟘, x, y) (𝟘, x, y) =
          Concise.ClaudeModel.kk (𝟙, Concise.ClaudeModel.po) (𝟙, Concise.ClaudeModel.po) →
        Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b (𝟘, x, y)) (𝟘, x, y) =
            Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po))
              (𝟙, Concise.ClaudeModel.po) →
          x * x† = 𝟙 ∧ y = 𝟘
```

### [frame_order](FrameBoost.lean#L44)

Lean theorem · axioms `[]` · 120 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b x y : F},
  b ≠ 𝟘 →
    Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b (𝟘, x, y)) (-𝟙, Concise.ClaudeModel.po) =
        Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po)) (𝟘, x, y) →
      (Concise.ClaudeModel.cu x)† = -Concise.ClaudeModel.cu x
```

### [frame_cube_phase](FrameBoost.lean#L54)

Lean theorem · axioms `[]` · 92 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x : F},
  x * x† = 𝟙 →
    (Concise.ClaudeModel.cu x)† = -Concise.ClaudeModel.cu x →
      Concise.ClaudeModel.cu x * Concise.ClaudeModel.cu x = -𝟙
```

### [frame_zero](FrameBoost.lean#L65)

Lean theorem · axioms `[]` · 115 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (P : Concise.ClaudeModel.P3 F),
  Concise.ClaudeModel.kk P (𝟙, Concise.ClaudeModel.po) = 𝟘 ↔ P.fst = 𝟘
```

### [frame_read](FrameBoost.lean#L79)

Lean theorem · axioms `[]` · 258 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† = a →
    b ≠ 𝟘 →
      a * a + -(b * b) = 𝟙 →
        ∀ (P : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.kk P (𝟙, Concise.ClaudeModel.po) = 𝟘 →
            Concise.ClaudeModel.kk P P =
                Concise.ClaudeModel.kk (𝟙, Concise.ClaudeModel.po) (𝟙, Concise.ClaudeModel.po) →
              Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b P) P =
                  Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po))
                    (𝟙, Concise.ClaudeModel.po) →
                Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b P) (-𝟙, Concise.ClaudeModel.po) =
                    Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po))
                      P →
                  P.fst = 𝟘 ∧
                    P.snd.snd = 𝟘 ∧
                      P.snd.fst * P.snd.fst† = 𝟙 ∧
                        (Concise.ClaudeModel.cu P.snd.fst)† = -Concise.ClaudeModel.cu P.snd.fst ∧
                          Concise.ClaudeModel.cu P.snd.fst * Concise.ClaudeModel.cu P.snd.fst = -𝟙 ∧
                            Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po
                              Concise.ClaudeModel.pe
                              (Concise.ClaudeModel.sm (Concise.ClaudeModel.cu P.snd.fst)
                                Concise.ClaudeModel.pe)
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `frame_axis`, `frame_cube_phase`, `frame_height`, `frame_order`, `frame_zero`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.


## FrameSquare

### [frame_action](FrameSquare.lean#L14)

Lean theorem · axioms `[]` · 136 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {i : F},
  i * i = -𝟙 →
    ∀ (Z : Concise.ClaudeModel.P3 F),
      Concise.FieldModel.PhaseGrowth.fullCompact 𝟘 𝟙 (i, 𝟘) Z = (i * Z.snd.fst, i * Z.fst, Z.snd.snd)
```

### [frame_commute](FrameSquare.lean#L32)

Lean theorem · axioms `[]` · 150 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {i : F},
  i * i = -𝟙 →
    have G := Concise.FieldModel.PhaseGrowth.fullCompact 𝟘 𝟙 (i, 𝟘);
    G (𝟙, Concise.ClaudeModel.po) = (𝟘, i, 𝟘) ∧
      G (G (𝟙, Concise.ClaudeModel.po)) = (-𝟙, Concise.ClaudeModel.po) ∧
        (∀ (X Y : Concise.ClaudeModel.P3 F),
            Concise.ClaudeModel.hh (G X) (G Y) = Concise.ClaudeModel.hh X Y) ∧
          (∀ (X Y : Concise.ClaudeModel.P3 F),
              Concise.ClaudeModel.kk (G X) (G Y) = Concise.ClaudeModel.kk X Y) ∧
            ∀ (c d : F) (Z : Concise.ClaudeModel.P3 F),
              Concise.ClaudeModel.CycleForms.H c d (G Z) = G (Concise.ClaudeModel.CycleForms.H c d Z)
```

Local dependencies include `frame_action`.

### [frame_square_read](FrameSquare.lean#L62)

Lean theorem · axioms `[]` · 259 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† = a →
    b ≠ 𝟘 →
      a * a + -(b * b) = 𝟙 →
        ∀ (G : Concise.ClaudeModel.P3 F → Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.kk (G (𝟙, Concise.ClaudeModel.po)) (𝟙, Concise.ClaudeModel.po) = 𝟘 →
            G (G (𝟙, Concise.ClaudeModel.po)) = (-𝟙, Concise.ClaudeModel.po) →
              Concise.ClaudeModel.CycleForms.H a b (G (𝟙, Concise.ClaudeModel.po)) =
                  G (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po)) →
                Concise.ClaudeModel.kk (G (𝟙, Concise.ClaudeModel.po)) (G (𝟙, Concise.ClaudeModel.po)) =
                    Concise.ClaudeModel.kk (𝟙, Concise.ClaudeModel.po) (𝟙, Concise.ClaudeModel.po) →
                  Concise.ClaudeModel.kk
                        (G (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po)))
                        (G (𝟙, Concise.ClaudeModel.po)) =
                      Concise.ClaudeModel.kk
                        (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po))
                        (𝟙, Concise.ClaudeModel.po) →
                    Concise.ClaudeModel.kk
                          (G (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po)))
                          (G (G (𝟙, Concise.ClaudeModel.po))) =
                        Concise.ClaudeModel.kk
                          (Concise.ClaudeModel.CycleForms.H a b (𝟙, Concise.ClaudeModel.po))
                          (G (𝟙, Concise.ClaudeModel.po)) →
                      have P := G (𝟙, Concise.ClaudeModel.po);
                      P.snd.snd = 𝟘 ∧
                        P.snd.fst * P.snd.fst† = 𝟙 ∧
                          Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po
                            Concise.ClaudeModel.pe
                            (Concise.ClaudeModel.sm (Concise.ClaudeModel.cu P.snd.fst) Concise.ClaudeModel.pe)
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `frame_axis`, `frame_cube_phase`, `frame_height`, `frame_order`, `frame_read`, `frame_zero`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [frame_cell_iff](FrameSquare.lean#L79)

Lean theorem · axioms `[]` · 273 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† = a →
    b ≠ 𝟘 →
      a * a + -(b * b) = 𝟙 →
        ∀ (X Y : Concise.ClaudeModel.Pt F),
          have E := (𝟙, Concise.ClaudeModel.po);
          Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X Y ↔
            X ≠ Concise.ClaudeModel.po ∧
              ∃ P,
                Concise.ClaudeModel.kk P E = 𝟘 ∧
                  Concise.ClaudeModel.kk P P = Concise.ClaudeModel.kk E E ∧
                    Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b P) P =
                        Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b E) E ∧
                      Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b P)
                            (-𝟙, Concise.ClaudeModel.po) =
                          Concise.ClaudeModel.kk (Concise.ClaudeModel.CycleForms.H a b E) P ∧
                        Y = Concise.ClaudeModel.sm (Concise.ClaudeModel.cu P.snd.fst) X
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `frame_action`, `frame_axis`, `frame_commute`, `frame_cube_phase`, `frame_height`, `frame_order`, `frame_read`, `frame_zero`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `opposite_branch`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [frame_square_iff](FrameSquare.lean#L109)

Lean theorem · axioms `[]` · 273 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  a† = a →
    b ≠ 𝟘 →
      a * a + -(b * b) = 𝟙 →
        have E := (𝟙, Concise.ClaudeModel.po);
        (∃ X Y,
            Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X Y) ↔
          ∃ G,
            Concise.ClaudeModel.kk (G E) E = 𝟘 ∧
              G (G E) = (-𝟙, Concise.ClaudeModel.po) ∧
                Concise.ClaudeModel.CycleForms.H a b (G E) = G (Concise.ClaudeModel.CycleForms.H a b E) ∧
                  ∀ (Z W : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.kk (G Z) (G W) = Concise.ClaudeModel.kk Z W
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `frame_action`, `frame_axis`, `frame_commute`, `frame_cube_phase`, `frame_height`, `frame_order`, `frame_read`, `frame_square_read`, `frame_zero`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [frame_example_iff](FrameSquare.lean#L126)

Lean theorem · axioms `[]` · 282 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have E := (𝟙, Concise.ClaudeModel.po);
  have B :=
    Concise.ClaudeModel.CycleForms.H
      ((Concise.ClaudeModel.four + 𝟙) * Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.three)
      (Concise.ClaudeModel.four * Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.three);
  (∃ X Y,
      Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X Y) ↔
    (∀ (Z W : Concise.ClaudeModel.P3 F), Concise.ClaudeModel.hh (B Z) W = Concise.ClaudeModel.hh Z (B W)) ∧
      (∀ (Z W : Concise.ClaudeModel.P3 F),
          Concise.ClaudeModel.CycleForms.hhMinus (B Z) (B W) = Concise.ClaudeModel.CycleForms.hhMinus Z W) ∧
        (∀ (Z W : Concise.ClaudeModel.P3 F),
            Concise.ClaudeModel.CycleForms.kkMinus (B Z) (B W) = Concise.ClaudeModel.CycleForms.kkMinus Z W) ∧
          ∃ G,
            Concise.ClaudeModel.kk (G E) E = 𝟘 ∧
              G (G E) = (-𝟙, Concise.ClaudeModel.po) ∧
                B (G E) = G (B E) ∧
                  ∀ (Z W : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.kk (G Z) (G W) = Concise.ClaudeModel.kk Z W
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `frame_action`, `frame_axis`, `frame_commute`, `frame_cube_phase`, `frame_height`, `frame_order`, `frame_read`, `frame_square_iff`, `frame_square_read`, `frame_zero`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.


## FramePull

### [pull_scale](FramePull.lean#L22)

Lean theorem · axioms `[]` · 3,092 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a : F}
  {d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F},
  (∀ (X : Concise.ClaudeModel.Pt F), d X = Concise.ClaudeModel.sm a X) →
    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          fun X Y => Concise.FieldModel.compactPoint (d X) (d Y)) ↔
      a * a† = 𝟙)
```

Local dependencies include `compact_link`, `pull_contact`, `pull_marks`.

### [pull_operator](FramePull.lean#L59)

Lean theorem · axioms `[]` · 3,110 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F),
  (∀ (v w : Concise.ClaudeModel.Pt F) (z : Concise.ClaudeModel.P3 F),
        Concise.ClaudeModel.CycleForms.compact (d v) (Concise.ClaudeModel.CycleForms.boost w z) =
          Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (d w) z)) ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
          fun X Y => Concise.FieldModel.compactPoint (d X) (d Y)) ↔
    Concise.ClaudeModel.CycleForms.Compatible d
```

Local dependencies include `compact_link`, `pull_contact`, `pull_marks`, `pull_scale`.

### [pull_recurrent](FramePull.lean#L77)

Lean theorem · axioms `[]` · 3,163 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U ↔
    X ≠ Concise.ClaudeModel.po ∧
      ∃ d,
        U = d X ∧
          (∀ (v w : Concise.ClaudeModel.Pt F) (z : Concise.ClaudeModel.P3 F),
              Concise.ClaudeModel.CycleForms.compact (d v) (Concise.ClaudeModel.CycleForms.boost w z) =
                Concise.ClaudeModel.CycleForms.boost v (Concise.ClaudeModel.CycleForms.compact (d w) z)) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                fun Y Z => Concise.FieldModel.compactPoint (d Y) (d Z))
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_link`, `compact_triangle`, `compatible_cell`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `pull_contact`, `pull_marks`, `pull_operator`, `pull_scale`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [pull_probe](FramePull.lean#L87)

Lean theorem · axioms `[]` · 3,106 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {d : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F},
  d Concise.ClaudeModel.po = Concise.ClaudeModel.po →
    (∀ (Y : Concise.ClaudeModel.Pt F), ∃ X, d X = Y) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
            fun X Y => Concise.FieldModel.compactPoint (d X) (d Y)) →
        (Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
            Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Concise.ClaudeModel.pe
            (d Concise.ClaudeModel.pe) ↔
          (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                  (𝟘, Concise.ClaudeModel.pe))).snd =
            (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                  (𝟘, Concise.ClaudeModel.pe))).snd)
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_iff_self`, `candidate_read`, `compact_link`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pole_on_ray`, `pull_contact`, `pull_marks`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `self_probe`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [pull_at_mark](FramePull.lean#L107)

Lean theorem · axioms `[]` · 3,173 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {U : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
      Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Concise.ClaudeModel.pe U ↔
    Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po Concise.ClaudeModel.pe U ∧
      ∃ d,
        d Concise.ClaudeModel.pe = U ∧
          d Concise.ClaudeModel.po = Concise.ClaudeModel.po ∧
            (∀ (Y : Concise.ClaudeModel.Pt F), ∃ X, d X = Y) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                  fun X Y => Concise.FieldModel.compactPoint (d X) (d Y))
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_iff_self`, `candidate_read`, `compact_link`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `full_transport`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_tables`, `pole_on_ray`, `pull_contact`, `pull_marks`, `pull_operator`, `pull_probe`, `pull_scale`, `radial_cell`, `recurrent_diagonal`, `recurrent_fixed`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `self_probe`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [pull_exists](FramePull.lean#L125)

Lean theorem · axioms `[]` · 3,174 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  (∃ X U,
      Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
        Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po X U) ↔
    ∃ d,
      d Concise.ClaudeModel.po = Concise.ClaudeModel.po ∧
        (∀ (Y : Concise.ClaudeModel.Pt F), ∃ X, d X = Y) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                fun X Y => Concise.FieldModel.compactPoint (d X) (d Y)) ∧
            (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                  (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                    (𝟘, Concise.ClaudeModel.pe))).snd =
              (Concise.ClaudeModel.CycleForms.boost Concise.ClaudeModel.pe
                  (Concise.ClaudeModel.CycleForms.compact (d Concise.ClaudeModel.pe)
                    (𝟘, Concise.ClaudeModel.pe))).snd
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_iff_self`, `candidate_read`, `compact_link`, `compact_triangle`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `full_transport`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_tables`, `pole_on_ray`, `pull_at_mark`, `pull_contact`, `pull_marks`, `pull_operator`, `pull_probe`, `pull_scale`, `radial_cell`, `recurrent_diagonal`, `recurrent_fixed`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `self_probe`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.


## FrameDiagonal

### [pull_twin_read](FrameDiagonal.lean#L23)

Lean theorem · axioms `[]` · 156 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F} {X : Concise.ClaudeModel.Pt F},
  X ≠ Concise.ClaudeModel.po →
    a† * b = 𝟙 →
      Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm a X) (Concise.ClaudeModel.sm a X) =
          Concise.FieldModel.compactPoint (Concise.ClaudeModel.sm b X) (Concise.ClaudeModel.sm b X) →
        a = b
```

Local dependencies include `Cone`, `cone_one`, `cone_strict`, `cross_reverse`, `crossed_norms`, `crossed_unit`.

### [pull_single_iff](FrameDiagonal.lean#L42)

Lean theorem · axioms `[]` · 258 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (Y U : Concise.ClaudeModel.Pt F),
      M Y U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M Y U) →
    X ≠ Concise.ClaudeModel.po →
      ((∀ (U V : Concise.ClaudeModel.Pt F),
          M X U → M X V → Concise.FieldModel.compactPoint U U = Concise.FieldModel.compactPoint V V) ↔
        ∀ (Y U : Concise.ClaudeModel.Pt F),
          M Y U →
            Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M Y U)
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_one`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `pull_twin_read`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [pull_shared_contact](FrameDiagonal.lean#L57)

Lean theorem · axioms `[]` · 130 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {U V W : Concise.ClaudeModel.Pt F},
  Concise.FieldModel.compactPoint (Concise.FieldModel.compactPoint U U) W = Concise.ClaudeModel.po →
    Concise.FieldModel.compactPoint (Concise.FieldModel.compactPoint V V) W = Concise.ClaudeModel.po →
      Concise.FieldModel.compactPoint U U = Concise.FieldModel.compactPoint V V
```

Local dependencies include `zero_cell`.

### [pull_single_contact](FrameDiagonal.lean#L73)

Lean theorem · axioms `[]` · 262 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (Y U : Concise.ClaudeModel.Pt F),
      M Y U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M Y U) →
    X ≠ Concise.ClaudeModel.po →
      ((∃ W,
          ∀ (U : Concise.ClaudeModel.Pt F),
            M X U →
              Concise.FieldModel.compactPoint (Concise.FieldModel.compactPoint U U) W =
                Concise.ClaudeModel.po) ↔
        ∀ (Y U : Concise.ClaudeModel.Pt F),
          M Y U →
            Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M Y U)
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_one`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `diag_live`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `pull_shared_contact`, `pull_single_iff`, `pull_twin_read`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `zero_cell`.

### [pull_visible_iff](FrameDiagonal.lean#L89)

Lean theorem · axioms `[]` · 3,102 declarations in closure.

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X : Concise.ClaudeModel.Pt F}
  {M : Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Prop},
  (∀ (Y U : Concise.ClaudeModel.Pt F),
      M Y U →
        Concise.FieldModel.SectionGlue.Update Concise.FieldModel.compactPoint
          Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M Y U) →
    X ≠ Concise.ClaudeModel.po →
      ((∀ (U V : Concise.ClaudeModel.Pt F),
          M X U →
            M X V →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Visible
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
                  Concise.FieldModel.compactPoint)
                Concise.ClaudeModel.pe Concise.ClaudeModel.pf (Concise.FieldModel.compactPoint U U) V) ↔
        ∀ (Y U : Concise.ClaudeModel.Pt F),
          M Y U →
            Concise.FieldModel.SectionGlue.Reuse Concise.FieldModel.compactPoint
              Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po M Y U)
```

Local dependencies include `Candidate`, `Cone`, `Recurrent`, `Reuse`, `Update`, `adjacent_scales`, `candidate_read`, `compact_triangle`, `cone_complement`, `cone_one`, `cone_strict`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `edge_live`, `edge_swap`, `even_transfer`, `fixed_from_forward`, `force_next`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `paired_equal`, `pole_on_ray`, `pull_single_iff`, `pull_twin_read`, `radial_cell`, `recurrent_diagonal`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `visible_cone`, `visible_self`, `zero_cell`.


## FrameSelection

### [frame_centre](FrameSelection.lean#L33)

Lean theorem · axioms `[]` · 3,338 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
              K ↔
            ∃ i, i * i = -𝟙 ∧ i† = -i)
```

Local dependencies include `RowSpan`, `chart_labels`, `compact_link`, `contact_scalar`, `coordinate_rows`, `event_compact_graph`, `event_signed_graph`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.

### [frame_recurrence](FrameSelection.lean#L56)

Lean theorem · axioms `[]` · 3,413 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
              K ↔
            ∃ x y,
              Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po x y)
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `RowSpan`, `Update`, `adjacent_scales`, `candidate_read`, `chart_labels`, `compact_link`, `compact_triangle`, `contact_scalar`, `coordinate_rows`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `event_compact_graph`, `event_signed_graph`, `fixed_from_forward`, `force_next`, `frame_centre`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_pencils`, `negative_turn_rows`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pencil_backward`, `pencil_forward`, `pole_on_ray`, `radial_cell`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `row_multiples`, `row_target`, `scalar_on_live`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `unit_representation`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`, `zero_cell`.

### [rerun_finite](FrameSelection.lean#L70)

Lean theorem · axioms `[]` · 4,211 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          have L :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false;
          have E := (𝟙, Concise.ClaudeModel.po);
          have J :=
            Concise.ClaudeModel.CycleForms.H
              ((Concise.ClaudeModel.four + 𝟙) * Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.three)
              (Concise.ClaudeModel.four * Concise.ClaudeModel.Fld.inv Concise.ClaudeModel.three);
          (∃ u D,
              D o o ∧
                D e u ∧
                  (∀ (y : X), ∃ x, D x y) ∧
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
                        fun x y z => ∃ a b, D x a ∧ D y b ∧ K a b z) ∧
                      Concise.NativeIncidencePlane.Radial (fun x y => K x y o) e u ∧
                        ∃ a b, K u e a ∧ L u e b ∧ L a b o) ↔
            (∀ (Z W : Concise.ClaudeModel.P3 F),
                Concise.ClaudeModel.hh (J Z) W = Concise.ClaudeModel.hh Z (J W)) ∧
              (∀ (Z W : Concise.ClaudeModel.P3 F),
                  Concise.ClaudeModel.CycleForms.hhMinus (J Z) (J W) =
                    Concise.ClaudeModel.CycleForms.hhMinus Z W) ∧
                (∀ (Z W : Concise.ClaudeModel.P3 F),
                    Concise.ClaudeModel.CycleForms.kkMinus (J Z) (J W) =
                      Concise.ClaudeModel.CycleForms.kkMinus Z W) ∧
                  ∃ U,
                    Concise.ClaudeModel.kk (U E) E = 𝟘 ∧
                      U (U E) = (-𝟙, Concise.ClaudeModel.po) ∧
                        J (U E) = U (J E) ∧
                          ∀ (Z W : Concise.ClaudeModel.P3 F),
                            Concise.ClaudeModel.kk (U Z) (U W) = Concise.ClaudeModel.kk Z W
```

Local dependencies include `Candidate`, `Recurrent`, `Reuse`, `RowSpan`, `Update`, `adjacent_scales`, `cancel_offset`, `candidate_read`, `chart_labels`, `collected_motion`, `compact_link`, `compact_triangle`, `contact_scalar`, `coordinate_rows`, `copy_branch`, `edge_live`, `edge_swap`, `even_transfer`, `event_compact_graph`, `event_signed_graph`, `fixed_cubic`, `fixed_from_forward`, `force_next`, `frame_action`, `frame_axis`, `frame_centre`, `frame_commute`, `frame_cube_phase`, `frame_example_iff`, `frame_height`, `frame_order`, `frame_read`, `frame_recurrence`, `frame_square_iff`, `frame_square_read`, `frame_zero`, `images_pin`, `images_read`, `images_recover`, `images_unit`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `mirror_cube`, `negative_cell`, `negative_pencils`, `negative_turn_rows`, `negative_zero`, `nested_pole`, `one_triangle`, `orbit_pair`, `pencil_backward`, `pencil_forward`, `pole_on_ray`, `radial_cell`, `read_self`, `recurrent_read`, `rerun_roots`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `row_multiples`, `row_target`, `scalar_on_live`, `signed_cell_iff`, `signed_cubes_adjoint`, `signed_different`, `signed_inverse_pole`, `signed_nested_pole`, `signed_regroup`, `signed_row_roots`, `signed_scale_diagonal`, `signed_scale_pole`, `signed_scale_selection`, `signed_scaled_pair`, `signed_trace_zero`, `signed_unit_swap`, `signed_whole_transport`, `signed_zero_unit`, `skew_edge`, `skew_partner`, `sm_live`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `unit_representation`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`, `zero_cell`.

### [frame_real_excluded](FrameSelection.lean#L87)

Lean theorem · axioms `[]` · 3,340 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          (∀ (a : F), a† = a) →
            ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
                K
```

Local dependencies include `RowSpan`, `chart_labels`, `compact_link`, `contact_scalar`, `coordinate_rows`, `event_compact_graph`, `event_signed_graph`, `frame_centre`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `opposite_branch`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `unit_representation`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.


## FrameExamples

### [model_span](FrameExamples.lean#L29)

Lean theorem · axioms `[]` · 89 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F], Concise.FieldModel.EventFrame.RowSpan Concise.ClaudeModel.h
```

Local dependencies include `RowSpan`.

### [generated_turn](FrameExamples.lean#L35)

Lean theorem · axioms `[]` · 2,983 declarations in closure.

```lean
∀ (F : Type) [inst : Concise.ClaudeModel.Fld F],
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  have q := fun x => (-x.snd, x.fst);
  Concise.FieldModel.EventFrame.Generated Concise.ClaudeModel.h q Concise.ClaudeModel.pf
      Concise.ClaudeModel.pe ∧
    (∀ (x y : Concise.ClaudeModel.Pt F), Concise.ClaudeModel.det (q x) (q y) = Concise.ClaudeModel.det x y) ∧
      (∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.FieldModel.compactPoint (q x) (q y) = Concise.FieldModel.compactPoint x y ∧
            Concise.FieldModel.PhaseGrowth.negPoint (q x) (q y) =
              Concise.FieldModel.PhaseGrowth.negPoint x y) ∧
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
            K fun x y z => K (q x) (q y) z) ∧
          (∀ (x : Concise.ClaudeModel.Pt F), q (q (q (q x))) = x) ∧
            ∀ (x : Concise.ClaudeModel.Pt F), q x = x → x = Concise.ClaudeModel.po
```

Local dependencies include `Generated`.

### [twist_event](FrameExamples.lean#L68)

Lean theorem · axioms `[]` · 5,374 declarations in closure.

```lean
∃ F x,
  have K :=
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
      Concise.FieldModel.compactPoint;
  have q := fun x_1 => (-x_1.snd, x_1.fst);
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
    Concise.FieldModel.EventFrame.RowSpan Concise.ClaudeModel.h ∧
      Concise.FieldModel.EventFrame.Generated Concise.ClaudeModel.h q Concise.ClaudeModel.pf
          Concise.ClaudeModel.pe ∧
        (∀ (x_1 y : Concise.ClaudeModel.Pt F),
            Concise.ClaudeModel.det (q x_1) (q y) = Concise.ClaudeModel.det x_1 y) ∧
          (∀ (x_1 y : Concise.ClaudeModel.Pt F),
              Concise.FieldModel.compactPoint (q x_1) (q y) = Concise.FieldModel.compactPoint x_1 y ∧
                Concise.FieldModel.PhaseGrowth.negPoint (q x_1) (q y) =
                  Concise.FieldModel.PhaseGrowth.negPoint x_1 y) ∧
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                K fun x y z => K (q x) (q y) z) ∧
              (∀ (x : Concise.ClaudeModel.Pt F), q (q (q (q x))) = x) ∧
                (∀ (x_1 : Concise.ClaudeModel.Pt F), q x_1 = x_1 → x_1 = Concise.ClaudeModel.po) ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
                      K ∧
                    Concise.FieldModel.PhaseGrowth.Reproducing F ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History.Continues
                          K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
                        (∀ (x_1 : Concise.ClaudeModel.Pt F),
                            x_1 ≠ Concise.ClaudeModel.po →
                              ∃ u,
                                Concise.FieldModel.SectionGlue.Candidate Concise.FieldModel.compactPoint
                                  Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po x_1 u) ∧
                          ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
                              K
```

Local dependencies include `Candidate`, `Cone`, `Generated`, `Recurrent`, `Replies`, `Reuse`, `RowSpan`, `Update`, `adjacent_scales`, `all_history`, `approach_return`, `approximation_without_phase`, `candidate_read`, `candidate_supply`, `cell_selection`, `choose_resolution`, `coeffs`, `col_live`, `compact_triangle`, `cone_chain`, `cone_complement`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_zero`, `copy_branch`, `cross_reverse`, `crossed_norms`, `crossed_unit`, `cubic_error`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `edge_live`, `edge_swap`, `eigen_perp`, `even_transfer`, `eventual_gap`, `eventual_middle`, `exchange_line`, `fixed_from_forward`, `force_next`, `gap_advances`, `gap_iff`, `generated_turn`, `greatest_step`, `individual_without_reuse`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `middle_error`, `mirror_cube`, `mixed_self`, `model_span`, `near_reply`, `negative_cell`, `negative_zero`, `nested_pole`, `nested_step`, `next_slope`, `norm_probe`, `old_resolution`, `old_scale_iff`, `one_resolution`, `one_triangle`, `orbit_pair`, `paired_equal`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `recurrent_diagonal`, `recurrent_iff_reply`, `recurrent_read`, `reflect_cube`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `scalar_of_ray`, `scalar_on_live`, `self_cube_one`, `skew_cells`, `skew_diagonal`, `skew_edge`, `skew_partner`, `slope_contract`, `slope_facts`, `slope_later`, `slope_order`, `slope_rate`, `slope_unit_error`, `sm_live`, `stage_two_iff`, `start_slopes`, `step_unique`, `strict_improvement`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `twin_gap`, `two_cells`, `unit_iff_perp`, `unit_reply`, `visible_cone`, `visible_scale`, `visible_self`, `visible_twins`, `weighted_shift`, `zero_cell`.

### [constructed_event](FrameExamples.lean#L89)

Lean theorem · axioms `[]` · 5,425 declarations in closure.

```lean
let F := Concise.FieldModel.Euclid.Complex;
have K :=
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Probes.Entries
    Concise.FieldModel.compactPoint;
have q := fun x => (-x.snd, x.fst);
Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
    K Concise.ClaudeModel.pe Concise.ClaudeModel.pf Concise.ClaudeModel.po ∧
  Concise.FieldModel.EventFrame.RowSpan Concise.ClaudeModel.h ∧
    Concise.FieldModel.EventFrame.Generated Concise.ClaudeModel.h q Concise.ClaudeModel.pf
        Concise.ClaudeModel.pe ∧
      (∀ (x y : Concise.ClaudeModel.Pt F),
          Concise.ClaudeModel.det (q x) (q y) = Concise.ClaudeModel.det x y) ∧
        (∀ (x y : Concise.ClaudeModel.Pt F),
            Concise.FieldModel.compactPoint (q x) (q y) = Concise.FieldModel.compactPoint x y ∧
              Concise.FieldModel.PhaseGrowth.negPoint (q x) (q y) =
                Concise.FieldModel.PhaseGrowth.negPoint x y) ∧
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
              K fun x y z => K (q x) (q y) z) ∧
            (∀ (x : Concise.ClaudeModel.Pt F), q (q (q (q x))) = x) ∧
              (∀ (x : Concise.ClaudeModel.Pt F), q x = x → x = Concise.ClaudeModel.po) ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range.Unique
                    K ∧
                  Concise.FieldModel.PhaseGrowth.Reproducing F ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
                        K ∧
                      ∀ (x : Concise.ClaudeModel.Pt F),
                        x ≠ Concise.ClaudeModel.po →
                          ∃ a b,
                            a ≠ b ∧
                              ∀ (y : Concise.ClaudeModel.Pt F),
                                Concise.FieldModel.SectionGlue.Recurrent Concise.FieldModel.compactPoint
                                    Concise.FieldModel.PhaseGrowth.negPoint Concise.ClaudeModel.po x y ↔
                                  y = a ∨ y = b
```

Local dependencies include `Between`, `Candidate`, `Cone`, `Generated`, `Recurrent`, `Replies`, `Reuse`, `RowSpan`, `Update`, `adjacent_scales`, `all_columns`, `all_history`, `candidate_read`, `cell_selection`, `chart_meet`, `coeffs`, `col_live`, `column_accuracy`, `compact_triangle`, `cone_chain`, `cone_diff`, `cone_divide`, `cone_fixed`, `cone_forces`, `cone_inv`, `cone_join`, `cone_one`, `cone_prod`, `cone_sq`, `cone_strict`, `cone_two`, `cone_up`, `cone_zero`, `copy_branch`, `cubic_grid`, `diag_live`, `diag_order`, `disjoint_iff_aligned`, `disjoint_iff_silent`, `edge_live`, `edge_swap`, `eigen_perp`, `enclosed_error`, `error_rate`, `euclid_normal`, `even_transfer`, `exchange_line`, `fixed_from_forward`, `force_next`, `gap_advances`, `gap_iff`, `generated_turn`, `invDiag`, `inv_data`, `limitsAt`, `mark`, `mark_arch`, `mark_bound_norm`, `mark_norm`, `mark_recovered`, `mark_succ`, `mark_zero`, `match_1_1`, `match_1_1`, `match_1_1`, `match_1_3`, `meeting_root`, `meeting_unique`, `mirror_cube`, `mixed_self`, `model_span`, `negative_cell`, `negative_zero`, `nested_pole`, `nested_step`, `next_slope`, `one_triangle`, `opposite_branch`, `orbit_pair`, `ordered_recurrence`, `plane_separates`, `pole_on_ray`, `radial_cell`, `ray_line`, `ray_of_outputs`, `ray_orthogonal`, `ray_polarity`, `ray_test`, `recurrent_diagonal`, `recurrent_fixed`, `recurrent_read`, `reuse_fixed`, `reuse_turn`, `reuse_update`, `root_enclosed`, `scalar_of_ray`, `scalar_on_live`, `self_cube_one`, `skew_cells`, `skew_edge`, `skew_partner`, `slope_contract`, `slope_facts`, `slope_order`, `slope_rate`, `sm_live`, `start_slopes`, `step_unique`, `transfer_mark`, `triangle_rigidity`, `triangle_unit`, `turn_graph`, `two_cells`, `two_orientations`, `unique_normalizer`, `unit_iff_perp`, `unit_reply`, `zero_cell`.


## FrameSummary

### [contact_recovery](FrameSummary.lean#L31)

Lean theorem · axioms `[]` · 3,571 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {K : X → X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          have B := fun x => (G x e, G x f);
          have J := fun x y => G y e = -G x f ∧ G y f = G x e;
          have T := fun x y z => ∃ a b, J x a ∧ J y b ∧ K a b z;
          have L :=
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                K)
              e false;
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.IntrinsicChart
              K e f o ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PointLogic
                K ∧
              B e = Concise.ClaudeModel.pe ∧
                B f = Concise.ClaudeModel.pf ∧
                  B o = Concise.ClaudeModel.po ∧
                    (∀ (p : Concise.ClaudeModel.Pt F), ∃ x, B x = p) ∧
                      (∀ (x y : X),
                          B x = B y ↔
                            Concise.NativeIncidenceDiagram.LocalBook.SameRow
                              (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                K)
                              x y) ∧
                        (∀ (x y : X), G x y = Concise.ClaudeModel.h (B x) (B y)) ∧
                          (∀ (x y z : X),
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing
                                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Links
                                    K)
                                  e x y z ↔
                                B z = (G x y, 𝟘)) ∧
                            (∀ (x y z : X), K x y z ↔ B z = (Concise.ClaudeModel.cu (𝟙 + G x y), 𝟘)) ∧
                              (∀ (x y z : X),
                                  L x y z ↔
                                    B z =
                                      (Concise.FieldModel.chartInv (Concise.ClaudeModel.cu (𝟙 + -G x y)),
                                        𝟘)) ∧
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.WholeComparison
                                    T ∧
                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                                      K T ∧
                                    (∀ (x u y v z : X),
                                        J x u → J y v → (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)) ∧
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.CentreRoots
                                          K ↔
                                        ∃ a, a * a = -𝟙 ∧ a† = -a)
```

Local dependencies include `RowSpan`, `axis_bridge`, `chart_labels`, `collected_motion`, `compact_link`, `contact_scalar`, `coordinate_rows`, `event_compact_graph`, `event_signed_graph`, `frame_centre`, `intrinsic_length_one`, `mark_expansion`, `marked_chart`, `marked_gram`, `negative_pencils`, `negative_turn_rows`, `pairing_readback`, `pencil_backward`, `pencil_forward`, `row_multiples`, `row_target`, `shared_event`, `unit_representation`, `xfer_cube`, `xfer_denom`, `xfer_domain`, `xfer_dual`, `xfer_form`, `xfer_metric`, `xfer_pairing`, `xfer_plus`, `xfer_push_dilation`, `xfer_push_probe`, `xfer_push_radial`, `xfer_push_scale`, `xfer_push_sum`, `xfer_push_times`, `xfer_radial`, `xfer_scale`, `xfer_star`, `xfer_times`, `xfer_via_all`, `xfer_via_exists`.

### [no_scalar_event](FrameSummary.lean#L70)

Lean theorem · axioms `[]` · 2,986 declarations in closure.

```lean
∀ {F X : Type} [inst : Concise.ClaudeModel.Fld F] {G : X → X → F} {q : X → X} {u v : X} {K : X → X → X → Prop}
  {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnsAt
      K e f o →
    (∀ (x y : X), K x y o ↔ G x y = -𝟙) →
      (∀ (x y : X), (G x y)† = G y x) →
        Concise.FieldModel.EventFrame.RowSpan G →
          Concise.FieldModel.EventFrame.Generated G q u v →
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release.Expands
                K fun x y z => K (q x) (q y) z) →
              ¬∃ a, ∀ (x y : X), G (q x) y = a * G x y
```

Local dependencies include `Generated`, `RowSpan`, `acted_multiple`, `anchor_nonzero`, `balanced_rows`, `block_formula`, `coincident_contacts`, `compact_link`, `contact_scalar`, `event_square`, `gram_clean`, `mark_anchor`, `pair_transpose`, `recover_gram`, `return_balance`, `row_multiples`, `row_target`, `scalar_collapse`, `shift_anchor`, `shift_row`, `shift_value`, `shifted_line`, `zero_row`.
