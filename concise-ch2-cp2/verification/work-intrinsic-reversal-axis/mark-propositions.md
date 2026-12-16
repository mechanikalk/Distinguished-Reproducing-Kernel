# Checked statements in the reversal and angular development

The statements below come from the elaborated Lean declarations. A theorem can have hypotheses even when its axiom list is empty.

The combined replay covers 188 theorems and 193 local declarations including generated helpers. It checked 10,472 proofs in 14,404 declarations with zero imported modules in the replay environment and trust level zero.

The local dependencies listed for each statement are transitive. The [full audit](mark-audit.json) includes the dependency terms, source hashes and generated helpers.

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
