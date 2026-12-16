# Local declarations

The 212 named theorems and 27 definitions in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnCorBase

### [cor_part](ReturnCorBase.lean#L48)

Def · Shared marks and signed differences, Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → (X → Y → Prop) → Prop
```

## ReturnCorChart

### [cor_chart](ReturnCorChart.lean#L53)

Def · Unique comparison from the literal datum

```lean
{X Y : Type} → (X → X → Prop) → (Y → Y → Prop) → Y → Y → Y → Prop
```

### [cor_present](ReturnCorChart.lean#L58)

Theorem · Unique comparison from the literal datum

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ Y R E F O,
      cor_chart
        Q R E F O
```

## ReturnCorDatum

### [cor_from_return](ReturnCorDatum.lean#L53)

Theorem · Unique comparison from the literal datum

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    (∃ Y R E F O,
        cor_chart
          Q R E F O) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y),
        cor_chart
            Q R E F O →
          ∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z),
            State.Start
                P i j z →
              cor_roots
                  P i j →
                have W :=
                  cor_graph
                    R E F O P i j z;
                ge_match
                    R E F O P i j z W ∧
                  W E i ∧
                    W O z ∧
                      (∀ {x : Y} {a b : Z}, W x a → W x b → a = b) ∧
                        (∀ {x y : Y} {a : Z}, W x a → W y a → x = y) ∧
                          (∀ {x y : Y} {a b : Z},
                              W x a →
                                W y b →
                                  (R x y ↔ P a b) ∧
                                    (State.NormBelow
                                        R E F x y ↔
                                      State.NormBelow
                                        P i j a b)) ∧
                            ∀ (T : Y → Z → Prop),
                              ge_match
                                  R E F O P i j z T →
                                ∀ (x : Y) (y : Z), W x y ↔ T x y
```

### [cor_two_inputs](ReturnCorDatum.lean#L65)

Theorem · Unique comparison from the literal datum

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop},
  Concise.ContactInput.datum Q →
    Concise.ContactInput.datum R →
      ∃ Z P i j z U S u v w,
        cor_chart
            Q P i j z ∧
          cor_chart
              R S u v w ∧
            ge_match
                P i j z S u v w
                (cor_graph
                  P i j z S u v w) ∧
              ∀ (T : Z → U → Prop),
                ge_match
                    P i j z S u v w T →
                  ∀ (x : Z) (y : U),
                    cor_graph
                        P i j z S u v w x y ↔
                      T x y
```

## ReturnCorDisplacement

### [cor_disp](ReturnCorDisplacement.lean#L50)

Def · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → X → Y → Prop
```

### [cor_axes](ReturnCorDisplacement.lean#L55)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {Y : Type} {R : Y → Y → Prop} {E F O a' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_mark
          Q e f o R E F O a a' →
        Concise.NativeIncidencePlane.Radial Q e a ∧ Concise.NativeIncidencePlane.Radial R E a'
```

### [cor_disp_add](ReturnCorDisplacement.lean#L60)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' z' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_disp
          Q e f o R E F O x x' →
        cor_disp
            Q e f o R E F O y y' →
          Concise.NativeIncidencePlane.Plus Q e f x y z →
            Concise.NativeIncidencePlane.Plus R E F x' y' z' →
              cor_disp
                Q e f o R E F O z z'
```

### [cor_disp_neg](ReturnCorDisplacement.lean#L77)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_disp
          Q e f o R E F O x x' →
        Concise.NativeIncidencePlane.Plus Q e f x y o →
          Concise.NativeIncidencePlane.Plus R E F x' y' O →
            cor_disp
              Q e f o R E F O y y'
```

### [cor_disp_scale](ReturnCorDisplacement.lean#L92)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' z' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_disp
          Q e f o R E F O x x' →
        cor_mark
            Q e f o R E F O y y' →
          Concise.NativeIncidencePlane.Times Q e f x y z →
            Concise.NativeIncidencePlane.Times R E F x' y' z' →
              cor_disp
                Q e f o R E F O z z'
```

## ReturnCorDual

### [cor_dual](ReturnCorDual.lean#L53)

Def · The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → (X → Y → Prop) → Prop
```

### [cor_dual_iff](ReturnCorDual.lean#L62)

Theorem · The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          (cor_dual
              Q e f o R E F O T ↔
            cor_plane_axes
              Q e f o R E F O T)
```

### [cor_exact](ReturnCorDual.lean#L77)

Theorem · The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          ∃ A B,
            cor_dual
                Q e f o R E F O A ∧
              cor_dual
                  Q e f o R E F O B ∧
                (∀ {x : X} {y : Y},
                    cor_graph
                        Q e f o R E F O x y →
                      A x y ∧ B x y) ∧
                  (∃ i I J,
                      State.AxialPhase
                          Q e f o i ∧
                        State.AxialPhase
                            R E F O I ∧
                          State.AxialPhase
                              R E F O J ∧
                            I ≠ J ∧
                              Concise.NativeIncidencePlane.Plus R E F I J O ∧
                                A i I ∧
                                  B i J ∧
                                    gp_grid
                                        Q e f R E F A i I ∧
                                      gp_grid
                                          Q e f R E F B i J ∧
                                        ¬gp_grid
                                            Q e f R E F B i I) ∧
                    ∀ (W : X → Y → Prop),
                      cor_plane_axes
                          Q e f o R E F O W →
                        (∀ (x : X) (y : Y), W x y ↔ A x y) ∨ ∀ (x : X) (y : Y), W x y ↔ B x y
```

## ReturnCorExtension

### [cor_adjoin](ReturnCorExtension.lean#L52)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o r q : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O r' q' : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          cor_part
              Q e f o R E F O T →
            T q q' →
              State.SquareValue
                  Q e f r →
                State.SquareValue
                    R E F r' →
                  Concise.NativeIncidencePlane.Times Q e f r r q →
                    Concise.NativeIncidencePlane.Times R E F r' r' q' →
                      ∃ W,
                        cor_part
                            Q e f o R E F O W ∧
                          (∀ {x : X} {y : Y}, T x y → W x y) ∧ W r r'
```

## ReturnCorFracBase

### [cor_fraction](ReturnCorFracBase.lean#L49)

Def · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → (Y → Y → Prop) → Y → Y → (X → Y → Prop) → X → Y → Prop
```

### [cor_frac_embed](ReturnCorFracBase.lean#L54)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O x' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T x x' →
          cor_fraction
            Q e f R E F T x x'
```

### [cor_frac_fixed](ReturnCorFracBase.lean#L60)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O x' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        cor_fraction
            Q e f R E F T x x' →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x x ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E F x' x'
```

### [cor_frac_test](ReturnCorFracBase.lean#L67)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d x n : X},
  State.Start
      Q e f o →
    State.SquareValue
        Q e f d →
      ¬Concise.NativeIncidencePlane.Origin Q d →
        Concise.NativeIncidencePlane.Times Q e f d x n →
          (State.SquareValue
              Q e f x ↔
            State.SquareValue
              Q e f n)
```

### [cor_frac_sign](ReturnCorFracBase.lean#L73)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O x' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        cor_fraction
            Q e f R E F T x x' →
          (State.SquareValue
              Q e f x ↔
            State.SquareValue
              R E F x')
```

### [cor_frac_neg](ReturnCorFracBase.lean#L81)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O x' y' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        cor_fraction
            Q e f R E F T x x' →
          Concise.NativeIncidencePlane.Plus Q e f x y o →
            Concise.NativeIncidencePlane.Plus R E F x' y' O →
              cor_fraction
                Q e f R E F T y y'
```

## ReturnCorFracClosure

### [cor_frac_add](ReturnCorFracClosure.lean#L48)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O x' y' z' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        cor_fraction
            Q e f R E F T x x' →
          cor_fraction
              Q e f R E F T y y' →
            Concise.NativeIncidencePlane.Plus Q e f x y z →
              Concise.NativeIncidencePlane.Plus R E F x' y' z' →
                cor_fraction
                  Q e f R E F T z z'
```

### [cor_frac_mul](ReturnCorFracClosure.lean#L67)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O x' y' z' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        cor_fraction
            Q e f R E F T x x' →
          cor_fraction
              Q e f R E F T y y' →
            Concise.NativeIncidencePlane.Times Q e f x y z →
              Concise.NativeIncidencePlane.Times R E F x' y' z' →
                cor_fraction
                  Q e f R E F T z z'
```

### [cor_frac_part](ReturnCorFracClosure.lean#L82)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        cor_part
          Q e f o R E F O
          (cor_fraction
            Q e f R E F T)
```

## ReturnCorFracInverse

### [cor_invert](ReturnCorFracInverse.lean#L49)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          Concise.NativeIncidencePlane.Times Q e f a b e →
            Concise.NativeIncidencePlane.Times R E F a' b' E →
              ∃ W,
                cor_part
                    Q e f o R E F O W ∧
                  (∀ {x : X} {y : Y}, T x y → W x y) ∧ W b b'
```

## ReturnCorImage

### [cor_image](ReturnCorImage.lean#L52)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          cb_constructible
              Q e f o x →
            ∃ y,
              cor_compatible
                  Q e f o R E F O x y ∧
                cb_constructible
                  R E F O y
```

## ReturnCorMarks

### [cor_mark](ReturnCorMarks.lean#L51)

Def · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → X → Y → Prop
```

### [cor_origin](ReturnCorMarks.lean#L56)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  cor_mark
    Q e f o R E F O o O
```

### [cor_next](ReturnCorMarks.lean#L58)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {E F O a' b' : Y},
  cor_mark
      Q e f o R E F O a a' →
    Concise.NativeIncidencePlane.Plus Q e f e a b →
      Concise.NativeIncidencePlane.Plus R E F E a' b' →
        cor_mark
          Q e f o R E F O b b'
```

### [cor_case](ReturnCorMarks.lean#L62)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {Y : Type} {R : Y → Y → Prop} {E F O a' : Y},
  cor_mark
      Q e f o R E F O a a' →
    a = o ∧ a' = O ∨
      ∃ b j,
        cor_mark
            Q e f o R E F O b j ∧
          Concise.NativeIncidencePlane.Plus Q e f e b a ∧ Concise.NativeIncidencePlane.Plus R E F E j a'
```

### [cor_mark_pos](ReturnCorMarks.lean#L71)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {Y : Type} {R : Y → Y → Prop} {E F O a' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_mark
          Q e f o R E F O a a' →
        State.SquareValue
            Q e f a ∧
          State.SquareValue
            R E F a'
```

### [cor_mark_min](ReturnCorMarks.lean#L83)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.SquareValue
        Q e f x →
      State.NormBelow
        Q e f o x
```

### [cor_mark_strict](ReturnCorMarks.lean#L88)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    State.SquareValue
        Q e f x →
      State.SquareValue
          Q e f y →
        Concise.NativeIncidencePlane.Plus Q e f e x y →
          State.NormBelow
              Q e f y o →
            False
```

### [cor_mark_le](ReturnCorMarks.lean#L94)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {E F O a' b' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_mark
          Q e f o R E F O a a' →
        cor_mark
            Q e f o R E F O b b' →
          (State.NormBelow
              Q e f a b ↔
            State.NormBelow
              R E F a' b')
```

## ReturnCorMatch

### [cor_graph](ReturnCorMatch.lean#L50)

Def · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → X → Y → Prop
```

### [cor_witness](ReturnCorMatch.lean#L54)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {E F O x' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cb_constructible
          Q e f o x →
        cor_compatible
            Q e f o R E F O x x' →
          cor_graph
            Q e f o R E F O x x'
```

### [cor_recognize](ReturnCorMatch.lean#L60)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {E F O x' : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          cor_graph
              Q e f o R E F O x x' →
            cor_compatible
                Q e f o R E F O x x' ∧
              cb_constructible
                R E F O x'
```

### [cor_add_eq](ReturnCorMatch.lean#L70)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' c' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          T b b' →
            T c c' →
              Concise.NativeIncidencePlane.Plus Q e f a b c → Concise.NativeIncidencePlane.Plus R E F a' b' c'
```

### [cor_mul_eq](ReturnCorMatch.lean#L77)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' c' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          T b b' →
            T c c' →
              Concise.NativeIncidencePlane.Times Q e f a b c →
                Concise.NativeIncidencePlane.Times R E F a' b' c'
```

### [cor_match](ReturnCorMatch.lean#L84)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          ge_match
            Q e f o R E F O
            (cor_graph
              Q e f o R E F O)
```

## ReturnCorOrder

### [cor_flip](ReturnCorOrder.lean#L49)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  cor_part
      Q e f o R E F O T →
    cor_part
      R E F O Q e f o fun y x => T x y
```

### [cor_sum](ReturnCorOrder.lean#L55)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          T b b' →
            ∃ x y,
              T x y ∧
                Concise.NativeIncidencePlane.Plus Q e f a b x ∧
                  Concise.NativeIncidencePlane.Plus R E F a' b' y
```

### [cor_mul](ReturnCorOrder.lean#L64)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          T b b' →
            ∃ x y,
              T x y ∧
                Concise.NativeIncidencePlane.Times Q e f a b x ∧
                  Concise.NativeIncidencePlane.Times R E F a' b' y
```

### [cor_gap](ReturnCorOrder.lean#L71)

Theorem · Shared marks and signed differences, Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Plus Q e f x d y →
      (State.NormBelow
          Q e f x y ↔
        State.SquareValue
          Q e f d)
```

### [cor_diff](ReturnCorOrder.lean#L77)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' c' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          T b b' →
            Concise.NativeIncidencePlane.Plus Q e f a c b →
              Concise.NativeIncidencePlane.Plus R E F a' c' b' → T c c'
```

### [cor_le](ReturnCorOrder.lean#L90)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' →
          T b b' →
            (State.NormBelow
                Q e f a b ↔
              State.NormBelow
                R E F a' b')
```

### [cor_single](ReturnCorOrder.lean#L99)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E F O →
      cor_part
          Q e f o R E F O T →
        T a a' → T a b' → a' = b'
```

## ReturnCorOriginal

### [cor_all](ReturnCorOriginal.lean#L51)

Theorem · Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          (∀ (x : X),
              idc_core
                Q e f o x) →
            (∀ (y : Y),
                idc_core
                  R E F O y) →
              ∃ G, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∧ G e E
```

### [cor_solutions](ReturnCorOriginal.lean#L61)

Theorem · Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop},
  rf_solution
      Q e K L →
    rf_solution
        R E C D' →
      (∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z),
          cx_frame
              K e P i j z →
            ∀ (x : Z),
              idc_core
                P i j z x) →
        (∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z),
            cx_frame
                C E P i j z →
              ∀ (x : Z),
                idc_core
                  P i j z x) →
          ∃ G,
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                (State.Links
                  K)
                (State.Links
                  C)
                G ∧
              G e E ∧
                ir_carry
                    G K C ∧
                  ir_carry
                    G L D'
```

### [cor_inside](ReturnCorOriginal.lean#L79)

Theorem · Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {E : Y} {U : X → Prop} {V : Y → Prop} {C D' : Y → Y → Y → Prop} {a : U e} {b : V E},
  idc_inside
      Q e K L U a →
    idc_inside
        R E C D' V b →
      ∃ G,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (idc_rel
              (State.Links
                K)
              U)
            (idc_rel
              (State.Links
                C)
              V)
            G ∧
          G ⟨e, a⟩ ⟨E, b⟩ ∧
            ir_carry
                G
                (idc_table
                  K U)
                (idc_table
                  C V) ∧
              ir_carry
                G
                (idc_table
                  L U)
                (idc_table
                  D' V)
```

### [cor_return](ReturnCorOriginal.lean#L90)

Theorem · Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop},
  Concise.ContactInput.datum Q →
    Concise.ContactInput.datum R →
      ∃ e K L U a E C D V b,
        rf_solution
            Q e K L ∧
          rf_solution
              R E C D ∧
            idc_inside
                Q e K L U a ∧
              idc_inside
                  R E C D V b ∧
                Concise.ContactInput.datum
                    (idc_rel
                      Q U) ∧
                  Concise.ContactInput.datum
                      (idc_rel
                        R V) ∧
                    ∃ G,
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                          (idc_rel
                            (State.Links
                              K)
                            U)
                          (idc_rel
                            (State.Links
                              C)
                            V)
                          G ∧
                        G ⟨e, a⟩ ⟨E, b⟩ ∧
                          ir_carry
                              G
                              (idc_table
                                K U)
                              (idc_table
                                C V) ∧
                            ir_carry
                              G
                              (idc_table
                                L U)
                              (idc_table
                                D V)
```

## ReturnCorPlaneAxis

### [cor_plane_axes](ReturnCorPlaneAxis.lean#L51)

Def · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → (X → Y → Prop) → Prop
```

### [cor_cp_coeff](ReturnCorPlaneAxis.lean#L57)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      gp_complex
          Q e f o i x →
        idc_core
            Q e f o x ∧
          Concise.NativeIncidencePlane.Radial Q e x
```

### [cor_axes_lift](ReturnCorPlaneAxis.lean#L64)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O I : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          State.AxialPhase
              Q e f o i →
            State.AxialPhase
                R E F O I →
              ge_match
                  Q e f o R E F O T →
                cor_plane_axes
                  Q e f o R E F O
                  (cx_lift
                    Q e f i R E F I T)
```

### [cor_axes_fixed](ReturnCorPlaneAxis.lean#L81)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          cor_plane_axes
              Q e f o R E F O W →
            ge_match
              Q e f o R E F O fun x y =>
              W x y ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x x
```

### [cor_axes_marks](ReturnCorPlaneAxis.lean#L98)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          cor_plane_axes
              Q e f o R E F O W →
            W e E ∧ W o O
```

### [cor_axes_single](ReturnCorPlaneAxis.lean#L103)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' : Y}
  {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          cor_plane_axes
              Q e f o R E F O W →
            W x x' → W x y' → x' = y'
```

## ReturnCorPlaneCoordinates

### [cor_cp_add](ReturnCorPlaneCoordinates.lean#L47)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y z : X},
  State.Start
      Q e f o →
    gp_complex
        Q e f o i x →
      gp_complex
          Q e f o i y →
        Concise.NativeIncidencePlane.Plus Q e f x y z →
          gp_complex
            Q e f o i z
```

### [cor_cp_neg](ReturnCorPlaneCoordinates.lean#L55)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      gp_complex
          Q e f o i x →
        Concise.NativeIncidencePlane.Plus Q e f x y o →
          gp_complex
            Q e f o i y
```

### [cor_cp_mul](ReturnCorPlaneCoordinates.lean#L65)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y z : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      gp_complex
          Q e f o i x →
        gp_complex
            Q e f o i y →
          Concise.NativeIncidencePlane.Times Q e f x y z →
            gp_complex
              Q e f o i z
```

### [cor_cp_star](ReturnCorPlaneCoordinates.lean#L74)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      gp_complex
          Q e f o i x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
          gp_complex
            Q e f o i y
```

### [cor_cp_axis](ReturnCorPlaneCoordinates.lean#L80)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Radial Q e x →
      gp_point
          Q e f o i x →
        gp_complex
          Q e f o i x
```

### [cor_cp_closed](ReturnCorPlaneCoordinates.lean#L87)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.AxialPhase
          Q e f o i →
        gp_closed
          Q e f o
          (gp_point
            Q e f o i)
```

### [cor_cp_point](ReturnCorPlaneCoordinates.lean#L111)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.AxialPhase
          Q e f o i →
        ∀ (x : X),
          idc_core
              Q e f o x ↔
            gp_point
              Q e f o i x
```

### [cor_cp_fixed](ReturnCorPlaneCoordinates.lean#L115)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x x →
        (idc_core
            Q e f o x ↔
          cb_constructible
            Q e f o x)
```

## ReturnCorPlaneGraph

### [cor_axes_left](ReturnCorPlaneGraph.lean#L49)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.Start
          R E F O →
        cor_plane_axes
            Q e f o R E F O W →
          ∀ (x : X),
            idc_core
                Q e f o x ↔
              ∃ y,
                gp_grid
                  Q e f R E F W x y
```

### [cor_axes_right](ReturnCorPlaneGraph.lean#L64)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  State.Start
      Q e f o →
    rf_law
        R E O →
      State.Start
          R E F O →
        cor_plane_axes
            Q e f o R E F O W →
          ∀ (y : Y),
            idc_core
                R E F O y ↔
              ∃ x,
                gp_grid
                  Q e f R E F W x y
```

### [cor_axes_values](ReturnCorPlaneGraph.lean#L77)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' : Y}
  {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.Start
          R E F O →
        cor_plane_axes
            Q e f o R E F O W →
          gp_grid
              Q e f R E F W x x' →
            gp_grid
                Q e f R E F W y y' →
              ∃ z z',
                W z z' ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y z ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing R E x' y' z'
```

### [cor_axes_edge](ReturnCorPlaneGraph.lean#L109)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' : Y}
  {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          cor_plane_axes
              Q e f o R E F O W →
            gp_grid
                Q e f R E F W x x' →
              gp_grid
                  Q e f R E F W y y' →
                (Q x y ↔ R x' y')
```

### [cor_axes_graph](ReturnCorPlaneGraph.lean#L121)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          cor_plane_axes
              Q e f o R E F O W →
            have G :=
              gp_grid
                Q e f R E F W;
            (∀ (x : X),
                idc_core
                    Q e f o x ↔
                  ∃ y, G x y) ∧
              (∀ (y : Y),
                  idc_core
                      R E F O y ↔
                    ∃ x, G x y) ∧
                G e E ∧
                  (∀ {x y : X} {a b : Y}, G x a → G y b → (Q x y ↔ R a b)) ∧
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (idc_rel
                        Q
                        (idc_core
                          Q e f o))
                      (idc_rel
                        R
                        (idc_core
                          R E F O))
                      fun x y => G x.val y.val
```

## ReturnCorPlaneOrientations

### [cor_axes_oriented](ReturnCorPlaneOrientations.lean#L51)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O I : Y}
  {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          State.AxialPhase
              Q e f o i →
            State.AxialPhase
                R E F O I →
              ge_match
                  Q e f o R E F O T →
                cor_plane_axes
                    Q e f o R E F O W →
                  W i I →
                    ∀ (x : X) (y : Y),
                      W x y ↔
                        cx_lift
                          Q e f i R E F I T x y
```

### [cor_axes_phase](ReturnCorPlaneOrientations.lean#L76)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          State.AxialPhase
              Q e f o i →
            cor_plane_axes
                Q e f o R E F O W →
              ∃ I,
                W i I ∧
                  State.AxialPhase
                    R E F O I
```

### [cor_axes_label](ReturnCorPlaneOrientations.lean#L88)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {R : Y → Y → Prop} {E F O x' : Y} {W : X → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          cor_plane_axes
              Q e f o R E F O W →
            Concise.NativeIncidencePlane.Radial Q e x →
              Concise.NativeIncidencePlane.Radial R E x' →
                (gp_grid
                    Q e f R E F W x x' ↔
                  W x x')
```

### [cor_axes_two](ReturnCorPlaneOrientations.lean#L106)

Theorem · Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          ge_match
              Q e f o R E F O T →
            ∃ A B,
              cor_plane_axes
                  Q e f o R E F O A ∧
                cor_plane_axes
                    Q e f o R E F O B ∧
                  (∀ {x : X} {y : Y}, T x y → A x y ∧ B x y) ∧
                    (∃ i I J,
                        State.AxialPhase
                            Q e f o i ∧
                          State.AxialPhase
                              R E F O I ∧
                            State.AxialPhase
                                R E F O J ∧
                              I ≠ J ∧
                                Concise.NativeIncidencePlane.Plus R E F I J O ∧
                                  A i I ∧
                                    B i J ∧
                                      gp_grid
                                          Q e f R E F A i I ∧
                                        gp_grid
                                            Q e f R E F B i J ∧
                                          ¬gp_grid
                                              Q e f R E F B i I) ∧
                      ∀ (W : X → Y → Prop),
                        cor_plane_axes
                            Q e f o R E F O W →
                          (∀ (x : X) (y : Y), W x y ↔ A x y) ∨ ∀ (x : X) (y : Y), W x y ↔ B x y
```

### [cor_gp_exists](ReturnCorPlaneOrientations.lean#L137)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_law
          R E O →
        State.Start
            R E F O →
          ge_match
              Q e f o R E F O T →
            ge_exhaustive
                Q e f o →
              ∃ W,
                gp_axis
                  Q e f R E F W
```

## ReturnCorPlaneRoots

### [cor_cp_div](ReturnCorPlaneRoots.lean#L47)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X},
  State.Start
      Q e f o →
    cb_constructible
        Q e f o a →
      cb_constructible
          Q e f o c →
        ¬Concise.NativeIncidencePlane.Origin Q a →
          Concise.NativeIncidencePlane.Times Q e f a b c →
            cb_constructible
              Q e f o b
```

### [cor_cp_half](ReturnCorPlaneRoots.lean#L54)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  State.Start
      Q e f o →
    cb_constructible
        Q e f o y →
      Concise.NativeIncidencePlane.Plus Q e f x x y →
        cb_constructible
          Q e f o x
```

### [cor_cp_norm](ReturnCorPlaneRoots.lean#L68)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b n : X},
  cb_constructible
      Q e f o a →
    cb_constructible
        Q e f o b →
      State.CartesianNorm
          Q e f a b n →
        cb_constructible
          Q e f o n
```

### [cor_cp_inv](ReturnCorPlaneRoots.lean#L74)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y : X},
  State.Start
      Q e f o →
    State.AxialPhase
        Q e f o i →
      gp_complex
          Q e f o i x →
        Concise.NativeIncidencePlane.Times Q e f x y e →
          gp_complex
            Q e f o i y
```

### [cor_cp_root](ReturnCorPlaneRoots.lean#L87)

Theorem · Generated coordinates in one plane, Two arithmetic comparisons given a fixed-line match, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i x y : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.AxialPhase
          Q e f o i →
        gp_complex
            Q e f o i y →
          Concise.NativeIncidencePlane.Times Q e f x x y →
            gp_complex
              Q e f o i x
```

## ReturnCorQuadratic

### [cor_quad](ReturnCorQuadratic.lean#L52)

Def · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → (X → Y → Prop) → X → Y → Prop
```

### [cor_quad_sum](ReturnCorQuadratic.lean#L57)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j x y z u v r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Times Q e f b r i →
      Concise.NativeIncidencePlane.Times Q e f d r j →
        Concise.NativeIncidencePlane.Plus Q e f a i x →
          Concise.NativeIncidencePlane.Plus Q e f c j y →
            Concise.NativeIncidencePlane.Plus Q e f x y z →
              Concise.NativeIncidencePlane.Plus Q e f a c u →
                Concise.NativeIncidencePlane.Plus Q e f b d v →
                  ∃ w,
                    Concise.NativeIncidencePlane.Times Q e f v r w ∧
                      Concise.NativeIncidencePlane.Plus Q e f u w z
```

### [cor_quad_opp](ReturnCorQuadratic.lean#L67)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i x y r : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Times Q e f b r i →
      Concise.NativeIncidencePlane.Plus Q e f a i x →
        Concise.NativeIncidencePlane.Plus Q e f x y o →
          Concise.NativeIncidencePlane.Plus Q e f a c o →
            Concise.NativeIncidencePlane.Plus Q e f b d o →
              ∃ w,
                Concise.NativeIncidencePlane.Times Q e f d r w ∧ Concise.NativeIncidencePlane.Plus Q e f c w y
```

### [cor_quad_times](ReturnCorQuadratic.lean#L76)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d h i j k x y z w u v t g r q : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Times Q e f r r q →
      Concise.NativeIncidencePlane.Times Q e f b r i →
        Concise.NativeIncidencePlane.Times Q e f d r j →
          Concise.NativeIncidencePlane.Plus Q e f a i x →
            Concise.NativeIncidencePlane.Plus Q e f c j y →
              Concise.NativeIncidencePlane.Times Q e f x y z →
                Concise.NativeIncidencePlane.Times Q e f a c u →
                  Concise.NativeIncidencePlane.Times Q e f b d v →
                    Concise.NativeIncidencePlane.Times Q e f a d t →
                      Concise.NativeIncidencePlane.Times Q e f b c w →
                        Concise.NativeIncidencePlane.Times Q e f v q k →
                          Concise.NativeIncidencePlane.Plus Q e f u k g →
                            Concise.NativeIncidencePlane.Plus Q e f t w h →
                              ∃ l,
                                Concise.NativeIncidencePlane.Times Q e f h r l ∧
                                  Concise.NativeIncidencePlane.Plus Q e f g l z
```

## ReturnCorRoots

### [cor_roots](ReturnCorRoots.lean#L50)

Def · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [cor_full](ReturnCorRoots.lean#L53)

Theorem · The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      cor_roots
        Q e f
```

### [cor_sign](ReturnCorRoots.lean#L56)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x x →
        State.SquareValue
            Q e f x ∨
          ∃ b,
            Concise.NativeIncidencePlane.Plus Q e f x b o ∧
              State.SquareValue
                Q e f b
```

### [cor_sqrt](ReturnCorRoots.lean#L61)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      State.SquareValue
          Q e f a →
        ∃ r,
          State.SquareValue
              Q e f r ∧
            Concise.NativeIncidencePlane.Times Q e f r r a
```

## ReturnCorScale

### [cor_scale_sign](ReturnCorScale.lean#L49)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b d u r : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O b' d' u' r' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
          Q e f o R E F O T →
        T d d' →
          T b b' →
            State.SquareValue
                Q e f r →
              State.SquareValue
                  R E F r' →
                Concise.NativeIncidencePlane.Times Q e f r r d →
                  Concise.NativeIncidencePlane.Times R E F r' r' d' →
                    Concise.NativeIncidencePlane.Times Q e f b r u →
                      Concise.NativeIncidencePlane.Times R E F b' r' u' →
                        State.SquareValue
                            Q e f u →
                          State.SquareValue
                            R E F u'
```

### [cor_quad_pos](ReturnCorScale.lean#L77)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b d x u r : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O x' a' b' d' u' r' : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          cor_part
              Q e f o R E F O T →
            T d d' →
              T a a' →
                T b b' →
                  State.SquareValue
                      Q e f r →
                    State.SquareValue
                        R E F r' →
                      Concise.NativeIncidencePlane.Times Q e f r r d →
                        Concise.NativeIncidencePlane.Times R E F r' r' d' →
                          Concise.NativeIncidencePlane.Times Q e f b r u →
                            Concise.NativeIncidencePlane.Times R E F b' r' u' →
                              Concise.NativeIncidencePlane.Plus Q e f a u x →
                                Concise.NativeIncidencePlane.Plus R E F a' u' x' →
                                  State.SquareValue
                                      Q e f x →
                                    State.SquareValue
                                      R E F x'
```

## ReturnCorSeed

### [cor_disp_times](ReturnCorSeed.lean#L49)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {Y : Type} {R : Y → Y → Prop} {E F O x' y' z' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_disp
          Q e f o R E F O x x' →
        cor_disp
            Q e f o R E F O y y' →
          Concise.NativeIncidencePlane.Times Q e f x y z →
            Concise.NativeIncidencePlane.Times R E F x' y' z' →
              cor_disp
                Q e f o R E F O z z'
```

### [cor_seed](ReturnCorSeed.lean#L73)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      ∃ T,
        cor_part
          Q e f o R E F O T
```

## ReturnCorSigns

### [cor_balance](ReturnCorSigns.lean#L50)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u n : X},
  State.Start
      Q e f o →
    State.SquareValue
        Q e f a →
      State.SquareValue
          Q e f n →
        Concise.NativeIncidencePlane.Plus Q e f b n o →
          Concise.NativeIncidencePlane.Times Q e f a a x →
            Concise.NativeIncidencePlane.Times Q e f b b y →
              Concise.NativeIncidencePlane.Plus Q e f a b u →
                (State.SquareValue
                    Q e f u ↔
                  State.NormBelow
                    Q e f y x)
```

### [cor_sign_sum](ReturnCorSigns.lean#L64)

Theorem · Extension by an inverse or nonnegative root, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u : X} {Y : Type} {R : Y → Y → Prop}
  {E F O x' y' a' b' u' : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a a →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b b →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E F a' a' →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint R E F b' b' →
                  (State.SquareValue
                        Q e f a ↔
                      State.SquareValue
                        R E F a') →
                    (State.SquareValue
                          Q e f b ↔
                        State.SquareValue
                          R E F b') →
                      Concise.NativeIncidencePlane.Times Q e f a a x →
                        Concise.NativeIncidencePlane.Times Q e f b b y →
                          Concise.NativeIncidencePlane.Times R E F a' a' x' →
                            Concise.NativeIncidencePlane.Times R E F b' b' y' →
                              (State.NormBelow
                                    Q e f x y ↔
                                  State.NormBelow
                                    R E F x' y') →
                                (State.NormBelow
                                      Q e f y x ↔
                                    State.NormBelow
                                      R E F y' x') →
                                  Concise.NativeIncidencePlane.Plus Q e f a b u →
                                    Concise.NativeIncidencePlane.Plus R E F a' b' u' →
                                      State.SquareValue
                                          Q e f u →
                                        State.SquareValue
                                          R E F u'
```

## ReturnCorStable

### [cor_compatible](ReturnCorStable.lean#L53)

Def · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
{X Y : Type} → (X → X → Prop) → X → X → X → (Y → Y → Prop) → Y → Y → Y → X → Y → Prop
```

### [cor_reverse](ReturnCorStable.lean#L58)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {Y : Type} {R : Y → Y → Prop} {E F O b' : Y},
  cor_compatible
      Q e f o R E F O a b' →
    cor_compatible
      R E F O Q e f o b' a
```

### [cor_together](ReturnCorStable.lean#L66)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
  {E F O a' b' : Y},
  cor_compatible
      Q e f o R E F O a a' →
    cor_compatible
        Q e f o R E F O b b' →
      cor_part
          Q e f o R E F O T →
        ∃ W,
          cor_part
              Q e f o R E F O W ∧
            (∀ {x : X} {y : Y}, T x y → W x y) ∧ W a a' ∧ W b b'
```

### [cor_stable](ReturnCorStable.lean#L73)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_part
        Q e f o R E F O
        (cor_compatible
          Q e f o R E F O)
```

### [cor_inv](ReturnCorStable.lean#L93)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {Y : Type} {R : Y → Y → Prop} {E F O a' b' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_compatible
          Q e f o R E F O a a' →
        Concise.NativeIncidencePlane.Times Q e f a b e →
          Concise.NativeIncidencePlane.Times R E F a' b' E →
            cor_compatible
              Q e f o R E F O b b'
```

### [cor_root](ReturnCorStable.lean#L102)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a r : X} {Y : Type} {R : Y → Y → Prop} {E F O a' r' : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          cor_compatible
              Q e f o R E F O a a' →
            State.SquareValue
                Q e f r →
              State.SquareValue
                  R E F r' →
                Concise.NativeIncidencePlane.Times Q e f r r a →
                  Concise.NativeIncidencePlane.Times R E F r' r' a' →
                    cor_compatible
                      Q e f o R E F O r r'
```

## ReturnCorUnique

### [cor_match_sign](ReturnCorUnique.lean#L49)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O a' : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      State.Start
          R E F O →
        ge_match
            Q e f o R E F O T →
          T a a' →
            State.SquareValue
                Q e f a →
              State.SquareValue
                R E F a'
```

### [cor_partial](ReturnCorUnique.lean#L58)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          ge_match
              Q e f o R E F O T →
            cor_part
              Q e f o R E F O T
```

### [cor_unique](ReturnCorUnique.lean#L75)

Theorem · Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  cor_roots
      Q e f →
    State.Start
        Q e f o →
      cor_roots
          R E F →
        State.Start
            R E F O →
          have W :=
            cor_graph
              Q e f o R E F O;
          ge_match
              Q e f o R E F O W ∧
            W e E ∧
              W o O ∧
                (∀ {x : X} {i j : Y}, W x i → W x j → i = j) ∧
                  (∀ {x y : X} {i : Y}, W x i → W y i → x = y) ∧
                    (∀ {x y : X} {i j : Y},
                        W x i →
                          W y j →
                            (Q x y ↔ R i j) ∧
                              (State.NormBelow
                                  Q e f x y ↔
                                State.NormBelow
                                  R E F i j)) ∧
                      ∀ (T : X → Y → Prop),
                        ge_match
                            Q e f o R E F O T →
                          ∀ (x : X) (y : Y), W x y ↔ T x y
```

## ReturnCorWalk

### [cor_mark_add](ReturnCorWalk.lean#L49)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {Y : Type} {R : Y → Y → Prop} {E F O a' b' c' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_mark
          Q e f o R E F O a a' →
        cor_mark
            Q e f o R E F O b b' →
          Concise.NativeIncidencePlane.Plus Q e f a b c →
            Concise.NativeIncidencePlane.Plus R E F a' b' c' →
              cor_mark
                Q e f o R E F O c c'
```

### [cor_mark_product](ReturnCorWalk.lean#L73)

Theorem · Shared marks and signed differences, Unique arithmetic comparison of generated fixed axes, Unique comparison from the literal datum, The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {Y : Type} {R : Y → Y → Prop} {E F O a' b' c' : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      cor_mark
          Q e f o R E F O a a' →
        cor_mark
            Q e f o R E F O b b' →
          Concise.NativeIncidencePlane.Times Q e f a b c →
            Concise.NativeIncidencePlane.Times R E F a' b' c' →
              cor_mark
                Q e f o R E F O c c'
```

## ReturnExteriorBasis

### [apply_row](ReturnExteriorBasis.lean#L39)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X → X → X → X → Prop
```

### [transform](ReturnExteriorBasis.lean#L42)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X × X × X → X × X × X → X × X × X → X × X × X → Prop
```

### [apply_value](ReturnExteriorBasis.lean#L47)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.row
        Q e R →
      Exterior.row
          Q e S →
        Concise.NativeIncidencePlane.Radial Q e a →
          Concise.NativeIncidencePlane.Radial Q e b →
            ∃ i j,
              Exterior.apply_row
                Q e f R S a b i j
```

### [change_value](ReturnExteriorBasis.lean#L58)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.row
        Q e R →
      Exterior.row
          Q e S →
        hg_vector
            Q e A →
          hg_vector
              Q e B →
            ∃ C F,
              Exterior.transform
                Q e f R S A B C F
```

### [change_minor](ReturnExteriorBasis.lean#L66)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k l u v t : X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.apply_row
          Q e f R S a b i j →
        Exterior.apply_row
            Q e f R S c d k l →
          Exterior.minor
              Q e f R S t →
            Exterior.minor
                Q e f (a, b) (c, d) u →
              Concise.NativeIncidencePlane.Times Q e f t u v →
                Exterior.minor
                  Q e f (i, j) (k, l) v
```

### [change_oriented](ReturnExteriorBasis.lean#L78)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d i j k l u v t : X} {s : Bool} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.apply_row
          Q e f R S a b i j →
        Exterior.apply_row
            Q e f R S c d k l →
          Exterior.minor
              Q e f R S t →
            Exterior.oriented
                Q e f s (a, b) (c, d) u →
              Concise.NativeIncidencePlane.Times Q e f t u v →
                Exterior.oriented
                  Q e f s (i, j) (k, l) v
```

### [change_wedge](ReturnExteriorBasis.lean#L86)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {s : Bool} {A B C F U V : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.transform
          Q e f R S A B C F →
        Exterior.minor
            Q e f R S t →
          Exterior.wedge
              Q e f s A B U →
            hg_scale
                Q e f t U V →
              Exterior.wedge
                Q e f s C F V
```

### [input_covariance](ReturnExteriorBasis.lean#L95)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x t : X} {s : Bool} {A B C F U V : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.transform
          Q e f R S A B C F →
        Exterior.minor
            Q e f R S t →
          Exterior.pole
              Q e f s A B U →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t x →
              hg_scale
                  Q e f x U V →
                Exterior.pole
                  Q e f s C F V
```

### [changed_pole](ReturnExteriorBasis.lean#L105)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {s : Bool} {A B C F U : X × X × X} {R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.transform
          Q e f R S A B C F →
        Exterior.minor
            Q e f R S t →
          Exterior.pole
              Q e f s A B U →
            ¬Concise.NativeIncidencePlane.Origin Q t →
              ∃ V x,
                Exterior.pole
                    Q e f s C F V ∧
                  hg_scale
                      Q e f x U V ∧
                    ¬Concise.NativeIncidencePlane.Origin Q x
```

### [polarLineSpread_basis_change](ReturnExteriorBasis.lean#L115)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X} {s : Bool} {q : X} {A B C F : X × X × X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ∀ {A' B' C' F' : X × X × X},
        hg_vector
            Q e A →
          hg_vector
              Q e B →
            hg_vector
                Q e C →
              hg_vector
                  Q e F →
                Exterior.transform
                    Q e f R S A B A' B' →
                  Exterior.minor
                      Q e f R S a →
                    ¬Concise.NativeIncidencePlane.Origin Q a →
                      Exterior.transform
                          Q e f L M C F C' F' →
                        Exterior.minor
                            Q e f L M b →
                          ¬Concise.NativeIncidencePlane.Origin Q b →
                            (Exterior.polar
                                Q e f o s A B C F q t ↔
                              Exterior.polar
                                Q e f o s A' B' C' F' q t)
```

## ReturnExteriorBlocks

### [regroup](ReturnExteriorBlocks.lean#L38)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s a b x →
      hg_sign
          Q e f s c d y →
        hg_sign
            Q e f s x y z →
          Concise.NativeIncidencePlane.Plus Q e f a d u →
            Concise.NativeIncidencePlane.Plus Q e f b c v →
              hg_sign
                Q e f s u v z
```

### [mixed](ReturnExteriorBlocks.lean#L56)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X × X → X × X → X → Prop
```

### [mixed_reverse](ReturnExteriorBlocks.lean#L59)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o v : X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.mixed
        Q e f L R M S v →
      Exterior.mixed
        Q e f M S L R v
```

### [mixed_sum](ReturnExteriorBlocks.lean#L64)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {L M N R S T H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.mixed
          Q e f L R M S a →
        Exterior.mixed
            Q e f L R N T b →
          Exterior.combine
              Q e f true M N H →
            Exterior.combine
                Q e f true S T J →
              Concise.NativeIncidencePlane.Plus Q e f a b c →
                Exterior.mixed
                  Q e f L R H J c
```

### [minor_combine](ReturnExteriorBlocks.lean#L75)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a d z u v : X} {s : Bool} {L M N R S T : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.combine
          Q e f s L M N →
        Exterior.combine
            Q e f s R S T →
          Exterior.minor
              Q e f L R a →
            Exterior.minor
                Q e f M S d →
              Exterior.mixed
                  Q e f L R M S v →
                Concise.NativeIncidencePlane.Plus Q e f a d u →
                  hg_sign
                      Q e f s u v z →
                    Exterior.minor
                      Q e f N T z
```

### [minor_reverse](ReturnExteriorBlocks.lean#L86)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.minor
          Q e f L M u →
        Exterior.minor
            Q e f M L v →
          Concise.NativeIncidencePlane.Plus Q e f u v o
```

### [minor_rank_one](ReturnExteriorBlocks.lean#L97)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {L R H : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.scale
          Q e f a H L →
        Exterior.scale
            Q e f b H R →
          Exterior.minor
            Q e f L R o
```

### [mixed_product](ReturnExteriorBlocks.lean#L105)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z : X} {L M R S H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.scale
          Q e f a H L →
        Exterior.scale
            Q e f b H R →
          Exterior.scale
              Q e f c J M →
            Exterior.scale
                Q e f d J S →
              Exterior.minor
                  Q e f (a, b) (c, d) x →
                Exterior.minor
                    Q e f H J y →
                  Concise.NativeIncidencePlane.Times Q e f x y z →
                    Exterior.mixed
                      Q e f L R M S z
```

### [two_blocks](ReturnExteriorBlocks.lean#L124)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z : X} {L M N R S T H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.scale
          Q e f a H L →
        Exterior.scale
            Q e f b H R →
          Exterior.scale
              Q e f c J M →
            Exterior.scale
                Q e f d J S →
              Exterior.combine
                  Q e f true L M N →
                Exterior.combine
                    Q e f true R S T →
                  Exterior.minor
                      Q e f (a, b) (c, d) x →
                    Exterior.minor
                        Q e f H J y →
                      Concise.NativeIncidencePlane.Times Q e f x y z →
                        Exterior.minor
                          Q e f N T z
```

## ReturnExteriorLagrange

### [oriented_adj](ReturnExteriorLagrange.lean#L38)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.fst R.fst →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.snd R.snd →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.fst S.fst →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.snd S.snd →
              Exterior.oriented
                  Q e f s L M u →
                Exterior.oriented
                    Q e f s R S v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [wedge_adj](ReturnExteriorLagrange.lean#L46)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_star
          Q e f A C →
        hg_star
            Q e f B F →
          Exterior.wedge
              Q e f s A B U →
            Exterior.wedge
                Q e f s C F V →
              hg_star
                Q e f U V
```

### [mixed_oriented](ReturnExteriorLagrange.lean#L56)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y z : X} {s : Bool} {L M R S H J : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.scale
          Q e f a H L →
        Exterior.scale
            Q e f b H R →
          Exterior.scale
              Q e f c J M →
            Exterior.scale
                Q e f d J S →
              Exterior.oriented
                  Q e f s (a, b) (c, d) x →
                Exterior.oriented
                    Q e f s H J y →
                  Concise.NativeIncidencePlane.Times Q e f x y z →
                    Exterior.mixed
                      Q e f L R M S z
```

### [slot_times](ReturnExteriorLagrange.lean#L65)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b c →
      hg_slot
          Q e f a b u →
        Concise.NativeIncidencePlane.Times Q e f a c u
```

### [split_row](ReturnExteriorLagrange.lean#L70)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o i j : X} {s : Bool} {A C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_star
        Q e f C U →
      hg_star
          Q e f F V →
        hg_form
            Q e f s A C i →
          hg_form
              Q e f s A F j →
            ∃ L M N H,
              Exterior.scale
                  Q e f A.fst (U.fst, V.fst) L ∧
                Exterior.scale
                    Q e f A.snd.fst (U.snd.fst, V.snd.fst) M ∧
                  Exterior.scale
                      Q e f A.snd.snd (U.snd.snd, V.snd.snd) N ∧
                    Exterior.combine
                        Q e f true M N H ∧
                      Exterior.combine
                        Q e f s L H (i, j)
```

### [cauchy_binet](ReturnExteriorLagrange.lean#L82)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {s : Bool} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              Exterior.wedge
                  Q e f s A B U →
                Exterior.wedge
                    Q e f s C F V →
                  hg_form
                      Q e f s U V u →
                    Exterior.pairing
                      Q e f s A B C F u
```

### [mixed_lagrange](ReturnExteriorLagrange.lean#L109)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {s : Bool} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              Exterior.pole
                  Q e f s A B U →
                Exterior.pole
                    Q e f s C F V →
                  (hg_form
                      Q e f s U V u ↔
                    Exterior.pairing
                      Q e f s C F A B u)
```

### [pole_norm](ReturnExteriorLagrange.lean#L122)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {s : Bool} {A B U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          Exterior.pole
              Q e f s A B U →
            (hg_form
                Q e f s U U u ↔
              Exterior.pairing
                Q e f s A B A B u)
```

## ReturnExteriorMinor

### [minor](ReturnExteriorMinor.lean#L40)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X → X × X → X → Prop
```

### [row](ReturnExteriorMinor.lean#L43)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X × X → Prop
```

### [scale](ReturnExteriorMinor.lean#L45)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X → X × X → X × X → Prop
```

### [combine](ReturnExteriorMinor.lean#L48)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X → X × X → X × X → Prop
```

### [minor_value](ReturnExteriorMinor.lean#L51)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.row
        Q e L →
      Exterior.row
          Q e M →
        ∃ u,
          Concise.NativeIncidencePlane.Radial Q e u ∧
            Exterior.minor
              Q e f L M u
```

### [minor_axis](ReturnExteriorMinor.lean#L58)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.minor
        Q e f L M u →
      Concise.NativeIncidencePlane.Radial Q e u
```

### [minor_single](ReturnExteriorMinor.lean#L62)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.minor
        Q e f L M u →
      Exterior.minor
          Q e f L M v →
        u = v
```

### [minor_zero](ReturnExteriorMinor.lean#L70)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {L : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.row
          Q e L →
        Exterior.minor
          Q e f L L o
```

### [minor_adj](ReturnExteriorMinor.lean#L75)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.fst R.fst →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f L.snd R.snd →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.fst S.fst →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f M.snd S.snd →
              Exterior.minor
                  Q e f L M u →
                Exterior.minor
                    Q e f R S v →
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [minor_scale](ReturnExteriorMinor.lean#L83)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c u v : X} {L M R S : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.scale
          Q e f a L R →
        Exterior.scale
            Q e f b M S →
          Exterior.minor
              Q e f L M u →
            Concise.NativeIncidencePlane.Times Q e f a b c →
              Concise.NativeIncidencePlane.Times Q e f c u v →
                Exterior.minor
                  Q e f R S v
```

### [scaled](ReturnExteriorMinor.lean#L93)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f a : X} {L R : X × X},
  Exterior.scale
      Q e f a L R →
    Exterior.row
      Q e R
```

### [combined](ReturnExteriorMinor.lean#L96)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {L M N : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.combine
        Q e f s L M N →
      Exterior.row
        Q e N
```

### [sign_axis](ReturnExteriorMinor.lean#L103)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s a b c →
      Concise.NativeIncidencePlane.Radial Q e c
```

### [sign_sum](ReturnExteriorMinor.lean#L108)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j k x y z : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s i j k →
      hg_sign
          Q e f s a b c →
        Concise.NativeIncidencePlane.Plus Q e f i a x →
          Concise.NativeIncidencePlane.Plus Q e f j b y →
            hg_sign
                Q e f s x y z →
              Concise.NativeIncidencePlane.Plus Q e f k c z
```

### [minor_left](ReturnExteriorMinor.lean#L115)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {s : Bool} {L M N R : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.combine
          Q e f s L M N →
        Exterior.minor
            Q e f L R a →
          Exterior.minor
              Q e f M R b →
            hg_sign
                Q e f s a b c →
              Exterior.minor
                Q e f N R c
```

### [minor_right](ReturnExteriorMinor.lean#L128)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {s : Bool} {L M N R : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.combine
        Q e f s L M N →
      Exterior.minor
          Q e f R L a →
        Exterior.minor
            Q e f R M b →
          hg_sign
              Q e f s a b c →
            Exterior.minor
              Q e f R N c
```

## ReturnExteriorPole

### [oriented](ReturnExteriorPole.lean#L39)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X → X × X → X → Prop
```

### [wedge](ReturnExteriorPole.lean#L44)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X × X → X × X × X → X × X × X → Prop
```

### [pole](ReturnExteriorPole.lean#L50)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X × X → X × X × X → X × X × X → Prop
```

### [pairing](ReturnExteriorPole.lean#L55)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X × X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [oriented_value](ReturnExteriorPole.lean#L59)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      Exterior.row
          Q e L →
        Exterior.row
            Q e M →
          ∃ u,
            Concise.NativeIncidencePlane.Radial Q e u ∧
              Exterior.oriented
                Q e f s L M u
```

### [oriented_single](ReturnExteriorPole.lean#L65)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {s : Bool} {L M : X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.oriented
        Q e f s L M a →
      Exterior.oriented
          Q e f s L M b →
        a = b
```

### [wedge_single](ReturnExteriorPole.lean#L71)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.wedge
        Q e f s A B U →
      Exterior.wedge
          Q e f s A B V →
        U = V
```

### [wedge_value](ReturnExteriorPole.lean#L75)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          ∃ U,
            hg_vector
                Q e U ∧
              Exterior.wedge
                Q e f s A B U
```

### [pole_vector](ReturnExteriorPole.lean#L85)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {s : Bool} {A B U : X × X × X},
  Exterior.pole
      Q e f s A B U →
    hg_vector
      Q e U
```

### [pole_unique](ReturnExteriorPole.lean#L89)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.pole
        Q e f s A B U →
      Exterior.pole
          Q e f s A B V →
        U = V
```

### [pole_value](ReturnExteriorPole.lean#L97)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          ∃ U,
            Exterior.pole
                Q e f s A B U ∧
              ∀ (V : X × X × X),
                Exterior.pole
                    Q e f s A B V →
                  V = U
```

### [pairing_value](ReturnExteriorPole.lean#L103)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              ∃ u,
                Concise.NativeIncidencePlane.Radial Q e u ∧
                  Exterior.pairing
                    Q e f s A B C F u
```

### [pairing_unique](ReturnExteriorPole.lean#L113)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.pairing
        Q e f s A B C F u →
      Exterior.pairing
          Q e f s A B C F v →
        u = v
```

### [pairing_adj](ReturnExteriorPole.lean#L123)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.pairing
          Q e f s A B C F u →
        Exterior.pairing
            Q e f s C F A B v →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

## ReturnExteriorRead

### [polar](ReturnExteriorRead.lean#L40)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X → Bool → X × X × X → X × X × X → X × X × X → X × X × X → X → X → Prop
```

### [eta](ReturnExteriorRead.lean#L45)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X × X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [polar_iff](ReturnExteriorRead.lean#L50)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {s : Bool} {q : X} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Exterior.pole
        Q e f s A B U →
      Exterior.pole
          Q e f s C F V →
        (Exterior.polar
            Q e f o s A B C F q t ↔
          hg_read
            Q e f o s U V q t)
```

### [exterior_modulus_eq_pole_modulus](ReturnExteriorRead.lean#L58)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v t : X} {s : Bool} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              Exterior.pole
                  Q e f s A B U →
                Exterior.pole
                    Q e f s C F V →
                  hg_form
                      Q e f s U U u →
                    hg_form
                        Q e f s V V v →
                      hg_form
                          Q e f s U V a →
                        hg_form
                            Q e f s V U b →
                          Concise.NativeIncidencePlane.Times Q e f u v d →
                            Concise.NativeIncidencePlane.Times Q e f a b c →
                              (Exterior.eta
                                  Q e f s A B C F t ↔
                                ¬Concise.NativeIncidencePlane.Origin Q d ∧
                                  Concise.NativeIncidencePlane.Times Q e f t d c)
```

### [polarLineSpread_formula](ReturnExteriorRead.lean#L79)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {s : Bool} {q : X} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              (Exterior.polar
                  Q e f o s A B C F q t ↔
                Exterior.eta
                    Q e f s A B C F t ∧
                  Concise.NativeIncidencePlane.Plus Q e f t q e)
```

### [line_domain](ReturnExteriorRead.lean#L97)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {A B C F : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            hg_vector
                Q e F →
              Exterior.pairing
                  Q e f s A B A B u →
                Exterior.pairing
                    Q e f s C F C F v →
                  (¬Concise.NativeIncidencePlane.Origin Q u ∧ ¬Concise.NativeIncidencePlane.Origin Q v ↔
                    ∃ q t,
                      Exterior.polar
                          Q e f o s A B C F q t ∧
                        (∀ (i j : X),
                            Exterior.polar
                                Q e f o s A B C F i j →
                              i = q ∧ j = t) ∧
                          Concise.NativeIncidencePlane.Plus Q e f q t e ∧
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q
                                q ∧
                              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f
                                t t)
```

## ReturnExteriorRecovery

### [polarLineSpread_volume_independent](ReturnExteriorRecovery.lean#L40)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X} {s : Bool} {q : X} {A B C F U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ∀ {U' V' : X × X × X},
        Exterior.pole
            Q e f s A B U →
          Exterior.pole
              Q e f s C F V →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
              ¬Concise.NativeIncidencePlane.Origin Q a →
                hg_scale
                    Q e f b U U' →
                  hg_scale
                      Q e f b V V' →
                    (Exterior.polar
                        Q e f o s A B C F q t ↔
                      hg_read
                        Q e f o s U' V' q t)
```

### [exterior_from_return](ReturnExteriorRecovery.lean#L50)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e o D Y R G E I O,
      sc_pair
          Q D D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R G ∧
          G e E ∧
            G o O ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian R E I ∧
                    (∀ (x y : Y),
                        ∃ a b c d,
                          Concise.NativeIncidencePlane.Grid R E I a b x ∧
                            Concise.NativeIncidencePlane.Grid R E I c d y ∧
                              ∀ (s : Bool) (q t : Y),
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric R E s x y q
                                    t ↔
                                  hg_read
                                    R E I O s (E, a, b) (E, c, d) q t) ∧
                      (∀ (s : Bool) (A B : Y × Y × Y),
                          hg_vector
                              R E A →
                            hg_vector
                                R E B →
                              ∃ U,
                                Exterior.pole
                                    R E I s A B U ∧
                                  hg_vector
                                      R E U ∧
                                    (∀ (V : Y × Y × Y),
                                        Exterior.pole
                                            R E I s A B V →
                                          V = U) ∧
                                      (∀ (V : Y × Y × Y),
                                          hg_vector
                                              R E V →
                                            (∀ (C : Y × Y × Y) (u : Y),
                                                hg_vector
                                                    R E C →
                                                  Exterior.volume
                                                      R E I A B C u →
                                                    hg_form
                                                      R E I s C V u) →
                                              V = U) ∧
                                        hg_form
                                            R E I s A U O ∧
                                          hg_form
                                              R E I s B U O ∧
                                            (∀ (C : Y × Y × Y) (u : Y),
                                                hg_vector
                                                    R E C →
                                                  (hg_form
                                                      R E I s C U u ↔
                                                    Exterior.volume
                                                      R E I A B C u)) ∧
                                              ∀ (u : Y),
                                                hg_form
                                                    R E I s U U u ↔
                                                  Exterior.pairing
                                                    R E I s A B A B u) ∧
                        ∀ (s : Bool) (A B C F : Y × Y × Y),
                          hg_vector
                              R E A →
                            hg_vector
                                R E B →
                              hg_vector
                                  R E C →
                                hg_vector
                                    R E F →
                                  (∃ a,
                                      Exterior.pairing
                                          R E I s A B C F a ∧
                                        ∀ (b : Y),
                                          Exterior.pairing
                                              R E I s A B C F b →
                                            b = a) ∧
                                    (∀ (U V : Y × Y × Y) (a : Y),
                                        Exterior.pole
                                            R E I s A B U →
                                          Exterior.pole
                                              R E I s C F V →
                                            (hg_form
                                                R E I s U V a ↔
                                              Exterior.pairing
                                                R E I s C F A B a)) ∧
                                      (∀ (q t : Y),
                                          Exterior.polar
                                              R E I O s A B C F q t ↔
                                            Exterior.eta
                                                R E I s A B C F t ∧
                                              Concise.NativeIncidencePlane.Plus R E I t q E) ∧
                                        (∀ (u v : Y),
                                            Exterior.pairing
                                                R E I s A B A B u →
                                              Exterior.pairing
                                                  R E I s C F C F v →
                                                (¬Concise.NativeIncidencePlane.Origin R u ∧
                                                    ¬Concise.NativeIncidencePlane.Origin R v ↔
                                                  ∃ q t,
                                                    Exterior.polar
                                                        R E I O s A B C F q t ∧
                                                      (∀ (i j : Y), ⋯) ∧
                                                        Concise.NativeIncidencePlane.Plus R E I q t E ∧
                                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                              R E I q q ∧
                                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                              R E I t t)) ∧
                                          ∀ (L M J N : Y × Y) (A' B' C' F' : Y × Y × Y) (a b q t : Y),
                                            Exterior.transform
                                                R E I L M A B A' B' →
                                              Exterior.minor
                                                  R E I L M a →
                                                ¬Concise.NativeIncidencePlane.Origin R a →
                                                  Exterior.transform
                                                      R E I J N C F C' F' →
                                                    Exterior.minor
                                                        R E I J N b →
                                                      ¬Concise.NativeIncidencePlane.Origin R b →
                                                        (Exterior.polar
                                                            R E I O s A B C F q t ↔
                                                          Exterior.polar
                                                            R E I O s A' B' C' F' q t)
```

## ReturnExteriorRiesz

### [slot_zero](ReturnExteriorRiesz.lean#L38)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
      hg_slot
        Q e f o a o
```

### [slot_unit](ReturnExteriorRiesz.lean#L41)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
      hg_slot
        Q e f e a b
```

### [coordinate_forms](ReturnExteriorRiesz.lean#L44)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      hg_star
          Q e f U W →
        hg_form
            Q e f s (e, o, o) U W.fst ∧
          ∃ y z,
            hg_sign
                Q e f s o W.snd.fst y ∧
              hg_sign
                  Q e f s o W.snd.snd z ∧
                hg_form
                    Q e f s (o, e, o) U y ∧
                  hg_form
                    Q e f s (o, o, e) U z
```

### [sign_cancel](ReturnExteriorRiesz.lean#L62)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s o a u →
      hg_sign
          Q e f s o b v →
        u = v → a = b
```

### [right_nondegenerate](ReturnExteriorRiesz.lean#L70)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e U →
      hg_vector
          Q e V →
        (∀ (C : X × X × X) (u : X),
            hg_vector
                Q e C →
              hg_form
                  Q e f s C U u →
                hg_form
                  Q e f s C V u) →
          U = V
```

### [riesz_iff_pole](ReturnExteriorRiesz.lean#L87)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {A B U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e U →
            ((∀ (C : X × X × X) (u : X),
                hg_vector
                    Q e C →
                  Exterior.volume
                      Q e f A B C u →
                    hg_form
                      Q e f s C U u) ↔
              Exterior.pole
                Q e f s A B U)
```

## ReturnExteriorVolume

### [volume](ReturnExteriorVolume.lean#L40)

Def · Signed exterior pairing and polar-line spread

```lean
{X : Type} → (X → X → Prop) → X → X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [volume_value](ReturnExteriorVolume.lean#L44)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_vector
            Q e C →
          ∃ u,
            Exterior.volume
              Q e f A B C u
```

### [volume_riesz](ReturnExteriorVolume.lean#L55)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {s : Bool} {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Exterior.pole
          Q e f s A B U →
        Exterior.volume
            Q e f A B C u →
          hg_form
            Q e f s C U u
```

### [corrected_riesz](ReturnExteriorVolume.lean#L76)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X} {s : Bool} {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e C →
            Exterior.pole
                Q e f s A B U →
              (hg_form
                  Q e f s C U u ↔
                Exterior.volume
                  Q e f A B C u)
```

### [swap_triple](ReturnExteriorVolume.lean#L82)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c i j k : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidencePlane.Times Q e f b c i →
        Concise.NativeIncidencePlane.Times Q e f a c j →
          Concise.NativeIncidencePlane.Times Q e f a i k → Concise.NativeIncidencePlane.Times Q e f b j k
```

### [cyclic_zero](ReturnExteriorVolume.lean#L88)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d h i j k x y z w u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      ∀ {g : X},
        Exterior.minor
            Q e f (b, h) (c, g) i →
          Exterior.minor
              Q e f (c, g) (a, d) j →
            Exterior.minor
                Q e f (a, d) (b, h) k →
              Concise.NativeIncidencePlane.Times Q e f a i x →
                Concise.NativeIncidencePlane.Times Q e f b j y →
                  Concise.NativeIncidencePlane.Times Q e f c k z →
                    Concise.NativeIncidencePlane.Plus Q e f y z w →
                      Concise.NativeIncidencePlane.Plus Q e f x w u → u = o
```

### [reverse_columns](ReturnExteriorVolume.lean#L106)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f a b c d u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
    Exterior.minor
        Q e f (a, b) (c, d) u →
      Exterior.minor
        Q e f (d, c) (b, a) u
```

### [incident](ReturnExteriorVolume.lean#L111)

Theorem · Signed exterior pairing and polar-line spread

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {s : Bool} {A B U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          Exterior.pole
              Q e f s A B U →
            hg_form
                Q e f s A U o ∧
              hg_form
                Q e f s B U o
```

## ReturnIntersectionAxis

### [ix_adjoint](ReturnIntersectionAxis.lean#L43)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f x y →
        idc_core
          Q e f o y
```

### [ix_coords](ReturnIntersectionAxis.lean#L79)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      Concise.NativeIncidencePlane.Grid Q e f a b x →
        idc_core
            Q e f o a ∧
          idc_core
            Q e f o b
```

## ReturnIntersectionBasis

### [ix_origin](ReturnIntersectionBasis.lean#L41)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    idc_core
      Q e f o o
```

### [ix_upright](ReturnIntersectionBasis.lean#L47)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    idc_core
      Q e f o f
```

### [ix_scale](ReturnIntersectionBasis.lean#L51)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o a →
      idc_core
          Q e f o x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e a x y →
          idc_core
            Q e f o y
```

### [ix_normal](ReturnIntersectionBasis.lean#L60)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x e →
      State.Normal
        Q x
```

### [ix_unit_vector](ReturnIntersectionBasis.lean#L72)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      idc_core
          Q e f o x →
        ¬Concise.NativeIncidencePlane.Origin Q x →
          ∃ y t,
            idc_core
                Q e f o y ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y e ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.ProjectiveScale Q e t x y ∧
                  ¬Concise.NativeIncidencePlane.Origin Q t
```

### [ix_mate](ReturnIntersectionBasis.lean#L92)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x x e →
        ∃ y,
          idc_core
              Q e f o y ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e y y e ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y o
```

## ReturnIntersectionDatum

### [ix_corner](ReturnIntersectionDatum.lean#L44)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Corner
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α →
        Concise.NativeIncidencePlane.Corner Q e f α.val
```

### [ix_grid](ReturnIntersectionDatum.lean#L51)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Grid
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ →
        Concise.NativeIncidencePlane.Grid Q e f α.val β.val γ.val
```

### [ix_plus](ReturnIntersectionDatum.lean#L62)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Plus
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ ↔
        Concise.NativeIncidencePlane.Plus Q e f α.val β.val γ.val
```

### [ix_times](ReturnIntersectionDatum.lean#L80)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Times
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ ↔
        Concise.NativeIncidencePlane.Times Q e f α.val β.val γ.val
```

### [ix_start](ReturnIntersectionDatum.lean#L95)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      State.Start
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        ⟨o,
          ix_origin
            s⟩
```

### [ix_law](ReturnIntersectionDatum.lean#L108)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      rf_law
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨o,
          ix_origin
            s⟩
```

### [ix_datum](ReturnIntersectionDatum.lean#L118)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.ContactInput.datum
        (idc_rel
          Q
          (idc_core
            Q e f o))
```

## ReturnIntersectionMotion

### [ix_pair_bridge](ReturnIntersectionMotion.lean#L41)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e) D →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D
```

### [ix_change](ReturnIntersectionMotion.lean#L49)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u u e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e v v e →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e u v o →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e)
            (State.ReadAxes
              Q e f u v)
```

### [ix_invariant](ReturnIntersectionMotion.lean#L73)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o u →
      idc_core
          Q e f o v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Transport
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e)
            (State.ReadAxes
              Q e f u v) →
          ∀ {x y : X},
            State.ReadAxes
                Q e f u v x y →
              (idc_core
                  Q e f o x ↔
                idc_core
                  Q e f o y)
```

### [ix_move](ReturnIntersectionMotion.lean#L90)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      idc_core
          Q e f o x →
        ∃ D y,
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
            D x y ∧
              Concise.NativeIncidencePlane.Radial Q e y ∧
                ∀ {a b : X},
                  D a b →
                    (idc_core
                        Q e f o a ↔
                      idc_core
                        Q e f o b)
```

### [ix_acts](ReturnIntersectionMotion.lean#L110)

Def · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
{X : Type} → (U : X → Prop) → (X → X → Prop) → Subtype U → Subtype U → Prop
```

### [ix_bridge](ReturnIntersectionMotion.lean#L112)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q D : X → X → Prop} {U : X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    (∀ {x y : X}, D x y → (U x ↔ U y)) →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (idc_rel
          Q U)
        (idc_rel
          Q U)
        (ix_acts
          U D)
```

### [ix_down](ReturnIntersectionMotion.lean#L122)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {U : X → Prop} {x y : Subtype U},
  Concise.NativeIncidencePlane.Radial Q x.val y.val →
    Concise.NativeIncidencePlane.Radial
      (idc_rel
        Q U)
      x y
```

### [ix_homogeneous](ReturnIntersectionMotion.lean#L129)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction.Homogeneous
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
```

## ReturnIntersectionOriginal

### [ix_transfer](ReturnIntersectionOriginal.lean#L49)

Theorem · Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
        T e E →
          (∀ (x : X),
              idc_core
                Q e f o x) →
            ∀ (y : Y),
              idc_core
                R E F O y
```

### [ix_image](ReturnIntersectionOriginal.lean#L66)

Theorem · Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o)
      (y : X),
      idc_core
          Q e f o y ↔
        ∃ x,
          gp_grid
            (idc_rel
              Q
              (idc_core
                Q e f o))
            ⟨e,
              idc_unit
                Q e f o⟩
            ⟨f,
              ix_upright
                s⟩
            Q e f
            (ix_axis
              Q e f o)
            x y
```

### [ix_pull](ReturnIntersectionOriginal.lean#L80)

Theorem · Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop}
  {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z} {G : X → Z → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (∀ (x : X),
          idc_core
            Q e f o x) →
        rf_solution
            R E C D' →
          cx_frame
              C E P i' j' o' →
            gp_axis
                Q e f P i' j' G →
              (∀ (z : Z),
                  idc_core
                      P i' j' o' z ↔
                    ∃ x,
                      gp_grid
                        Q e f P i' j' G x z) →
                ∃ H,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (State.Links
                        C)
                      P H ∧
                    H E i' ∧
                      have V :=
                        idc_pull
                          P i' j' o' H;
                      ∃ u,
                        idc_inside
                            R E C D' V u ∧
                          ∃ B,
                            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                                (idc_rel
                                  (State.Links
                                    C)
                                  V)
                                B ∧
                              B e ⟨E, u⟩
```

### [ix_actual](ReturnIntersectionOriginal.lean#L124)

Theorem · Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {Y : Type} {R : Y → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop} {Z : Type} {P : Z → Z → Prop}
  {i' j' o' : Z},
  rf_solution
      R E C D' →
    cx_frame
        C E P i' j' o' →
      ∃ H,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (State.Links
              C)
            P H ∧
          H E i' ∧
            have V :=
              idc_pull
                P i' j' o' H;
            ∃ u,
              idc_inside
                  R E C D' V u ∧
                ∃ B,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (idc_rel
                        P
                        (idc_core
                          P i' j' o'))
                      (idc_rel
                        (State.Links
                          C)
                        V)
                      B ∧
                    B
                      ⟨i',
                        idc_unit
                          P i' j' o'⟩
                      ⟨E, u⟩
```

### [ix_return](ReturnIntersectionOriginal.lean#L133)

Theorem · Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.datum Q →
    ∃ e K L U a,
      rf_solution
          Q e K L ∧
        idc_inside
            Q e K L U a ∧
          Concise.ContactInput.datum
              (idc_rel
                Q U) ∧
            Concise.ContactInput.datum
                (idc_rel
                  (State.Links
                    K)
                  U) ∧
              Concise.ContactInput.datum
                  (idc_rel
                    (State.Links
                      L)
                    U) ∧
                ∀ (sign : Bool),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                    (idc_table
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e sign) U)
                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                      (idc_rel
                        Q U)
                      ⟨e, a⟩ sign)
```

## ReturnIntersectionOutput

### [ix_difference](ReturnIntersectionOutput.lean#L42)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X} {U : X → Prop},
  State.Start
      Q e f o →
    gp_closed
        Q e f o U →
      U x → U z → Concise.NativeIncidencePlane.Plus Q e f x y z → U y
```

### [ix_pair](ReturnIntersectionOutput.lean#L54)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      idc_core
          Q e f o y →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.pairing Q e x y z →
          idc_core
            Q e f o z
```

### [ix_form](ReturnIntersectionOutput.lean#L72)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    ∀ {sign : Bool},
      idc_core
          Q e f o x →
        idc_core
            Q e f o y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e sign x y z →
            idc_core
              Q e f o z
```

### [ix_kernel](ReturnIntersectionOutput.lean#L82)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    ∀ {sign : Bool},
      idc_core
          Q e f o x →
        idc_core
            Q e f o y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e sign x y z →
            idc_core
              Q e f o z
```

### [ix_metric](ReturnIntersectionOutput.lean#L100)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z q : X},
  State.Start
      Q e f o →
    ∀ {sign : Bool},
      idc_core
          Q e f o x →
        idc_core
            Q e f o y →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric Q e sign x y q z →
            idc_core
                Q e f o q ∧
              idc_core
                Q e f o z
```

### [ix_outputs](ReturnIntersectionOutput.lean#L117)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    gp_outputs
      Q e
      (idc_core
        Q e f o)
```

### [ix_feedback](ReturnIntersectionOutput.lean#L123)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (x : X),
      idc_core
          Q e f o x ↔
        ∀ (U : X → Prop),
          gp_closed
              Q e f o U →
            gp_outputs
                Q e U →
              U x
```

## ReturnIntersectionRead

### [ix_division](ReturnIntersectionRead.lean#L41)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      idc_core
          Q e f o z →
        Concise.NativeIncidencePlane.Times Q e f x y z →
          ¬Concise.NativeIncidencePlane.Origin Q x →
            idc_core
              Q e f o y
```

### [ix_touch](ReturnIntersectionRead.lean#L49)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X},
  State.Start
      Q e f o →
    Concise.NativeIncidencePlane.Radial Q e x →
      Concise.NativeIncidencePlane.Radial Q e y →
        idc_core
            Q e f o x →
          Q x y →
            idc_core
              Q e f o y
```

### [ix_test](ReturnIntersectionRead.lean#L59)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x t : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      idc_core
          Q e f o k →
        ¬Concise.NativeIncidencePlane.Origin Q k →
          Concise.NativeIncidencePlane.Radial Q k t →
            Q x t →
              idc_core
                Q e f o t
```

### [ix_common_axis](ReturnIntersectionRead.lean#L65)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y z : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o x →
      idc_core
          Q e f o y →
        Concise.NativeIncidencePlane.Radial Q e x →
          Q x z →
            Q y z →
              ∃ w,
                idc_core
                    Q e f o w ∧
                  Q x w ∧ Q y w
```

### [ix_radial](ReturnIntersectionRead.lean#L93)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (Concise.NativeIncidencePlane.Radial
          (idc_rel
            Q
            (idc_core
              Q e f o))
          α β ↔
        Concise.NativeIncidencePlane.Radial Q α.val β.val)
```

### [ix_zero_test](ReturnIntersectionRead.lean#L108)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α :
    Subtype
      (idc_core
        Q e f o)},
  State.Start
      Q e f o →
    (Concise.NativeIncidencePlane.Origin
        (idc_rel
          Q
          (idc_core
            Q e f o))
        α ↔
      Concise.NativeIncidencePlane.Origin Q α.val)
```

### [ix_same](ReturnIntersectionRead.lean#L118)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ¬Concise.NativeIncidencePlane.Origin Q α.val →
        (Concise.NativeIncidencePlane.Same
            (idc_rel
              Q
              (idc_core
                Q e f o))
            α β γ ↔
          Concise.NativeIncidencePlane.Same Q α.val β.val γ.val)
```

### [ix_rows](ReturnIntersectionRead.lean#L125)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (idc_rel
            Q
            (idc_core
              Q e f o))
          α β ↔
        Concise.NativeIncidenceDiagram.LocalBook.SameRow Q α.val β.val)
```

## ReturnIntersectionSolution

### [ix_grid_iff](ReturnIntersectionSolution.lean#L43)

Theorem · Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β γ :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidencePlane.Grid
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β γ ↔
        Concise.NativeIncidencePlane.Grid Q e f α.val β.val γ.val
```

### [ix_star](ReturnIntersectionSolution.lean#L53)

Theorem · The two orientations including both signed tables, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
          (idc_rel
            Q
            (idc_core
              Q e f o))
          ⟨e,
            idc_unit
              Q e f o⟩
          ⟨f,
            ix_upright
              s⟩
          α β ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f α.val β.val
```

### [ix_axis](ReturnIntersectionSolution.lean#L73)

Def · The two orientations including both signed tables, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
{X : Type} →
  (Q : X → X → Prop) →
    (e f o : X) →
      Subtype
          (idc_core
            Q e f o) →
        X → Prop
```

### [ix_comparison](ReturnIntersectionSolution.lean#L76)

Theorem · The two orientations including both signed tables, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      gp_axis
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        Q e f
        (ix_axis
          Q e f o)
```

### [ix_solution](ReturnIntersectionSolution.lean#L91)

Theorem · The two orientations including both signed tables, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      rf_solution
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        (idc_table
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true)
          (idc_core
            Q e f o))
        (idc_table
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false)
          (idc_core
            Q e f o))
```

### [ix_again](ReturnIntersectionSolution.lean#L107)

Theorem · Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o)
      (x :
        Subtype
          (idc_core
            Q e f o)),
      idc_core
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        ⟨o,
          ix_origin
            s⟩
        x
```

## ReturnIntersectionSpine

### [ix_exchange](ReturnIntersectionSpine.lean#L44)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.ExchangeAxes
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
```

### [ix_parallel](ReturnIntersectionSpine.lean#L64)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
        (∀ {x y : X},
            M x y →
              (idc_core
                  Q e f o x ↔
                idc_core
                  Q e f o y)) →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel
            (idc_rel
              Q
              (idc_core
                Q e f o))
            (ix_acts
              (idc_core
                Q e f o)
              M)
```

### [ix_translation](ReturnIntersectionSpine.lean#L78)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X},
  State.Start
      Q e f o →
    idc_core
        Q e f o a →
      State.SaturateRows
          Q (Concise.NativeIncidencePlane.AddPoint Q e f a) x y →
        (idc_core
            Q e f o x ↔
          idc_core
            Q e f o y)
```

### [ix_slide](ReturnIntersectionSpine.lean#L96)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      ∃ M,
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Slide
            (idc_rel
              Q
              (idc_core
                Q e f o))
            ⟨f,
              ix_upright
                s⟩
            M ∧
          M
            ⟨o,
              ix_origin
                s⟩
            ⟨e,
              idc_unit
                Q e f o⟩
```

### [ix_dilation](ReturnIntersectionSpine.lean#L108)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {M : X → X → Prop},
  State.Start
      Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Q M →
      M o o →
        M e a →
          idc_core
              Q e f o a →
            ¬Concise.NativeIncidencePlane.Origin Q a →
              M x y →
                (idc_core
                    Q e f o x ↔
                  idc_core
                    Q e f o y)
```

### [ix_no_common](ReturnIntersectionSpine.lean#L120)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}
  {α β :
    Subtype
      (idc_core
        Q e f o)},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      (¬State.CommonNeighbor
            (idc_rel
              Q
              (idc_core
                Q e f o))
            α β ↔
        ¬State.CommonNeighbor
            Q α.val β.val)
```

### [ix_spine](ReturnIntersectionSpine.lean#L131)

Theorem · The two orientations including both signed tables, Arithmetic and idempotence on the generated restriction, Restriction of one literal input to its original labels, Direct comparison on original labels from any two inputs

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    ∀
      (s :
        State.Start
          Q e f o),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
        (idc_rel
          Q
          (idc_core
            Q e f o))
        ⟨e,
          idc_unit
            Q e f o⟩
        ⟨f,
          ix_upright
            s⟩
        ⟨o,
          ix_origin
            s⟩
```

