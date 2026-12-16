# Local declarations

The 156 named theorems and 29 other declarations in the new modules are listed here. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnGridBasis

### [value](ReturnGridBasis.lean#L14)

Def · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → F
```

### [step](ReturnGridBasis.lean#L16)

Def · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} →
  [Concise.ClaudeModel.Fld F] → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F
```

### [incident](ReturnGridBasis.lean#L18)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (p l : Concise.ClaudeModel.Pt F),
  Concise.ClaudeModel.Q p l ↔ Concise.FiniteGrid.value p l = 𝟘
```

### [difference](ReturnGridBasis.lean#L23)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (p l z : Concise.ClaudeModel.Pt F),
  Concise.FiniteGrid.value p l =
    p.fst * (Concise.FiniteGrid.step l z).fst + p.snd * (Concise.FiniteGrid.step l z).snd +
      Concise.FiniteGrid.value p z
```

### [nonzero](ReturnGridBasis.lean#L27)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a b : Concise.ClaudeModel.Pt F),
  ¬Concise.ClaudeModel.Q a b → Concise.FiniteGrid.value a b ≠ 𝟘
```

### [determinant](ReturnGridBasis.lean#L30)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y x y z : Concise.ClaudeModel.Pt F},
  ¬Concise.ClaudeModel.Q X x ∧ Concise.ClaudeModel.Q X y ∧ Concise.ClaudeModel.Q X z →
    Concise.ClaudeModel.Q Y x ∧ ¬Concise.ClaudeModel.Q Y y ∧ Concise.ClaudeModel.Q Y z →
      Concise.ClaudeModel.det (Concise.FiniteGrid.step x z) (Concise.FiniteGrid.step y z) ≠ 𝟘
```

### [basis](ReturnGridBasis.lean#L47)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (a b c : Concise.ClaudeModel.Pt F),
  Concise.ClaudeModel.det a b ≠ 𝟘 → ∃ r s, c.fst = r * a.fst + s * b.fst ∧ c.snd = r * a.snd + s * b.snd
```

### [equation](ReturnGridBasis.lean#L54)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y x y z : Concise.ClaudeModel.Pt F},
  ¬Concise.ClaudeModel.Q X x ∧ Concise.ClaudeModel.Q X y ∧ Concise.ClaudeModel.Q X z →
    Concise.ClaudeModel.Q Y x ∧ ¬Concise.ClaudeModel.Q Y y ∧ Concise.ClaudeModel.Q Y z →
      ∀ (l : Concise.ClaudeModel.Pt F),
        ∃ a b c,
          ∀ (p : Concise.ClaudeModel.Pt F),
            Concise.FiniteGrid.value p l =
              a * Concise.FiniteGrid.value p x + b * Concise.FiniteGrid.value p y +
                c * Concise.FiniteGrid.value p z
```

## ReturnGridComplete

### [complete](ReturnGridComplete.lean#L16)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (r : F),
  r† = r → r * r * r = 𝟙 + 𝟙 → Concise.FiniteGrid.test Concise.ClaudeModel.Q
```

## ReturnGridCoordinates

### [coord](ReturnGridCoordinates.lean#L13)

Def · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} →
  [Concise.ClaudeModel.Fld F] →
    Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → Concise.ClaudeModel.Pt F → F
```

### [axis_point](ReturnGridCoordinates.lean#L15)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (p x z : Concise.ClaudeModel.Pt F),
  Concise.ClaudeModel.Q p x → Concise.FiniteGrid.coord x z p = 𝟘
```

### [live](ReturnGridCoordinates.lean#L19)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {y z P : Concise.ClaudeModel.Pt F},
  ¬Concise.ClaudeModel.Q P y → ¬Concise.ClaudeModel.Q P z → Concise.FiniteGrid.coord y z P ≠ 𝟘
```

### [slope](ReturnGridCoordinates.lean#L26)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y x y z l : Concise.ClaudeModel.Pt F},
  ¬Concise.ClaudeModel.Q X x ∧ Concise.ClaudeModel.Q X y ∧ Concise.ClaudeModel.Q X z →
    Concise.ClaudeModel.Q Y x ∧ ¬Concise.ClaudeModel.Q Y y ∧ Concise.ClaudeModel.Q Y z →
      ¬Concise.ClaudeModel.Q Y l →
        ∃ a b,
          ∀ (p : Concise.ClaudeModel.Pt F),
            Concise.ClaudeModel.Q p l →
              Concise.FiniteGrid.value p y =
                a * Concise.FiniteGrid.value p x + b * Concise.FiniteGrid.value p z
```

### [finite](ReturnGridCoordinates.lean#L43)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y z P : Concise.ClaudeModel.Pt F} {a b : F},
  Concise.FiniteGrid.value P y = a * Concise.FiniteGrid.value P x + b * Concise.FiniteGrid.value P z →
    ¬Concise.ClaudeModel.Q P z → Concise.FiniteGrid.coord y z P = a * Concise.FiniteGrid.coord x z P + b
```

### [vanishes](ReturnGridCoordinates.lean#L48)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {O x y z : Concise.ClaudeModel.Pt F} {a b : F},
  Concise.FiniteGrid.value O y = a * Concise.FiniteGrid.value O x + b * Concise.FiniteGrid.value O z →
    Concise.ClaudeModel.Q O x ∧ Concise.ClaudeModel.Q O y ∧ ¬Concise.ClaudeModel.Q O z → b = 𝟘
```

### [equal_coord](ReturnGridCoordinates.lean#L54)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y x y z P R S : Concise.ClaudeModel.Pt F},
  ¬Concise.ClaudeModel.Q X x ∧ Concise.ClaudeModel.Q X y ∧ Concise.ClaudeModel.Q X z →
    Concise.ClaudeModel.Q Y x ∧ ¬Concise.ClaudeModel.Q Y y ∧ Concise.ClaudeModel.Q Y z →
      Concise.FiniteGrid.parallel Concise.ClaudeModel.Q X Y P R S →
        ¬Concise.ClaudeModel.Q P z →
          ¬Concise.ClaudeModel.Q R z →
            ¬Concise.ClaudeModel.Q S z →
              Concise.FiniteGrid.coord y z P = Concise.FiniteGrid.coord y z R ∧
                Concise.FiniteGrid.coord y z P = Concise.FiniteGrid.coord y z S
```

### [through_origin](ReturnGridCoordinates.lean#L69)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {X Y O x y z l : Concise.ClaudeModel.Pt F},
  ¬Concise.ClaudeModel.Q X x ∧ Concise.ClaudeModel.Q X y ∧ Concise.ClaudeModel.Q X z →
    Concise.ClaudeModel.Q Y x ∧ ¬Concise.ClaudeModel.Q Y y ∧ Concise.ClaudeModel.Q Y z →
      Concise.ClaudeModel.Q O x ∧ Concise.ClaudeModel.Q O y ∧ ¬Concise.ClaudeModel.Q O z →
        ¬Concise.ClaudeModel.Q Y l →
          Concise.ClaudeModel.Q O l →
            ∃ a,
              ∀ (p : Concise.ClaudeModel.Pt F),
                Concise.ClaudeModel.Q p l →
                  Concise.FiniteGrid.value p y = a * Concise.FiniteGrid.value p x ∧
                    (¬Concise.ClaudeModel.Q p z →
                      Concise.FiniteGrid.coord y z p = a * Concise.FiniteGrid.coord x z p)
```

## ReturnGridHistory

### [equivalent](ReturnGridHistory.lean#L20)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {P R : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent P R →
    (Concise.FiniteGrid.test P ↔ Concise.FiniteGrid.test R)
```

### [ground](ReturnGridHistory.lean#L27)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (real : ∀ (a : F), a† = a),
  Concise.FiniteGrid.test Concise.ClaudeModel.Q ↔ ∃ t, t * t * t = 𝟙 + 𝟙
```

### [small_history](ReturnGridHistory.lean#L38)

Theorem · Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∃ X K L e f o S,
  cu_history
      K L e f o S ∧
    ¬cb_target
          K e ∧
      ¬Concise.FiniteGrid.test
          (State.Links
            K)
```

### [history_field](ReturnGridHistory.lean#L56)

Theorem · Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {B : Type} [inst : Concise.ClaudeModel.Fld B],
  (∀ (a : B), a† = a) →
    (∀ (a : B), (∃ b, b * b = a) ∨ ∃ b, b * b = -a) →
      (∃ x, x * x * x = 𝟙 + 𝟙) →
        ∀ (l : Concise.FieldModel.Listing B),
          ∃ X K L e f o S,
            cu_history
                K L e f o S ∧
              cb_target
                  K e ∧
                Concise.FiniteGrid.test
                  (State.Links
                    K)
```

### [large_history](ReturnGridHistory.lean#L80)

Theorem · Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∃ X K L e f o S,
  cu_history
      K L e f o S ∧
    cb_target
        K e ∧
      Concise.FiniteGrid.test
        (State.Links
          K)
```

## ReturnGridImage

### [image](ReturnGridImage.lean#L21)

Theorem · Pattern and doubled unit in complexified plane models

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  have K :=
    State.Probes.Entries
      Concise.FieldModel.compactPoint;
  cb_target
      K Concise.ClaudeModel.pe ↔
    ∃ t, t * t * t = 𝟙 + 𝟙
```

### [image_iff](ReturnGridImage.lean#L40)

Theorem · Pattern and doubled unit in complexified plane models

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] (real : ∀ (a : F), a† = a),
  have K :=
    State.Probes.Entries
      Concise.FieldModel.compactPoint;
  Concise.FiniteGrid.test
      (State.Links
        K) ↔
    cb_target
      K Concise.ClaudeModel.pe
```

## ReturnGridParallel

### [left_depth](ReturnGridParallel.lean#L12)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FiniteGrid.depth 𝟙 𝟘 𝟘 ≠ 𝟘
```

### [right_depth](ReturnGridParallel.lean#L15)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FiniteGrid.depth 𝟘 𝟙 𝟘 ≠ 𝟘
```

### [diag_depth](ReturnGridParallel.lean#L18)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FiniteGrid.depth 𝟙 𝟙 𝟘 ≠ 𝟘
```

### [misses](ReturnGridParallel.lean#L22)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y z a b c : F},
  Concise.FiniteGrid.depth x y z ≠ 𝟘 →
    Concise.FiniteGrid.bias a b c ≠ 𝟘 →
      a * x + b * y + c * z = 𝟙 →
        ¬Concise.ClaudeModel.Q (Concise.FiniteGrid.point x y z) (Concise.FiniteGrid.line a b c)
```

### [parallel_vertical](ReturnGridParallel.lean#L27)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x a b c : F},
  Concise.FiniteGrid.NN x →
    Concise.FiniteGrid.NN a →
      Concise.FiniteGrid.NN b →
        Concise.FiniteGrid.NN c →
          Concise.FiniteGrid.parallel Concise.ClaudeModel.Q (Concise.FiniteGrid.point 𝟘 𝟙 𝟘)
            (Concise.FiniteGrid.point 𝟙 𝟘 𝟘) (Concise.FiniteGrid.point x a 𝟙) (Concise.FiniteGrid.point x b 𝟙)
            (Concise.FiniteGrid.point x c 𝟙)
```

### [parallel_horizontal](ReturnGridParallel.lean#L39)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b y : F},
  Concise.FiniteGrid.NN a →
    Concise.FiniteGrid.NN b →
      Concise.FiniteGrid.NN y →
        Concise.FiniteGrid.parallel Concise.ClaudeModel.Q (Concise.FiniteGrid.point 𝟙 𝟘 𝟘)
          (Concise.FiniteGrid.point 𝟘 𝟙 𝟘) (Concise.FiniteGrid.point a y 𝟙) (Concise.FiniteGrid.point b y 𝟙)
          (Concise.FiniteGrid.point b y 𝟙)
```

## ReturnGridPattern

### [parallel](ReturnGridPattern.lean#L13)

Def · Finite incidence test, Transport between the two faces and obstruction to maps, Pattern and doubled unit in complexified plane models, Visibility on an induced finite stage of the history, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [test](ReturnGridPattern.lean#L21)

Def · Finite incidence test, Transport between the two faces and obstruction to maps, Pattern and doubled unit in complexified plane models, Visibility on an induced finite stage of the history, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [parallel_carry](ReturnGridPattern.lean#L34)

Theorem · Pattern and doubled unit in complexified plane models, Visibility on an induced finite stage of the history, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X Y : Type} {P : X → X → Prop} {Q : Y → Y → Prop} {G : X → Y → Prop},
  (∀ (a : X), ∃ b, G a b) →
    (∀ {a b : X} {c d : Y}, G a c → G b d → (P a b ↔ Q c d)) →
      ∀ {u v a b c : X} {U V A B C : Y},
        G u U →
          G v V →
            G a A →
              G b B →
                G c C → Concise.FiniteGrid.parallel P u v a b c → Concise.FiniteGrid.parallel Q U V A B C
```

### [transfer](ReturnGridPattern.lean#L46)

Theorem · Pattern and doubled unit in complexified plane models, Visibility on an induced finite stage of the history, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X Y : Type} {P : X → X → Prop} {Q : Y → Y → Prop} {G : X → Y → Prop},
  (∀ (a : X), ∃ b, G a b) →
    (∀ {a b : X} {c d : Y}, G a c → G b d → (P a b ↔ Q c d)) →
      Concise.FiniteGrid.test P → Concise.FiniteGrid.test Q
```

## ReturnGridProjection

### [depth](ReturnGridProjection.lean#L12)

Def · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F → F
```

### [bias](ReturnGridProjection.lean#L13)

Def · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F → F
```

### [point](ReturnGridProjection.lean#L14)

Def · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F → Concise.ClaudeModel.Pt F
```

### [line](ReturnGridProjection.lean#L16)

Def · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → F → F → Concise.ClaudeModel.Pt F
```

### [projection](ReturnGridProjection.lean#L21)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y z a b c : F},
  Concise.FiniteGrid.depth x y z ≠ 𝟘 →
    Concise.FiniteGrid.bias a b c ≠ 𝟘 →
      (Concise.ClaudeModel.Q (Concise.FiniteGrid.point x y z) (Concise.FiniteGrid.line a b c) ↔
        a * x + b * y + c * z = 𝟘)
```

### [avoid](ReturnGridProjection.lean#L47)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F}, a ≠ b → b + -a ≠ 𝟘
```

### [fin](ReturnGridProjection.lean#L51)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {x y : F},
  Concise.FiniteGrid.NN x → Concise.FiniteGrid.NN y → Concise.FiniteGrid.depth x y 𝟙 ≠ 𝟘
```

## ReturnGridSides

### [column_read](ReturnGridSides.lean#L20)

Theorem · Transport between the two faces and obstruction to maps, Existence of the common induced solution

```lean
∀ {X : Type} {Q P D : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sc_pair
        Q D D →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) P →
        (Concise.FiniteGrid.test P ↔ Concise.FiniteGrid.test Q)
```

### [sides](ReturnGridSides.lean#L29)

Theorem · Transport between the two faces and obstruction to maps, Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop} {e : X},
  rf_solution
      Q e K L →
    (Concise.FiniteGrid.test Q ↔
        Concise.FiniteGrid.test
          (State.Links
            K)) ∧
      (Concise.FiniteGrid.test Q ↔
        Concise.FiniteGrid.test
          (State.Links
            L))
```

### [obstruction](ReturnGridSides.lean#L43)

Theorem · Transport between the two faces and obstruction to maps, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop},
  Concise.FiniteGrid.test Q →
    ¬Concise.FiniteGrid.test R →
      ∀ (G H : X → Y → Prop),
        (∀ (a : X), ∃ b, G a b) →
          (∀ (a : X), ∃ b, H a b) → ¬∀ {a b : X} {c d : Y}, G a c → H b d → (Q a b ↔ R c d)
```

## ReturnGridSign

### [NN](ReturnGridSign.lean#L12)

Def · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Prop
```

### [Pos](ReturnGridSign.lean#L13)

Def · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{F : Type} → [Concise.ClaudeModel.Fld F] → F → Prop
```

### [nn_add](ReturnGridSign.lean#L15)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FiniteGrid.NN a → Concise.FiniteGrid.NN b → Concise.FiniteGrid.NN (a + b)
```

### [pos_add](ReturnGridSign.lean#L20)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b : F},
  Concise.FiniteGrid.Pos a → Concise.FiniteGrid.NN b → Concise.FiniteGrid.Pos (a + b)
```

### [nn0](ReturnGridSign.lean#L28)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FiniteGrid.NN 𝟘
```

### [pos1](ReturnGridSign.lean#L29)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FiniteGrid.Pos 𝟙
```

### [pos2](ReturnGridSign.lean#L30)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F], Concise.FiniteGrid.Pos (𝟙 + 𝟙)
```

### [admits_norm](ReturnGridSign.lean#L32)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r : F},
  r† = r → r * r * r = 𝟙 + 𝟙 → Concise.FiniteGrid.NN r ∧ Concise.FiniteGrid.NN (r * r)
```

### [not_two](ReturnGridSign.lean#L48)

Theorem · Pattern and doubled unit in complexified plane models, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {r : F}, r * r * r = 𝟙 + 𝟙 → r ≠ 𝟙 + 𝟙
```

## ReturnGridSound

### [triple](ReturnGridSound.lean#L12)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F] {a b u v w t : F},
  u ≠ 𝟘 → a ≠ 𝟘 → a * v = b * u → a * w = b * v → a * t = b * w → t = u + u → ∃ r, r * r * r = 𝟙 + 𝟙
```

### [sound](ReturnGridSound.lean#L27)

Theorem · Pattern and doubled unit in complexified plane models, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {F : Type} [inst : Concise.ClaudeModel.Fld F],
  Concise.FiniteGrid.test Concise.ClaudeModel.Q → ∃ r, r * r * r = 𝟙 + 𝟙
```

## ReturnGridTransport

### [parallel_pair](ReturnGridTransport.lean#L11)

Theorem · Transport between the two faces and obstruction to maps, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X Y : Type} {P : X → X → Prop} {Q : Y → Y → Prop} {G H : X → Y → Prop},
  (∀ (a : X), ∃ b, H a b) →
    (∀ {a b : X} {c d : Y}, G a c → H b d → (P a b ↔ Q c d)) →
      ∀ {u v a b c : X} {U V A B C : Y},
        G u U →
          G v V →
            G a A →
              G b B →
                G c C → Concise.FiniteGrid.parallel P u v a b c → Concise.FiniteGrid.parallel Q U V A B C
```

### [bipartite](ReturnGridTransport.lean#L22)

Theorem · Transport between the two faces and obstruction to maps, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X Y : Type} {P : X → X → Prop} {Q : Y → Y → Prop} {G H : X → Y → Prop},
  (∀ (a : X), ∃ b, G a b) →
    (∀ (a : X), ∃ b, H a b) →
      (∀ {a b : X} {c d : Y}, G a c → H b d → (P a b ↔ Q c d)) →
        Concise.FiniteGrid.test P → Concise.FiniteGrid.test Q
```

### [columns](ReturnGridTransport.lean#L64)

Theorem · Transport between the two faces and obstruction to maps, Existence of the common induced solution

```lean
∀ {X : Type} {P R H : X → X → Prop},
  (∀ (a : X), ∃ b, H a b) →
    (∀ (b : X), ∃ a, H a b) →
      (∀ {a b : X}, H a b → ∀ (x : X), P x a ↔ R x b) →
        (Concise.FiniteGrid.test P ↔ Concise.FiniteGrid.test R)
```

## ReturnHomogeneousForm

### [hg_value](ReturnHomogeneousForm.lean#L35)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          ∃ u,
            Concise.NativeIncidencePlane.Radial Q e u ∧
              hg_form
                Q e f s A B u
```

### [hg_unique](ReturnHomogeneousForm.lean#L44)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_form
        Q e f s A B u →
      hg_form
          Q e f s A B v →
        u = v
```

### [hg_adj](ReturnHomogeneousForm.lean#L54)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_form
        Q e f s A B u →
      hg_form
          Q e f s B A v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [hg_slot_axis](ReturnHomogeneousForm.lean#L61)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f a b u : X},
  hg_slot
      Q e f a b u →
    Concise.NativeIncidencePlane.Radial Q e u
```

### [hg_mul_left](ReturnHomogeneousForm.lean#L65)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k u v : X} {s : Bool} {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_form
        Q e f s A B u →
      hg_scale
          Q e f k A C →
        Concise.NativeIncidencePlane.Times Q e f k u v →
          hg_form
            Q e f s C B v
```

### [hg_add_left](ReturnHomogeneousForm.lean#L76)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o w u v : X} {s : Bool} {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_form
        Q e f s A B u →
      hg_form
          Q e f s C B v →
        hg_plus
            Q e f A C U →
          Concise.NativeIncidencePlane.Plus Q e f u v w →
            hg_form
              Q e f s U B w
```

### [hg_lift](ReturnHomogeneousForm.lean#L89)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Grid Q e f a b x →
      Concise.NativeIncidencePlane.Grid Q e f c d y →
        ∀ (s : Bool) (u : X),
          hg_form
              Q e f s (e, a, b) (e, c, d) u ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.form Q e s x y u
```

## ReturnHomogeneousGram

### [hg_gram](ReturnHomogeneousGram.lean#L37)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v t : X} {s : Bool} {q : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_form
              Q e f s A A u →
            hg_form
                Q e f s B B v →
              hg_form
                  Q e f s A B a →
                hg_form
                    Q e f s B A b →
                  Concise.NativeIncidencePlane.Times Q e f u v d →
                    Concise.NativeIncidencePlane.Times Q e f a b c →
                      (hg_read
                          Q e f o s A B q t ↔
                        ¬Concise.NativeIncidencePlane.Origin Q d ∧
                          Concise.NativeIncidencePlane.Plus Q e f t q e ∧
                            Concise.NativeIncidencePlane.Times Q e f t d c)
```

### [hg_transpose](ReturnHomogeneousGram.lean#L67)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v t : X} {s : Bool} {q : X} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_vector
              Q e U →
            hg_vector
                Q e V →
              hg_form
                  Q e f s A A u →
                hg_form
                    Q e f s B B v →
                  hg_form
                      Q e f s A B a →
                    hg_form
                        Q e f s B A b →
                      hg_form
                          Q e f s U U u →
                        hg_form
                            Q e f s V V v →
                          hg_form
                              Q e f s V U a →
                            hg_form
                                Q e f s U V b →
                              (hg_read
                                  Q e f o s A B q t ↔
                                hg_read
                                  Q e f o s U V q t)
```

### [hg_star](ReturnHomogeneousGram.lean#L81)

Def · Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → X × X × X → X × X × X → Prop
```

### [hg_star_exists](ReturnHomogeneousGram.lean#L84)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      ∃ U,
        hg_star
            Q e f A U ∧
          hg_star
              Q e f U A ∧
            ∀ (V : X × X × X),
              hg_star
                  Q e f A V →
                V = U
```

### [hg_star_slot](ReturnHomogeneousGram.lean#L92)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b x y u : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a x →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b y →
          hg_slot
              Q e f a b u →
            hg_slot
              Q e f y x u
```

### [hg_star_form](ReturnHomogeneousGram.lean#L99)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {s : Bool} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_star
          Q e f A U →
        hg_star
            Q e f B V →
          hg_form
              Q e f s A B a →
            hg_form
              Q e f s V U a
```

### [hg_star_read](ReturnHomogeneousGram.lean#L106)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o t : X} {s : Bool} {q : X} {A B U V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_star
          Q e f A U →
        hg_star
            Q e f B V →
          (hg_read
              Q e f o s A B q t ↔
            hg_read
              Q e f o s U V q t)
```

## ReturnHomogeneousInvariance

### [hg_domain](ReturnHomogeneousInvariance.lean#L40)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u v : X} {s : Bool} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_vector
          Q e A →
        hg_vector
            Q e B →
          hg_form
              Q e f s A A u →
            hg_form
                Q e f s B B v →
              (¬Concise.NativeIncidencePlane.Origin Q u ∧ ¬Concise.NativeIncidencePlane.Origin Q v ↔
                ∃ q t,
                  hg_read
                      Q e f o s A B q t ∧
                    (∀ (x y : X),
                        hg_read
                            Q e f o s A B x y →
                          x = q ∧ y = t) ∧
                      Concise.NativeIncidencePlane.Plus Q e f q t e ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f q q ∧
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f t
                              t ∧
                            (Concise.NativeIncidencePlane.Origin Q t ↔
                              hg_form
                                Q e f s A B o))
```

### [hg_invariance](ReturnHomogeneousInvariance.lean#L76)

Theorem · Nonzero rescaling and adjoint invariance from the datum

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
                    (∀ (s : Bool) (A B : Y × Y × Y) (u v : Y),
                        hg_vector
                            R E A →
                          hg_vector
                              R E B →
                            hg_form
                                R E I s A A u →
                              hg_form
                                  R E I s B B v →
                                (¬Concise.NativeIncidencePlane.Origin R u ∧
                                    ¬Concise.NativeIncidencePlane.Origin R v ↔
                                  ∃ q t,
                                    hg_read
                                        R E I O s A B q t ∧
                                      (∀ (x y : Y),
                                          hg_read
                                              R E I O s A B x y →
                                            x = q ∧ y = t) ∧
                                        Concise.NativeIncidencePlane.Plus R E I q t E ∧
                                          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                              R E I q q ∧
                                            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                R E I t t ∧
                                              (Concise.NativeIncidencePlane.Origin R t ↔
                                                hg_form
                                                  R E I s A B O))) ∧
                      (∀ (s : Bool) (A B : Y × Y × Y) (q t : Y) (U W : Y × Y × Y) (k r : Y),
                          hg_read
                              R E I O s A B q t →
                            hg_project
                                R E I O s A B U W k →
                              hg_form
                                  R E I s U U r →
                                ¬Concise.NativeIncidencePlane.Origin R r →
                                  hg_read
                                    R E I O s A U t q) ∧
                        (∀ (s : Bool) (A B U V : Y × Y × Y) (a b q t : Y),
                            hg_scale
                                R E I a A U →
                              hg_scale
                                  R E I b B V →
                                ¬Concise.NativeIncidencePlane.Origin R a →
                                  ¬Concise.NativeIncidencePlane.Origin R b →
                                    (hg_read
                                        R E I O s A B q t ↔
                                      hg_read
                                        R E I O s U V q t)) ∧
                          (∀ (s : Bool) (A B U V : Y × Y × Y) (q t : Y),
                              hg_star
                                  R E I A U →
                                hg_star
                                    R E I B V →
                                  (hg_read
                                      R E I O s A B q t ↔
                                    hg_read
                                      R E I O s U V q t)) ∧
                            ∀ (x y : Y),
                              ∃ a b c d,
                                Concise.NativeIncidencePlane.Grid R E I a b x ∧
                                  Concise.NativeIncidencePlane.Grid R E I c d y ∧
                                    ∀ (s : Bool) (q t : Y),
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric R E s
                                          x y q t ↔
                                        hg_read
                                          R E I O s (E, a, b) (E, c, d) q t
```

## ReturnHomogeneousMetric

### [hg_read](ReturnHomogeneousMetric.lean#L37)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → X → Bool → X × X × X → X × X × X → X → X → Prop
```

### [hg_ratios](ReturnHomogeneousMetric.lean#L43)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k m u v t : X} {s : Bool} {q r : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_form
            Q e f s A A u →
          hg_form
              Q e f s B B v →
            hg_form
                Q e f s A B a →
              hg_form
                  Q e f s B A b →
                ¬Concise.NativeIncidencePlane.Origin Q v →
                  Concise.NativeIncidencePlane.Times Q e f k v a →
                    Concise.NativeIncidencePlane.Times Q e f k b m →
                      Concise.NativeIncidencePlane.Plus Q e f m r u →
                        (hg_read
                            Q e f o s A B q t ↔
                          ¬Concise.NativeIncidencePlane.Origin Q u ∧
                            Concise.NativeIncidencePlane.Times Q e f q u r ∧
                              Concise.NativeIncidencePlane.Times Q e f t u m)
```

### [hg_metric](ReturnHomogeneousMetric.lean#L68)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
        Concise.NativeIncidencePlane.Grid Q e f a b x →
          Concise.NativeIncidencePlane.Grid Q e f c d y →
            ∀ (s : Bool) (q t : X),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric Q e s x y q t ↔
                hg_read
                  Q e f o s (e, a, b) (e, c, d) q t
```

## ReturnHomogeneousNorms

### [hg_norms](ReturnHomogeneousNorms.lean#L37)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b k u : X} {s : Bool} {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e U →
        hg_vector
            Q e W →
          hg_form
              Q e f s A A u →
            hg_form
                Q e f s B A b →
              hg_project
                  Q e f o s A B U W k →
                hg_form
                    Q e f s U W o →
                  hg_form
                      Q e f s W U o →
                    ∃ m r,
                      hg_form
                          Q e f s W W m ∧
                        hg_form
                            Q e f s U U r ∧
                          hg_form
                              Q e f s A W m ∧
                            hg_form
                                Q e f s W A m ∧
                              hg_form
                                  Q e f s A U r ∧
                                hg_form
                                    Q e f s U A r ∧
                                  Concise.NativeIncidencePlane.Times Q e f k b m ∧
                                    Concise.NativeIncidencePlane.Plus Q e f m r u ∧
                                      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          Q e f m m ∧
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                          Q e f r r
```

### [hg_split](ReturnHomogeneousNorms.lean#L63)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X} {s : Bool} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_form
            Q e f s A A u →
          hg_form
              Q e f s B B v →
            hg_form
                Q e f s A B a →
              hg_form
                  Q e f s B A b →
                ¬Concise.NativeIncidencePlane.Origin Q v →
                  ∃ U W k m r,
                    hg_project
                        Q e f o s A B U W k ∧
                      (∀ (C V : X × X × X) (j : X),
                          hg_project
                              Q e f o s A B C V j →
                            C = U ∧ V = W ∧ j = k) ∧
                        hg_vector
                            Q e U ∧
                          hg_vector
                              Q e W ∧
                            hg_form
                                Q e f s U W o ∧
                              hg_form
                                  Q e f s W U o ∧
                                hg_form
                                    Q e f s W W m ∧
                                  hg_form
                                      Q e f s U U r ∧
                                    hg_form
                                        Q e f s A W m ∧
                                      hg_form
                                          Q e f s W A m ∧
                                        hg_form
                                            Q e f s A U r ∧
                                          hg_form
                                              Q e f s U A r ∧
                                            Concise.NativeIncidencePlane.Times Q e f k v a ∧
                                              Concise.NativeIncidencePlane.Times Q e f k b m ∧
                                                Concise.NativeIncidencePlane.Plus Q e f m r u ∧
                                                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                      Q e f m m ∧
                                                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint
                                                      Q e f r r
```

## ReturnHomogeneousProjection

### [hg_project](ReturnHomogeneousProjection.lean#L38)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → X → Bool → X × X × X → X × X × X → X × X × X → X × X × X → X → Prop
```

### [hg_projection](ReturnHomogeneousProjection.lean#L42)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a v : X} {s : Bool} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_form
            Q e f s A B a →
          hg_form
              Q e f s B B v →
            ¬Concise.NativeIncidencePlane.Origin Q v →
              ∃ U W k,
                hg_project
                    Q e f o s A B U W k ∧
                  hg_vector
                      Q e U ∧
                    hg_vector
                        Q e W ∧
                      Concise.NativeIncidencePlane.Times Q e f k v a ∧
                        ∀ (C V : X × X × X) (j : X),
                          hg_project
                              Q e f o s A B C V j →
                            C = U ∧ V = W ∧ j = k
```

### [hg_reflect](ReturnHomogeneousProjection.lean#L70)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {s : Bool} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_form
            Q e f s A B a →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a b →
            hg_form
              Q e f s B A b
```

### [hg_orthogonal](ReturnHomogeneousProjection.lean#L76)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {s : Bool} {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e B →
      hg_vector
          Q e U →
        hg_vector
            Q e W →
          hg_project
              Q e f o s A B U W k →
            hg_form
                Q e f s U W o ∧
              hg_form
                Q e f s W U o
```

## ReturnHomogeneousRecovery

### [hg_from_return](ReturnHomogeneousRecovery.lean#L39)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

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
                    (∀ (s : Bool) (A B : Y × Y × Y),
                        hg_vector
                            R E A →
                          hg_vector
                              R E B →
                            ∃ u v a b,
                              hg_form
                                  R E I s A A u ∧
                                hg_form
                                    R E I s B B v ∧
                                  hg_form
                                      R E I s A B a ∧
                                    hg_form
                                        R E I s B A b ∧
                                      (¬Concise.NativeIncidencePlane.Origin R v → ∃ U W, Exists ⋯)) ∧
                      ∀ (x y : Y),
                        ∃ a b c d,
                          Concise.NativeIncidencePlane.Grid R E I a b x ∧
                            Concise.NativeIncidencePlane.Grid R E I c d y ∧
                              ∀ (s : Bool) (q t : Y),
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.metric R E s x y q
                                    t ↔
                                  hg_read
                                    R E I O s (E, a, b) (E, c, d) q t
```

## ReturnHomogeneousRescale

### [hg_scale_twice](ReturnHomogeneousRescale.lean#L35)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_scale
        Q e f b A B →
      hg_scale
          Q e f a B C →
        Concise.NativeIncidencePlane.Times Q e f a b c →
          hg_scale
            Q e f c A C
```

### [hg_scale_reverse](ReturnHomogeneousRescale.lean#L40)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {A B : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_scale
        Q e f a A B →
      ¬Concise.NativeIncidencePlane.Origin Q a →
        ∃ b,
          ¬Concise.NativeIncidencePlane.Origin Q b ∧
            hg_scale
              Q e f b B A
```

### [hg_scale_add](ReturnHomogeneousRescale.lean#L50)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {A B C U V W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_plus
        Q e f A B C →
      hg_scale
          Q e f a A U →
        hg_scale
            Q e f a B V →
          hg_scale
              Q e f a C W →
            hg_plus
              Q e f U V W
```

### [hg_scale_projection](ReturnHomogeneousRescale.lean#L58)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k : X} {s : Bool} {A B C U V W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_project
        Q e f o s A B U W k →
      hg_scale
          Q e f a A C →
        hg_scale
            Q e f b B V →
          ¬Concise.NativeIncidencePlane.Origin Q b →
            ∀ {L M : X × X × X},
              hg_scale
                  Q e f a U L →
                hg_scale
                    Q e f a W M →
                  ∃ j,
                    hg_project
                      Q e f o s C V L M j
```

### [hg_scale_read](ReturnHomogeneousRescale.lean#L75)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X} {s : Bool} {q : X} {A B C V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_scale
          Q e f a A C →
        hg_scale
            Q e f b B V →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            ¬Concise.NativeIncidencePlane.Origin Q b →
              hg_read
                  Q e f o s A B q t →
                hg_read
                  Q e f o s C V q t
```

### [hg_rescaling](ReturnHomogeneousRescale.lean#L98)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b t : X} {s : Bool} {q : X} {A B C V : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_scale
          Q e f a A C →
        hg_scale
            Q e f b B V →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            ¬Concise.NativeIncidencePlane.Origin Q b →
              (hg_read
                  Q e f o s A B q t ↔
                hg_read
                  Q e f o s C V q t)
```

## ReturnHomogeneousRight

### [hg_chain](ReturnHomogeneousRight.lean#L35)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d y z : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Times Q e f a b c →
      Concise.NativeIncidencePlane.Times Q e f b d y →
        Concise.NativeIncidencePlane.Times Q e f c d z → Concise.NativeIncidencePlane.Times Q e f a y z
```

### [hg_mul_right](ReturnHomogeneousRight.lean#L40)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k l : X} {s : Bool} {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_form
          Q e f s A B a →
        hg_scale
            Q e f k B C →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
            Concise.NativeIncidencePlane.Times Q e f a l b →
              hg_form
                Q e f s A C b
```

### [hg_add_right](ReturnHomogeneousRight.lean#L49)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o w u v : X} {s : Bool} {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e B →
        hg_vector
            Q e C →
          hg_form
              Q e f s A B u →
            hg_form
                Q e f s A C v →
              hg_plus
                  Q e f B C U →
                Concise.NativeIncidencePlane.Plus Q e f u v w →
                  hg_form
                    Q e f s A U w
```

### [hg_scaled_norm](ReturnHomogeneousRight.lean#L60)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b k l m : X} {s : Bool} {A C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_form
          Q e f s A A a →
        hg_scale
            Q e f k A C →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f k l →
            Concise.NativeIncidencePlane.Times Q e f k l m →
              Concise.NativeIncidencePlane.Times Q e f a m b →
                hg_form
                  Q e f s C C b
```

### [hg_nonnull](ReturnHomogeneousRight.lean#L68)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a k : X} {s : Bool} {A C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Abelian Q e f →
      hg_form
          Q e f s A A a →
        hg_scale
            Q e f k A C →
          ¬Concise.NativeIncidencePlane.Origin Q a →
            ¬Concise.NativeIncidencePlane.Origin Q k →
              ∃ b,
                hg_form
                    Q e f s C C b ∧
                  ¬Concise.NativeIncidencePlane.Origin Q b
```

## ReturnHomogeneousSlots

### [hg_vector](ReturnHomogeneousSlots.lean#L36)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X × X × X → Prop
```

### [hg_plus](ReturnHomogeneousSlots.lean#L39)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → X × X × X → X × X × X → X × X × X → Prop
```

### [hg_scale](ReturnHomogeneousSlots.lean#L42)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → X → X × X × X → X × X × X → Prop
```

### [hg_slot](ReturnHomogeneousSlots.lean#L45)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [hg_sign](ReturnHomogeneousSlots.lean#L48)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X → X → X → Prop
```

### [hg_form](ReturnHomogeneousSlots.lean#L52)

Def · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
{X : Type} → (X → X → Prop) → X → X → Bool → X × X × X → X × X × X → X → Prop
```

### [hg_slot_value](ReturnHomogeneousSlots.lean#L56)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e b →
        ∃ x,
          Concise.NativeIncidencePlane.Radial Q e x ∧
            hg_slot
              Q e f a b x
```

### [hg_slot_unique](ReturnHomogeneousSlots.lean#L62)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_slot
        Q e f a b u →
      hg_slot
          Q e f a b v →
        u = v
```

### [hg_slot_adj](ReturnHomogeneousSlots.lean#L69)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_slot
        Q e f a b u →
      hg_slot
          Q e f b a v →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [hg_slot_mul](ReturnHomogeneousSlots.lean#L75)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c k u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_slot
        Q e f a b u →
      Concise.NativeIncidencePlane.Times Q e f k a c →
        Concise.NativeIncidencePlane.Times Q e f k u v →
          hg_slot
            Q e f c b v
```

### [hg_slot_add](ReturnHomogeneousSlots.lean#L80)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d w u v : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_slot
        Q e f a b u →
      hg_slot
          Q e f c b v →
        Concise.NativeIncidencePlane.Plus Q e f a c d →
          Concise.NativeIncidencePlane.Plus Q e f u v w →
            hg_slot
              Q e f d b w
```

### [hg_sign_value](ReturnHomogeneousSlots.lean#L90)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    ∀ (s : Bool),
      Concise.NativeIncidencePlane.Radial Q e a →
        Concise.NativeIncidencePlane.Radial Q e b →
          ∃ u,
            Concise.NativeIncidencePlane.Radial Q e u ∧
              hg_sign
                Q e f s a b u
```

### [hg_sign_unique](ReturnHomogeneousSlots.lean#L99)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s a b u →
      hg_sign
          Q e f s a b v →
        u = v
```

### [hg_sign_adj](ReturnHomogeneousSlots.lean#L106)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f a c →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f b d →
        hg_sign
            Q e f s a b u →
          hg_sign
              Q e f s c d v →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Adjoint Q e f u v
```

### [hg_sign_mul](ReturnHomogeneousSlots.lean#L118)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d k u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s a b u →
      Concise.NativeIncidencePlane.Times Q e f k a c →
        Concise.NativeIncidencePlane.Times Q e f k b d →
          Concise.NativeIncidencePlane.Times Q e f k u v →
            hg_sign
              Q e f s c d v
```

### [hg_sign_add](ReturnHomogeneousSlots.lean#L125)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c d x y w u v : X} {s : Bool},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_sign
        Q e f s a b u →
      hg_sign
          Q e f s c d v →
        Concise.NativeIncidencePlane.Plus Q e f a c x →
          Concise.NativeIncidencePlane.Plus Q e f b d y →
            Concise.NativeIncidencePlane.Plus Q e f u v w →
              hg_sign
                Q e f s x y w
```

## ReturnHomogeneousSwap

### [hg_scaled_valid](ReturnHomogeneousSwap.lean#L35)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f k : X} {A B : X × X × X},
  hg_scale
      Q e f k A B →
    hg_vector
        Q e A ∧
      hg_vector
        Q e B
```

### [hg_retained_valid](ReturnHomogeneousSwap.lean#L40)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_plus
        Q e f W U A →
      hg_vector
        Q e U
```

### [hg_swap](ReturnHomogeneousSwap.lean#L48)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {s : Bool} {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_project
        Q e f o s A B U W k →
      hg_project
        Q e f o s A U W U e
```

### [hg_projection_identity](ReturnHomogeneousSwap.lean#L60)

Theorem · Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k t : X} {s : Bool} {q r : X} {A B U W : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_read
        Q e f o s A B q t →
      hg_project
          Q e f o s A B U W k →
        hg_form
            Q e f s U U r →
          ¬Concise.NativeIncidencePlane.Origin Q r →
            hg_read
              Q e f o s A U t q
```

## ReturnHomogeneousVector

### [hg_eq](ReturnHomogeneousVector.lean#L35)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {A B : X × X × X}, A.fst = B.fst → A.snd.fst = B.snd.fst → A.snd.snd = B.snd.snd → A = B
```

### [hg_scale_exists](ReturnHomogeneousVector.lean#L46)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {A : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidencePlane.Radial Q e k →
      hg_vector
          Q e A →
        ∃ B,
          hg_scale
              Q e f k A B ∧
            hg_vector
              Q e B
```

### [hg_scale_unique](ReturnHomogeneousVector.lean#L53)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k : X} {A B C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_scale
        Q e f k A B →
      hg_scale
          Q e f k A C →
        B = C
```

### [hg_solve](ReturnHomogeneousVector.lean#L58)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A C : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_vector
        Q e A →
      hg_vector
          Q e C →
        ∃ B,
          hg_plus
              Q e f A B C ∧
            hg_vector
              Q e B
```

### [hg_cancel](ReturnHomogeneousVector.lean#L68)

Theorem · Projection and measurements on homogeneous triples from the datum, Nonzero rescaling and adjoint invariance from the datum

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {A B C U : X × X × X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    hg_plus
        Q e f A B U →
      hg_plus
          Q e f A C U →
        B = C
```

## ReturnInducedChart

### [idc_chart](ReturnInducedChart.lean#L46)

Theorem · Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        rf_law
            R E O →
          State.Start
              R E F O →
            let V :=
              idc_core
                R E F O;
            have W :=
              idc_rel
                R V;
            have i :=
              ⟨E,
                idc_unit
                  R E F O⟩;
            have A :=
              idc_table
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E true) V;
            have B :=
              idc_table
                (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E false) V;
            gp_closed
                R E F O V ∧
              gp_outputs
                  R E V ∧
                (∃ G, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q W G ∧ G e i) ∧
                  Concise.ContactInput.datum W ∧
                    rf_solution
                        W i A B ∧
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree A
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual W i true) ∧
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree B
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual W i false) ∧
                          ir_carry_ops
                              (idc_in
                                V)
                              W R i E ∧
                            (∀ (sign : Bool),
                                ir_carry
                                    (idc_in
                                      V)
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance W i
                                      sign)
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance R E
                                      sign) ∧
                                  ir_carry
                                    (idc_in
                                      V)
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread W i
                                      sign)
                                    (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread R E
                                      sign)) ∧
                              ∀ (Z : Type) (P : Z → Z → Prop) (a b c : Z),
                                cx_frame
                                    A i P a b c →
                                  ∀ (w : Z),
                                    idc_core
                                      P a b c w
```

### [idc_unique](ReturnInducedChart.lean#L71)

Theorem · Common comparison of restrictions in different planes

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E F O : Y} {Z : Type}
  {P : Z → Z → Prop} {i' j' o' : Z},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        rf_law
            R E O →
          State.Start
              R E F O →
            rf_law
                P i' o' →
              State.Start
                  P i' j' o' →
                let U :=
                  idc_core
                    R E F O;
                let V :=
                  idc_core
                    P i' j' o';
                ∃ G,
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                      (idc_rel
                        R U)
                      (idc_rel
                        P V)
                      G ∧
                    G
                        ⟨E,
                          idc_unit
                            R E F O⟩
                        ⟨i',
                          idc_unit
                            P i' j' o'⟩ ∧
                      ∀ (sign : Bool),
                        ir_carry
                          G
                          (idc_table
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E sign) U)
                          (idc_table
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual P i' sign) V)
```

## ReturnInducedEvent

### [idc_local](ReturnInducedEvent.lean#L50)

Theorem · Visibility on an induced finite stage of the history, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {S : Nat → X → Prop},
  (∀ (x : X), ∃ m, ∀ (n : Nat), m ≤ n → S n x) →
    ∀ (x : X) {P : Nat → Prop}, (∃ m, ∀ (n : Nat), m ≤ n → S n x → P n) → ∃ m, ∀ (n : Nat), m ≤ n → P n
```

### [idc_witness](ReturnInducedEvent.lean#L58)

Theorem · Visibility on an induced finite stage of the history, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {S : Nat → X → Prop},
  (∀ (x : X), ∃ m, ∀ (n : Nat), m ≤ n → S n x) →
    Concise.FiniteGrid.test Q →
      ∃ m,
        ∀ (n : Nat),
          m ≤ n →
            Concise.FiniteGrid.test
              (idc_rel
                Q (S n))
```

### [idc_forget](ReturnInducedEvent.lean#L97)

Theorem · Visibility on an induced finite stage of the history, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {U : X → Prop},
  Concise.FiniteGrid.test
      (idc_rel
        Q U) →
    Concise.FiniteGrid.test Q
```

### [idc_event](ReturnInducedEvent.lean#L103)

Theorem · Visibility on an induced finite stage of the history, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} {L : X → X → X → Prop} {S : Nat → X → Prop},
  cu_history
      K L e f o S →
    (Concise.FiniteGrid.test
          (State.Links
            K) ↔
        ∃ m,
          ∀ (n : Nat),
            m ≤ n →
              Concise.FiniteGrid.test
                (idc_rel
                  (State.Links
                    K)
                  (S n))) ∧
      (Concise.FiniteGrid.test
          (State.Links
            K) ↔
        ∃ n,
          Concise.FiniteGrid.test
            (idc_rel
              (State.Links
                K)
              (S n)))
```

## ReturnInducedLeast

### [idc_core](ReturnInducedLeast.lean#L48)

Def · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [idc_unit](ReturnInducedLeast.lean#L51)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} (Q : X → X → Prop) (e f o : X),
  idc_core
    Q e f o e
```

### [idc_closed](ReturnInducedLeast.lean#L54)

Theorem · Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} (Q : X → X → Prop) (e f o : X),
  gp_closed
    Q e f o
    (idc_core
      Q e f o)
```

### [idc_cover](ReturnInducedLeast.lean#L63)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ((∀ (x : X),
          idc_core
            Q e f o x) ↔
        ge_exhaustive
          Q e f o)
```

### [idc_generate](ReturnInducedLeast.lean#L70)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        ∀ (x : X),
          idc_core
            Q e f o x
```

### [idc_preimage](ReturnInducedLeast.lean#L83)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y}
  {V : Y → Prop},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      gp_axis
          Q e f R E F T →
        gp_closed
            R E F O V →
          gp_closed
            Q e f o fun x =>
            ∀ (y : Y),
              gp_grid
                  Q e f R E F T x y →
                V y
```

### [idc_image](ReturnInducedLeast.lean#L122)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.Start
          R E F O →
        ge_exhaustive
            Q e f o →
          gp_axis
              Q e f R E F T →
            ∀ (y : Y),
              (∃ x,
                  gp_grid
                    Q e f R E F T x y) ↔
                idc_core
                  R E F O y
```

### [idc_minimal](ReturnInducedLeast.lean#L130)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        State.Start
            R E F O →
          gp_axis
              Q e f R E F T →
            let V :=
              idc_core
                R E F O;
            have i :=
              ⟨E,
                idc_unit
                  R E F O⟩;
            have W :=
              idc_trace
                (gp_grid
                  Q e f R E F T)
                V;
            gp_outputs
                R E V ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                  (idc_rel
                    R V)
                  W ∧
                W e i ∧
                  rf_solution
                    (idc_rel
                      R V)
                    i
                    (idc_table
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E true) V)
                    (idc_table
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E false) V)
```

### [idc_iteration](ReturnInducedLeast.lean#L144)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {T : X → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop} {Z : Type} {P : Z → Z → Prop}
  {i' j' o' : Z},
  rf_solution
      Q e K L →
    cx_frame
        K e P i' j' o' →
      ge_exhaustive
          P i' j' o' →
        rf_solution
            R E C D' →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
            T e E →
              ∀ (W : Type) (A : W → W → Prop) (a b c : W),
                cx_frame
                    C E A a b c →
                  ∀ (w : W),
                    idc_core
                      A a b c w
```

## ReturnInducedOriginal

### [idc_inside](ReturnInducedOriginal.lean#L49)

Def · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
{Y : Type} → (Y → Y → Prop) → (E : Y) → (Y → Y → Y → Prop) → (Y → Y → Y → Prop) → (V : Y → Prop) → V E → Prop
```

### [idc_actual](ReturnInducedOriginal.lean#L61)

Theorem · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop}
  {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z} {G : X → Z → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        rf_solution
            R E C D' →
          cx_frame
              C E P i' j' o' →
            gp_axis
                Q e f P i' j' G →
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

### [idc_again](ReturnInducedOriginal.lean#L94)

Theorem · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {Y : Type} {R : Y → Y → Prop} {E : Y} {V : Y → Prop} {C D' : Y → Y → Y → Prop} (a : V E),
  idc_inside
      R E C D' V a →
    have Q :=
      idc_rel
        R V;
    have i := ⟨E, a⟩;
    Concise.ContactInput.datum Q ∧
      Concise.ContactInput.datum
          (idc_rel
            (State.Links
              C)
            V) ∧
        Concise.ContactInput.datum
            (idc_rel
              (State.Links
                D')
              V) ∧
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
              (idc_table
                C V)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q i true) ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
              (idc_table
                D' V)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q i false)
```

## ReturnInducedPoles

### [idc_pole_chart](ReturnInducedPoles.lean#L46)

Theorem · Transfer to the actual subset, Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  State.Start
      Q e f o →
    ∀ (x y : X),
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false x y o ↔
        State.Links
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false) x y
```

### [idc_pole](ReturnInducedPoles.lean#L58)

Theorem · Transfer to the actual subset, Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e o : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidencePlane.Origin
        (State.Links
          K)
        o →
      ∀ (x y : X),
        L x y o ↔
          State.Links
            L x y
```

### [idc_links](ReturnInducedPoles.lean#L72)

Theorem · Transfer to the actual subset, Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E : Y}
  {V : Y → Prop} {C D' : Y → Y → Y → Prop},
  State.Start
      Q e f o →
    rf_solution
        R E C D' →
      gp_copy
          Q e C D' E T →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
            (idc_rel
              (State.Links
                C)
              V)
            (idc_trace
              T V) →
          (∃ a,
              T o a ∧
                Concise.NativeIncidencePlane.Origin
                  (State.Links
                    C)
                  a) →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                (idc_rel
                  (State.Links
                    C)
                  V)
                (State.Links
                  (idc_table
                    C V)) ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
                (idc_rel
                  (State.Links
                    D')
                  V)
                (State.Links
                  (idc_table
                    D' V))
```

## ReturnInducedPull

### [idc_pull](ReturnInducedPull.lean#L46)

Def · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
{Y Z : Type} → (Z → Z → Prop) → Z → Z → Z → (Y → Z → Prop) → Y → Prop
```

### [idc_single](ReturnInducedPull.lean#L49)

Theorem · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x : X} {Y : Type} {E x' y' : Y} {C : Y → Y → Y → Prop} {Z : Type}
  {P : Z → Z → Prop} {i' j' o' : Z} {G : X → Z → Prop} {H : Y → Z → Prop},
  State.Start
      Q e f o →
    State.Start
        P i' j' o' →
      gp_axis
          Q e f P i' j' G →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (State.Links
              C)
            P H →
          H E i' →
            State.DistinctAxis
                (State.Links
                  C)
                E →
              Concise.NativeIncidencePlane.Radial Q e x →
                gp_through
                    (gp_grid
                      Q e f P i' j' G)
                    H x x' →
                  gp_through
                      (gp_grid
                        Q e f P i' j' G)
                      H x y' →
                    x' = y'
```

### [idc_pull_image](ReturnInducedPull.lean#L61)

Theorem · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {E : Y} {C : Y → Y → Y → Prop} {Z : Type}
  {P : Z → Z → Prop} {i' j' o' : Z} {G : X → Z → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        cx_frame
            C E P i' j' o' →
          gp_axis
              Q e f P i' j' G →
            ∀ (H : Y → Z → Prop) (y : Y),
              idc_pull
                  P i' j' o' H y ↔
                ∃ x,
                  gp_through
                    (gp_grid
                      Q e f P i' j' G)
                    H x y
```

### [idc_either](ReturnInducedPull.lean#L71)

Theorem · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {Y : Type} {R : Y → Y → Prop} {E : Y} {V : Y → Prop} {C D' : Y → Y → Y → Prop},
  rf_solution
      R E C D' →
    ∀ (unit : V E),
      rf_solution
          (idc_rel
            (State.Links
              C)
            V)
          ⟨E, unit⟩
          (idc_table
            C V)
          (idc_table
            D' V) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (idc_rel
              (State.Links
                D')
              V)
            (State.Links
              (idc_table
                D' V)) →
          rf_solution
            (idc_rel
              R V)
            ⟨E, unit⟩
            (idc_table
              C V)
            (idc_table
              D' V)
```

## ReturnInducedRead

### [idc_in](ReturnInducedRead.lean#L46)

Def · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{Y : Type} → (V : Y → Prop) → Subtype V → Y → Prop
```

### [idc_descend](ReturnInducedRead.lean#L48)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {Y : Type} {T : X → Y → Prop} {V : Y → Prop} {C : Y → Y → Y → Prop}
  {A : Subtype V → Subtype V → Subtype V → Prop},
  (∀ (u : Subtype V),
      ∃ x,
        idc_trace
          T V x u) →
    ir_carry
        (idc_trace
          T V)
        K A →
      ir_carry
          T K C →
        ir_carry
          (idc_in
            V)
          A C
```

### [idc_algebra](ReturnInducedRead.lean#L58)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E : Y}
  {V : Y → Prop} {e' : Subtype V},
  (∀ (u : Subtype V),
      ∃ x,
        idc_trace
          T V x u) →
    ir_carry_ops
        (idc_trace
          T V)
        Q
        (idc_rel
          R V)
        e e' →
      ir_carry_ops
          T Q R e E →
        ir_carry_ops
          (idc_in
            V)
          (idc_rel
            R V)
          R e' E
```

### [idc_read](ReturnInducedRead.lean#L72)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y}
  {V : Y → Prop},
  State.Start
      Q e f o →
    State.Start
        R E F O →
      gp_axis
          Q e f R E F T →
        ∀ (i : Subtype V),
          gp_grid
              Q e f R E F T e i.val →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                (idc_rel
                  R V)
                (idc_trace
                  (gp_grid
                    Q e f R E F T)
                  V) →
              State.DistinctAxis
                  (idc_rel
                    R V)
                  i →
                ir_carry_ops
                    (idc_in
                      V)
                    (idc_rel
                      R V)
                    R i E ∧
                  ∀ (sign : Bool),
                    ir_carry
                        (idc_in
                          V)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance
                          (idc_rel
                            R V)
                          i sign)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance R E sign) ∧
                      ir_carry
                        (idc_in
                          V)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread
                          (idc_rel
                            R V)
                          i sign)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread R E sign)
```

## ReturnInducedRecord

### [idc_four](ReturnInducedRecord.lean#L50)

Theorem · Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop},
  rf_solution
      Q e K L →
    rf_solution
        R E C D' →
      ∀ (n m i j : Nat) (P : Prop),
        fold_record
            K n
            (fold_record
              L m
              (fold_record
                C i
                (fold_record
                  D' j P))) ↔
          P
```

### [idc_recorded_gap](ReturnInducedRecord.lean#L59)

Theorem · Recording across the two levels

```lean
∃ X Q e K L U a,
  have R :=
    idc_rel
      Q U;
  have A :=
    idc_table
      K U;
  have B :=
    idc_table
      L U;
  rf_solution
      Q e K L ∧
    rf_solution
        R ⟨e, a⟩ A B ∧
      (∃ x, ¬U x) ∧
        ∀ (n m i j : Nat),
          fold_record
            K n
            (fold_record
              L m
              (fold_record
                A i
                (fold_record
                  B j
                  (Concise.ContactInput.datum Q ∧
                    Concise.ContactInput.datum R ∧
                      Concise.FiniteGrid.test Q ∧
                        ¬Concise.FiniteGrid.test R ∧
                          (∀ (p q : Nat),
                              ¬fold_record
                                  A p
                                  (fold_record
                                    B q (Concise.FiniteGrid.test R))) ∧
                            (∀ (p q : Nat),
                                fold_record
                                  A p
                                  (fold_record
                                    B q (Concise.FiniteGrid.test Q))) ∧
                              ∀ (p q r s : Nat) (P : Prop),
                                fold_record
                                    A p
                                    (fold_record
                                      B q
                                      (fold_record
                                        K r
                                        (fold_record
                                          L s P))) ↔
                                  P))))
```

## ReturnInducedSlice

### [idc_rel](ReturnInducedSlice.lean#L47)

Def · Visibility on an induced finite stage of the history, Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{Y : Type} → (Y → Y → Prop) → (V : Y → Prop) → Subtype V → Subtype V → Prop
```

### [idc_table](ReturnInducedSlice.lean#L49)

Def · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{Y : Type} → (Y → Y → Y → Prop) → (V : Y → Prop) → Subtype V → Subtype V → Subtype V → Prop
```

### [idc_trace](ReturnInducedSlice.lean#L52)

Def · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
{X Y : Type} → (X → Y → Prop) → (V : Y → Prop) → X → Subtype V → Prop
```

### [idc_graph](ReturnInducedSlice.lean#L54)

Theorem · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {V : Y → Prop},
  (∀ (x : X), ∃ y, T x y) →
    (∀ {x y : X} {a b : Y}, T x a → T y b → (Q x y ↔ R a b)) →
      (∀ (y : Y), V y ↔ ∃ x, T x y) →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
          (idc_rel
            R V)
          (idc_trace
            T V)
```

### [idc_cut](ReturnInducedSlice.lean#L66)

Theorem · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {T : X → Y → Prop} {E : Y} {V : Y → Prop} {C D' : Y → Y → Y → Prop},
  rf_solution
      Q e K L →
    (∀ (x : X), ∃ y, T x y) →
      T e E →
        (∀ {x y : X} {a b : Y}, T x a → T y b → (Q x y ↔ R a b)) →
          (∀ {x : X} {i j : Y}, Concise.NativeIncidencePlane.Radial Q e x → T x i → T x j → i = j) →
            ir_carry
                T K C →
              ir_carry
                  T L D' →
                (∀ (y : Y), V y ↔ ∃ x, T x y) →
                  ∀ (unit : V E),
                    rf_solution
                      (idc_rel
                        R V)
                      ⟨E, unit⟩
                      (idc_table
                        C V)
                      (idc_table
                        D' V)
```

### [idc_grid](ReturnInducedSlice.lean#L81)

Theorem · Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E F O : Y}
  {V : Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      State.Start
          R E F O →
        gp_axis
            Q e f R E F T →
          (∀ (y : Y),
              V y ↔
                ∃ x,
                  gp_grid
                    Q e f R E F T x y) →
            ∀ (unit : V E),
              rf_solution
                (idc_rel
                  R V)
                ⟨E, unit⟩
                (idc_table
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E true) V)
                (idc_table
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual R E false) V)
```

## ReturnInducedStrict

### [idc_strict](ReturnInducedStrict.lean#L48)

Theorem · Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {Y : Type} {E F O : Y} {C D' : Y → Y → Y → Prop} {S : Nat → Y → Prop},
  cu_history
      C D' E F O S →
    Concise.FiniteGrid.test
        (State.Links
          C) →
      cb_target
          C E →
        have R :=
          State.Links
            C;
        let V :=
          idc_core
            R E F O;
        have W :=
          idc_rel
            R V;
        have i :=
          ⟨E,
            idc_unit
              R E F O⟩;
        Concise.ContactInput.datum R ∧
          Concise.ContactInput.datum W ∧
            gp_closed
                R E F O V ∧
              gp_outputs
                  R E V ∧
                rf_solution
                    W i
                    (idc_table
                      C V)
                    (idc_table
                      D' V) ∧
                  ir_carry_ops
                      (idc_in
                        V)
                      W R i E ∧
                    (∀ (sign : Bool),
                        ir_carry
                            (idc_in
                              V)
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance W i sign)
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.quadrance R E sign) ∧
                          ir_carry
                            (idc_in
                              V)
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread W i sign)
                            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective.spread R E sign)) ∧
                      (∃ a b d,
                          Concise.NativeIncidencePlane.Plus R E F E E d ∧
                            V d ∧
                              Concise.NativeIncidencePlane.Times R E F a a b ∧
                                Concise.NativeIncidencePlane.Times R E F b a d ∧
                                  ¬V a ∧ ∃ m, ∀ (n : Nat), m ≤ n → S n a ∧ S n d) ∧
                        ¬Concise.FiniteGrid.test W ∧
                          (∃ m,
                              ∀ (n : Nat),
                                m ≤ n →
                                  Concise.FiniteGrid.test
                                    (idc_rel
                                      R (S n))) ∧
                            ∀ (G H : Y → Subtype V → Prop),
                              (∀ (x : Y), ∃ y, G x y) →
                                (∀ (x : Y), ∃ y, H x y) →
                                  ¬∀ {x y : Y} {i j : Subtype V}, G x i → H y j → (R x y ↔ W i j)
```

### [idc_nested](ReturnInducedStrict.lean#L91)

Theorem · Explicit proper induced solution and finite distinction

```lean
∃ X Q U F,
  Concise.ContactInput.datum Q ∧
    Concise.ContactInput.datum
        (idc_rel
          Q U) ∧
      (∃ a, F a ∧ ¬U a) ∧
        State.Release.Batch
            F ∧
          Concise.FiniteGrid.test
              (idc_rel
                Q F) ∧
            ¬Concise.FiniteGrid.test
                  (idc_rel
                    Q U) ∧
              ∀ (G H : X → Subtype U → Prop),
                (∀ (x : X), ∃ y, G x y) →
                  (∀ (x : X), ∃ y, H x y) →
                    ¬∀ {x y : X} {i j : Subtype U}, G x i → H y j → (Q x y ↔ Q i.val j.val)
```

## ReturnInducedTransport

### [idc_axis](ReturnInducedTransport.lean#L49)

Theorem · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {E : Y},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
    State.DistinctAxis
        Q e →
      T e E →
        (∀ {x : X} {i j : Y}, Concise.NativeIncidencePlane.Radial Q e x → T x i → T x j → i = j) →
          State.DistinctAxis
            R E
```

### [idc_across](ReturnInducedTransport.lean#L63)

Theorem · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop} {Z : Type} {P : Z → Z → Prop}
  {G : X → Z → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q P G →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge R P fun u v => ∃ x, T x u ∧ G x v
```

### [idc_transport](ReturnInducedTransport.lean#L77)

Theorem · Transfer to the actual subset, Intrinsic image, iteration and measurements along a given axis correspondence, Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {Y : Type}
  {R : Y → Y → Prop} {T : X → Y → Prop} {E : Y} {C D' : Y → Y → Y → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R T →
      T e E →
        State.DistinctAxis
            R E →
          ir_carry
              T K C →
            ir_carry
                T L D' →
              rf_solution
                R E C D'
```

### [idc_input](ReturnInducedTransport.lean#L88)

Theorem · Common comparison of restrictions in different planes, Original-label restriction along a given axis correspondence, Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.ContactInput.datum Q
```

### [idc_same](ReturnInducedTransport.lean#L91)

Theorem · Original-label restriction along a given axis correspondence, Existence of the common induced solution

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop} {P : X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q P →
      rf_solution
        P e K L
```

## ReturnInducedUniversal

### [idc_no_pattern](ReturnInducedUniversal.lean#L52)

Theorem · Existence of the common induced solution, Explicit proper induced solution and finite distinction, Recording across the two levels

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        ¬Concise.FiniteGrid.test Q
```

### [idc_no_inner](ReturnInducedUniversal.lean#L59)

Theorem · Existence of the common induced solution

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {Y : Type} {R : Y → Y → Prop} {E : Y} {V : Y → Prop}
  {C D' : Y → Y → Y → Prop},
  rf_law
      Q e o →
    State.Start
        Q e f o →
      ge_exhaustive
          Q e f o →
        ¬cb_cube
              Q e f →
          ∀ (u : V E) {T : X → Subtype V → Prop},
            idc_inside
                R E C D' V u →
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                  (idc_rel
                    (State.Links
                      C)
                    V)
                  T →
                ¬Concise.FiniteGrid.test
                      (idc_rel
                        R V) ∧
                  ¬raw_double
                      (idc_rel
                        R V)
```

### [idc_universal](ReturnInducedUniversal.lean#L76)

Theorem · Existence of the common induced solution

```lean
∃ X Q e,
  Concise.ContactInput.datum Q ∧
    ¬Concise.FiniteGrid.test Q ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (C D : Y → Y → Y → Prop),
        rf_solution
            R E C D →
          ∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z),
            cx_frame
                C E P i j z →
              ∃ H,
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                    (State.Links
                      C)
                    P H ∧
                  H E i ∧
                    have V :=
                      idc_pull
                        P i j z H;
                    ∃ u,
                      idc_inside
                          R E C D V u ∧
                        Concise.ContactInput.datum
                            (idc_rel
                              R V) ∧
                          ¬Concise.FiniteGrid.test
                                (idc_rel
                                  R V) ∧
                            ¬raw_double
                                  (idc_rel
                                    R V) ∧
                              ∃ G,
                                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                                    (idc_rel
                                      (State.Links
                                        C)
                                      V)
                                    G ∧
                                  G e ⟨E, u⟩
```

### [idc_return](ReturnInducedUniversal.lean#L95)

Theorem · Existence of the common induced solution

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
                ¬Concise.FiniteGrid.test
                      (idc_rel
                        Q U) ∧
                  ¬raw_double
                        (idc_rel
                          Q U) ∧
                    ∀ (sign : Bool),
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Agree
                        (idc_table
                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e sign) U)
                        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual
                          (idc_rel
                            Q U)
                          ⟨e, a⟩ sign)
```

## ReturnRawDistinct

### [raw_histories](ReturnRawDistinct.lean#L39)

Theorem · Unmarked relations and the three-move separation

```lean
∃ X Y K L C D e f o E I O S A,
  cu_history
      K L e f o S ∧
    cu_history
        C D E I O A ∧
      ∀ (P : X → X → Prop) (R : Y → Y → Prop),
        P =
              State.Links
                K ∨
            P =
              State.Links
                L →
          R =
                State.Links
                  C ∨
              R =
                State.Links
                  D →
            Concise.ContactInput.datum P ∧
              Concise.ContactInput.datum R ∧
                ¬raw_double
                      P ∧
                  raw_double
                      R ∧
                    ¬∃ G,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge P R G ∨
                          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge P
                            (po_other
                              R)
                            G
```

### [raw_distinct](ReturnRawDistinct.lean#L65)

Theorem · Unmarked relations and the three-move separation

```lean
∃ X Y Q R,
  Concise.ContactInput.datum Q ∧
    Concise.ContactInput.datum R ∧
      ¬∃ G,
          (∀ (x : X), ∃ y, G x y) ∧
            (∀ (y : Y), ∃ x, G x y) ∧ ∀ {x y : X} {u v : Y}, G x u → G y v → (Q x y ↔ R u v)
```

### [raw_no_unique](ReturnRawDistinct.lean#L76)

Theorem · Supporting result

```lean
¬∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop),
    Concise.ContactInput.datum Q →
      Concise.ContactInput.datum R → ∃ G, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G
```

## ReturnRawObservation

### [raw_double](ReturnRawObservation.lean#L40)

Def · Three successive moves in any frame, Unmarked relations and the three-move separation, Existence of the common induced solution

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [raw_double_at](ReturnRawObservation.lean#L45)

Theorem · Three successive moves in any frame, Unmarked relations and the three-move separation, Existence of the common induced solution

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    (raw_double
        Q ↔
      cb_target
        K e)
```

### [raw_double_map](ReturnRawObservation.lean#L60)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop},
  Concise.ContactInput.datum Q →
    Concise.ContactInput.datum R →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R F ∨
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
            (po_other
              R)
            F →
        (raw_double
            Q ↔
          raw_double
            R)
```

### [raw_double_faces](ReturnRawObservation.lean#L69)

Theorem · Supporting result

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    (raw_double
          (State.Links
            K) ↔
        raw_double
          Q) ∧
      (raw_double
          (State.Links
            L) ↔
        raw_double
          Q)
```

### [raw_conflict](ReturnRawObservation.lean#L75)

Theorem · Unmarked relations and the three-move separation

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop} {E : Y}
  {L : X → X → X → Prop} {C J' : Y → Y → Y → Prop},
  rf_solution
      Q e K L →
    rf_solution
        R E C J' →
      ¬cb_target
            K e →
        cb_target
            C E →
          ¬∃ G,
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∨
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
                  (po_other
                    R)
                  G
```

## ReturnRawRepeat

### [raw_three](ReturnRawRepeat.lean#L38)

Def · Three successive moves in any frame, Unmarked relations and the three-move separation

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

### [raw_unit_product](ReturnRawRepeat.lean#L41)

Theorem · Three successive moves in any frame, Unmarked relations and the three-move separation

```lean
∀ {X : Type} {Q : X → X → Prop} {e x : X},
  Concise.NativeIncidencePlane.Radial Q e x →
    ent_mul
      (ent_kernel
        Q e)
      e e x x
```

### [raw_unit_step](ReturnRawRepeat.lean#L45)

Theorem · Three successive moves in any frame, Unmarked relations and the three-move separation

```lean
∀ {X : Type} {Q : X → X → Prop} {e o d : X} {M N : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.NativeIncidencePlane.Radial Q e d →
      (N e d ↔
        ent_add
          (ent_kernel
            Q e)
          e o N e e d)
```

### [raw_three_chart](ReturnRawRepeat.lean#L58)

Theorem · Three successive moves in any frame, Unmarked relations and the three-move separation

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M N : X → X → Prop} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O : Y},
  cpx_base
      Q e o M →
    ent_datum
        Q →
      sc_pair
          Q D D →
        uc_base
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o N →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) R F →
            F e E →
              F o O →
                Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
                  (∀ (u v : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R u v → u = v) →
                    (raw_three
                        Q e N ↔
                      cb_cube
                        R E I)
```

### [raw_chart_target](ReturnRawRepeat.lean#L110)

Theorem · Three successive moves in any frame, Unmarked relations and the three-move separation

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {Y : Type} {R : Y → Y → Prop}
  {F : X → Y → Prop} {E I O : Y} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
        (State.Links
          K)
        R F →
      F e E →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O →
          (∀ (u v : Y), Concise.NativeIncidenceDiagram.LocalBook.SameRow R u v → u = v) →
            (cb_target
                K e ↔
              cb_cube
                R E I)
```

### [raw_three_at](ReturnRawRepeat.lean#L137)

Theorem · Three successive moves in any frame, Unmarked relations and the three-move separation

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      (raw_double
          Q ↔
        ¬Q e e ∧
            raw_three
              Q e M ∨
          Q e e ∧
            raw_three
              Q e
              (State.Chain
                (po_neg
                  Q o)
                M))
```

### [raw_three_compact](ReturnRawRepeat.lean#L161)

Theorem · Unmarked relations and the three-move separation

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  Concise.ContactInput.datum Q →
    sgl_frame
        Q e o M →
      ¬Q e e →
        (raw_double
            Q ↔
          raw_three
            Q e M)
```

## ReturnRawSeparation

### [raw_clean](ReturnRawSeparation.lean#L38)

Theorem · Unmarked relations and the three-move separation

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∀ (x : X),
      ¬State.Links
          K x x
```

### [raw_separation](ReturnRawSeparation.lean#L46)

Theorem · Unmarked relations and the three-move separation

```lean
∃ X Y Q R,
  Concise.ContactInput.datum Q ∧
    Concise.ContactInput.datum R ∧
      (∀ (x : X), ¬Q x x) ∧
        (∀ (y : Y), ¬R y y) ∧
          (∀ (e o : X) (M : X → X → Prop),
              sgl_frame
                  Q e o M →
                ¬raw_three
                    Q e M) ∧
            (∀ (a b : Y) (N : Y → Y → Prop),
                sgl_frame
                    R a b N →
                  raw_three
                    R a N) ∧
              ¬∃ G, Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G
```

