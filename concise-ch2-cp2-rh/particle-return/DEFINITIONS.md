# Definitions from the proof archive

[Back to the theorem](README.md) · [How to check this appendix](#checking-the-appendix)

A row is the list of answers obtained by keeping the first argument fixed.
[Origin](#origin) means all its answers are negative. [SameRow](#samerow)
means the answers coincide at every second argument. Both are predicates
on the original relation.

| Question | Definitions to inspect |
|---|---|
| Which entries are visible from the datum? | [Directions and agreement](proof/InternalDirectionsAndRows.lean#L11), [views and links](proof/InternalDirectionsAndRows.lean#L65) |
| What does the theorem call a solution? | [rax_solution](#rax_solution), [rax_fixed](#rax_fixed), [rax_observe](#rax_observe), [observe](#observe) |
| How are sums, products and pair readings expressed? | [IntrinsicSum](#intrinsicsum), [ProbeSum](#probesum), [am_mul](#am_mul), [ap_value](#ap_value) |
| Where do the axes and area occur? | [rw_marked](#rw_marked), [wa](#wa), [AreaProduct](proof/InternalProducts.lean#L4114) |
| Which motions and counts participate? | [TableAction](#tableaction), [KeepsLabels](#keepslabels), [rc_count](#rc_count) |
| What does recording use? | [pure_record](#pure_record), [pure_chain](#pure_chain), [hs_member](proof/InternalFoundation.lean#L6540) |

Lean printed these 130 definition bodies and seven constructor types
from the [archive](verification/support.gz) after the [loader](tools/DatumSupport.lean.in)
checked its contents. They cover the project's named definitions and
structure constructors in that archive. Compiler matchers, case eliminators,
Lean's own names, and proofs are omitted. For a structure, read the
arguments to its constructor as the requirements on an instance.

Each section gives the namespace once. The short names in the types
and bodies follow Lean's printer. A dagger marks a private name.
These are rendered terms for inspection. The build reads the archive
and never imports this document.

## ContactInput namespace

`Concise.ContactInput`

### edgeReturn

```lean
edgeReturn : {X : Type} → (X → X → Prop) → Prop :=
fun {X} Q =>
  have row := fun x y => ∀ (t : X), Q x t ↔ Q y t;
  have along := fun x y => row x y ∨ ¬∃ z, Q x z ∧ Q y z;
  have same := fun k x y => ∀ (w : X), along k w → (Q x w ↔ Q y w);
  have motion := fun T =>
    (∀ (x : X), ∃ y, T x y) ∧
      (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X), along k x ↔ along k y;
  have pair := fun H J =>
    motion H ∧ motion J ∧ ∀ {x y u v : X}, H x u → J y v → Q x y → Q u v;
  have turn := fun D =>
    (∀ (x : X), ∃ y, D x y) ∧
      (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v → (Q x y ↔ Q u v);
  have shift := fun M =>
    (∀ (x : X), ∃ y, M x y) ∧
      (∀ (y : X), ∃ x, M x y) ∧
        ∀ {k x y u v : X}, (¬∀ (w : X), ¬Q k w) → M x u → M y v → same k x y → same k u v;
  have twice := fun A x y => ∃ z, A x z ∧ A z y;
  ∃ e o f M p,
    (∀ (x y : X), Q x y → Q y x) ∧
      shift M ∧
        M o e ∧
          (∀ (t : X), along e t → ¬Q f t) ∧
            (¬∀ (t : X), ¬Q f t) ∧
              (∀ (x u : X),
                  M x u →
                    (∃ t, along e t ∧ Q u t) ∨
                      Q x e ∧
                        (along e x ∨
                          ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
                ∀ (a : X),
                  along e a →
                    row a o ∨
                      ∃ H J i,
                        pair H J ∧
                          H e i ∧
                            H i a ∧
                              ∃ b c d j V W,
                                pair V W ∧
                                  twice J e b ∧
                                    twice H b c ∧
                                      twice H p d ∧ V b p ∧ V c d ∧ W d j ∧ ¬row j e
```

### observe

```lean
observe : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  have row := fun x y => ∀ (t : X), Q x t ↔ Q y t;
  have blank := fun x => ∀ (t : X), ¬Q x t;
  have along := fun x y => row x y ∨ ¬∃ z, Q x z ∧ Q y z;
  have same := fun k x y => ∀ (t : X), along k t → (Q x t ↔ Q y t);
  have quiet := fun k y => ∀ (t : X), along k t → ¬Q y t;
  have step := fun x y u => ∀ (k : X), quiet k y → same k x u;
  have test := fun B =>
    (∀ (x y u : X), step x y u → B x y → B u y) ∧
      (∀ (x y v : X), step y x v → B x y → B x v) ∧ ∀ (x y : X), B x x → B y y;
  have link := fun x y u v => ∀ (B : X → X → Prop), test B → B x y → B u v;
  have read := fun T x z => ∀ (k u v : X), T x u → T k v → link z k u v;
  have cycle := fun Z x t => ∃ k i u v, Q i k ∧ Q u k ∧ Z x k i u ∧ Z t k u v ∧ row v i;
  have action := fun Z x y v z => ∃ u, Z x y v u ∧ read (Z x y) u z;
  have inverse := fun T z => blank z ∧ read T e z ∨ read T z e;
  have allowed := fun Z =>
    ∀ (o : X),
      blank o →
        ((∀ (x y v : X), ∃ u, Z x y v u) ∧
            (∀ (k x a y v u b : X),
                ¬blank k → Z x y v u → Z a y v b → same k x a → same k u b) ∧
              (∀ (y v u : X), Z o y v u → row u v) ∧
                ∀ (x y v k u t : X), Z x y v u → Z y x k t → (Q u k ↔ Q v t)) ∧
          ∀ (n z : X), cycle Z e n → Z n e e z → blank z;
  ∃ Z,
    allowed Z ∧
      (∀ (x y z : X), K x y z ↔ read (action Z x y) e z) ∧
        ∀ (x y z : X), L x y z ↔ ∃ t, cycle Z x t ∧ inverse (action Z t y) z
```

### rows

```lean
rows : {X : Type} → (X → X → Prop) → Prop :=
fun {X} Q =>
  have row := fun x y => ∀ (t : X), Q x t ↔ Q y t;
  have along := fun x y => row x y ∨ ¬∃ z, Q x z ∧ Q y z;
  have same := fun k x y => ∀ (w : X), along k w → (Q x w ↔ Q y w);
  have motion := fun T =>
    (∀ (x : X), ∃ y, T x y) ∧
      (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X), along k x ↔ along k y;
  have pair := fun H J =>
    motion H ∧ motion J ∧ ∀ {x y u v : X}, H x u → J y v → Q x y → Q u v;
  have turn := fun D =>
    (∀ (x : X), ∃ y, D x y) ∧
      (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v → (Q x y ↔ Q u v);
  have shift := fun M =>
    (∀ (x : X), ∃ y, M x y) ∧
      (∀ (y : X), ∃ x, M x y) ∧
        ∀ {k x y u v : X}, (¬∀ (w : X), ¬Q k w) → M x u → M y v → same k x y → same k u v;
  have twice := fun A x y => ∃ z, A x z ∧ A z y;
  ∃ e o f M D P,
    (∀ (x y : X), Q x y → Q y x) ∧
      shift M ∧
        M o e ∧
          (∀ (t : X), along e t → ¬Q f t) ∧
            turn D ∧
              D f e ∧
                (∀ (x u : X),
                    M x u →
                      (∃ t, along e t ∧ Q u t) ∨
                        Q x e ∧
                          (along e x ∨
                            ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
                  (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬row i j) ∧
                    ∀ (a : X),
                      along e a →
                        row a o ∨
                          ∃ H J i u v,
                            pair H J ∧
                              H e i ∧
                                H i a ∧
                                  D e u ∧
                                    D i v ∧
                                      H u v ∧
                                        (Q a e → twice H a e) ∧
                                          ∃ b c d z,
                                            twice J b e ∧
                                              P b c ∧ twice H c z ∧ twice J d a ∧ P d z
```

### transverse

```lean
transverse : {X : Type} → (X → X → Prop) → Prop :=
fun {X} Q =>
  have row := fun x y => ∀ (t : X), Q x t ↔ Q y t;
  have along := fun x y => row x y ∨ ¬∃ z, Q x z ∧ Q y z;
  have same := fun k x y => ∀ (w : X), along k w → (Q x w ↔ Q y w);
  have motion := fun T =>
    (∀ (x : X), ∃ y, T x y) ∧
      (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X), along k x ↔ along k y;
  have pair := fun H J =>
    motion H ∧ motion J ∧ ∀ {x y u v : X}, H x u → J y v → Q x y → Q u v;
  have turn := fun D =>
    (∀ (x : X), ∃ y, D x y) ∧
      (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v → (Q x y ↔ Q u v);
  have shift := fun M =>
    (∀ (x : X), ∃ y, M x y) ∧
      (∀ (y : X), ∃ x, M x y) ∧
        ∀ {k x y u v : X}, (¬∀ (w : X), ¬Q k w) → M x u → M y v → same k x y → same k u v;
  have twice := fun A x y => ∃ z, A x z ∧ A z y;
  ∃ e o f M P,
    (∀ (x y : X), Q x y → Q y x) ∧
      shift M ∧
        M o e ∧
          (∀ (t : X), along e t → ¬Q f t) ∧
            (¬∀ (t : X), ¬Q f t) ∧
              (∀ (x u : X),
                  M x u →
                    (∃ t, along e t ∧ Q u t) ∨
                      Q x e ∧
                        (along e x ∨
                          ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
                (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬row i j) ∧
                  ∀ (a : X),
                    along e a →
                      row a o ∨
                        ∃ H J i,
                          pair H J ∧
                            H e i ∧
                              H i a ∧
                                ∃ b c d z,
                                  twice J b e ∧ P b c ∧ twice H c z ∧ twice J d a ∧ P d z
```

### unscaled

```lean
unscaled : {X : Type} → (X → X → Prop) → Prop :=
fun {X} Q =>
  have row := fun x y => ∀ (t : X), Q x t ↔ Q y t;
  have along := fun x y => row x y ∨ ¬∃ z, Q x z ∧ Q y z;
  have same := fun k x y => ∀ (w : X), along k w → (Q x w ↔ Q y w);
  have motion := fun T =>
    (∀ (x : X), ∃ y, T x y) ∧
      (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X), along k x ↔ along k y;
  have pair := fun H J =>
    motion H ∧ motion J ∧ ∀ {x y u v : X}, H x u → J y v → Q x y → Q u v;
  have turn := fun D =>
    (∀ (x : X), ∃ y, D x y) ∧
      (∀ (y : X), ∃ x, D x y) ∧ ∀ {x y u v : X}, D x u → D y v → (Q x y ↔ Q u v);
  have shift := fun M =>
    (∀ (x : X), ∃ y, M x y) ∧
      (∀ (y : X), ∃ x, M x y) ∧
        ∀ {k x y u v : X}, (¬∀ (w : X), ¬Q k w) → M x u → M y v → same k x y → same k u v;
  have twice := fun A x y => ∃ z, A x z ∧ A z y;
  ∃ e o f M D P,
    (∀ (x y : X), Q x y → Q y x) ∧
      shift M ∧
        M o e ∧
          (∀ (t : X), along e t → ¬Q f t) ∧
            turn D ∧
              D f e ∧
                (∀ (x u : X),
                    M x u →
                      (∃ t, along e t ∧ Q u t) ∨
                        Q x e ∧
                          (along e x ∨
                            ∃ t a V, along f t ∧ Q u t ∧ turn V ∧ V x a ∧ along e a)) ∧
                  (∃ T i j, pair P T ∧ P e i ∧ T j e ∧ ¬row i j) ∧
                    ∀ (a : X),
                      along e a →
                        row a o ∨
                          ∃ H J i u v,
                            pair H J ∧
                              H e i ∧
                                H i a ∧
                                  D e u ∧
                                    D i v ∧
                                      H u v ∧
                                        ∃ b c d z,
                                          twice J b e ∧
                                            P b c ∧ twice H c z ∧ twice J d a ∧ P d z
```

## NativeIncidencePlane namespace

`Concise.NativeIncidencePlane`

### Origin

```lean
Origin : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} P x => ∀ (y : X), ¬P x y
```

### Radial

```lean
Radial : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

### Same

```lean
Same : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

## LocalBook namespace

`Concise.NativeIncidenceDiagram.LocalBook`

### SameRow

```lean
SameRow : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

## Profile namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile`

### Axial

```lean
Axial : {X Y : Type} → (X → X → Prop) → X → (Y → Y → Prop) → Y → (X → Y → Prop) → X → Y → Prop :=
fun {X Y} Q e R a G x p => G x p ∧ Radial Q e x ∧ Radial R a p
```

### Bridge

```lean
Bridge.mk : ∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop},
  (∀ (x : X), ∃ y, G x y) →
    (∀ (y : Y), ∃ x, G x y) →
      (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R G
```

### ConstantRow

```lean
ConstantRow : {X : Type} → (X → X → X → Prop) → X → X → Prop :=
fun {X} K x z => ∀ (y : X), K x y z
```

### IntrinsicSum

```lean
IntrinsicSum : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q x y z => ∃ T, ProbeSum Q T ∧ T x y z
```

### KeepsLabels

```lean
KeepsLabels : {X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} K S => ∀ {x y u v : X}, S x u → S y v → ∀ (z : X), K x y z ↔ K u v z
```

### KernelEdges

```lean
KernelEdges : {X : Type} → (X → X → X → Prop) → X → X → Prop :=
fun {X} K x y => ∃ z w, K x y z ∧ ConstantRow K z w
```

### PeriodFour

```lean
PeriodFour : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q S =>
  (∀ (x y z u v : X), S x y → S y z → S z u → S u v → SameRow Q v x) ∧
    ∃ x y z, S x y ∧ S y z ∧ ¬SameRow Q z x
```

### ProbeSum

```lean
ProbeSum.mk : ∀ {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop},
  (∀ (x y : X), ∃ z, T x y z) →
    (∀ {o : X}, Origin Q o → ∀ (x : X), T o x x ∧ T x o x) →
      (∀ {k x u y v z w : X},
          ¬Origin Q k → Same Q k x u → Same Q k y v → T x y z → T u v w → Same Q k z w) →
        ProbeSum Q T
```

### Reverse

```lean
Reverse : {X Y : Type} → (X → Y → Prop) → Y → X → Prop :=
fun {X Y} G y x => G x y
```

### TableAction

```lean
TableAction.mk : ∀ {X : Type} {K : X → X → X → Prop} {S : X → X → Prop},
  (∀ (x : X), ∃ y, S x y) →
    (∀ (y : X), ∃ x, S x y) →
      (∀ {x y u v : X},
          SameRow (KernelEdges K) x u → SameRow (KernelEdges K) y v → S x y → S u v) →
        KeepsLabels K S → TableAction K S
```

### TableSelected

```lean
TableSelected : {X : Type} → (X → X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} K S =>
  TableAction K S ∧
    (∀ (T : X → X → Prop),
        TableAction K T → ∀ {x y u v : X}, T x u → T y v → (S x y ↔ S u v)) ∧
      PeriodFour (KernelEdges K) S
```

## Generation namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation`

### Crossing

```lean
Crossing : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q k l => ∀ (x y : X), ∃ z, Same Q k x z ∧ Same Q l z y
```

### Four

```lean
Four : {X : Type} → (X → X → Prop) → Prop :=
fun {X} Q =>
  ∃ a b c d,
    ¬Origin Q a ∧
      ¬Origin Q b ∧
        ¬Origin Q c ∧
          ¬Origin Q d ∧
            Crossing Q a b ∧
              Crossing Q c d ∧
                Separates Q a c ∧ Separates Q a d ∧ Separates Q b c ∧ Separates Q b d
```

### Parallel

```lean
Parallel.mk : ∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x : X), ∃ y, M x y) →
    (∀ (y : X), ∃ x, M x y) →
      (∀ {k x y u v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) →
        Parallel Q M
```

### ProbeHit

```lean
ProbeHit : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
```

### Separates

```lean
Separates : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q k l => ∀ {x y : X}, Same Q k x y → Same Q l x y → SameRow Q x y
```

### ShiftSum

```lean
ShiftSum : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q a b x y z =>
  ∃ o M,
    Origin Q o ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Route✝ Q a b M ∧
        M o x ∧ M y z
```

### Slide

```lean
Slide.mk : ∀ {X : Type} {Q : X → X → Prop} {k : X} {M : X → X → Prop},
  Parallel Q M → (∀ {x y : X}, M x y → Same Q k x y) → Slide Q k M
```

### Slides

```lean
Slides : {X : Type} → (X → X → Prop) → Prop :=
fun {X} Q => ∀ (k : X), ¬Origin Q k → ∀ (x y : X), Same Q k x y → ∃ M, Slide Q k M ∧ M x y
```

## OrbitPlane namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane`

### Aligned

```lean
Aligned : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

### TracksPencil

```lean
TracksPencil : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} Q D k l => ∀ {x y a b : X}, D x a → D y b → (Same Q k x y ↔ Same Q l a b)
```

### Via

```lean
Via : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} D M x y => ∃ a b, D x a ∧ M a b ∧ D y b
```

## Seed namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed`

### Equivalent

```lean
Equivalent : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q R => ∀ (x y : X), Q x y ↔ R x y
```

### Reversible

```lean
Reversible.mk : ∀ {X : Type} {Q : X → X → Prop} {T : X → X → X → Prop},
  ProbeSum Q T →
    (∀ (x z : X), ∃ y, T x y z) →
      (∀ {k x y z u v : X}, ¬Origin Q k → T x y z → T x u v → Same Q k z v → Same Q k y u) →
        Reversible Q T
```

## Private Generation namespace

`_private.NativeGenerationShiftCore.0.Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation`

### Generation Chain

```lean
Chain : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} M N x y => ∃ z, M x z ∧ N z y
```

### Commutes

```lean
Commutes : {X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q M N =>
  ∀ {k x y z u v : X}, ¬Origin Q k → M x y → N x z → N y u → M z v → Same Q k u v
```

### Route

```lean
Route : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop :=
fun {X} Q a b M =>
  ∃ A B,
    Slide Q a A ∧
      Slide Q b B ∧
        M = Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Chain✝ A B
```

## Relational namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational`

### Detects

```lean
Detects : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q e f => ∀ (x : X), (∀ (t : X), Radial Q e t ∨ Radial Q f t → ¬Q x t) → Origin Q x
```

## State namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State`

### AtBit

```lean
AtBit : {X : Type} → (X → X → X → Prop) → X → Prop :=
fun {X} K x => Origin (Links K) x ∨ AtUnit K x
```

### AtUnit

```lean
AtUnit : {X : Type} → (X → X → X → Prop) → X → Prop :=
fun {X} K x => ∃ z, Origin (Links K) z ∧ K z z x
```

### State Chain

```lean
Chain : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} D M x z => ∃ y, D x y ∧ M y z
```

### LineMotion

```lean
LineMotion : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q T =>
  (∀ (x : X), ∃ y, T x y) ∧
    (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X), Aligned Q k x ↔ Aligned Q k y
```

### LinkedPair

```lean
LinkedPair : {X : Type} → (X → X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} K M N =>
  LineMotion (Links K) M ∧
    LineMotion (Links K) N ∧
      ∀ {x y u v : X}, M x u → N y v → ∀ (z : X), (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z)
```

### Links

```lean
Links : {X : Type} → (X → X → X → Prop) → X → X → Prop :=
fun {X} K x y => KernelEdges K x y ∨ KernelEdges K y x
```

### OrderedAt

```lean
OrderedAt : {X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q T k x y z => ∀ {a b u v : X}, T x y a → T y z b → T a z u → T x b v → Same Q k u v
```

### ReadsBit

```lean
ReadsBit : {X : Type} → (X → X → X → Prop) → Prop → X → Prop :=
fun {X} K P x => AtBit K x ∧ (P ↔ AtUnit K x)
```

### VerifiedBit

```lean
VerifiedBit : {X : Type} → (X → X → X → Prop) → Prop → Prop :=
fun {X} K P => ∃ x, ReadsBit K P x ∧ AtUnit K x
```

## Growth namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth`

### Step

```lean
Step : {X : Type} → (X → X → X → Prop) → (X → Prop) → X → Prop :=
fun {X} K S z => S z ∨ ∃ x y, S x ∧ S y ∧ K x y z
```

## Joint namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint`

### ac_compact

```lean
ac_compact : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o x y z => ∃ a, ap_value Q e o x y a ∧ ac_shift Q e o a z
```

### ac_partner

```lean
ac_partner : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o x y z =>
  ∃ a b c,
    ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧ ac_shift Q e o b c ∧ ac_recip Q e o c z
```

### ac_recip

```lean
ac_recip : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e o a z => SameRow Q a o ∧ SameRow Q z o ∨ am_mul Q e o a z e
```

### ac_shift

```lean
ac_shift : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e o a z => ∃ b c, IntrinsicSum Q e a b ∧ am_mul Q e o b b c ∧ am_mul Q e o b c z
```

### ag_laws

```lean
ag_laws.mk : ∀ {X : Type} {Q : X → X → Prop} {o : X},
  Origin Q o →
    Slides Q →
      Four Q →
        Reversible Q (IntrinsicSum Q) →
          (∀ {x y z w : X}, IntrinsicSum Q x y z → IntrinsicSum Q x y w → SameRow Q z w) →
            (∀ {x y z a b u v : X},
                IntrinsicSum Q x y a →
                  IntrinsicSum Q y z b →
                    IntrinsicSum Q a z u → IntrinsicSum Q x b v → SameRow Q u v) →
              (∀ {x y u v : X},
                  IntrinsicSum Q x y u → IntrinsicSum Q y x v → SameRow Q u v) →
                (∀ {x y z u v : X},
                    IntrinsicSum Q x y u →
                      IntrinsicSum Q x z v → SameRow Q u v → SameRow Q y z) →
                  (∀ (x : X), ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o) →
                    (∀ {x k : X}, ¬Origin Q k → Same Q k o x → ∃ M, Slide Q k M ∧ M o x) →
                      (∀ {T U : X → X → X → Prop} {x y z w : X},
                          ProbeSum Q T → ProbeSum Q U → T x y z → U x y w → SameRow Q z w) →
                        (∀ (x : X),
                            ∃ y,
                              ∀ {T : X → X → X → Prop},
                                ProbeSum Q T →
                                  (∃ z, T x y z ∧ SameRow Q z o) ∧
                                    ∃ z, T y x z ∧ SameRow Q z o) →
                          ag_laws Q o
```

### am_mul

```lean
am_mul : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o a x y => SameRow Q a o ∧ SameRow Q y o ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ H x y
```

### am_star

```lean
am_star : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e o a b => SameRow Q a o ∧ SameRow Q b o ∨ ∃ H J, pmv_pair Q H J ∧ H e a ∧ J b e
```

### ap_value

```lean
ap_value : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o x y a => Aligned Q e a ∧ ∀ {t b : X}, am_mul Q e o t y b → (Q x b ↔ Q a t)
```

### aq_read

```lean
aq_read : {X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop :=
fun {X} Q e o x y q t =>
  ∃ a b c d r s,
    ap_value Q e o x x a ∧
      ap_value Q e o y y b ∧
        ap_value Q e o x y c ∧
          ap_value Q e o y x d ∧
            am_mul Q e o a b r ∧
              am_mul Q e o c d s ∧
                ¬SameRow Q r o ∧ IntrinsicSum Q q t e ∧ am_mul Q e o t r s
```

### au_fixed

```lean
au_fixed : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  ∃ o f M D P,
    rw_marked Q e o f M D P ∧
      (∀ (x y z : X), K x y z ↔ ac_compact Q e o x y z) ∧
        ∀ (x y z : X), L x y z ↔ ac_partner Q e o x y z
```

### au_solution

```lean
au_solution : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  Equivalent Q (Links K) ∧ au_fixed (Links K) e K L ∨
    Equivalent Q (Links L) ∧ au_fixed (Links L) e K L
```

### ce_grid

```lean
ce_grid : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o p =>
  ∀ (a : X),
    Aligned Q e a →
      SameRow Q a o ∨
        ∃ H J i,
          pmv_pair Q H J ∧
            H e i ∧
              H i a ∧
                ∃ b c d j V W,
                  pmv_pair Q V W ∧
                    Chain J J e b ∧
                      Chain H H b c ∧ Chain H H p d ∧ V b p ∧ V c d ∧ W d j ∧ ¬SameRow Q j e
```

### ce_raw

```lean
ce_raw : {X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → X → Prop :=
fun {X} Q e o f M p =>
  (∀ (x y : X), Q x y → Q y x) ∧
    pmx_map Q M ∧ M o e ∧ sx_quiet Q e f ∧ ¬Origin Q f ∧ rw_step Q e f M ∧ ce_grid Q e o p
```

### dc_at

```lean
dc_at : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} Q e => ∃ o f M D P, dc_raw Q e o f M D P
```

### dc_closed

```lean
dc_closed : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop :=
fun {X} Q e o P =>
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬SameRow Q i j) ∧
    ∀ (a : X),
      Aligned Q e a →
        SameRow Q a o ∨
          ∃ H J i,
            pmv_pair Q H J ∧
              H e i ∧
                H i a ∧ (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a
```

### dc_grid

```lean
dc_grid : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop :=
fun {X} Q e o P =>
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬SameRow Q i j) ∧
    ∀ (a : X),
      Aligned Q e a →
        SameRow Q a o ∨
          ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a ∧ op_path P (Chain H H) (Chain J J) e a
```

### dc_marked

```lean
dc_marked : {X : Type} →
  (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o f M D P =>
  (∀ (x y : X), Q x y → Q y x) ∧
    pmx_map Q M ∧
      M o e ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_closed Q e o P
```

### dc_raw

```lean
dc_raw : {X : Type} →
  (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o f M D P =>
  (∀ (x y : X), Q x y → Q y x) ∧
    pmx_map Q M ∧
      M o e ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ dc_grid Q e o P
```

### ev_link

```lean
ev_link : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q x y u v => ∀ (A : X → X → Prop), ev_test Q A → A x y → A u v
```

### ev_step

```lean
ev_step : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q x y u => ∀ (k : X), sx_quiet Q k y → Same Q k x u
```

### ev_test

```lean
ev_test : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q A =>
  (∀ (x y u : X), ev_step Q x y u → A x y → A u y) ∧
    (∀ (x y v : X), ev_step Q y x v → A x y → A x v) ∧ ∀ (x y : X), A x x → A y y
```

### il_at

```lean
il_at : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} Q e => ∃ o f M P, il_raw Q e o f M P
```

### il_raw

```lean
il_raw : {X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o f M P =>
  (∀ (x y : X), Q x y → Q y x) ∧
    pmx_map Q M ∧ M o e ∧ sx_quiet Q e f ∧ ¬Origin Q f ∧ rw_step Q e f M ∧ dc_grid Q e o P
```

### ir_carry

```lean
ir_carry : {X Y : Type} → (X → Y → Prop) → (X → X → X → Prop) → (Y → Y → Y → Prop) → Prop :=
fun {X Y} G K L => ∀ {x y z : X} {u v w : Y}, G x u → G y v → G z w → (K x y z ↔ L u v w)
```

### ir_push

```lean
ir_push : {X Y : Type} → (X → Y → Prop) → (X → X → Prop) → Y → Y → Prop :=
fun {X Y} D M a b => ∃ x y, D x a ∧ D y b ∧ M x y
```

### ixc_swap

```lean
ixc_swap : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o f x y =>
  ∃ a b u v,
    am_mul Q e o a f u ∧ am_mul Q e o b f v ∧ IntrinsicSum Q a v x ∧ IntrinsicSum Q b u y
```

### ls_inverse

```lean
ls_inverse : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e a b => ∃ H J, pmv_pair Q H J ∧ H e a ∧ H b e
```

### mg_center

```lean
mg_center : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q M =>
  (∀ (x : X), ∃ y, M x y) ∧
    (∀ {x y u v : X}, M x u → M y v → Q x y → Q u v) ∧
      ∀ (D : X → X → Prop),
        Bridge Q Q D → ∀ {x u v a b : X}, M x u → D x v → D u a → M v b → SameRow Q a b
```

### mg_opposite

```lean
mg_opposite : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q x y => ∃ M, mg_center Q M ∧ (∃ a b, M a b ∧ ¬SameRow Q a b) ∧ M x y
```

### op_path

```lean
op_path : {X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} P A B e a => ∃ b c d z, B b e ∧ P b c ∧ A c z ∧ B d a ∧ P d z
```

### phl_read

```lean
phl_read : {X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop :=
fun {X} Q e P =>
  ∀ (A B : X → X → Prop),
    sc_pair Q A B →
      have T := Chain (Reverse B) P;
      ∃ u v, Chain T A e u ∧ Chain A T e v ∧ SameRow Q u v
```

### pmv_pair

```lean
pmv_pair : {X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q H J =>
  LineMotion Q H ∧ LineMotion Q J ∧ ∀ {x y u v : X}, H x u → J y v → Q x y → Q u v
```

### pmx_map

```lean
pmx_map : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q M =>
  (∀ (x : X), ∃ y, M x y) ∧
    (∀ (y : X), ∃ x, M x y) ∧
      ∀ {k x y u v : X}, ¬Origin Q k → M x u → M y v → Same Q k x y → Same Q k u v
```

### pmx_step

```lean
pmx_step : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop :=
fun {X} Q e o M =>
  pmx_map Q M ∧ M o e ∧ ∀ (x y : X), M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### po_flip

```lean
po_flip : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q o x y => ∃ z, po_neg Q o y z ∧ Q x z
```

### po_map

```lean
po_map : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} Q o =>
  sc_pair Q (po_neg Q o) (po_neg Q o) ∧ ∀ {x y : X}, po_neg Q o x y → po_neg Q o y x
```

### po_neg

```lean
po_neg : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q o x y => IntrinsicSum Q x y o
```

### pure_chain

```lean
pure_chain : {X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop → Prop → Prop :=
fun {X} K L P R =>
  ∀ (C : Prop → Prop),
    C P →
      (∀ (T : Prop), C T → C (pure_record K T)) →
        (∀ (T : Prop), C T → C (pure_record L T)) → C R
```

### pure_record

```lean
pure_record : {X : Type} → (X → X → X → Prop) → Prop → Prop :=
fun {X} K P =>
  ∃ x,
    Growth.Step K (Origin (Links K)) x ∧
      ReadsBit K (VerifiedBit K P) x ∧ AtUnit K x ∧ ∀ (S : X → Prop), Range.Fixed K S → S x
```

### pure_record_ready

```lean
pure_record_ready : {X : Type} → (X → X → X → Prop) → X → Prop :=
fun {X} K e => ∃ x, Origin (Links K) x ∧ (∀ (y : X), K x y e) ∧ ∃ z, K e e z
```

### raq_bridge

```lean
raq_bridge : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e f o =>
  ∀ {x y u v a : X}, wa Q e f o u v a → (ev_link Q x y u v ↔ wa Q e f o x y a)
```

### raq_effect

```lean
raq_effect : {X : Type} → (X → X → Prop) → X → X → X → X → X → X → X → X → Prop :=
fun {X} Q e f o x y q i j =>
  ∀ {u v a b : X},
    rmv Q e o x y i u →
      rmv Q e o x y j v → wa Q e f o i j a → am_mul Q e o q a b → wa Q e f o u v b
```

### raq_move

```lean
raq_move : {X : Type} → (X → X → Prop) → X → X → (X → X → X → X → Prop) → Prop :=
fun {X} Q e o R₀ =>
  (∀ (x y v : X), ∃ u, R₀ x y v u) ∧ ∀ {x y v u : X}, R₀ x y v u → rmv Q e o x y v u
```

### rax_admits

```lean
rax_admits : {X : Type} → (X → X → Prop) → X → (X → X → X → X → Prop) → Prop :=
fun {X} Q e R₀ => ∀ (o : X), Origin Q o → rax_rule Q e o R₀
```

### rax_fixed

```lean
rax_fixed : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L => (∃ o f M D P, rw_marked Q e o f M D P) ∧ rax_observe Q e K L
```

### rax_observe

```lean
rax_observe : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  ∃ R₀,
    rax_admits Q e R₀ ∧
      (∀ (x y z : X), K x y z ↔ rf_value Q R₀ e x y z) ∧
        ∀ (x y z : X), L x y z ↔ rf_partner Q R₀ e x y z
```

### rax_rule

```lean
rax_rule : {X : Type} → (X → X → Prop) → X → X → (X → X → X → X → Prop) → Prop :=
fun {X} Q e o R₀ =>
  rpb_test Q o R₀ ∧ ∀ (n z : X), rf_cycle Q R₀ e n → R₀ n e e z → Origin Q z
```

### rax_solution

```lean
rax_solution : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  Equivalent Q (Links K) ∧ rax_fixed (Links K) e K L ∨
    Equivalent Q (Links L) ∧ rax_fixed (Links L) e K L
```

### rb_still

```lean
rb_still : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} Q x => ∀ (M N : X → X → Prop), sc_pair Q M N → ∀ (z : X), M x z → SameRow Q x z
```

### rball

```lean
rball : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o x => ∃ a, ap_value Q e o x x a ∧ ro_less Q e o a e
```

### rc_count

```lean
rc_count : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o x =>
  ∀ (S : X → Prop),
    (∀ (a : X), SameRow Q a o → S a) → (∀ (a b : X), S a → IntrinsicSum Q a e b → S b) → S x
```

### rd_cut

```lean
rd_cut : {X : Type} → (X → X → Prop) → (X → Prop) → (X → Prop) → Prop :=
fun {X} Q I J => ∃ r v, I v ∧ ¬Q r v ∧ ∀ (x : X), J x ↔ I x ∧ Q r x
```

### rd_depth

```lean
rd_depth : {X : Type} → (X → X → Prop) → X → X → (X → Prop) → X → Prop :=
fun {X} Q e o I a =>
  ∀ (R : (X → Prop) → X → Prop),
    (∀ (x : X), SameRow Q x o → R (fun x => True) x) →
      (∀ (U V : X → Prop) (x y : X), R U x → rd_cut Q U V → IntrinsicSum Q x e y → R V y) →
        R I a
```

### rd_height

```lean
rd_height : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o a =>
  rd_possible Q e o a ∧ ∀ (x : X), rd_possible Q e o x → SameRow Q x a ∨ ro_less Q e o x a
```

### rd_possible

```lean
rd_possible : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o a => ∃ I, rd_depth Q e o I a
```

### rd_terminal

```lean
rd_terminal : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o a =>
  rd_possible Q e o a ∧ ∀ (x : X), IntrinsicSum Q a e x → ¬rd_possible Q e o x
```

### rf_action

```lean
rf_action : {X : Type} → (X → X → Prop) → (X → X → X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q A x y w z => ∃ u, A x y w u ∧ rf_reproduce Q (A x y) u z
```

### rf_cycle

```lean
rf_cycle : {X : Type} → (X → X → Prop) → (X → X → X → X → Prop) → X → X → Prop :=
fun {X} Q A x t => ∃ k w u v, Q w k ∧ Q u k ∧ A x k w u ∧ A t k u v ∧ SameRow Q v w
```

### rf_inverse

```lean
rf_inverse : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} Q M e z => Origin Q z ∧ rf_reproduce Q M e z ∨ rf_reproduce Q M z e
```

### rf_partner

```lean
rf_partner : {X : Type} → (X → X → Prop) → (X → X → X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q A e x y z => ∃ t, rf_cycle Q A x t ∧ rf_inverse Q (rf_action Q A t y) e z
```

### rf_reproduce

```lean
rf_reproduce : {X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} Q M w z => ∀ {k u v : X}, M w u → M k v → ev_link Q z k u v
```

### rf_value

```lean
rf_value : {X : Type} → (X → X → Prop) → (X → X → X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q A e x y z => rf_reproduce Q (rf_action Q A x y) e z
```

### rgc_eval

```lean
rgc_eval : {X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop :=
fun {X} Q e o a x y z =>
  ∃ v u, ap_value Q e o x y v ∧ IntrinsicSum Q e v u ∧ rpow_at Q e o u a z
```

### rgc_partner

```lean
rgc_partner : {X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop :=
fun {X} Q e o a x y z =>
  ∃ v b u d,
    ap_value Q e o x y v ∧
      IntrinsicSum Q v b o ∧ IntrinsicSum Q e b u ∧ rpow_at Q e o u a d ∧ ac_recip Q e o d z
```

### rmv

```lean
rmv : {X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop :=
fun {X} Q e o x y v u =>
  ∃ a b, ap_value Q e o v y a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q v b u
```

### rmv_paired

```lean
rmv_paired : {X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → Prop :=
fun {X} Q e o C =>
  ∀ {x y v k u t a b : X},
    rmv_slide Q e o C x y v u →
      rmv_slide Q e o C y x k t →
        ap_value Q e o u k a → ap_value Q e o v t b → SameRow Q a b
```

### rmv_slide

```lean
rmv_slide : {X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e o C x y v u => ∃ a b, C v y a ∧ am_mul Q e o a x b ∧ IntrinsicSum Q v b u
```

### ro_less

```lean
ro_less : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e o a b => ∃ x, ro_positive Q e o x ∧ IntrinsicSum Q a x b
```

### ro_positive

```lean
ro_positive : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o a => ro_real_square Q e o a ∧ ¬SameRow Q a o
```

### ro_real_square

```lean
ro_real_square : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q e o a => ∃ x, am_star Q e o x x ∧ am_mul Q e o x x a
```

### rpb_coeff

```lean
rpb_coeff : {X : Type} → (X → X → Prop) → X → (X → X → X → X → Prop) → X → X → X → Prop :=
fun {X} Q e Z v y a => ∃ u, Z e y v u ∧ IntrinsicSum Q v a u
```

### rpb_test

```lean
rpb_test : {X : Type} → (X → X → Prop) → X → (X → X → X → X → Prop) → Prop :=
fun {X} Q o Z =>
  (∀ (x y v : X), ∃ u, Z x y v u) ∧
    (∀ {k x a y v u b : X},
        ¬Origin Q k → Z x y v u → Z a y v b → Same Q k x a → Same Q k u b) ∧
      (∀ {y v u : X}, Z o y v u → SameRow Q u v) ∧
        ∀ {x y v k u t : X}, Z x y v u → Z y x k t → (Q u k ↔ Q v t)
```

### rpow_at

```lean
rpow_at : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o x a y =>
  Aligned Q e x ∧
    ∀ (R : X → X → Prop),
      (∀ (b u : X), SameRow Q b o → SameRow Q u e → R b u) →
        (∀ (b c u v : X), R b u → IntrinsicSum Q b e c → am_mul Q e o x u v → R c v) → R a y
```

### rsh_step

```lean
rsh_step : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o x y u => ∃ a b, am_mul Q e o a y b ∧ IntrinsicSum Q x b u
```

### rsh_test

```lean
rsh_test : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop :=
fun {X} Q e o A =>
  (∀ (x y u : X), rsh_step Q e o x y u → A x y → A u y) ∧
    (∀ (x y v : X), rsh_step Q e o y x v → A x y → A x v) ∧ ∀ (x y : X), A x x → A y y
```

### rw_at

```lean
rw_at : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} Q e => ∃ o f M D P, rw_marked Q e o f M D P
```

### rw_grid

```lean
rw_grid : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o D P =>
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬SameRow Q i j) ∧
    ∀ (a : X),
      Aligned Q e a →
        SameRow Q a o ∨
          ∃ H J i u v,
            pmv_pair Q H J ∧
              H e i ∧
                H i a ∧
                  D e u ∧
                    D i v ∧
                      H u v ∧
                        (Q a e → Chain H H a e) ∧ op_path P (Chain H H) (Chain J J) e a
```

### rw_marked

```lean
rw_marked : {X : Type} →
  (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o f M D P =>
  (∀ (x y : X), Q x y → Q y x) ∧
    pmx_map Q M ∧
      M o e ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ rw_grid Q e o D P
```

### rw_step

```lean
rw_step : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop :=
fun {X} Q e f M =>
  ∀ (x u : X),
    M x u →
      (∃ t, Radial Q e t ∧ Q u t) ∨
        Q x e ∧
          (Aligned Q e x ∨
            ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
```

### sc_pair

```lean
sc_pair : {X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q M N =>
  LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u v)
```

### sx_edges

```lean
sx_edges : {X : Type} → (X → X → Prop) → X → X → X → X → X → Prop :=
fun {X} Q e o x y z => Q x y ∧ z = o ∨ Origin Q x ∧ z = e
```

### sx_quiet

```lean
sx_quiet : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q e x => ∀ (t : X), Radial Q e t → ¬Q x t
```

### un_at

```lean
un_at : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} Q e => ∃ o f M D P, un_marked Q e o f M D P
```

### un_grid

```lean
un_grid : {X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o D P =>
  (∃ T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬SameRow Q i j) ∧
    ∀ (a : X),
      Aligned Q e a →
        SameRow Q a o ∨
          ∃ H J i u v,
            pmv_pair Q H J ∧
              H e i ∧ H i a ∧ D e u ∧ D i v ∧ H u v ∧ op_path P (Chain H H) (Chain J J) e a
```

### un_marked

```lean
un_marked : {X : Type} →
  (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q e o f M D P =>
  (∀ (x y : X), Q x y → Q y x) ∧
    pmx_map Q M ∧
      M o e ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ rw_step Q e f M ∧ un_grid Q e o D P
```

### un_shift

```lean
un_shift : {X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} H J M x y => ∃ a b, J a x ∧ M a b ∧ H b y
```

### wa

```lean
wa : {X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop :=
fun {X} Q e f o x y z =>
  ∃ a b c d p q,
    ap_value Q e o x e a ∧
      ap_value Q e o x f b ∧
        ap_value Q e o y e c ∧
          ap_value Q e o y f d ∧
            am_mul Q e o a d p ∧ am_mul Q e o b c q ∧ IntrinsicSum Q z q p
```

## Range namespace

`Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range`

### Fixed

```lean
Fixed : {X : Type} → (X → X → X → Prop) → (X → Prop) → Prop :=
fun {X} K S => (∃ x, S x) ∧ ∀ (x : X), S x ↔ Range.Hull K (Growth.Step K S) x
```

### Hull

```lean
Hull : {X : Type} → (X → X → X → Prop) → (X → Prop) → X → Prop :=
fun {X} K S x => ∃ m, S m ∧ Range.Precedes K x m
```

### Precedes

```lean
Precedes : {X : Type} → (X → X → X → Prop) → X → X → Prop :=
fun {X} K x y => ∃ a b u v, K x x a ∧ K y y b ∧ K u u a ∧ K v v b ∧ K u v a
```

## Checking the appendix

The [package checks](README.md#verification) verify the Lean declarations
and the pinned archive. This optional comparison checks the printed Lean
blocks in this document. It requires the same compiler and process-list
access. Run it from the package directory. It uses one guarded process
with a 4 GiB limit and writes the extracted data in a temporary directory.

<details>
<summary>Reproduce and compare the 137 printed entries</summary>

```sh
python3 -B - <<'PY'
from pathlib import Path
import json, gzip, check
from tools import lean_guard
exe = Path.home()/".elan/manual-toolchains/lean-4.29.1-direct/bin/lean"
assert check.sha(exe.read_bytes()) == check.COMPILER
raw = gzip.decompress((check.LEDGER/'kernel.json.gz').read_bytes())
assert check.inspect(raw) == json.loads((check.LEDGER/'summary.json').read_text())
from tempfile import TemporaryDirectory
scratch = TemporaryDirectory()
stage = Path(scratch.name)
(stage/'reduced').write_bytes(gzip.decompress((check.LEDGER/'support.gz').read_bytes()))
wanted = (check.LEDGER/'support.txt').read_text()
(stage/'wanted').write_text(wanted)
defs = [n for n,k,*_ in json.loads(raw)[0]
        if n in wanted.splitlines() and 'Concise.' in n
        and k in ('definition','constructor') and '.match_' not in n
        and not n.endswith('.casesOn')]
(stage/'terms').write_text('\n'.join(defs))
code = (check.ROOT/'tools/DatumSupport.lean.in').read_text() + """
open Concise.ContactInput Concise.NativeIncidencePlane Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Generation Seed OrbitPlane
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint
open Lean Elab Command
run_cmd do
  let (data, _) ← readModuleData "reduced"
  let names := (← IO.FS.readFile "terms").splitOn "\\n"
  let mut defs := #[]
  for c in data.constants do
    unless names.contains c.name.toString do continue
    let row ← liftTermElabM do
      withOptions (fun opt => (opt.setBool `pp.proofs true).setBool `pp.deepTerms true) do
        let ty := (← Meta.ppExpr c.type).pretty 92
        let mut body := ""
        if let some v := c.value? then body := (← Meta.ppExpr v).pretty 92
        return Json.arr #[toJson c.name.toString, toJson ty, toJson body]
    defs := defs.push row
  IO.FS.writeFile "reading.json" (Json.arr defs).compress
"""
(stage/'Extract.lean').write_text(code)
lean_guard.LEAN_MB = lean_guard.RSS_MB = 4096
check.guarded(exe, ['-DElab.async=false','-s65536','Extract.lean'],stage)
rows = json.loads((stage/'reading.json').read_text())
assert sorted(n for n, _, _ in rows) == sorted(defs)
import re
doc = Path("DEFINITIONS.md").read_text()
blocks = re.findall(r"^```lean\n(.*?)\n```$",doc,re.S|re.M)
def render(row):
    n, t, b = row
    label = n.rsplit(".",1)[-1] if b else n.rsplit(".",2)[-2] + ".mk"
    return label + " : " + t + (" :=\n" + b if b else "")
assert sorted(map(render,rows)) == sorted(blocks)
print("All",len(rows),"printed entries agree.")
scratch.cleanup()
PY
```

</details>
