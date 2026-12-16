# The assumptions in `pr_basis`

The theorem takes a type `X`, a binary relation `Q`, and three points `e f o`. Its premise has ten conjuncts. The first eight give the initial geometric frame. The ninth asks for two-step coverage. The tenth asks for one of these motions to end incident to the start while its intermediate point has no self-incidence.

Expanding the premise reaches 17 project definitions and four structures with their four constructors. The other 14 declarations belong to Lean’s logical vocabulary. There is no field, number type, order, scalar operator or theorem in this dependency set. The project predicates include universal quantification over points and relations. They are substantive conditions.

The entries below give definition bodies and the types of the structures and constructors. The short names omit namespace prefixes. [The complete index](paired-basis.json) retains the qualified names and lists the immediate dependencies.

## `pr_basis`

Definition in `PairedRecoverBuild`

```lean
fun {X} Q e f o =>
  Origin Q o ∧
    (∀ {a x : X}, Radial Q e a → Q a x → Q x a) ∧
      DistinctAxis Q e ∧
        Detects Q e f ∧
          ExchangeAxes Q e f ∧
            Homogeneous Q e ∧
              (∃ M, Slide Q f M ∧ M o e) ∧
                (∀ (x : X), ∃ a, Radial Q e a ∧ Same Q e a x) ∧
                  pr_repeat Q e ∧ ∃ z a, pr_trial Q e z a ∧ Q e a ∧ ¬Q z z
```

## `pr_repeat`

Definition in `PairedRecoverPivot`

```lean
fun {X} Q e => ∀ (a : X), Radial Q e a → ¬Origin Q a → ∃ z, pr_trial Q e z a
```

## `pr_trial`

Definition in `PairedRecoverPivot`

```lean
fun {X} Q e z a =>
  ∃ M N,
    Covers M ∧
      LineMotion Q N ∧ (∀ {x y u v : X}, M x u → N y v → SameProbes Q x y u v) ∧ M e z ∧ M z a
```

## `Aligned`

Definition in `NativePencilOrbitBase`

```lean
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## `Bridge`

Inductive in `NativeProfileBridge`

```lean
{X Y : Type} → (X → X → Prop) → (Y → Y → Prop) → (X → Y → Prop) → Prop
```

## `Bridge.mk`

Constructor in `NativeProfileBridge`

```lean
∀ {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {G : X → Y → Prop},
  (∀ (x : X), ∃ y, G x y) →
    (∀ (y : Y), ∃ x, G x y) →
      (∀ {x y : X} {p q : Y}, G x p → G y q → (Q x y ↔ R p q)) → Bridge Q R G
```

## `Corner`

Definition in `NativeIncidenceGrid`

```lean
fun {X} P e f d => Same P e e d ∧ Same P f f d
```

## `Covers`

Definition in `NativeStateSymmetryRelation`

```lean
fun {X} D => (∀ (x : X), ∃ y, D x y) ∧ ∀ (y : X), ∃ x, D x y
```

## `Detects`

Definition in `NativeRelationalFrameDetection`

```lean
fun {X} Q e f => ∀ (x : X), (∀ (t : X), Radial Q e t ∨ Radial Q f t → ¬Q x t) → Origin Q x
```

## `Dilation`

Inductive in `NativeFrameDilation`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

## `Dilation.mk`

Constructor in `NativeFrameDilation`

```lean
∀ {X : Type} {Q T : X → X → Prop},
  (∀ (x : X), ∃ y, T x y) →
    (∀ {x y : X}, T x y → Radial Q x y) →
      (∀ {k x y u v : X}, ¬Origin Q k → Same Q k x y → T x u → T y v → Same Q k u v) →
        Dilation Q T
```

## `DistinctAxis`

Definition in `NativeStateSymmetryAcross`

```lean
fun {X} Q e => ∀ {x y : X}, Radial Q e x → SameRow Q y x → y = x
```

## `ExchangeAxes`

Definition in `NativePencilOrbitBase`

```lean
fun {X} Q e f =>
  ∃ S,
    Bridge Q Q S ∧
      S e f ∧ S f e ∧ ∀ {k x : X}, NativeIncidencePlane.Corner Q e f k → Radial Q k x → S x x
```

## `Homogeneous`

Definition in `NativeDirectionPlane`

```lean
fun {X} Q e => ∀ (x : X), ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y ∧ ∀ (z : X), S z y → ¬x ≠ z
```

## `LineMotion`

Definition in `NativeTotalPairs`

```lean
fun {X} Q T =>
  (∀ (x : X), ∃ y, T x y) ∧
    (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X), Aligned Q k x ↔ Aligned Q k y
```

## `Origin`

Definition in `NativeRadial`

```lean
fun {X} P x => ∀ (y : X), ¬P x y
```

## `Parallel`

Inductive in `NativeGenerationShiftCore`

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

## `Parallel.mk`

Constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q M : X → X → Prop},
  (∀ (x : X), ∃ y, M x y) →
    (∀ (y : X), ∃ x, M x y) →
      (∀ {k x y u v : X}, ¬Origin Q k → M x u → M y v → (Same Q k x y ↔ Same Q k u v)) →
        Generation.Parallel Q M
```

## `ProbeHit`

Definition in `NativeGenerationProbesCore`

```lean
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
```

## `Radial`

Definition in `NativeRadial`

```lean
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

## `Same`

Definition in `NativeIncidenceGrid`

```lean
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

## `SameProbes`

Definition in `NativeGenerationProbesCore`

```lean
fun {X} Q x y u v => ∀ (D : X → X → Prop), Dilation Q D → (ProbeHit Q D x y ↔ ProbeHit Q D u v)
```

## `SameRow`

Definition in `NativePolarNames`

```lean
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

## `Slide`

Inductive in `NativeGenerationShiftCore`

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

## `Slide.mk`

Constructor in `NativeGenerationShiftCore`

```lean
∀ {X : Type} {Q : X → X → Prop} {k : X} {M : X → X → Prop},
  Generation.Parallel Q M → (∀ {x y : X}, M x y → Same Q k x y) → Slide Q k M
```

## Lean logic

`And`, `And.intro`, `Eq`, `Eq.refl`, `Exists`, `Exists.intro`, `False`, `Iff`, `Iff.intro`, `Ne`, `Not`, `Or`, `Or.inl`, `Or.inr`.

The inventory covers named constants. Lean’s type theory, binders, universe rules, definitional equality and kernel remain the foundation for these checks.
