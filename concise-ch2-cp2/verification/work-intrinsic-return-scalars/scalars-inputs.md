# Comparing the two self-adjoint lines

These are the complete dependencies of [cx_line](ReturnScalarContact.lean#L47). Each input uses an incidence relation and two frame points. The candidate relation T between the lines must preserve and reflect addition and contact on its domain.

Lean printed the types and bodies below. Namespace prefixes are shortened. The [audit](scalars-audit.json) also traces the scalar extensions, arithmetic, comparison of the two solutions and the recording procedure.

## cx_line

`ReturnScalarContact` · definition

```lean
{X Y : Type} → (X → X → Prop) → X → X → (Y → Y → Prop) → Y → Y → (X → Y → Prop) → Prop
fun {X Y} Q e f R E F T => (∀ {x : X} {y : Y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧ (∀
  (x : X), Adjoint Q e f x x → ∃ y, T x y) ∧ (∀ (y : Y), Adjoint R E F y y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧ ∀ {x y : X} {a b : Y}, T x a → T y b → (Q x y ↔ R a b)
```

## Adjoint

`NativePolarTransportBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e f x z => Radial Q e z ∧ ∃ k, Grid Q e f e x k ∧ Same Q k z f
```

## ir_carry

`IntrinsicRowsCarryBase` · definition

```lean
{X Y : Type} → (X → Y → Prop) → (X → X → X → Prop) → (Y → Y → Y → Prop) → Prop
fun {X Y} G K L => ∀ {x y z : X} {u v w : Y}, G x u → G y v → G z w → (K x y z ↔ L u v w)
```

## Corner

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e f d => Same P e e d ∧ Same P f f d
```

## Grid

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b z => Radial P e a ∧ Radial P e b ∧ Same P e a z ∧ ∃ d w, Corner P e f d ∧ Radial
  P d w ∧ Same P e b w ∧ Same P f z w
```

## Plus

`NativePlaneArithmetic` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f a b c => Radial P e c ∧ ∃ z d, Grid P e f a b z ∧ Corner P e f d ∧ Same P d z c
```

## Radial

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} P x y => x = y ∨ ¬∃ z, P x z ∧ P y z
```

## Same

`NativeIncidenceGrid` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
fun {X} P e x y => ∀ (w : X), Radial P e w → (P x w ↔ P y w)
```

## Other declarations

* `And` · inductive in `Init.Prelude`
* `And.intro` · constructor in `Init.Prelude`
* `Eq` · inductive in `Init.Prelude`
* `Eq.refl` · constructor in `Init.Prelude`
* `Exists` · inductive in `Init.Core`
* `Exists.intro` · constructor in `Init.Core`
* `False` · inductive in `Init.Prelude`
* `Iff` · inductive in `Init.Core`
* `Iff.intro` · constructor in `Init.Core`
* `Not` · definition in `Init.Prelude`
* `Or` · inductive in `Init.Prelude`
* `Or.inl` · constructor in `Init.Prelude`
* `Or.inr` · constructor in `Init.Prelude`
