# Incidence inputs for the local return

Lean follows both types and values from `fc_sentence`. The resulting 41 declarations include core logic. Here are the 28 project definitions. The two marks are bound within the sentence. Long namespaces are shortened. The complete names and dependency types appear in [language-audit.json](language-audit.json).

## fc_sentence

`ReturnFocusBasis` · definition

```lean
{X : Type} → (X → X → Prop) → Prop
fun {X} Q => ∃ e o, fc_basis Q e o
```

## fc_basis

`ReturnFocusBasis` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => (∀ (a b : X), Radial Q e a → Q a b → Q b a) ∧ fc_shift Q e o ∧ fc_axis Q e ∧
  fc_directions Q e o ∧ fc_points Q e o ∧ fc_double Q e
```

## ProbeHit

`NativeGenerationProbesCore` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} Q D x y => ∃ t, D y t ∧ Q x t
```

## Aligned

`NativePencilOrbitBase` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∃ z, Radial Q x z ∧ SameRow Q z y
```

## Chain

`NativeStateSymmetryGroup` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
fun {X} D M x z => ∃ y, D x y ∧ M y z
```

## fc_axis

`ReturnFocusQuiet` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => sx_next Q (sx_quiet Q e) e ∧ ∀ (x : X), sx_next Q (sx_quiet Q e) x → ∀ (a : X),
  Radial Q e a → Radial Q a x
```

## fc_column

`ReturnFocusRead` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} Q e k a x y => ∀ (i j : X), sc_pair Q (fc_trace Q e i) (fc_trace Q e j) → (ProbeHit Q
  (fc_trace Q e i) x k ↔ ProbeHit Q (fc_trace Q e i) y a)
```

## fc_directions

`ReturnFocusDirections` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ f, ∀ (x : X), ∃ y a b, have T := fc_rotation Q e f a b; (∀ (z : X), ∃ v, T z v)
  ∧ (∀ (v : X), ∃ z, T z v) ∧ (∀ {s t u v : X}, T s u → T t v → (Q s t ↔ Q u v)) ∧ T x y ∧ Radial
  Q e y ∧ ∀ (h : X), Radial Q e h → h = o ∨ ∃ i, sc_pair Q (fc_trace Q e h) (fc_trace Q e i) ∧
  fc_trace Q e h e h ∧ rs_edge Q (fc_trace Q e h) (fc_trace Q e i) T
```

## fc_double

`ReturnFocusPoints` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} Q e => ∃ d x y z, sc_pair Q (fc_trace Q e d) (fc_trace Q e d) ∧ fc_trace Q e d x y ∧
  fc_trace Q e d y z ∧ Q z x
```

## fc_link

`ReturnFocusTrace` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e a x y => Aligned Q x y ∧ ∀ (t : X), Q e t → Q x t → ∃ w, Aligned Q t w ∧ Q a w ∧ Q y w
```

## fc_points

`ReturnFocusPoints` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∀ (a h : X), Radial Q e a → Radial Q e h → a = o ∨ h = o ∨ ∃ b k d j, fc_walk Q e
  a b d ∧ fc_walk Q e h k j ∧ (b = e → k = e → rs_edge Q (fc_trace Q e d) (fc_trace Q e d)
  (fc_trace Q e j))
```

## fc_rotation

`ReturnFocusRead` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → X → Prop
fun {X} Q e f a b x y => fc_column Q e e a x y ∧ fc_column Q e f b x y
```

## fc_shift

`ReturnFocusShift` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e o => ∃ f a, (∀ (x : X), ∃ y, AddPoint Q e f e x y) ∧ (∀ (y : X), ∃ x, AddPoint Q e f e
  x y) ∧ (∀ {k x y u v : X}, ¬Origin Q k → AddPoint Q e f e x u → AddPoint Q e f e y v → (Same Q k
  x y ↔ Same Q k u v)) ∧ AddPoint Q e f e a o ∧ Q a e ∧ AddPoint Q e f e o e ∧ (∀ (t : X),
  sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, AddPoint Q e f e u v ∧ Q u t ∧ Q v t) ∧ ∀ (x y : X),
  AddPoint Q e f e x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

## fc_trace

`ReturnFocusTrace` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e a x y => (Origin Q x → Origin Q y) ∧ fc_link Q e a x y ∧ ∀ (u : X), (∃ t, Q e t ∧ Q u
  t) → ∃ v, fc_link Q e a u v ∧ fc_link Q u v x y
```

## fc_walk

`ReturnFocusPoints` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
fun {X} Q e a b d => ∃ z k, sc_pair Q (fc_trace Q e z) (fc_trace Q e k) ∧ sc_pair Q (fc_trace Q e
  d) (fc_trace Q e d) ∧ fc_trace Q e z e z ∧ fc_trace Q e k b z ∧ fc_trace Q e d b a
```

## rs_edge

`ReturnResidualFaithful` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N D => ∃ x y z w, Q x y ∧ Chain M D x z ∧ Chain D N y w ∧ Q z w
```

## sc_pair

`SymmetryCorePair` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q M N => LineMotion Q M ∧ LineMotion Q N ∧ ∀ {x y u v : X}, M x u → N y v → (Q x y ↔ Q u
  v)
```

## sx_next

`SymmetryTrackLayer` · definition

```lean
{X : Type} → (X → X → Prop) → (X → Prop) → X → Prop
fun {X} Q S z => ∃ y, ¬Origin Q y ∧ S y ∧ sx_quiet Q y z
```

## sx_quiet

`SymmetryTrackHidden` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q e x => ∀ (t : X), Radial Q e t → ¬Q x t
```

## LineMotion

`NativeTotalPairs` · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
fun {X} Q T => (∀ (x : X), ∃ y, T x y) ∧ (∀ (y : X), ∃ x, T x y) ∧ ∀ {x y : X}, T x y → ∀ (k : X),
  Aligned Q k x ↔ Aligned Q k y
```

## SameRow

`NativePolarNames` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
fun {X} Q x y => ∀ (z : X), Q x z ↔ Q y z
```

## AddPoint

`NativePlaneAddition` · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
fun {X} P e f x y z => ∃ a b c d u v, Grid P e f a b x ∧ Grid P e f c d y ∧ Plus P e f a c u ∧
  Plus P e f b d v ∧ Grid P e f u v z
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

## Origin

`NativeRadial` · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
fun {X} P x => ∀ (y : X), ¬P x y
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
