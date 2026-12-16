# The 19 definitions behind Start

This is the dependency list of the original incidence predicate `Start Q e f o`. It is distinct from the 19 names in the later draft of the [height construction](../work-native-incidence-height/Definitions.md). The names below were extracted from the [Lean replay](replay.json) of `Start`, dropping the constructors and built-in logic. The excerpts use the source files in the user's model copy.

**There are three top-level tests.** The [model proof](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-claude-model/ClaudeStart.lean#L346) proves `WeakSketch`, `Commute` and `ContactUnit` for the same field plane. The first contains ten fields. The fifteen names after these tests supply their vocabulary. Each model proof still depends on `Fld F`.

Here `X` is a point type, `Q` is a binary relation, and `e`, `f`, `o` are the pivot, transverse point and origin. The code excerpts retain the variable and namespace conventions of their source modules.

## 1. [`Start`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetryStart.lean#L27)

The three simultaneous tests for the marked incidence relation.

```lean
def Start (Q : X → X → Prop) (e f o : X) :=
  WeakSketch Q e f o ∧ Commute Q ∧ ContactUnit Q e
```

## 2. [`WeakSketch`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetrySketchCore.lean#L34)

Ten conditions on the same origin, axes and incidence.

```lean
structure WeakSketch (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  unit : ¬ Origin Q e
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  axis : DistinctAxis Q e
  detect : Detects Q e f
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  read : ∀ x, ∃ a, Radial Q e a ∧ Same Q e a x
  move : WeakPivotMoves Q e o
```

## 3. [`Commute`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetryCommute.lean#L15)

Parallel motions fixing an origin commute on incidence rows.

```lean
def Commute (Q : X → X → Prop) :=
  ∀ o, Origin Q o → ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N →
    M o o → N o o → ∀ x a b u v, M x a → N x b → M b u → N a v → SameRow Q u v
```

## 4. [`ContactUnit`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetryInversion.lean#L32)

A turn takes the proposed unit to a point incident with it.

```lean
def ContactUnit (Q : X → X → Prop) (a : X) :=
  ∃ D b, Turn Q D ∧ D a b ∧ Q a b
```

## 5. [`Origin`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-incidence-calculus/NativeRadial.lean#L14)

The point has no incident neighbor.

```lean
def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y
```

## 6. [`CommonNeighbor`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetrySketchCore.lean#L27)

Two points have a common incident neighbor.

```lean
def CommonNeighbor (Q : X → X → Prop) (x y : X) := ∃ t, Q x t ∧ Q y t
```

## 7. [`Radial`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-incidence-calculus/NativeRadial.lean#L11)

The points agree or they have no common neighbor.

```lean
def Radial (P : X → X → Prop) (x y : X) : Prop :=
  x=y ∨ ¬ ∃ z, P x z ∧ P y z
```

## 8. [`SameRow`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-polar-laws/NativePolarNames.lean#L15)

Two points have the same entire incidence row.

```lean
def SameRow (Q : X → X → Prop) (x y : X) := ∀ z, Q x z ↔ Q y z
```

## 9. [`Same`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-incidence-calculus/NativeIncidenceGrid.lean#L13)

Two rows agree when tested along the specified direction.

```lean
def Same (P : X → X → Prop) (e x y : X) : Prop :=
  ∀ w, Radial P e w → (P x w ↔ P y w)
```

## 10. [`Corner`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-incidence-calculus/NativeIncidenceGrid.lean#L16)

A point matches the two designated axis readings.

```lean
def Corner (P : X → X → Prop) (e f d : X) : Prop :=
  Same P e e d ∧ Same P f f d
```

## 11. [`DistinctAxis`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetryAcross.lean#L27)

Each radial point is the only representative of its incidence row.

```lean
def DistinctAxis (Q : X → X → Prop) (e : X) :=
  ∀ {x y}, Radial Q e x → SameRow Q y x → y=x
```

## 12. [`Detects`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-relational-frame/NativeRelationalFrameDetection.lean#L15)

A point invisible on both axis probes is an origin.

```lean
def Detects (Q : X → X → Prop) (e f : X) :=
  ∀ x, (∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) → Origin Q x
```

## 13. [`Bridge`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-profile-comparison/NativeProfileBridge.lean#L16)

A total, onto correspondence preserves and reflects incidence.

```lean
structure Bridge (Q : X → X → Prop) (R : Y → Y → Prop) (G : X → Y → Prop) : Prop where
  left : ∀ x, ∃ y, G x y
  right : ∀ y, ∃ x, G x y
  edge : ∀ {x y p q}, G x p → G y q → (Q x y ↔ R p q)
```

## 14. [`ExchangeAxes`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-pencil-orbits/NativePencilOrbitBase.lean#L31)

A bridge exchanges the axes and fixes the corner directions.

```lean
def ExchangeAxes (Q : X → X → Prop) (e f : X) :=
  ∃ S, Bridge Q Q S ∧ S e f ∧ S f e ∧
    ∀ {k x}, Corner Q e f k → Radial Q k x → S x x
```

## 15. [`Homogeneous`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-direction-recovery/NativeDirectionPlane.lean#L40)

Every point can be moved onto the marked axis, with the displayed double-negation condition on its preimages.

```lean
def Homogeneous (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ S y, Bridge Q Q S ∧ S x y ∧ Radial Q e y ∧ ∀ z, S z y → ¬ x≠z
```

## 16. [`Parallel`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-symmetry-generation/NativeGenerationShiftCore.lean#L15)

A total, onto relation preserves every directional comparison.

```lean
structure Parallel (Q M : X → X → Prop) : Prop where
  total : ∀ x, ∃ y, M x y
  onto : ∀ y, ∃ x, M x y
  compare : ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v →
    (Same Q k x y ↔ Same Q k u v)
```

## 17. [`Slide`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-symmetry-generation/NativeGenerationShiftCore.lean#L21)

A parallel relation also preserves a given directional reading along each move.

```lean
structure Slide (Q : X → X → Prop) (k : X) (M : X → X → Prop) : Prop
    extends Parallel Q M where
  along : ∀ {x y}, M x y → Same Q k x y
```

## 18. [`WeakPivotMoves`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetrySketchCore.lean#L29)

Every nonzero radial target can be reached from the pivot by a parallel relation preserving the indicated absence of common neighbors.

```lean
def WeakPivotMoves (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a →
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧
      ∀ x y, M x y → (¬ CommonNeighbor Q e x ↔ ¬ CommonNeighbor Q a y)
```

## 19. [`Turn`](/Users/socrates/projects/physics/fpl/concise-ch2-cp2-claude/verification/work-native-state-symmetry/NativeStateSymmetryInversion.lean#L27)

A parallel relation fixes an origin, squares to the identity on rows and moves at least one row in the stated negative sense.

```lean
def Turn (Q D : X → X → Prop) :=
  Generation.Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧
  (∀ x y z, D x y → D y z → SameRow Q x z) ∧
  ¬ (∀ x y, D x y → SameRow Q x y)
```
