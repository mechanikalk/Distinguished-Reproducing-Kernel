# The 19 original definitions and the seven in use

Each `def` below introduces terminology. A predicate with value in `Prop` describes a test. Writing its definition supplies no proof that any table passes it. In particular, assuming `JointHeight K e f o` required all six conjuncts. Expanding that name changes none of those obligations.

The first section preserves the original Lean declarations as excerpts from the draft. They are not compiled alongside the revised declarations. Six names survive, sometimes with different bodies. The new name is `RowReading`. The equivalence of the projective and paired readings uses `OrbitSource`. There is no claim that the two formulas coincide for arbitrary ternary relations.

* `X` is the point type. `K x y z` says that comparing x and y yields z. `Q` denotes incidence, usually `Links K`.
* `e`, `f` and `o` are candidate marks for the unit, a second direction and the origin. `M` is a relation giving one step.
* `U` and `V` are sets of points expressed as predicates. `F` and `G` are families of such sets. The initial family consists of sets that contain every point.

## Original draft

### 1. `FullRow`

The initial set contains every point. Written out in `RowStages`.

```lean
def FullRow (U : X → Prop) := ∀ x, U x
```

### 2. `RowCut`

A comparison restricts a candidate set and removes at least one point. The witnesses now occur in `Narrow`.

```lean
def RowCut (Q : X → X → Prop) (U V : X → Prop) :=
  ∃ a b, U b ∧ ¬ Q a b ∧ ∀ x, V x ↔ U x ∧ Q a x
```

### 3. `Narrow`

Collect all strict cuts of the current family of sets. Retained with the cut written out.

```lean
def Narrow (Q : X → X → Prop) (F : (X → Prop) → Prop) (V : X → Prop) :=
  ∃ U, F U ∧ RowCut Q U V
```

### 4. `CanNarrow`

At least one strict cut is available. Written as `∃ V, Narrow Q F V`.

```lean
def CanNarrow (Q : X → X → Prop) (F : (X → Prop) → Prop) :=
  ∃ V, Narrow Q F V
```

### 5. `RowStages`

Advance the value by one step while taking all possible strict cuts together. Retained with the initial family and step condition written out.

```lean
def RowStages (Q M : X → X → Prop) (e : X) (F : (X → Prop) → Prop) (t : X) :=
  ∀ R : ((X → Prop) → Prop) → X → Prop, R FullRow e →
    (∀ G a b, R G a → CanNarrow Q G → M a b → R (Narrow Q G) b) → R F t
```

### 6. `AtHeight`

The reading is reached and no further cut is available. The stopping condition appears directly in `HeightTable`.

```lean
def AtHeight (Q M : X → X → Prop) (e t : X) :=
  ∃ F, RowStages Q M e F t ∧ ¬ CanNarrow Q F
```

### 7. `IncidenceHeightThree`

There are three strict stages and no fourth. The geometric argument is in `height_from_corner`, `no_four_rows` and `at_height_iff`. The reader takes no prescribed degree.

```lean
def IncidenceHeightThree (Q : X → X → Prop) :=
  CanNarrow Q FullRow ∧ CanNarrow Q (Narrow Q FullRow) ∧
  CanNarrow Q (Narrow Q (Narrow Q FullRow)) ∧
  ¬ CanNarrow Q (Narrow Q (Narrow Q (Narrow Q FullRow)))
```

### 8. `DifferentNeighbors`

A point has two neighbors whose rows can be distinguished. Written out in the point separation proofs.

```lean
def DifferentNeighbors (Q : X → X → Prop) (x : X) :=
  ∃ a b, Q x a ∧ Q x b ∧ ¬ SameRow Q a b
```

### 9. `HeightFactor`

Form the unit plus the paired comparison on the radial axis. `OrbitSource.height_factor` proves the link to the existing `JointEntry`.

```lean
def HeightFactor (K : X → X → X → Prop) (e x y b : X) :=
  ∃ a, SymmetryPairing K e x y a ∧ Radial (Links K) e b ∧ IntrinsicSum (Links K) e a b
```

### 10. `HeightAt`

Read the value at the last stage using a paired motion and specified marks. `OrbitSource.height_at` derives this description of the shared table.

```lean
def HeightAt (K : X → X → X → Prop) (e o x y z : X) :=
  ∃ b, HeightFactor K e x y b ∧ AtHeight (Links K) (fun u v => SymmetryProduct K e o u b v) e z
```

### 11. `HeightTable`

Collect terminal readings using marks recognized by the table. Retained with a projective reader. `OrbitSource.paired_reading` relates the two readings stage by stage.

```lean
def HeightTable (K : X → X → X → Prop) (x y z : X) :=
  ∃ e o, AtUnit K e ∧ Origin (Links K) o ∧ HeightAt K e o x y z
```

### 12. `HeightEquation`

Use the terminal reading as the stop relation in the path equation. `height_equation_iff` uses `PathEquation` directly with the new table.

```lean
def HeightEquation (K : X → X → X → Prop) (e f o : X) :=
  PathEquation K e f o (HeightAt K e o e e)
```

### 13. `IncidenceAt`

Read the last stage using projective pairing, sum and product. The step computation is shared in `RowReading`.

```lean
def IncidenceAt (Q : X → X → Prop) (e x y z : X) :=
  ∃ b, (∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a b) ∧
    AtHeight Q (fun u v => Projective.times Q e u b v) e z
```

### 14. `IncidenceTable`

Collect the projective readings at the unit. This is now the construction of `HeightTable`.

```lean
def IncidenceTable (K : X → X → X → Prop) (x y z : X) :=
  ∃ e, AtUnit K e ∧ IncidenceAt (Links K) e x y z
```

### 15. `UnitReading`

Read the diagonal value at a given stage. Specialize `RowReading` to `e e e`.

```lean
def UnitReading (K : X → X → X → Prop) (F : (X → Prop) → Prop) (t : X) :=
  ∃ e o h, AtUnit K e ∧ Origin (Links K) o ∧ HeightFactor K e e e h ∧
    RowStages (Links K) (fun u v => SymmetryProduct K e o u h v) e F t
```

### 16. `WithinHeight`

Every observed unit diagonal label is reached at some stage. Retained. It requires evidence on the input table.

```lean
def WithinHeight (K : X → X → X → Prop) :=
  ∀ e z, AtUnit K e → K e e z → ∃ F, UnitReading K F z
```

### 17. `FillsHeight`

No observed unit diagonal label is reached while a further cut is possible. Retained. It requires separate evidence on the input table.

```lean
def FillsHeight (K : X → X → X → Prop) :=
  ∀ e z, AtUnit K e → K e e z → ∀ F, CanNarrow (Links K) F → ¬ UnitReading K F z
```

### 18. `JointHeight`

Collect the frame, axis, rectangle, path and both height conditions. `joint_height_iff` displays the conjunction explicitly.

```lean
def JointHeight (K : X → X → X → Prop) (e f o : X) :=
  ProbeFrame K e f o ∧ DistinctAxis (Links K) e ∧ ¬ Box (Links K) ∧
    PathEquation K e f o (K e e) ∧ WithinHeight K ∧ FillsHeight K
```

### 19. `HeightPartner`

Reverse the second point, then invert the terminal label with a separate zero case. Retained using the shared `HeightTable`.

```lean
def HeightPartner (K : X → X → X → Prop) (x y z : X) :=
  ∃ e o v a, AtUnit K e ∧ Origin (Links K) o ∧ IntrinsicSum (Links K) y v o ∧
    HeightTable K x v a ∧ ((Origin (Links K) a ∧ Origin (Links K) z) ∨ SymmetryInverse K e a z)
```

## Revised declarations

The first four declarations construct the reader. The next two state simultaneous tests on the observed table. The last describes the opposite comparison. The tests can be proved for the output of the construction under the orbit conditions. For an input table, their conjunction is equivalent to exact return under those conditions.

### [`Narrow`](NativeIncidenceHeightRows.lean#L18)

```lean
def Narrow (Q : X → X → Prop) (F : (X → Prop) → Prop) (V : X → Prop) :=
  ∃ U, F U ∧ ∃ a b, U b ∧ ¬ Q a b ∧ ∀ x, V x ↔ U x ∧ Q a x
```

### [`RowStages`](NativeIncidenceHeightRows.lean#L21)

```lean
def RowStages (Q M : X → X → Prop) (e : X) (F : (X → Prop) → Prop) (t : X) :=
  ∀ R : ((X → Prop) → Prop) → X → Prop, R (fun U => ∀ x, U x) e →
    (∀ G a b, R G a → (∃ V, Narrow Q G V) → M a b → R (Narrow Q G) b) → R F t
```

### [`RowReading`](NativeIncidenceHeightReader.lean#L16)

```lean
def RowReading (Q : X → X → Prop) (e x y : X) (F : (X → Prop) → Prop) (z : X) :=
  ∃ b, (∃ a, Projective.pairing Q e x y a ∧ Projective.plus Q e e a b) ∧
    RowStages Q (fun u v => Projective.times Q e u b v) e F z
```

### [`HeightTable`](NativeIncidenceHeightReader.lean#L20)

```lean
def HeightTable (K : X → X → X → Prop) (x y z : X) :=
  ∃ e, AtUnit K e ∧ ∃ F, RowReading (Links K) e x y F z ∧ ¬ ∃ V, Narrow (Links K) F V
```

### [`WithinHeight`](NativeIncidenceHeightTests.lean#L16)

```lean
def WithinHeight (K : X → X → X → Prop) :=
  ∀ e z, AtUnit K e → K e e z → ∃ F, RowReading (Links K) e e e F z
```

### [`FillsHeight`](NativeIncidenceHeightTests.lean#L19)

```lean
def FillsHeight (K : X → X → X → Prop) :=
  ∀ e z, AtUnit K e → K e e z → ∀ F,
    (∃ V, Narrow (Links K) F V) → ¬ RowReading (Links K) e e e F z
```

### [`HeightPartner`](NativeIncidenceHeightDual.lean#L16)

```lean
def HeightPartner (K : X → X → X → Prop) (x y z : X) :=
  ∃ e o v a, AtUnit K e ∧ Origin (Links K) o ∧ IntrinsicSum (Links K) y v o ∧
    HeightTable K x v a ∧ ((Origin (Links K) a ∧ Origin (Links K) z) ∨ SymmetryInverse K e a z)
```
