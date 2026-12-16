# Contact selection in Lean

The 13 new modules contain 56 theorems and 3 definitions. Every declaration has an empty axiom list. Hypotheses remain visible in the types. The theorems `contact_real` and `contact_exists` supply concrete models.

The [combined inventory](contact-closure.json) covers 15,671 submitted declarations including 11,855 theorem statements. The [kernel replay](contact-audit.json) also generated 252 additional recursors. These are counted separately.

The 42 earlier reports in [the baseline](JointAdjoints.zip) contain 4,982 theorem names outside this replay. Of those, 2,718 had axiom dependencies in the earlier reports. This comparison uses declaration names only.

The index shortens the common namespace prefix and normalizes whitespace. The JSON preserves the original Lean pretty-printed types.

| Module | Theorems | Definitions |
|---|---:|---:|
| [ContactCentre](#contactcentre) | 4 | 0 |
| [ContactCollision](#contactcollision) | 1 | 0 |
| [ContactDegree](#contactdegree) | 2 | 0 |
| [ContactFibre](#contactfibre) | 3 | 0 |
| [ContactIncidence](#contactincidence) | 7 | 1 |
| [ContactLabels](#contactlabels) | 7 | 0 |
| [ContactLeast](#contactleast) | 6 | 1 |
| [ContactMinimum](#contactminimum) | 3 | 1 |
| [ContactOperators](#contactoperators) | 3 | 0 |
| [ContactPhase](#contactphase) | 4 | 0 |
| [ContactSelect](#contactselect) | 2 | 0 |
| [ContactSelectionEntry](#contactselectionentry) | 6 | 0 |
| [ContactThree](#contactthree) | 8 | 0 |

## ContactCentre

### [`contact_unit_factor`](ContactCentre.lean#L33) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b m x u : X}, OrbitPlane.Spine Q e f o →
  OrbitPlane.Polar.Abelian Q e f → OrbitPlane.Polar.Adjoint Q e f a b →
  Concise.NativeIncidencePlane.Times Q e f a b e → Concise.NativeIncidencePlane.Times Q e f a a u →
  SquareValue Q e f x → Concise.NativeIncidencePlane.Times Q e f u x m →
  Concise.NativeIncidencePlane.Plus Q e f e m o → x = e
```

### [`contact_central_radius`](ContactCentre.lean#L52) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a x y z : X} {D : X → X → Prop}, ReturnsAt K e f o →
  CentralMotion K D → D e a → D x y → D y z → Links K z x → Projective.pairing (Links K) e x x e ∧ ∃
  b, Cycle.OrthogonalOutputs K a b
```

### [`contact_central`](ContactCentre.lean#L75) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → ((∃ D x y z, CentralMotion K D
  ∧ D x y ∧ D y z ∧ Links K z x) ↔ Ordered.ordered_cycle K)
```

### [`contact_central_action`](ContactCentre.lean#L92) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y z : X} {D : X → X → Prop} (r : ReturnsAt K e f o),
  CentralMotion K D → D x y → D y z → Links K z x → ∃ A, Ordered.ordered_phase (ReturnsAt.spine r) A
  ∧ Ordered.ordered_products (ReturnsAt.spine r) (Ordered.ordered_scale (ReturnsAt.spine r) A) ∧ (∀
  (u v : X), D u v → Ordered.ordered_geometry_action (ReturnsAt.spine r) A u v) ∧ ∀ (u v w s t : X),
  D u v → D v w → D w s → D s t → Concise.NativeIncidenceDiagram.LocalBook.SameRow (Links K) u t
```


## ContactCollision

### [`contact_collision_of_history`](ContactCollision.lean#L30) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → ScriptSign.script_sign_history
  K → ∃ x, Concise.NativeIncidencePlane.Radial (Links K) e x ∧ K x e e ∧ ¬OrbitPlane.Polar.Adjoint
  (Links K) e f x x
```


## ContactDegree

### [`contact_degree_column`](ContactDegree.lean#L29) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o d h j x u t : X}, DiagonalClosed Q K e
  f o → Concise.NativeIncidencePlane.Plus Q e f e e h → K e e d → SuccessorPoint Q e j →
  Projective.exponent Q e h j d → Concise.NativeIncidencePlane.Plus Q e f e x u →
  Projective.exponent Q e u j t → K x e t
```

### [`contact_degree`](ContactDegree.lean#L44) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, DiagonalClosed (Links K) K e f o →
  Joint.joint_bound K e f o → (∃ x, Concise.NativeIncidencePlane.Radial (Links K) e x ∧ (∀ (z : X),
  K x e z → z = e) ∧ ¬OrbitPlane.Polar.Adjoint (Links K) e f x x) → ReturnsAt K e f o
```


## ContactFibre

### [`contact_moved`](ContactFibre.lean#L29) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Radial (Links K) e x → x ≠ o → K x e e → ¬OrbitPlane.Polar.Adjoint
  (Links K) e f x x
```

### [`contact_conjugate`](ContactFibre.lean#L42) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Radial (Links K) e x → x ≠ o → K x e e → ∃ y,
  Concise.NativeIncidencePlane.Radial (Links K) e y ∧ y ≠ o ∧ x ≠ y ∧ K y e e ∧
  OrbitPlane.Polar.Adjoint (Links K) e f x y
```

### [`contact_fibre_return`](ContactFibre.lean#L59) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, DiagonalClosed (Links K) K e f o →
  Joint.joint_bound K e f o → (∃ x y, Concise.NativeIncidencePlane.Radial (Links K) e x ∧
  Concise.NativeIncidencePlane.Radial (Links K) e y ∧ x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ (∀ (z : X), K x e z →
  z = e) ∧ ∀ (z : X), K y e z → z = e) → ReturnsAt K e f o
```


## ContactIncidence

### [`contact_repeat`](ContactIncidence.lean#L34) · definition

```lean
{X : Type} → (X → X → Prop) → Prop
```

### [`contact_transfer`](ContactIncidence.lean#L38) · theorem

```lean
∀ {X : Type} {Q P : X → X → Prop}, Seed.Equivalent Q P → Joint.contact_repeat Q →
  Joint.contact_repeat P
```

### [`contact_square`](ContactIncidence.lean#L44) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z w t : X} {T : X → X → Prop}, OrbitPlane.Spine Q e f o →
  Concise.NativeIncidencePlane.Radial Q e a → Q a t → Dilation Q T → T e z → T z w → Q w t →
  Concise.NativeIncidencePlane.Times Q e f z z a
```

### [`contact_repeat_roots`](ContactIncidence.lean#L53) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → Joint.contact_repeat (Links K)
  → ScriptSign.script_sign_history K
```

### [`contact_scale_row`](ContactIncidence.lean#L69) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y w : X}, OrbitPlane.Spine Q e f o → ProjectiveScale Q e
  a x y → ProjectiveScale Q e a x w → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y w
```

### [`contact_global`](ContactIncidence.lean#L79) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop}, ReturnsAt K e
  f o → ScriptSign.script_sign_history K → Seed.Equivalent Q (Links K) → Dilation Q D → ∃ T,
  Dilation Q T ∧ ∀ (x y z w : X), D x y → T x z → T z w →
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y w
```

### [`contact_incidence`](ContactIncidence.lean#L95) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → (Joint.contact_repeat Q ↔ ScriptSign.script_sign_history K)
```

### [`contact_local_global`](ContactIncidence.lean#L104) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → (Joint.contact_repeat Q ↔ ∀ (D : X → X
  → Prop), Dilation Q D → ∃ T, Dilation Q T ∧ ∀ (x y z w : X), D x y → T x z → T z w →
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y w)
```


## ContactLabels

### [`contact_label_column`](ContactLabels.lean#L30) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → ∀ (d : X), LabelUse K d ↔ ∃ x,
  Concise.NativeIncidencePlane.Radial (Links K) e x ∧ K x e d
```

### [`contact_label_cube`](ContactLabels.lean#L44) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a d : X}, ReturnsAt K e f o → Seed.Cube (Links K) e a d →
  LabelUse K d
```

### [`contact_label_divide`](ContactLabels.lean#L54) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a d z : X}, OrbitPlane.Spine Q e f o →
  OrbitPlane.Polar.Abelian Q e f → ¬Concise.NativeIncidencePlane.Origin Q a → Seed.Cube Q e a d →
  Concise.NativeIncidencePlane.Times Q e f z z d → ∃ b, Concise.NativeIncidencePlane.Times Q e f b b
  a ∧ Seed.Cube Q e b z
```

### [`contact_label_square`](ContactLabels.lean#L70) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d z : X} {M N : X → X → Prop}, ReturnsAt K e f o →
  LinkedPair K M N → M e z → M z d → Concise.NativeIncidencePlane.Times (Links K) e f z z d
```

### [`contact_label_intermediate`](ContactLabels.lean#L81) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o d z : X} {M N : X → X → Prop}, ReturnsAt K e f o →
  LabelUse K d → LinkedPair K M N → M e z → M z d → ∃ x, Concise.NativeIncidencePlane.Radial (Links
  K) e x ∧ K x e z
```

### [`contact_labels`](ContactLabels.lean#L94) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (ScriptSign.script_sign_history
  K ↔ ∀ (d : X), LabelUse K d → ¬Concise.NativeIncidencePlane.Origin (Links K) d → ∃ M N z,
  LinkedPair K M N ∧ M e z ∧ M z d)
```

### [`contact_label_unmarked`](ContactLabels.lean#L122) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (ScriptSign.script_sign_history
  K ↔ ∃ u b, ConstantRow K u b ∧ ∀ (x d : X), K x b d → d = u ∨ ∃ M N z y, LinkedPair K M N ∧ M b z
  ∧ M z d ∧ K y b z)
```


## ContactLeast

### [`contact_least`](ContactLeast.lean#L31) · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → X → X → Prop
```

### [`contact_least_of_history`](ContactLeast.lean#L35) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  ScriptSign.script_sign_history K → Seed.Equivalent Q (Links K) → Joint.contact_least Q K e f o
```

### [`contact_unique`](ContactLeast.lean#L39) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X} {L : X → X → X → Prop},
  Joint.contact_least Q K e f o → Joint.contact_least Q L e f o → Seed.Agree K L
```

### [`contact_construct`](ContactLeast.lean#L55) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → Joint.contact_repeat Q → have A :=
  Seed.Dual Q e true; OrbitPlane.Polar.Partners A (Seed.Dual Q e false) e f o ∧ Seed.Equivalent Q
  (Links A) ∧ ReturnsAt A e f o ∧ ScriptSign.script_sign_history A ∧ Joint.contact_least Q A e f o ∧
  ∀ (L : X → X → X → Prop), Joint.contact_least Q L e f o → Seed.Agree L A
```

### [`contact_characterization`](ContactLeast.lean#L66) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o ∧ ScriptSign.script_sign_history
  K ↔ Joint.contact_repeat (Links K) ∧ Joint.contact_least (Links K) K e f o
```

### [`contact_source`](ContactLeast.lean#L82) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, OrbitSource K e f o → (Joint.contact_repeat (Links
  K) ↔ ScriptSign.script_sign_history K)
```

### [`contact_preserves`](ContactLeast.lean#L88) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, OrbitSource K e f o → Joint.contact_repeat (Links
  K) → have Q := Links K; have A := Seed.Dual Q e true; Joint.contact_least Q A e f o ∧ (Seed.Agree
  K A ↔ ReturnsAt K e f o) ∧ (∀ (D : X → X → Prop), (OrbitPlane.Transport K D ↔ OrbitPlane.Transport
  A D) ∧ (Coupled K D ↔ Coupled A D)) ∧ (∀ (M N : X → X → Prop), LinkedPair K M N ↔ LinkedPair A M
  N) ∧ ScriptSign.script_sign_history K ∧ ScriptSign.script_sign_history A
```


## ContactMinimum

### [`contact_candidate`](ContactMinimum.lean#L31) · definition

```lean
{X : Type} → (X → X → Prop) → (X → X → X → Prop) → X → X → X → Prop
```

### [`contact_lower`](ContactMinimum.lean#L38) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a d h u : X}, Joint.contact_candidate
  Q K e f o → Concise.NativeIncidencePlane.Plus Q e f e e h → Concise.NativeIncidencePlane.Times Q e
  f h h a → Concise.NativeIncidencePlane.Times Q e f a h u → K e e d → NormBelow Q e f u d
```

### [`contact_candidate_of_history`](ContactMinimum.lean#L77) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  ScriptSign.script_sign_history K → Seed.Equivalent Q (Links K) → Joint.contact_candidate Q K e f o
```

### [`contact_minimum`](ContactMinimum.lean#L93) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o d t : X} {L : X → X → X → Prop},
  ReturnsAt K e f o → Seed.Equivalent Q (Links K) → Joint.contact_candidate Q L e f o → K e e d → L
  e e t → NormBelow Q e f d t
```


## ContactOperators

### [`contact_operators`](ContactOperators.lean#L45) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x w : X} {T : X → X → Prop} (r : ReturnsAt K e f o) (g :
  Dilation (Links K) T) (ex : T e x), T x w → Links K w e → have p := ReturnsAt.spine r; have a :=
  PolarCode.polar_code_of x (g.ray ex); Ordered.ordered_phase p a ∧ Ordered.ordered_products p
  (Ordered.ordered_scale p a) ∧ ∀ (v : PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), have u := Ordered.ordered_scale p a v; have B :=
  Ordered.ordered_boost p v; have C := Ordered.ordered_compact p u; (∀ (y z :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), Joint.joint_read p false y (B y) z (B z) ∧
  Joint.joint_read p true y (C y) z (C z)) ∧ (∀ (y : PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e),
  Ordered.ordered_eq3 (C y) (Ordered.ordered_act p a (B y))) ∧ (¬Ordered.ordered_eq2 v
  (PolarCode.polar_code_zero p, PolarCode.polar_code_zero p) → ∀ (s : PolarCode.polar_code_carrier
  (Links K) e), have t := (s, v); PolarCode.polar_code_eq (Ordered.ordered_h p u v)
  (PolarCode.polar_code_neg p (Ordered.ordered_h p v u)) ∧ Ordered.ordered_eq2 (C (C t)).snd
  (Ordered.ordered_act p (PolarCode.polar_code_neg p (PolarCode.polar_code_one (Links K) e)) (B (B
  t))).snd)
```

### [`contact_thermal`](ContactOperators.lean#L72) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → (Joint.contact_repeat Q ↔ (∃ T x w, Dilation Q T ∧ T e x ∧ T x w ∧ Q
  w e) ∧ ∀ (y : X) (N : Nat), ∃ k, N ≤ k ∧ ∃ w, Temperature.Response K e f y (2 ^ (k + 1) + 1) (2 ^
  (k + 1)) w)
```

### [`contact_operators_of_repeat`](ContactOperators.lean#L80) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → Joint.contact_repeat (Links K)
  → ∃ T x w, Dilation (Links K) T ∧ T e x ∧ T x w ∧ Links K w e
```


## ContactPhase

### [`contact_phase_read`](ContactPhase.lean#L33) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x w : X} {T : X → X → Prop}, ReturnsAt K e f o → Dilation
  (Links K) T → T e x → T x w → Links K w e → ∃ y, Cycle.OrthogonalOutputs K x y
```

### [`contact_phase_write`](ContactPhase.lean#L47) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x y : X}, ReturnsAt K e f o → Cycle.OrthogonalOutputs K x
  y → ∃ T w, Dilation (Links K) T ∧ T e x ∧ T x w ∧ Links K w e
```

### [`contact_phase`](ContactPhase.lean#L60) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → ((∃ T x w, Dilation Q T ∧ T e x ∧ T x w ∧ Q w e) ↔
  Ordered.ordered_cycle K)
```

### [`contact_antipode`](ContactPhase.lean#L70) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q e → ∃ D
  m, Dilation Q D ∧ D e m ∧ Q m e
```


## ContactSelect

### [`contact_history`](ContactSelect.lean#L31) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o x : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Radial (Links K) e x → ¬OrbitPlane.Polar.Adjoint (Links K) e f x x →
  Positive.positive_ladder K e → ScriptSign.script_sign_history K
```

### [`contact_select`](ContactSelect.lean#L49) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o ∧ ScriptSign.script_sign_history
  K ↔ DiagonalClosed (Links K) K e f o ∧ Joint.joint_bound K e f o ∧ (∃ x,
  Concise.NativeIncidencePlane.Radial (Links K) e x ∧ (∀ (z : X), K x e z → z = e) ∧
  ¬Generation.SameProbes (Links K) e x x e) ∧ Positive.positive_ladder K e
```


## ContactSelectionEntry

### [`contact_capped`](ContactSelectionEntry.lean#L29) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o ∧ ScriptSign.script_sign_history
  K ↔ Joint.contact_candidate (Links K) K e f o ∧ Joint.joint_bound K e f o ∧
  Positive.positive_ladder K e
```

### [`contact_register`](ContactSelectionEntry.lean#L41) · theorem

```lean
∀ (P : Prop), P → ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K → ∀ (n : Nat),
  Joint.fold_record K n P
```

### [`contact_record`](ContactSelectionEntry.lean#L47) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X} (n : Nat), ReturnsAt K e f o ∧
  ScriptSign.script_sign_history K ↔ Joint.fold_record K n (Joint.contact_repeat (Links K)) ∧
  Joint.fold_record K n (Joint.contact_least (Links K) K e f o)
```

### [`contact_fold`](ContactSelectionEntry.lean#L60) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → Joint.contact_repeat Q → have A :=
  Seed.Dual Q e true; ∀ (n : Nat), Joint.fold_record A n (Start Q e f o) ∧ Joint.fold_record A n
  (Joint.contact_repeat Q) ∧ Joint.fold_record A n (Joint.contact_least Q A e f o) ∧
  Joint.fold_record A n (∀ (m : Nat) (P : Prop), Joint.fold_record A m P ↔ P)
```

### [`contact_real`](ContactSelectionEntry.lean#L70) · theorem

```lean
∃ X K e f o, ReturnsAt K e f o ∧ WholeComparison K ∧ Range.Unique K ∧ History.Continues K e f o ∧
  Start (Links K) e f o ∧ (∃ D m, Dilation (Links K) D ∧ D e m ∧ Links K m e) ∧ (¬∃ T x w, Dilation
  (Links K) T ∧ T e x ∧ T x w ∧ Links K w e) ∧ ¬Joint.contact_repeat (Links K)
```

### [`contact_exists`](ContactSelectionEntry.lean#L86) · theorem

```lean
∃ X K e f o, Start (Links K) e f o ∧ Joint.contact_repeat (Links K) ∧ Joint.contact_least (Links K)
  K e f o ∧ WholeComparison K ∧ ¬Repeat.Law K e f o ∧ ∀ (n : Nat), Joint.fold_record K n
  (Joint.contact_repeat (Links K)) ∧ Joint.fold_record K n (Joint.contact_least (Links K) K e f o)
```


## ContactThree

### [`contact_three_sum`](ContactThree.lean#L32) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}, OrbitPlane.Spine Q e f o → OrbitPlane.Polar.Abelian Q
  e f → Concise.NativeIncidencePlane.Radial Q e u → u ≠ e → Seed.Cube Q e u e → ∃ i l,
  Concise.NativeIncidencePlane.Times Q e f u u i ∧ Concise.NativeIncidencePlane.Plus Q e f i u l ∧
  Concise.NativeIncidencePlane.Plus Q e f l e o
```

### [`contact_three_cube`](ContactThree.lean#L52) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o u : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q e → (∃
  i l, Concise.NativeIncidencePlane.Times Q e f u u i ∧ Concise.NativeIncidencePlane.Plus Q e f i u
  l ∧ Concise.NativeIncidencePlane.Plus Q e f l e o) → u ≠ e ∧ Seed.Cube Q e u e
```

### [`contact_three_discriminant`](ContactThree.lean#L75) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o d h k u t : X}, OrbitPlane.Spine Q e f o →
  OrbitPlane.Polar.Abelian Q e f → Concise.NativeIncidencePlane.Plus Q e f e e h →
  Concise.NativeIncidencePlane.Plus Q e f e h t → Concise.NativeIncidencePlane.Times Q e f h u d →
  Concise.NativeIncidencePlane.Plus Q e f e d k → ((∃ i l, Concise.NativeIncidencePlane.Times Q e f
  u u i ∧ Concise.NativeIncidencePlane.Plus Q e f i u l ∧ Concise.NativeIncidencePlane.Plus Q e f l
  e o) ↔ ∃ n, Concise.NativeIncidencePlane.Times Q e f k k n ∧ Concise.NativeIncidencePlane.Plus Q e
  f n t o)
```

### [`contact_three_root_iff`](ContactThree.lean#L116) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o h t : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Plus (Links K) e f e e h → Concise.NativeIncidencePlane.Plus (Links
  K) e f e h t → ((∃ x, Concise.NativeIncidencePlane.Radial (Links K) e x ∧ K x e e ∧
  ¬OrbitPlane.Polar.Adjoint (Links K) e f x x) ↔ ∃ k n, Concise.NativeIncidencePlane.Times (Links K)
  e f k k n ∧ Concise.NativeIncidencePlane.Plus (Links K) e f n t o)
```

### [`contact_three_skew`](ContactThree.lean#L153) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a h k t : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q
  e → OrbitPlane.Polar.Abelian Q e f → Concise.NativeIncidencePlane.Plus Q e f e e h →
  Concise.NativeIncidencePlane.Plus Q e f e h t → Concise.NativeIncidencePlane.Times Q e f k k a →
  Concise.NativeIncidencePlane.Plus Q e f a t o → ¬Concise.NativeIncidencePlane.Origin Q k ∧ ∃ j,
  OrbitPlane.Polar.Adjoint Q e f k j ∧ Concise.NativeIncidencePlane.Plus Q e f k j o ∧
  Concise.NativeIncidencePlane.Times Q e f k j t
```

### [`contact_three_fixed_iff`](ContactThree.lean#L179) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o h t : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Plus (Links K) e f e e h → Concise.NativeIncidencePlane.Plus (Links
  K) e f e h t → (∃ x, Concise.NativeIncidencePlane.Radial (Links K) e x ∧ K x e e ∧
  ¬OrbitPlane.Polar.Adjoint (Links K) e f x x) → (Ordered.ordered_cycle K ↔ ∃ b,
  OrbitPlane.Polar.Adjoint (Links K) e f b b ∧ Concise.NativeIncidencePlane.Times (Links K) e f b b
  t)
```

### [`contact_three_normalize`](ContactThree.lean#L196) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o b h t : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Plus (Links K) e f e e h → Concise.NativeIncidencePlane.Plus (Links
  K) e f e h t → OrbitPlane.Polar.Adjoint (Links K) e f b b → Concise.NativeIncidencePlane.Times
  (Links K) e f b b t → ((∃ x, Concise.NativeIncidencePlane.Radial (Links K) e x ∧ K x e e ∧
  ¬OrbitPlane.Polar.Adjoint (Links K) e f x x) ↔ Ordered.ordered_cycle K)
```

### [`contact_three_iff`](ContactThree.lean#L216) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o h y w : X}, ReturnsAt K e f o →
  Concise.NativeIncidencePlane.Plus (Links K) e f e e h → Projective.pairing (Links K) e y y h →
  Temperature.Response K e f y 3 2 w → ((∃ x, Concise.NativeIncidencePlane.Radial (Links K) e x ∧ K
  x e e ∧ ¬OrbitPlane.Polar.Adjoint (Links K) e f x x) ↔ Ordered.ordered_cycle K)
```
