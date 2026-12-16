# Recovering a normalized frame from paired motions

The 10 new modules contain 47 theorems and 3 definitions. Every declaration has an empty axiom list. Each theorem retains the hypotheses shown in its type. Recording a proof at every finite depth still uses the stated whole comparison condition.

The [combined inventory](paired-closure.json) covers 18,932 submitted declarations including 14,036 theorem statements. The [kernel replay](paired-audit.json) also generated 257 additional recursors. These are counted separately.

The 42 earlier reports in [the historical comparison](JointAdjoints.zip) contain 3,074 theorem names outside this replay. Of those, 2,718 had axiom dependencies in the earlier reports. This audit adds 1,905 earlier theorems. For 48 discrepancies in printing, Lean checked the original types against the current proof terms. The archived and current statements are in [the historical inventory](candidates.json).

The inherited types come from [the pinned signed archive](SignedDiagonal.zip). The index shortens the common namespace prefix and normalizes whitespace. The JSON preserves the original Lean pretty-printed types.

| Module | Theorems | Definitions |
|---|---:|---:|
| [PairedRecoverBack](#pairedrecoverback) | 3 | 0 |
| [PairedRecoverBuild](#pairedrecoverbuild) | 4 | 1 |
| [PairedRecoverCentre](#pairedrecovercentre) | 5 | 0 |
| [PairedRecoverContact](#pairedrecovercontact) | 5 | 0 |
| [PairedRecoverEntry](#pairedrecoverentry) | 7 | 0 |
| [PairedRecoverHeat](#pairedrecoverheat) | 3 | 0 |
| [PairedRecoverNormalize](#pairedrecovernormalize) | 5 | 0 |
| [PairedRecoverPivot](#pairedrecoverpivot) | 7 | 2 |
| [PairedRecoverSplit](#pairedrecoversplit) | 2 | 0 |
| [PairedRecoverTrial](#pairedrecovertrial) | 6 | 0 |

## PairedRecoverBack

### [`prb_aligned`](PairedRecoverBack.lean#L32) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o a x : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → ScriptSign.script_sign_history K →
  ¬Concise.NativeIncidencePlane.Origin Q x → OrbitPlane.Aligned Q x a →
  ¬Concise.NativeIncidencePlane.Origin Q a → ∃ M N z, LineMotion Q M ∧ LineMotion Q N ∧ (∀ {x y u v
  : X}, M x u → N y v → Generation.SameProbes Q x y u v) ∧ M x z ∧ M z a
```

### [`prb_all`](PairedRecoverBack.lean#L46) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → ScriptSign.script_sign_history K → ∀ (x a : X),
  ¬Concise.NativeIncidencePlane.Origin Q x → Concise.NativeIncidencePlane.Radial Q x a →
  ¬Concise.NativeIncidencePlane.Origin Q a → ∃ M N z, LineMotion Q M ∧ LineMotion Q N ∧ (∀ {x y u v
  : X}, M x u → N y v → Generation.SameProbes Q x y u v) ∧ M x z ∧ M z a
```

### [`prb_back`](PairedRecoverBack.lean#L54) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → ScriptSign.script_sign_history K → ∀ (a : X),
  Concise.NativeIncidencePlane.Radial Q e a → ¬Concise.NativeIncidencePlane.Origin Q a → ∃ M N z,
  LineMotion Q M ∧ LineMotion Q N ∧ (∀ {x y u v : X}, M x u → N y v → Generation.SameProbes Q x y u
  v) ∧ M e z ∧ M z a
```


## PairedRecoverBuild

### [`pr_basis`](PairedRecoverBuild.lean#L34) · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [`pr_frame`](PairedRecoverBuild.lean#L40) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Joint.pr_basis Q e f o → WeakSketch Q e f o ∧ Commute Q
  ∧ Joint.contact_repeat Q ∧ ∃ b c, Concise.NativeIncidencePlane.Radial Q e b ∧ Start Q b c o ∧
  Joint.sd_probe_repeat Q b
```

### [`pr_necessary`](PairedRecoverBuild.lean#L48) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Start Q e f o → Joint.contact_repeat Q → Joint.pr_basis
  Q e f o
```

### [`pr_build`](PairedRecoverBuild.lean#L60) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Joint.pr_basis Q e f o → ∃ b c, have K := Seed.Dual Q b
  true; have L := Seed.Dual Q b false; Concise.NativeIncidencePlane.Radial Q e b ∧ Start Q b c o ∧
  OrbitPlane.Polar.Partners K L b c o ∧ Seed.Equivalent Q (Links K) ∧ ReturnsAt K b c o ∧
  ScriptSign.script_sign_history K ∧ Joint.sd_reproduce K L ∧ Joint.contact_least Q K b c o ∧ (∀ (A
  : X → X → X → Prop), Joint.contact_least Q A b c o → Seed.Agree A K) ∧ (∀ (x : X),
  ¬Concise.NativeIncidencePlane.Origin Q x → Joint.pr_repeat Q x) ∧ ∀ (x : X), ¬Q x x
```

### [`pr_iff`](PairedRecoverBuild.lean#L74) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop}, (∃ e f o, Joint.pr_basis Q e f o) ↔ ∃ K e f o, ReturnsAt K e f o ∧
  Seed.Equivalent Q (Links K) ∧ ScriptSign.script_sign_history K
```


## PairedRecoverCentre

### [`pr_column`](PairedRecoverCentre.lean#L34) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y v : X}, OrbitPlane.Spine Q e f o → Projective.pairing Q
  e e v k → Concise.NativeIncidencePlane.Times Q e f x k y → Projective.pairing Q e x v y
```

### [`pr_central`](PairedRecoverCentre.lean#L48) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a v : X} {M : X → X → Prop}, OrbitPlane.Spine Q e f o →
  Generation.Parallel Q M → M o o → M e a → (∀ {x y : X}, M x y → Generation.SameProbes Q x e y v) →
  ScalarCentre Q e f a
```

### [`pr_axis_center`](PairedRecoverCentre.lean#L70) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  Concise.NativeIncidencePlane.Radial Q e a → ¬Concise.NativeIncidencePlane.Origin Q a →
  ScalarCentre Q e f a ∧ ∃ z, Concise.NativeIncidencePlane.Times Q e f z z a
```

### [`pr_arithmetic`](PairedRecoverCentre.lean#L86) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  OrbitPlane.Polar.Abelian Q e f ∧ ∀ (a : X), Concise.NativeIncidencePlane.Radial Q e a → ∃ z,
  Concise.NativeIncidencePlane.Times Q e f z z a
```

### [`pr_commute`](PairedRecoverCentre.lean#L102) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  Commute Q
```


## PairedRecoverContact

### [`prc_edge_fixed`](PairedRecoverContact.lean#L33) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → (∃ x y, Q x y) → ∃ s, Q e s
  ∧ OrbitPlane.Polar.Adjoint Q e f s s
```

### [`prc_contact_axis`](PairedRecoverContact.lean#L48) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → OrbitPlane.Polar.Abelian Q e
  f → (∀ (a : X), Concise.NativeIncidencePlane.Radial Q e a → ∃ z,
  Concise.NativeIncidencePlane.Times Q e f z z a) → (∃ x y, Q x y) → (∀ (x : X),
  Concise.NativeIncidencePlane.Radial Q e x → ¬Q x x) → ∃ b, Concise.NativeIncidencePlane.Radial Q e
  b ∧ ContactUnit Q b
```

### [`prc_contact`](PairedRecoverContact.lean#L65) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → OrbitPlane.Polar.Abelian Q e
  f → (∀ (a : X), Concise.NativeIncidencePlane.Radial Q e a → ∃ z,
  Concise.NativeIncidencePlane.Times Q e f z z a) → (∃ x y, Q x y) → (∀ (x : X), ¬Q x x) → ∃ b,
  ContactUnit Q b
```

### [`prc_free`](PairedRecoverContact.lean#L72) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q e →
  OrbitPlane.Polar.Abelian Q e f → ∀ (x : X), ¬Q x x
```

### [`prc_edge`](PairedRecoverContact.lean#L79) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Generation.Anchor Q e → ∃ x
  y, Q x y
```


## PairedRecoverEntry

### [`pr_trial_outputs`](PairedRecoverEntry.lean#L32) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o z : X}, ReturnsAt K e f o → ((∃ a, Joint.pr_trial (Links
  K) e z a ∧ Links K e a) ↔ ∃ k, Cycle.OrthogonalOutputs K z k)
```

### [`pr_two_intermediates`](PairedRecoverEntry.lean#L55) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a z : X}, ReturnsAt K e f o → Joint.pr_trial (Links K) e
  z a → Links K e a → ∃ k, z ≠ k ∧ OrbitPlane.Polar.Adjoint (Links K) e f z k ∧
  Concise.NativeIncidencePlane.Plus (Links K) e f z k o ∧ ∀ (x : X), (∃ d, Joint.pr_trial (Links K)
  e x d ∧ Links K e d) ↔ x = z ∨ x = k
```

### [`pr_trial_operators`](PairedRecoverEntry.lean#L66) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o a z : X} (r : ReturnsAt K e f o), Joint.pr_trial (Links
  K) e z a → Links K e a → have p := ReturnsAt.spine r; ∃ i, i.val z ∧ Ordered.ordered_phase p i ∧
  Ordered.ordered_products p (Ordered.ordered_scale p i) ∧ ∀ (v : PolarCode.polar_code_carrier
  (Links K) e × PolarCode.polar_code_carrier (Links K) e), have B := Ordered.ordered_boost p v; have
  C := Ordered.ordered_compact p (Ordered.ordered_scale p i v); (∀ (x y :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), Joint.joint_read p false x (B x) y (B y)) ∧ (∀ (x y :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), Joint.joint_read p true x (C x) y (C y)) ∧ (∀ (x :
  PolarCode.polar_code_carrier (Links K) e × PolarCode.polar_code_carrier (Links K) e ×
  PolarCode.polar_code_carrier (Links K) e), Ordered.ordered_eq3 (C x) (Ordered.ordered_act p i (B
  x))) ∧ (¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero p, PolarCode.polar_code_zero p) →
  Joint.joint_trace p (fun x y => y = B x) fun x y => y = C x)
```

### [`pr_operators`](PairedRecoverEntry.lean#L90) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Joint.pr_basis Q e f o → ∃ b c, have K := Seed.Dual Q b
  true; have L := Seed.Dual Q b false; let A := PolarCode.polar_code_carrier (Links K) b; let Y := A
  × A × A; OrbitPlane.Polar.Partners K L b c o ∧ Seed.Equivalent Q (Links K) ∧ ∃ r, have p :=
  ReturnsAt.spine r; ∃ B C v i, (∀ (x : Y), ∃ y, B x y) ∧ (∀ (x : Y), ∃ y, C x y) ∧
  Joint.sd_axis_checks p false B ∧ Joint.sd_axis_checks p true C ∧ Joint.joint_trace p B C ∧ (∀ (x a
  y t : Y), B x a → B y t → Joint.joint_read p false x a y t) ∧ (∀ (x a y t : Y), C x a → C y t →
  Joint.joint_read p true x a y t) ∧ ¬Ordered.ordered_eq2 v (PolarCode.polar_code_zero p,
  PolarCode.polar_code_zero p) ∧ Ordered.ordered_phase p i ∧ (∀ (x y : Y), B x y →
  Ordered.ordered_eq3 y (Ordered.ordered_boost p v x)) ∧ (∀ (x y : Y), C x y → Ordered.ordered_eq3 y
  (Ordered.ordered_act p i (Ordered.ordered_boost p v x))) ∧ Ordered.ordered_products p
  (Ordered.ordered_scale p i)
```

### [`pr_record`](PairedRecoverEntry.lean#L112) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, Joint.pr_basis Q e f o → ∃ b c, have K := Seed.Dual Q b
  true; ReturnsAt K b c o ∧ Seed.Equivalent Q (Links K) ∧ ∀ (n : Nat), have R := Joint.fold_record K
  n; R (Joint.pr_basis Q e f o) ∧ R (Joint.pr_basis Q b c o) ∧ R (WeakPivotMoves Q e o) ∧ R (Commute
  Q) ∧ R (ContactUnit Q b) ∧ R (Start Q b c o) ∧ R (ScriptSign.script_sign_history K) ∧ R (∀ (m :
  Nat) (P : Prop), Joint.fold_record K m P ↔ P)
```

### [`pr_returned`](PairedRecoverEntry.lean#L130) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (Joint.pr_repeat (Links K) e ↔
  ScriptSign.script_sign_history K)
```

### [`pr_exists`](PairedRecoverEntry.lean#L135) · theorem

```lean
∃ X Q e f o, Joint.pr_basis Q e f o ∧ Start Q e f o ∧ (∀ (x : X),
  ¬Concise.NativeIncidencePlane.Origin Q x → Joint.pr_repeat Q x) ∧ ∀ (n : Nat), Joint.fold_record
  (Seed.Dual Q e true) n (Joint.pr_basis Q e f o)
```


## PairedRecoverHeat

### [`pr_heat_cycle`](PairedRecoverHeat.lean#L33) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o c i j l x w : X}, ReturnsAt K e f o →
  OrbitPlane.Polar.Adjoint (Links K) e f i j → Concise.NativeIncidencePlane.Plus (Links K) e f i j o
  → Concise.NativeIncidencePlane.Times (Links K) e f i j c → Projective.pairing (Links K) e x x l →
  Concise.NativeIncidencePlane.Plus (Links K) e f e l c → ∀ {n m : Nat}, Temperature.Response K e f
  x (n + n + 1) (m + m) w → Ordered.ordered_cycle K
```

### [`pr_heat_sample`](PairedRecoverHeat.lean#L51) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {e f o : X}, ReturnsAt K e f o → (∃ x y u v, K x y u ∧ K y x v ∧
  u ≠ v) → have Q := Links K; ∃ i j c l x d, OrbitPlane.Polar.Adjoint Q e f i j ∧
  Concise.NativeIncidencePlane.Plus Q e f i j o ∧ Concise.NativeIncidencePlane.Times Q e f i j c ∧
  Projective.pairing Q e x x l ∧ Concise.NativeIncidencePlane.Plus Q e f e l c ∧ K x x d ∧ (∀ (n m :
  Nat) (w : X), Temperature.Response K e f x (n + n + 1) (m + m) w → Ordered.ordered_cycle K) ∧ ∀ (y
  t u : X), K y y t → K t t u → K d e u → Ordered.ordered_cycle K
```

### [`pr_heat_miss`](PairedRecoverHeat.lean#L70) · theorem

```lean
∃ X K e f o x d, ReturnsAt K e f o ∧ Range.Unique K ∧ Release.Expands K K ∧ History.Continues K e f
  o ∧ Positive.positive_return K e f ∧ (∃ a b u v, K a b u ∧ K b a v ∧ u ≠ v) ∧
  ¬Ordered.ordered_cycle K ∧ K x x d ∧ (∀ (n m : Nat) (w : X), ¬Temperature.Response K e f x (n + n
  + 1) (m + m) w) ∧ (¬∃ y t u, K y y t ∧ K t t u ∧ K d e u) ∧ ¬Joint.pr_repeat (Links K) e
```


## PairedRecoverNormalize

### [`pr_unmarked_test`](PairedRecoverNormalize.lean#L34) · theorem

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e f o x : X}, ReturnsAt K e f o →
  Seed.Equivalent Q (Links K) → ScriptSign.script_sign_history K →
  ¬Concise.NativeIncidencePlane.Origin Q x → Joint.pr_repeat Q x
```

### [`pr_global`](PairedRecoverNormalize.lean#L40) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D : X → X → Prop}, OrbitPlane.Spine Q e f o →
  Joint.pr_repeat Q e → Dilation Q D → ∃ T, Dilation Q T ∧ ∀ (x y z w : X), D x y → T x z → T z w →
  Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y w
```

### [`pr_local`](PairedRecoverNormalize.lean#L52) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  Joint.contact_repeat Q
```

### [`pr_normalize`](PairedRecoverNormalize.lean#L61) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e → (∃ x
  y, Q x y) → (∀ (x : X), Concise.NativeIncidencePlane.Radial Q e x → ¬Q x x) → ∃ b c,
  Concise.NativeIncidencePlane.Radial Q e b ∧ Start Q b c o ∧ Joint.sd_probe_repeat Q b
```

### [`pr_sketch`](PairedRecoverNormalize.lean#L76) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, (∃ x y, Q x y) → Joint.pr_repeat Q e →
  Concise.NativeIncidencePlane.Origin Q o → (∀ {a x : X}, Concise.NativeIncidencePlane.Radial Q e a
  → Q a x → Q x a) → DistinctAxis Q e →
  OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Detects Q e f →
  OrbitPlane.ExchangeAxes Q e f → Direction.Homogeneous Q e → (∃ M, Generation.Slide Q f M ∧ M o e)
  → (∀ (x : X), ∃ a, Concise.NativeIncidencePlane.Radial Q e a ∧ Concise.NativeIncidencePlane.Same Q
  e a x) → WeakSketch Q e f o
```


## PairedRecoverPivot

### [`pr_trial`](PairedRecoverPivot.lean#L35) · definition

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [`pr_repeat`](PairedRecoverPivot.lean#L40) · definition

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [`pr_edge`](PairedRecoverPivot.lean#L43) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X}, Generation.SameProbes Q x y u v → (Q x y ↔ Q u v)
```

### [`pr_neighbor`](PairedRecoverPivot.lean#L46) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {x y u v : X} {M N : X → X → Prop}, LineMotion Q N → (∀ {x y u v :
  X}, M x u → N y v → Generation.SameProbes Q x y u v) → M x u → M y v → (CommonNeighbor Q x y ↔
  CommonNeighbor Q u v)
```

### [`pr_origin`](PairedRecoverPivot.lean#L57) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {x u : X} {M N : X → X → Prop}, LineMotion Q N → (∀ {x y u v : X}, M
  x u → N y v → Generation.SameProbes Q x y u v) → M x u → (Concise.NativeIncidencePlane.Origin Q x
  ↔ Concise.NativeIncidencePlane.Origin Q u)
```

### [`pr_parallel`](PairedRecoverPivot.lean#L68) · theorem

```lean
∀ {X : Type} {Q M N : X → X → Prop}, (∀ {x y : X}, Q x y → Q y x) → Covers M → LineMotion Q N → (∀
  {x y u v : X}, M x u → N y v → Generation.SameProbes Q x y u v) → Generation.Parallel Q M
```

### [`pr_fixes`](PairedRecoverPivot.lean#L89) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M N : X → X → Prop}, Concise.NativeIncidencePlane.Origin
  Q o → DistinctAxis Q e → Covers M → LineMotion Q N → (∀ {x y u v : X}, M x u → N y v →
  Generation.SameProbes Q x y u v) → M o o
```

### [`pr_pivot`](PairedRecoverPivot.lean#L99) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}, (∀ {x y : X}, Q x y → Q y x) →
  Concise.NativeIncidencePlane.Origin Q o → DistinctAxis Q e → Joint.pr_repeat Q e → WeakPivotMoves
  Q e o
```

### [`pr_unit`](PairedRecoverPivot.lean#L110) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X}, (∃ x y, Q x y) → Joint.pr_repeat Q e →
  ¬Concise.NativeIncidencePlane.Origin Q e
```


## PairedRecoverSplit

### [`pr_roots`](PairedRecoverSplit.lean#L32) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → (∃ x y, Q x y) →
  Joint.contact_repeat Q → ∀ (a : X), Concise.NativeIncidencePlane.Radial Q e a → ∃ z,
  Concise.NativeIncidencePlane.Times Q e f z z a
```

### [`pr_split`](PairedRecoverSplit.lean#L51) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → (∃ x y, Q x y) → (∀ (x : X),
  Concise.NativeIncidencePlane.Radial Q e x → ¬Q x x) → (Joint.pr_repeat Q e ↔ Commute Q ∧
  Joint.contact_repeat Q)
```


## PairedRecoverTrial

### [`pr_one_middle`](PairedRecoverTrial.lean#L34) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X}, OrbitPlane.Spine Q e f o → OrbitPlane.Polar.Abelian
  Q e f → Concise.NativeIncidencePlane.Times Q e f z z a → Q e a → OrbitPlane.Polar.Adjoint Q e f a
  a ∧ (Q z z ∨ ContactUnit Q z ∧ ∃ k, OrbitPlane.Polar.Adjoint Q e f z k ∧
  Concise.NativeIncidencePlane.Plus Q e f z k o)
```

### [`pr_one_square`](PairedRecoverTrial.lean#L66) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  Concise.NativeIncidencePlane.Times Q e f z z a → Q e a → ¬Q z z → ContactUnit Q z
```

### [`pr_trial_square`](PairedRecoverTrial.lean#L72) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X}, OrbitPlane.Spine Q e f o → Joint.pr_trial Q e z a →
  Concise.NativeIncidencePlane.Times Q e f z z a
```

### [`pr_trial_adjoint`](PairedRecoverTrial.lean#L81) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  Joint.pr_trial Q e z a → Q e a → ¬Q z z → OrbitPlane.Polar.Adjoint Q e f a a ∧ ContactUnit Q z ∧ ∃
  k, OrbitPlane.Polar.Adjoint Q e f z k ∧ Concise.NativeIncidencePlane.Plus Q e f z k o
```

### [`pr_trial_normal`](PairedRecoverTrial.lean#L89) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a z : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e →
  Joint.pr_trial Q e z a → Q e a → ¬Q z z → Concise.NativeIncidencePlane.Radial Q e z ∧ ContactUnit
  Q z ∧ ∃ c, Start Q z c o ∧ Joint.sd_probe_repeat Q z
```

### [`pr_trial_iff`](PairedRecoverTrial.lean#L105) · theorem

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X}, OrbitPlane.Spine Q e f o → Joint.pr_repeat Q e → ((∃ z
  a, Joint.pr_trial Q e z a ∧ Q e a ∧ ¬Q z z) ↔ (∃ x y, Q x y) ∧ ∀ (x : X),
  Concise.NativeIncidencePlane.Radial Q e x → ¬Q x x)
```
