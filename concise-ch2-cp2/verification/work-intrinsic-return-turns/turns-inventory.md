# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [turns-audit.json](turns-audit.json).

## ReturnTurnProjection

### [tn_project](ReturnTurnProjection.lean#L42)

Definition

```lean
def tn_project (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a
```

### [tn_split](ReturnTurnProjection.lean#L47)

Theorem

```lean
theorem tn_split (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o) (ax : pj_axis Q e o) (proj : tn_project Q e) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

### [tn_project_of](ReturnTurnProjection.lean#L62)

Theorem

```lean
theorem tn_project_of (g : sc_base Q e o) (ax : pj_axis Q e o) : tn_project Q e
```

## ReturnTurnAction

### [tn_back](ReturnTurnAction.lean#L44)

Theorem

```lean
theorem tn_back (m : sc_pair Q M N) : sc_pair Q (Reverse M) (Reverse N)
```

### [tn_ray](ReturnTurnAction.lean#L49)

Theorem

```lean
theorem tn_ray (m : sc_pair Q M N) (xi : M x i) (r : Radial Q k i) :
    Aligned Q k x
```

### [tn_silent](ReturnTurnAction.lean#L53)

Theorem

```lean
theorem tn_silent (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (s : sx_quiet Q k x) : sx_quiet Q k i
```

### [tn_same](ReturnTurnAction.lean#L60)

Theorem

```lean
theorem tn_same (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (uj : M u j) (s : Same Q k x u) : Same Q k i j
```

### [tn_flat](ReturnTurnAction.lean#L70)

Theorem

```lean
theorem tn_flat (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i) :
    ev_step Q i x x
```

### [tn_action](ReturnTurnAction.lean#L77)

Theorem

```lean
theorem tn_action (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (xi : M x i)
    (uj : M u j) (s : ev_link Q x y u v) : ev_link Q i y j v
```

## ReturnTurnPin

### [tn_pin](ReturnTurnPin.lean#L43)

Theorem

```lean
theorem tn_pin (sym : ∀ x y, Q x y → Q y x)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (m : sc_pair Q M N) (ex : M e x) (ay : Aligned Q e y)
    (s : ev_link Q x b y b) : SameRow Q x y
```

### [tn_distinguish](ReturnTurnPin.lean#L58)

Theorem

```lean
theorem tn_distinguish (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (rx : Aligned Q e x) (ry : Aligned Q e y) (s : ev_link Q x b y b) :
    SameRow Q x y
```

## ReturnTurnColumns

### [tn_column](ReturnTurnColumns.lean#L43)

Definition

```lean
def tn_column (Q D : X → X → Prop) :=
  ∀ v, ∃ y, ∀ {x u}, D x u → ev_link Q x y u v
```

### [tn_column_of](ReturnTurnColumns.lean#L48)

Theorem

```lean
theorem tn_column_of (h : ev_input Q e o) (d : sc_turn Q D) : tn_column Q D
```

## ReturnTurnCommute

### [tn_reach](ReturnTurnCommute.lean#L46)

Definition

```lean
def tn_reach (Q : X → X → Prop) (e : X) :=
  ∀ x, ∃ y D, Bridge Q Q D ∧ tn_column Q D ∧ D x y ∧ Aligned Q e y
```

### [tn_test](ReturnTurnCommute.lean#L49)

Theorem

```lean
theorem tn_test (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (pin : ev_unit Q e) (reach : tn_reach Q e)
    (m : sc_pair Q M N) (n : sc_pair Q U V) (xi : M x i) (xj : U x j)
    (s : ∀ y, ev_link Q i y j y) : SameRow Q i j
```

### [tn_commute](ReturnTurnCommute.lean#L68)

Theorem

```lean
theorem tn_commute (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (pin : ev_unit Q e) (reach : tn_reach Q e)
    (d : Bridge Q Q D) (col : tn_column Q D) (m : sc_pair Q M N)
    (xu : D x u) (xi : M x i) (iw : D i w) (uv : M u v) : SameRow Q w v
```

### [tn_turn](ReturnTurnCommute.lean#L77)

Theorem

```lean
theorem tn_turn (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ax : pj_axis Q e o) (pin : ev_unit Q e) (reach : tn_reach Q e)
    (d : Bridge Q Q D) (col : tn_column Q D) : sc_turn Q D
```

## ReturnTurnLaw

### [tn_base](ReturnTurnLaw.lean#L45)

Definition

```lean
def tn_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
    pj_axis Q e o ∧ tn_project Q e ∧ tn_reach Q e
```

### [tn_input](ReturnTurnLaw.lean#L50)

Definition

```lean
def tn_input (Q : X → X → Prop) (e o : X) :=
  tn_base Q e o ∧ ev_unit Q e ∧ ev_cover Q e
```

### [tn_law](ReturnTurnLaw.lean#L54)

Definition

```lean
def tn_law (Q : X → X → Prop) (e o : X) :=
  tn_base Q e o ∧ ∃ b, rf_gauge Q e b
```

### [tn_recover](ReturnTurnLaw.lean#L57)

Theorem

```lean
theorem tn_recover (g : tn_base Q e o) (pin : ev_unit Q e) :
    sc_base Q e o ∧ pj_axis Q e o
```

### [tn_base_of](ReturnTurnLaw.lean#L65)

Theorem

```lean
theorem tn_base_of (h : ev_input Q e o) : tn_base Q e o
```

### [tn_derive](ReturnTurnLaw.lean#L74)

Theorem

```lean
theorem tn_derive (h : tn_input Q e o) : ev_input Q e o
```

### [tn_input_iff](ReturnTurnLaw.lean#L79)

Theorem

```lean
theorem tn_input_iff : tn_input Q e o ↔ ev_input Q e o
```

### [tn_law_iff](ReturnTurnLaw.lean#L82)

Theorem

```lean
theorem tn_law_iff : tn_law Q e o ↔ rf_law Q e o
```

### [tn_forward](ReturnTurnLaw.lean#L89)

Theorem

```lean
theorem tn_forward (h : tn_law Q e o) : tn_input Q e o
```

### [tn_turn_iff](ReturnTurnLaw.lean#L92)

Theorem

```lean
theorem tn_turn_iff (h : tn_input Q e o) :
    sc_turn Q D ↔ Bridge Q Q D ∧ tn_column Q D
```

### [tn_start](ReturnTurnLaw.lean#L99)

Theorem

```lean
theorem tn_start : tn_input Q e o ↔ ∃ f, Start Q e f o
```

## ReturnTurnChoice

### [tn_choice](ReturnTurnChoice.lean#L45)

Theorem

```lean
theorem tn_choice (h : tn_input Q e o) :
    (∃ A, rf_exact Q A) ∧ (∃ K L, rf_observe Q e K L) ∧
    (∀ K L, rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)) ∧
    (∀ K L, rf_observe Q e K L → ∀ x y,
      AxisValue Q e (K x y) ∧ AxisValue Q e (L x y)) ∧
    (∀ A, rf_exact Q A → ∀ x y, Q x y ↔ rf_silent_image Q (A x y))
```

### [tn_degree](ReturnTurnChoice.lean#L57)

Theorem

```lean
theorem tn_degree (h : tn_input Q e o) (obs : rf_observe Q e K L) :
    ∃ a t d z, IntrinsicSum Q e a o ∧ Projective.form Q e true e e t ∧
      K e e d ∧ L a e z ∧ Projective.times Q e d z e ∧ ∀ m n : Nat,
      (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔ (m=3 ∧ n=3)
```

### [tn_extra](ReturnTurnChoice.lean#L70)

Theorem

```lean
theorem tn_extra (h : tn_input Q e o) :
    ∃ f, Start Q e f o ∧
      (tn_law Q e o ↔ ∀ a, Radial Q e a → ∃ b, Times Q e f b b a)
```

### [tn_boundary](ReturnTurnChoice.lean#L83)

Theorem

```lean
theorem tn_boundary :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      tn_input (Links K) e o ∧ rf_observe (Links K) e K L ∧ Expands K K ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ y, ∃ w, Temperature.Response K e f y 3 2 w) ∧
      ¬ tn_law (Links K) e o
```

## ReturnTurnOrbit

### [tn_transport](ReturnTurnOrbit.lean#L45)

Theorem

```lean
theorem tn_transport (h : rf_solution Q e K L) (j : rf_solution Q a K' L')
    (d : Bridge Q Q D) :
    (ir_carry D K K' ↔ D e a) ∧ (ir_carry D L L' ↔ D e a)
```

### [tn_agreement](ReturnTurnOrbit.lean#L74)

Theorem

```lean
theorem tn_agreement (h : rf_solution Q e K L) (j : rf_solution Q a K' L') :
    (Agree K K' ↔ e=a) ∧ (Agree L L' ↔ e=a)
```

### [tn_orbit](ReturnTurnOrbit.lean#L88)

Theorem

```lean
theorem tn_orbit (h : rf_solution Q e K L) (j : rf_solution Q a K' L') :
    ∃ D, Bridge Q Q D ∧ D e a ∧ ir_carry_ops D Q Q e a ∧
      ir_carry D K K' ∧ ir_carry D L L'
```

### [tn_direct](ReturnTurnOrbit.lean#L100)

Theorem

```lean
theorem tn_direct (h : rf_law Q e o) :
    rf_solution Q e (Dual Q e true) (Dual Q e false)
```

### [tn_opposite](ReturnTurnOrbit.lean#L110)

Theorem

```lean
theorem tn_opposite (h : rf_law Q e o) :
    ∃ a, a≠e ∧ rf_law Q a o ∧ rf_solution Q a (Dual Q a true) (Dual Q a false) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧ ¬ Agree (Dual Q e false) (Dual Q a false)
```

### [tn_closed](ReturnTurnOrbit.lean#L120)

Theorem

```lean
theorem tn_closed :
    ∃ (X : Type) (K L U V : X → X → X → Prop) (e a o : X) (D : X → X → Prop),
      a≠e ∧ rf_law (Links K) e o ∧ rf_law (Links K) a o ∧
      rf_solution (Links K) e K L ∧ rf_solution (Links K) a U V ∧
      ¬ Agree K U ∧ ¬ Agree L V ∧
      Bridge (Links K) (Links K) D ∧ D e a ∧ ir_carry D K U ∧ ir_carry D L V
```

## ReturnTurnAcross

### [tn_across](ReturnTurnAcross.lean#L46)

Theorem

```lean
theorem tn_across (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge Q R G) :
    (ir_carry G K K' ↔ G e E) ∧ (ir_carry G L L' ↔ G e E)
```

### [tn_across_compact](ReturnTurnAcross.lean#L77)

Theorem

```lean
theorem tn_across_compact (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge (Links K) (Links K') G) :
    (ir_carry G K K' ↔ G e E) ∧ (ir_carry G L L' ↔ G e E)
```

### [tn_across_partner](ReturnTurnAcross.lean#L83)

Theorem

```lean
theorem tn_across_partner (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge (Links L) (Links L') G) :
    (ir_carry G K K' ↔ G e E) ∧ (ir_carry G L L' ↔ G e E)
```

### [tn_align](ReturnTurnAcross.lean#L90)

Theorem

```lean
theorem tn_align (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge Q R G) :
    ∃ T, Bridge R R T ∧
      let H := fun x z => ∃ y, G x y ∧ T y z
      Bridge Q R H ∧ H e E ∧ ir_carry_ops H Q R e E ∧ ir_carry H K K' ∧ ir_carry H L L'
```

## ReturnTurnLinks

### [tn_edge](ReturnTurnLinks.lean#L48)

Theorem

```lean
theorem tn_edge (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (p : ir_carry T K C) {i j : Y} (xi : T x i) (yj : T y j) :
    KernelEdges K x y → KernelEdges C i j
```

### [tn_links](ReturnTurnLinks.lean#L59)

Theorem

```lean
theorem tn_links (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (p : ir_carry T K C) : Bridge (Links K) (Links C) T
```

## ReturnTurnPair

### [tn_one](ReturnTurnPair.lean#L49)

Theorem

```lean
theorem tn_one (h : rf_solution Q e K L) (j : rf_solution R E C F)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    (ir_carry T K C ↔ ir_carry T L F) ∧
    (ir_carry T K C ↔ Bridge (Links K) (Links C) T ∧ T e E) ∧
    (ir_carry T L F ↔ Bridge (Links L) (Links F) T ∧ T e E)
```

### [tn_classification](ReturnTurnPair.lean#L65)

Theorem

```lean
theorem tn_classification (h : rf_solution Q e K L) (j : rf_solution R E C F) :
    ((∃ D, Bridge (Links K) (Links C) D) ↔
      ∃ D, Bridge (Links K) (Links C) D ∧ D e E ∧
        ir_carry_ops D (Links K) (Links C) e E ∧ ir_carry D K C ∧ ir_carry D L F) ∧
    ((∃ D, Bridge (Links K) (Links C) D) ↔ ∃ D, Bridge (Links L) (Links F) D)
```

### [tn_partner](ReturnTurnPair.lean#L87)

Theorem

```lean
theorem tn_partner {P : X → X → Prop} {U V : X → X → X → Prop}
    (h : rf_solution Q e K L) (j : rf_solution P a U V) :
    (Agree K U ↔ Agree L V) ∧ (Agree K U → e=a)
```

## ReturnTurnCriterion

### [tn_polarity](ReturnTurnCriterion.lean#L48)

Theorem

```lean
theorem tn_polarity (p : po_datum Q) (r : po_datum R) :
    Bridge (po_core Q) (po_core R) T ↔ Bridge Q R T ∨ Bridge Q (po_other R) T
```

### [tn_incidence](ReturnTurnCriterion.lean#L68)

Theorem

```lean
theorem tn_incidence (h : rf_solution Q e K L) (j : rf_solution R E C F) :
    Bridge (Links K) (Links C) T ↔ Bridge Q R T ∨ Bridge Q (po_other R) T
```

### [tn_criterion](ReturnTurnCriterion.lean#L83)

Theorem

```lean
theorem tn_criterion (h : rf_solution Q e K L) (j : rf_solution R E C F)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    (ir_carry T K C ↔ ir_carry T L F) ∧
    (ir_carry T K C ↔ (Bridge Q R T ∨ Bridge Q (po_other R) T) ∧ T e E)
```

### [tn_remaining](ReturnTurnCriterion.lean#L93)

Theorem

```lean
theorem tn_remaining (h : rf_solution Q e K L) (j : rf_solution R E C F) :
    (∃ D, Bridge Q R D ∨ Bridge Q (po_other R) D) ↔
    ∃ D : X → Y → Prop, (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
      ir_carry D K C ∧ ir_carry D L F
```

## ReturnTurnRecord

### [tn_universal](ReturnTurnRecord.lean#L46)

Theorem

```lean
theorem tn_universal :
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop),
      pj_datum Q → pj_datum R → ∃ D, Bridge Q R D ∨ Bridge Q (po_other R) D) ↔
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C F, rf_solution Q e K L → rf_solution R a C F →
      ∃ D : X → Y → Prop, (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
        ir_carry D K C ∧ ir_carry D L F)
```

### [tn_record](ReturnTurnRecord.lean#L63)

Theorem

```lean
theorem tn_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a : Y) C F, rf_solution R a C F →
        ((∃ D, Bridge Q R D ∨ Bridge Q (po_other R) D) ↔
         ∃ D : X → Y → Prop, (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
           ir_carry D K C ∧ ir_carry D L F)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (a b : Y), tn_input R a b →
        (∀ D, sc_turn R D ↔ Bridge R R D ∧ tn_column R D) ∧
        (∀ C F, rf_observe R a C F ↔ Agree C (Dual R a true) ∧ Agree F (Dual R a false))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
