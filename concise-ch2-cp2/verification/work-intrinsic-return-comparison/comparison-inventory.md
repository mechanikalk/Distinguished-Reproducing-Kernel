# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [comparison-audit.json](comparison-audit.json).

## ReturnCompareBase

### [rv_tick](ReturnCompareBase.lean#L48)

Definition

```lean
def rv_tick (K : X → X → X → Prop) (i : X) :=
  ∀ V : X → Prop, (∀ o e, ConstantRow K o e → V e) →
    (∀ x y, V x → K x x y → V y) → V i
```

### [rv_top](ReturnCompareBase.lean#L52)

Definition

```lean
def rv_top (K : X → X → X → Prop) (U : X → Prop) (b : X) :=
  ∀ x, U x → Range.Precedes K x b
```

### [rv_reply](ReturnCompareBase.lean#L56)

Definition

```lean
def rv_reply (K : X → X → X → Prop) (U : X → Prop) :=
  ∃ x, ∀ b, Range.Precedes K x b ↔ rv_top K U b
```

### [rv_closed](ReturnCompareBase.lean#L61)

Definition

```lean
def rv_closed (K : X → X → X → Prop) :=
  ∀ U : X → Prop, (∃ b, rv_top K U b) → rv_reply K U
```

### [rv_growth](ReturnCompareBase.lean#L66)

Definition

```lean
def rv_growth (K : X → X → X → Prop) (S : X → X → Prop) :=
  (∀ i, rv_tick K i → ∃ x, S i x ∧ rv_top K (S i) x) ∧
  (∀ i j, rv_tick K i → K i i j → ∀ x, S i x → S j x) ∧
  ∀ i j, rv_tick K i → K i i j → ∃ x, S j x ∧ ∀ y, S i y → ¬ Range.Precedes K x y
```

### [rv_seen](ReturnCompareBase.lean#L71)

Definition

```lean
def rv_seen (K : X → X → X → Prop) (S : X → X → Prop) (x : X) :=
  ∃ i, rv_tick K i ∧ S i x
```

### [rv_return](ReturnCompareBase.lean#L74)

Definition

```lean
def rv_return (K : X → X → X → Prop) :=
  ∀ S, rv_growth K S → (∃ b, rv_top K (rv_seen K S) b) → rv_reply K (rv_seen K S)
```

### [rv_stages](ReturnCompareBase.lean#L78)

Definition

```lean
def rv_stages (K : X → X → X → Prop) (S : Nat → X → Prop) :=
  (∀ n, ∃ x, S n x ∧ rv_top K (S n) x) ∧
  (∀ n x, S n x → S (n+1) x) ∧
  ∀ n, ∃ x, S (n+1) x ∧ ∀ y, S n y → ¬ Range.Precedes K x y
```

### [rv_numbered](ReturnCompareBase.lean#L83)

Definition

```lean
def rv_numbered (K : X → X → X → Prop) :=
  ∀ S, rv_stages K S → (∃ b, rv_top K (fun x => ∃ n, S n x) b) →
    rv_reply K (fun x => ∃ n, S n x)
```

## ReturnCompareRadius

### [rv_le](ReturnCompareRadius.lean#L46)

Theorem

```lean
theorem rv_le (r : ReturnsAt K e f o) (xx : Projective.pairing (Links K) e x x a)
    (yy : Projective.pairing (Links K) e y y b) :
    Range.Precedes K x y ↔ NormBelow (Links K) e f a b
```

### [rv_realize](ReturnCompareRadius.lean#L51)

Theorem

```lean
theorem rv_realize (s : Start Q e f o) (ox : NormBelow Q e f o x) :
    ∃ z, Projective.pairing Q e z z x
```

### [rv_nonneg](ReturnCompareRadius.lean#L56)

Theorem

```lean
theorem rv_nonneg (s : Start Q e f o) (xx : Projective.pairing Q e x x a) :
    NormBelow Q e f o a
```

### [rv_fixed](ReturnCompareRadius.lean#L60)

Theorem

```lean
theorem rv_fixed (s : Start Q e f o) (xx : Projective.pairing Q e x x a) :
    Adjoint Q e f a a
```

### [rv_total](ReturnCompareRadius.lean#L64)

Theorem

```lean
theorem rv_total (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (x y : X) : Range.Precedes K x y ∨ Range.Precedes K y x
```

## ReturnCompareIndex

### [rv_indices](ReturnCompareIndex.lean#L49)

Theorem

```lean
theorem rv_indices (r : ReturnsAt K e f o) :
    ∃ I : Nat → X → Prop, lim_sequence I ∧ I 0 e ∧
      (∀ n x, I n x → rv_tick K x) ∧ (∀ x, rv_tick K x → ∃ n, I n x) ∧
      (∀ n m x, I n x → I m x → n=m) ∧
      ∀ n x y, I n x → (I (n+1) y ↔ K x x y)
```

## ReturnCompareClock

### [rv_transfer](ReturnCompareClock.lean#L48)

Theorem

```lean
theorem rv_transfer {A B : X → Prop} (same : ∀ x, A x ↔ B x)
    (test : (∃ b, rv_top K A b) → rv_reply K A)
    (top : ∃ b, rv_top K B b) : rv_reply K B
```

### [rv_internal](ReturnCompareClock.lean#L58)

Theorem

```lean
theorem rv_internal (r : ReturnsAt K e f o) {S : Nat → X → Prop} (stages : rv_stages K S) :
    ∃ B, rv_growth K B ∧ ∀ x, (∃ n, S n x) ↔ rv_seen K B x
```

### [rv_clock](ReturnCompareClock.lean#L91)

Theorem

```lean
theorem rv_clock (r : ReturnsAt K e f o) : rv_return K ↔ rv_numbered K
```

## ReturnCompareBridge

### [rv_bridge_tick](ReturnCompareBridge.lean#L50)

Theorem

```lean
theorem rv_bridge_tick (d : Bridge Q R T) (m : ir_carry T K C)
    (u : T x x') (tick : rv_tick K x) : rv_tick C x'
```

### [rv_bridge_reply](ReturnCompareBridge.lean#L66)

Theorem

```lean
theorem rv_bridge_reply (d : Bridge Q R T) (m : ir_carry T K C)
    (l : ∀ x, U x → ∃ y, T x y ∧ V y) (r : ∀ y, V y → ∃ x, T x y ∧ U x)
    (law : (∃ b, rv_top K U b) → rv_reply K U)
    (bound : ∃ b, rv_top C V b) : rv_reply C V
```

### [rv_bridge_closed](ReturnCompareBridge.lean#L87)

Theorem

```lean
theorem rv_bridge_closed (d : Bridge Q R T) (m : ir_carry T K C)
    (law : rv_closed K) : rv_closed C
```

### [rv_closed_transport](ReturnCompareBridge.lean#L95)

Theorem

```lean
theorem rv_closed_transport (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (m : ir_carry T K C) : rv_closed K ↔ rv_closed C
```

### [rv_bridge_pin](ReturnCompareBridge.lean#L103)

Theorem

```lean
theorem rv_bridge_pin (d : Bridge Q R T) (m : ir_carry T K C)
    (cf : ∀ x a b, C x x a → C x x b → a=b)
    (tick : rv_tick K i) (u : T i x') (v : T i y') : x'=y'
```

### [rv_bridge_growth](ReturnCompareBridge.lean#L114)

Theorem

```lean
theorem rv_bridge_growth (d : Bridge Q R T) (m : ir_carry T K C)
    (cf : ∀ x a b, C x x a → C x x b → a=b) {S : Y → Y → Prop} (s : rv_growth C S) :
    rv_growth K (fun i x => ∃ j y, T i j ∧ T x y ∧ S j y)
```

### [rv_bridge_return](ReturnCompareBridge.lean#L137)

Theorem

```lean
theorem rv_bridge_return (d : Bridge Q R T) (m : ir_carry T K C)
    (cf : ∀ x a b, C x x a → C x x b → a=b)
    (law : rv_return K) : rv_return C
```

### [rv_transport_diag](ReturnCompareBridge.lean#L150)

Theorem

```lean
theorem rv_transport_diag (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (m : ir_carry T K C)
    (kf : ∀ x a b, K x x a → K x x b → a=b)
    (cf : ∀ x a b, C x x a → C x x b → a=b) : rv_return K ↔ rv_return C
```

### [rv_transport](ReturnCompareBridge.lean#L158)

Theorem

```lean
theorem rv_transport (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (m : ir_carry T K C)
    (kf : ∀ x y a b, K x y a → K x y b → a=b)
    (cf : ∀ x y a b, C x y a → C x y b → a=b) : rv_return K ↔ rv_return C
```

## ReturnCompareCarrier

### [rv_bridge_functional](ReturnCompareCarrier.lean#L51)

Theorem

```lean
theorem rv_bridge_functional (h : rf_solution Q e K L) :
    ∀ x y a b, K x y a → K x y b → a=b
```

### [rv_bridge_frame](ReturnCompareCarrier.lean#L68)

Theorem

```lean
theorem rv_bridge_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    rv_return K ↔ rv_return (Dual R E true)
```

### [rv_bridge_closed_frame](ReturnCompareCarrier.lean#L74)

Theorem

```lean
theorem rv_bridge_closed_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    rv_closed K ↔ rv_closed (Dual R E true)
```

## ReturnCompareSup

### [rv_sup](ReturnCompareSup.lean#L48)

Theorem

```lean
theorem rv_sup (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A U : X → Prop} (pop : ∃ t, A t ∧ NormBelow (Links K) e f o t)
    (rep : ∀ {x b}, Projective.pairing (Links K) e x x b →
      (rv_top K U x ↔ lub_upper (Links K) e f A b)) :
    rv_reply K U ↔ ∃ a, lub_upper (Links K) e f A a ∧
      ∀ b, lub_upper (Links K) e f A b → NormBelow (Links K) e f a b
```

## ReturnComparePeaks

### [rv_numbered_of](ReturnComparePeaks.lean#L48)

Theorem

```lean
theorem rv_numbered_of (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (rise : lim_rise (Links K) e f o) : rv_numbered K
```

## ReturnCompareStages

### [rv_expand](ReturnCompareStages.lean#L51)

Theorem

```lean
theorem rv_expand (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A : Nat → X → Prop} (seq : lim_sequence A)
    (reads : ∀ n z, A n z → ∃ x, Projective.quadrance (Links K) e true o x z)
    (step : ∀ n z w, A n z → A (n+1) w → NormLess (Links K) e z w) :
    ∃ S : Nat → X → Prop, rv_stages K S ∧ rv_top K (fun y => ∃ n, S n y) e ∧
      (∀ {x b}, Projective.pairing (Links K) e x x b →
        (rv_top K (fun y => ∃ n, S n y) x ↔ lub_upper (Links K) e f (fun t => ∃ n, A n t) b)) ∧
      ∀ n t, A n t → ∃ x, S n x ∧ Projective.pairing (Links K) e x x t
```

### [rv_to_strict](ReturnCompareStages.lean#L103)

Theorem

```lean
theorem rv_to_strict (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    (num : rv_numbered K) : lim_strict (Links K) e f o
```

## ReturnCompareClosed

### [rv_closed_iff](ReturnCompareClosed.lean#L48)

Theorem

```lean
theorem rv_closed_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : rv_closed K ↔ lub_complete (Links K) e f
```

## ReturnCompareBatch

### [rv_answer](ReturnCompareBatch.lean#L47)

Definition

```lean
def rv_answer (K : X → X → X → Prop) (U V : X → Prop) (x : X) :=
  rv_top K U x ∧ ∀ y, V y → Range.Precedes K x y
```

### [rv_finite](ReturnCompareBatch.lean#L50)

Definition

```lean
def rv_finite (K : X → X → X → Prop) (U V : X → Prop) :=
  ∀ A B, Batch A → Batch B → (∀ x, A x → U x) → (∀ x, B x → V x) →
    ∃ z, rv_answer K A B z
```

### [rv_fill](ReturnCompareBatch.lean#L54)

Definition

```lean
def rv_fill (K : X → X → X → Prop) :=
  ∀ U V, (∃ v, V v) → rv_finite K U V → ∃ z, rv_answer K U V z
```

### [rv_batch_reply](ReturnCompareBatch.lean#L59)

Theorem

```lean
theorem rv_batch_reply (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (batch : Batch U) : rv_reply K U
```

### [rv_finite_iff](ReturnCompareBatch.lean#L82)

Theorem

```lean
theorem rv_finite_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) {V : X → Prop} :
    rv_finite K U V ↔ ∀ b, V b → rv_top K U b
```

### [rv_fill_iff](ReturnCompareBatch.lean#L97)

Theorem

```lean
theorem rv_fill_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : rv_fill K ↔ rv_closed K
```

## ReturnCompareStrict

### [rv_strict_radius](ReturnCompareStrict.lean#L48)

Theorem

```lean
theorem rv_strict_radius (h : rf_law Q e o) (s : Start Q e f o) (batch : Batch U) :
    ∃ m, NormLess Q e o m ∧ NormLess Q e m e ∧
      ∀ x a, U x → Projective.pairing Q e x x a → NormLess Q e o a → NormLess Q e m a
```

### [rv_strict_batch](ReturnCompareStrict.lean#L70)

Theorem

```lean
theorem rv_strict_batch (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (batch : Batch U)
    (pos : ∀ x, U x → ¬ Range.Precedes K x o) :
    ∃ z, ¬ Range.Precedes K z o ∧ Range.Precedes K z e ∧
      ∀ x, U x → Range.Precedes K z x ∧ ¬ Range.Precedes K x z
```

### [rv_strict_gap](ReturnCompareStrict.lean#L92)

Theorem

```lean
theorem rv_strict_gap (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    ∃ U : X → Prop, (∀ x, U x → Range.Precedes K x e ∧ ¬ Range.Precedes K x o) ∧
      (∀ V, Batch V → (∀ x, V x → U x) →
        ∃ z, ¬ Range.Precedes K z o ∧ Range.Precedes K z e ∧
          ∀ x, V x → Range.Precedes K z x ∧ ¬ Range.Precedes K x z) ∧
      ¬ ∃ z, ¬ Range.Precedes K z o ∧ ∀ x, U x → Range.Precedes K z x
```

## ReturnCompareLaw

### [rv_strict_iff](ReturnCompareLaw.lean#L49)

Theorem

```lean
theorem rv_strict_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : rv_return K ↔ lim_strict (Links K) e f o
```

### [rv_frame](ReturnCompareLaw.lean#L54)

Theorem

```lean
theorem rv_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    rv_return K ↔ dy_law R E O
```

### [rv_main](ReturnCompareLaw.lean#L70)

Theorem

```lean
theorem rv_main (h : rf_solution Q e K L) : rv_return K ↔ dy_incidence Q
```

### [rv_hit](ReturnCompareLaw.lean#L74)

Theorem

```lean
theorem rv_hit (h : rf_solution Q e K L) (uniq : Range.Unique K) :
    rv_return K ↔ hr_incident Q
```

## ReturnCompareSplit

### [rv_native_split](ReturnCompareSplit.lean#L49)

Theorem

```lean
theorem rv_native_split (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [rv_split](ReturnCompareSplit.lean#L57)

Theorem

```lean
theorem rv_split (h : rf_solution Q e K L) :
    rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [rv_batch_cost](ReturnCompareSplit.lean#L70)

Theorem

```lean
theorem rv_batch_cost (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    rv_fill K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [rv_radial_cost](ReturnCompareSplit.lean#L75)

Theorem

```lean
theorem rv_radial_cost (h : rf_solution Q e K L) (t : rv_return K) :
    Range.Unique K ↔ hr_lpo
```

## ReturnCompareSelection

### [rv_forced](ReturnCompareSelection.lean#L48)

Theorem

```lean
theorem rv_forced (h : rf_law Q e o) :
    ∃ K L, rf_observe Q e K L ∧ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      (∀ C D, rf_observe Q e C D ↔ Agree C K ∧ Agree D L) ∧
      ∀ x a, x≠o → IntrinsicSum Q x a o →
        ∃ t d z, Projective.form Q e true x x t ∧ K x x d ∧ L a x z ∧
          Projective.times Q e d z e ∧ ∀ m n : Nat,
          (Projective.power Q e t m d ∧
            ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔ (m=3 ∧ n=3)
```

### [rv_either](ReturnCompareSelection.lean#L71)

Theorem

```lean
theorem rv_either (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (one : ir_carry T K C ∨ ir_carry T L D') :
    (rv_return K ↔ rv_return C) ∧ (rv_closed K ↔ rv_closed C)
```

### [rv_class](ReturnCompareSelection.lean#L82)

Theorem

```lean
theorem rv_class (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (t : rv_return K) :
    (rv_return C ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
      (∀ y, ∃ x, G x y) ∧ ir_carry G K C) ∧
    (rv_return C ↔ ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧
      (∀ y, ∃ x, G x y) ∧ ir_carry G L D')
```

## ReturnCompareAvoid

### [rv_misses](ReturnCompareAvoid.lean#L50)

Definition

```lean
def rv_misses (K : X → X → X → Prop) (U : X → Prop) (x : X) :=
  (∃ y, U y ∧ ¬ Range.Precedes K y x) ∨ (∃ y, rv_top K U y ∧ ¬ Range.Precedes K x y)
```

### [rv_gap](ReturnCompareAvoid.lean#L53)

Definition

```lean
def rv_gap (K : X → X → X → Prop) (e : X) :=
  ∃ S, rv_growth K S ∧ rv_top K (rv_seen K S) e ∧
    rv_finite K (rv_seen K S) (rv_top K (rv_seen K S)) ∧
    ∀ x, rv_misses K (rv_seen K S) x
```

### [rv_gap_reject](ReturnCompareAvoid.lean#L58)

Theorem

```lean
theorem rv_gap_reject (r : ReturnsAt K e f o) (gap : rv_gap K e) :
    ¬ rv_return K ∧ ¬ rv_closed K ∧ ¬ rv_fill K
```

### [rv_avoid](ReturnCompareAvoid.lean#L74)

Theorem

```lean
theorem rv_avoid (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ A : Nat → X → Prop, lim_sequence A ∧
      (∀ n t, A n t → ∃ x, Projective.quadrance (Links K) e true o x t) ∧
      (∀ n t u, A n t → A (n+1) u → NormLess (Links K) e t u) ∧
      ∀ n x a, S n x → Projective.pairing (Links K) e x x a →
        (∃ u, A (n+1) u ∧ NormLess (Links K) e a u) ∨
        ∃ v, lub_upper (Links K) e f (fun z => ∃ n, A n z) v ∧ NormLess (Links K) e v a
```

## ReturnCompareDiagonal

### [rv_diagonal](ReturnCompareDiagonal.lean#L50)

Theorem

```lean
theorem rv_diagonal (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ B, rv_growth K B ∧ rv_top K (rv_seen K B) e ∧
      ∀ n x, S n x → rv_misses K (rv_seen K B) x
```

### [rv_exhaustion](ReturnCompareDiagonal.lean#L70)

Theorem

```lean
theorem rv_exhaustion (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (S : Nat → X → Prop) (fin : ∀ n, Batch (S n))
    (all : ∀ x, ∃ n, S n x) : rv_gap K e
```

### [rv_history](ReturnCompareDiagonal.lean#L79)

Theorem

```lean
theorem rv_history {S : Nat → X → Prop} (j : cu_history K L e f o S) : rv_gap K e
```

## ReturnCompareRecord

### [rv_escape](ReturnCompareRecord.lean#L50)

Theorem

```lean
theorem rv_escape (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (c : rv_return K) (S : Nat → X → Prop)
    (fin : ∀ n, Batch (S n)) :
    ∃ x, Range.Precedes K x e ∧ (∀ n, ¬ S n x) ∧
      ∃ B, rv_growth K B ∧ ∀ y, Range.Precedes K x y ↔ rv_top K (rv_seen K B) y
```

### [rv_counter](ReturnCompareRecord.lean#L66)

Theorem

```lean
theorem rv_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      rv_gap K e ∧ rv_gap C E ∧ ¬ rv_return K ∧ ¬ rv_return C ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D)
```

### [rv_record](ReturnCompareRecord.lean#L82)

Theorem

```lean
theorem rv_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (rv_return K ↔ dy_incidence Q) ∧
       (rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
       (rv_return K → (Range.Unique K ↔ hr_lpo)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
