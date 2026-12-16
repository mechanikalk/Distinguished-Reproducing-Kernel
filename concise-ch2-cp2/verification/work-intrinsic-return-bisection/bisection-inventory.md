# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [bisection-audit.json](bisection-audit.json).

## ReturnBisectBase

### [dy_mid](ReturnBisectBase.lean#L47)

Definition

```lean
def dy_mid (Q : X → X → Prop) (e a b m : X) :=
  ∃ d, Projective.plus Q e a d m ∧ Projective.plus Q e m d b
```

### [dy_step](ReturnBisectBase.lean#L50)

Definition

```lean
def dy_step (Q : X → X → Prop) (e a b u v : X) :=
  ∃ m, dy_mid Q e a b m ∧ ((u=a ∧ v=m) ∨ (u=m ∧ v=b))
```

### [dy_in](ReturnBisectBase.lean#L53)

Definition

```lean
def dy_in (Q : X → X → Prop) (e a b x : X) :=
  NormTest Q e a x ∧ NormTest Q e x b
```

### [dy_path](ReturnBisectBase.lean#L58)

Definition

```lean
def dy_path (Q : X → X → Prop) (e o : X) (D : Nat → X → X → Prop) :=
  D 0 o e ∧ (∀ n, ∃ a b, D n a b ∧ ∀ u v, D n u v → u=a ∧ v=b) ∧
  ∀ n a b u v, D n a b → D (n+1) u v → dy_step Q e a b u v
```

### [dy_meets](ReturnBisectBase.lean#L62)

Definition

```lean
def dy_meets (Q : X → X → Prop) (e : X) (D : Nat → X → X → Prop) (x : X) :=
  ∀ n a b, D n a b → dy_in Q e a b x
```

### [dy_full](ReturnBisectBase.lean#L65)

Definition

```lean
def dy_full (Q : X → X → Prop) (e o : X) :=
  ∀ D : Nat → X → X → Prop, dy_path Q e o D →
    ∃ x, dy_meets Q e D x ∧ ∀ y, dy_meets Q e D y → y=x
```

## ReturnBisectChain

### [dy_chain](ReturnBisectChain.lean#L48)

Definition

```lean
def dy_chain (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  D o e ∧
  (∀ a b, D a b → NormTest Q e o a ∧ NormTest Q e a b ∧ NormTest Q e b e) ∧
  (∀ a b u v, D a b → D u v →
    (NormTest Q e a u ∧ NormTest Q e v b) ∨ (NormTest Q e u a ∧ NormTest Q e b v)) ∧
  ∀ a b, D a b → ∃ u v, D u v ∧ dy_step Q e a b u v
```

### [dy_common](ReturnBisectChain.lean#L55)

Definition

```lean
def dy_common (Q : X → X → Prop) (e : X) (D : X → X → Prop) (x : X) :=
  ∀ a b, D a b → dy_in Q e a b x
```

### [dy_law](ReturnBisectChain.lean#L58)

Definition

```lean
def dy_law (Q : X → X → Prop) (e o : X) :=
  ∀ D : X → X → Prop, dy_chain Q e o D →
    ∃ x, dy_common Q e D x ∧ ∀ y, dy_common Q e D y → y=x
```

### [dy_table](ReturnBisectChain.lean#L62)

Definition

```lean
def dy_table (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ dy_law (Links K) e o
```

## ReturnBisectMid

### [dy_middle](ReturnBisectMid.lean#L49)

Theorem

```lean
theorem dy_middle (s : Start Q e f o) (fa : Adjoint Q e f a a)
    (fb : Adjoint Q e f b b) (ab : NormLess Q e a b) :
    ∃ m, dy_mid Q e a b m ∧ Adjoint Q e f m m ∧ NormLess Q e a m ∧ NormLess Q e m b ∧
      ∀ t, dy_mid Q e a b t → t=m
```

### [dy_valid](ReturnBisectMid.lean#L85)

Theorem

```lean
theorem dy_valid (s : Start Q e f o) {W : Nat → X → X → Prop}
    (p : dy_path Q e o W) {n : Nat} (d : W n a b) :
    Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ NormLess Q e a b
```

## ReturnBisectIndex

### [dy_indices](ReturnBisectIndex.lean#L50)

Theorem

```lean
theorem dy_indices (s : Start Q e f o) :
    ∃ N : Nat → X → Prop, lim_sequence N ∧ N 0 o ∧
      (∀ n x, N n x → Projective.Mark Q e x) ∧
      (∀ x, Projective.Mark Q e x → ∃ n, N n x) ∧
      (∀ n m x, N n x → N m x → n=m) ∧
      ∀ n x y, N n x → (N (n+1) y ↔ Projective.plus Q e x e y)
```

## ReturnBisectMarks

### [dy_history](ReturnBisectMarks.lean#L48)

Definition

```lean
def dy_history (Q : X → X → Prop) (e o : X) (W : X → X → X → Prop) :=
  W o o e ∧
  (∀ i, Projective.Mark Q e i →
    ∃ a b, W i a b ∧ ∀ u v, W i u v → u=a ∧ v=b) ∧
  ∀ i j a b u v, Projective.Mark Q e i → Projective.plus Q e i e j →
    W i a b → W j u v → dy_step Q e a b u v
```

### [dy_mark_common](ReturnBisectMarks.lean#L55)

Definition

```lean
def dy_mark_common (Q : X → X → Prop) (e : X) (W : X → X → X → Prop) (x : X) :=
  ∀ i a b, Projective.Mark Q e i → W i a b → dy_in Q e a b x
```

### [dy_marked](ReturnBisectMarks.lean#L58)

Definition

```lean
def dy_marked (Q : X → X → Prop) (e o : X) :=
  ∀ W : X → X → X → Prop, dy_history Q e o W →
    ∃ x, dy_mark_common Q e W x ∧ ∀ y, dy_mark_common Q e W y → y=x
```

### [dy_zero_test](ReturnBisectMarks.lean#L63)

Definition

```lean
def dy_zero_test (Q : X → X → Prop) (e : X) :=
  ∀ P : X → Prop, (∀ i, Projective.Mark Q e i → P i ∨ ¬ P i) →
    (∀ i, Projective.Mark Q e i → ¬ P i) ∨ ¬ (∀ i, Projective.Mark Q e i → ¬ P i)
```

### [dy_mark_iff](ReturnBisectMarks.lean#L68)

Theorem

```lean
theorem dy_mark_iff (s : Start Q e f o) : dy_marked Q e o ↔ dy_full Q e o
```

### [dy_decisions](ReturnBisectMarks.lean#L113)

Theorem

```lean
theorem dy_decisions (s : Start Q e f o) : dy_zero_test Q e ↔ lim_wlpo
```

## ReturnBisectChoose

### [dy_choose](ReturnBisectChoose.lean#L48)

Theorem

```lean
theorem dy_choose (s : Start Q e f o) (P : Nat → X → Prop)
    (dec : ∀ n m, Adjoint Q e f m m → P n m ∨ ¬ P n m) :
    ∃ W, dy_path Q e o W ∧
      ∀ n a b u v, W n a b → W (n+1) u v →
        ∃ m, Adjoint Q e f m m ∧ NormLess Q e a m ∧ NormLess Q e m b ∧
          ((P n m ∧ u=a ∧ v=m) ∨ (¬ P n m ∧ u=m ∧ v=b))
```

## ReturnBisectLogic

### [dy_logic](ReturnBisectLogic.lean#L48)

Theorem

```lean
theorem dy_logic (s : Start Q e f o) (full : dy_full Q e o) : lim_wlpo
```

## ReturnBisectSup

### [dy_sup](ReturnBisectSup.lean#L48)

Theorem

```lean
theorem dy_sup (h : rf_law Q e o) (s : Start Q e f o) (full : dy_full Q e o)
    (pop : ∃ z, U z)
    (inside : ∀ z, U z → Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormBelow Q e f z e)
    (dec : ∀ m, Adjoint Q e f m m →
      (∀ z, U z → NormBelow Q e f z m) ∨ ¬ (∀ z, U z → NormBelow Q e f z m)) :
    ∃ x, lub_upper Q e f U x ∧ ∀ t, lub_upper Q e f U t → NormBelow Q e f x t
```

## ReturnBisectFrom

### [dy_width_double](ReturnBisectFrom.lean#L50)

Theorem

```lean
theorem dy_width_double (s : Start Q e f o) (step : dy_step Q e a b u v)
    (bw : Plus Q e f b w a) : ∃ z, Plus Q e f v z u ∧ Plus Q e f z z w
```

### [dy_width_zero](ReturnBisectFrom.lean#L72)

Theorem

```lean
theorem dy_width_zero (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o)
    (path : dy_path Q e o W) (ft : Adjoint Q e f t t)
    (upper : ∀ n a b w, W n a b → Plus Q e f b w a → NormBelow Q e f w t) :
    NormBelow Q e f o t
```

### [dy_from_nested](ReturnBisectFrom.lean#L109)

Theorem

```lean
theorem dy_from_nested (s : Start Q e f o) (path : dy_path Q e o W)
    (le : i₀ ≤ j₀) (ab : W i₀ a b) (uv : W j₀ u v) :
    NormBelow Q e f a u ∧ NormBelow Q e f v b
```

### [dy_from_cross](ReturnBisectFrom.lean#L131)

Theorem

```lean
theorem dy_from_cross (s : Start Q e f o) (path : dy_path Q e o W)
    (ab : W i₀ a b) (uv : W j₀ u v) : NormBelow Q e f a v
```

### [dy_width_compare](ReturnBisectFrom.lean#L142)

Theorem

```lean
theorem dy_width_compare (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o)
    (path : dy_path Q e o W) (mx : dy_meets Q e W x) (my : dy_meets Q e W y) :
    NormBelow Q e f x y
```

### [dy_from](ReturnBisectFrom.lean#L165)

Theorem

```lean
theorem dy_from (h : rf_law Q e o) (s : Start Q e f o) (r : lim_rise Q e f o) :
    dy_full Q e o
```

## ReturnBisectNested

### [dy_child](ReturnBisectNested.lean#L52)

Theorem

```lean
theorem dy_child (s : Start Q e f o) (d : dy_chain Q e o D)
    (ab : D a b) (fa : Adjoint Q e f a a) (fb : Adjoint Q e f b b) (lt : NormLess Q e a b) :
    ∃ u v, D u v ∧ dy_step Q e a b u v ∧ Adjoint Q e f u u ∧ Adjoint Q e f v v ∧
      NormLess Q e u v ∧ ∀ r t, D r t → dy_step Q e a b r t → r=u ∧ t=v
```

### [dy_number](ReturnBisectNested.lean#L83)

Theorem

```lean
theorem dy_number (s : Start Q e f o) (d : dy_chain Q e o D) :
    ∃ W, dy_path Q e o W ∧ ∀ n a b, W n a b → D a b
```

## ReturnBisectFamily

### [dy_path_chain](ReturnBisectFamily.lean#L50)

Theorem

```lean
theorem dy_path_chain (s : Start Q e f o) (path : dy_path Q e o W) :
    dy_chain Q e o (fun a b => ∃ n, W n a b)
```

### [dy_extend](ReturnBisectFamily.lean#L70)

Theorem

```lean
theorem dy_extend (h : rf_law Q e o) (s : Start Q e f o) (d : dy_chain Q e o D)
    (path : dy_path Q e o W) (inside : ∀ n a b, W n a b → D a b)
    (hit : dy_meets Q e W x) (only : ∀ y, dy_meets Q e W y → y=x) :
    dy_common Q e D x
```

### [dy_chain_iff](ReturnBisectFamily.lean#L109)

Theorem

```lean
theorem dy_chain_iff (h : rf_law Q e o) (s : Start Q e f o) :
    dy_law Q e o ↔ dy_full Q e o
```

## ReturnBisectBridge

### [dy_chain_pull](ReturnBisectBridge.lean#L48)

Theorem

```lean
theorem dy_chain_pull {V' : Y → Y → Prop} (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (chain : dy_chain R E O V') :
    dy_chain Q e o (fun x y => ∃ u v, T x u ∧ T y v ∧ V' u v)
```

### [dy_law_forward](ReturnBisectBridge.lean#L74)

Theorem

```lean
theorem dy_law_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O) (law : dy_law Q e o) : dy_law R E O
```

### [dy_frame](ReturnBisectBridge.lean#L96)

Theorem

```lean
theorem dy_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    dy_table K e ↔ dy_law R E O
```

## ReturnBisectUnit

### [dy_unit_row](ReturnBisectUnit.lean#L50)

Theorem

```lean
theorem dy_unit_row (h : rf_solution Q e K L) (ho : Origin (Links K) o) (x z : X) :
    K o x z ↔ z=e
```

### [dy_intrinsic](ReturnBisectUnit.lean#L70)

Definition

```lean
def dy_intrinsic (K : X → X → X → Prop) : Prop :=
  ∃ o e, Origin (Links K) o ∧ K o o e ∧ dy_law (Links K) e o
```

### [dy_unmark](ReturnBisectUnit.lean#L73)

Theorem

```lean
theorem dy_unmark (h : rf_solution Q e K L) : dy_intrinsic K ↔ dy_table K e
```

## ReturnBisectIncidence

### [dy_incidence](ReturnBisectIncidence.lean#L49)

Definition

```lean
def dy_incidence (Q : X → X → Prop) : Prop :=
  ∃ a o, DistinctAxis Q a ∧ po_unit_row Q a ∧
    Origin (po_core Q) o ∧ dy_law (po_core Q) a o
```

### [dy_on](ReturnBisectIncidence.lean#L55)

Theorem

```lean
theorem dy_on (h : rf_solution Q e K L) : dy_intrinsic K ↔ dy_incidence Q
```

### [dy_either](ReturnBisectIncidence.lean#L73)

Theorem

```lean
theorem dy_either (h : rf_solution Q e K L) :
    (dy_incidence (Links K) ↔ dy_incidence Q) ∧
    (dy_incidence (Links L) ↔ dy_incidence Q)
```

## ReturnBisectRise

### [dy_rise](ReturnBisectRise.lean#L50)

Theorem

```lean
theorem dy_rise (h : rf_law Q e o) (s : Start Q e f o) (full : dy_full Q e o) :
    lim_rise Q e f o
```

### [dy_equiv](ReturnBisectRise.lean#L71)

Theorem

```lean
theorem dy_equiv (h : rf_law Q e o) (s : Start Q e f o) :
    dy_law Q e o ↔ lim_strict Q e f o
```

### [dy_marks](ReturnBisectRise.lean#L75)

Theorem

```lean
theorem dy_marks (h : rf_law Q e o) (s : Start Q e f o) :
    dy_law Q e o ↔ dy_marked Q e o
```

## ReturnBisectTable

### [dy_table_iff](ReturnBisectTable.lean#L50)

Theorem

```lean
theorem dy_table_iff (h : rf_solution Q e K L) : dy_intrinsic K ↔ lim_table K e
```

### [dy_joint](ReturnBisectTable.lean#L55)

Theorem

```lean
theorem dy_joint (h : rf_solution Q e K L) : dy_intrinsic K ↔ lim_joint K L e
```

### [dy_split](ReturnBisectTable.lean#L58)

Theorem

```lean
theorem dy_split (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    dy_intrinsic K ↔ lim_ready K e ∧ dy_zero_test R E
```

### [dy_cost](ReturnBisectTable.lean#L63)

Theorem

```lean
theorem dy_cost (h : rf_solution Q e K L) (test : dy_intrinsic K) : lim_wlpo
```

## ReturnBisectClass

### [dy_reduction](ReturnBisectClass.lean#L49)

Theorem

```lean
theorem dy_reduction (h : rf_solution Q e K L) : dy_incidence Q ↔ lim_table K e
```

### [dy_pair](ReturnBisectClass.lean#L54)

Theorem

```lean
theorem dy_pair (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y)
    (one : ir_carry T K C ∨ ir_carry T L D') :
    T e E ∧ ir_carry T K C ∧ ir_carry T L D' ∧
      ir_carry_ops T (Links K) (Links C) e E ∧
      ∀ i, ir_carry T (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry T (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

### [dy_necessary](ReturnBisectClass.lean#L72)

Theorem

```lean
theorem dy_necessary (h : rf_solution Q e K L) (test : dy_incidence Q) :
    lim_wlpo ∧ cb_target K e
```

### [dy_class](ReturnBisectClass.lean#L77)

Theorem

```lean
theorem dy_class (h : pj_datum Q) (j : pj_datum R) (test : dy_incidence Q) :
    dy_incidence R ↔ ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G
```

### [dy_tables](ReturnBisectClass.lean#L86)

Theorem

```lean
theorem dy_tables (h : rf_solution Q e K L) (j : rf_solution R E C D') (test : dy_incidence Q) :
    dy_incidence R ↔ ∃ G, Bridge (Links K) (Links C) G ∧ G e E ∧
      ir_carry_ops G (Links K) (Links C) e E ∧ ir_carry G K C ∧ ir_carry G L D' ∧
      ∀ i, ir_carry G (Projective.quadrance (Links K) e i) (Projective.quadrance (Links C) E i) ∧
        ir_carry G (Projective.spread (Links K) e i) (Projective.spread (Links C) E i)
```

## ReturnBisectRecord

### [dy_counter](ReturnBisectRecord.lean#L49)

Theorem

```lean
theorem dy_counter :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o : X) (E F O : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop),
      cu_history K L e f o S ∧ cu_history C D E F O A ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ¬ dy_incidence (Links K) ∧ ¬ dy_incidence (Links C) ∧
      ¬ ∃ G, Bridge (Links K) (Links C) G ∨ Bridge (Links K) (po_other (Links C)) G
```

### [dy_record](ReturnBisectRecord.lean#L70)

Theorem

```lean
theorem dy_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (dy_incidence Q ↔ dy_intrinsic K) ∧
       (dy_incidence Q ↔ lim_joint K L e) ∧
       (dy_incidence Q → lim_wlpo ∧ cb_target K e) ∧
       (∀ (Y : Type) (R : Y → Y → Prop), pj_datum R → dy_incidence Q →
         (dy_incidence R ↔ ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
