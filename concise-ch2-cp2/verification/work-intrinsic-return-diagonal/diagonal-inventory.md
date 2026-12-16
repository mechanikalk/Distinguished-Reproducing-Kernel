# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [diagonal-audit.json](diagonal-audit.json).

## ReturnDiagonalUnit

### [dg_incident](ReturnDiagonalUnit.lean#L36)

Theorem

```lean
theorem dg_incident (p : Spine Q e f o) (anc : Anchor Q e) (edge : Q x y) (z : X) :
    Projective.quadrance Q e true x y z ↔ z=e
```

### [dg_diagonal](ReturnDiagonalUnit.lean#L59)

Theorem

```lean
theorem dg_diagonal (p : Spine Q e f o) (anc : Anchor Q e) (x z : X) :
    Projective.spread Q e true x x z ↔ z=e
```

## ReturnDiagonalEvaluate

### [dg_one_spread](ReturnDiagonalEvaluate.lean#L37)

Theorem

```lean
theorem dg_one_spread (p : Spine Q e f o) (anc : Anchor Q e)
    (s : Spine P a b c) (other : Anchor P a) (D : X → X → Prop) (x u : X) :
    (∃ z w, Projective.spread Q e true x x z ∧ Projective.spread P a true u u w ∧ D z w) ↔
    D e a
```

### [dg_one_quadrance](ReturnDiagonalEvaluate.lean#L49)

Theorem

```lean
theorem dg_one_quadrance (p : Spine Q e f o) (anc : Anchor Q e)
    (s : Spine P a b c) (other : Anchor P a) (g : Bridge Q P D)
    (dx : D x u) (dy : D y v) (edge : Q x y) :
    (∃ z w, Projective.quadrance Q e true x y z ∧ Projective.quadrance P a true u v w ∧ D z w) ↔
    D e a
```

### [dg_evaluation](ReturnDiagonalEvaluate.lean#L66)

Theorem

```lean
theorem dg_evaluation (h : Start Q e f o) (k : Start P a b c)
    (g : Bridge Q P D) (dx : D x u) :
    let A := Dual Q e true
    let B := Dual P a true
    ((∃ z w, Projective.spread Q e true x x z ∧ Projective.spread P a true u u w ∧ D z w)
      ↔ Corresponds D A B) ∧
    (Corresponds D A B ↔ D e a) ∧
    (Corresponds D A B ↔ CoherentMove D Q P e a A B) ∧
    (∀ z w, Projective.spread Q e true x x z → Projective.spread P a true u u w →
      (D z w ↔ Corresponds D A B))
```

## ReturnDiagonalRun

### [dg_run](ReturnDiagonalRun.lean#L37)

Definition

```lean
def dg_run (K L : X → X → X → Prop) :=
  ∀ R : (X → X → X → Prop) → Prop, R K →
    (∀ A B, R A → FullReply A B → R B) → R L
```

### [dg_uniform](ReturnDiagonalRun.lean#L43)

Definition

```lean
def dg_uniform (K : X → X → X → Prop) (e : X) :=
  ∀ L, dg_run K L →
    (∀ x z, ReadS L x x z ↔ z=e) ∧
    (∀ x y, Links L x y → ∀ z, ReadQ L x y z ↔ z=e)
```

### [dg_read](ReturnDiagonalRun.lean#L48)

Theorem

```lean
theorem dg_read (r : ReturnsAt K e f o) :
    (∀ x z, ReadS K x x z ↔ z=e) ∧
    (∀ x y, Links K x y → ∀ z, ReadQ K x y z ↔ z=e)
```

### [dg_progress](ReturnDiagonalRun.lean#L58)

Theorem

```lean
theorem dg_progress (w : WholeComparison K) (path : dg_run K L) :
    Agree K L ∧ WholeComparison L ∧ ∃ B, FullReply L B ∧ dg_run K B ∧ Expands L B
```

### [dg_uniform_iff](ReturnDiagonalRun.lean#L68)

Theorem

```lean
theorem dg_uniform_iff (r : ReturnsAt K e f o) (a : X) : dg_uniform K a ↔ a=e
```

## ReturnDiagonalHistory

### [dg_every](ReturnDiagonalHistory.lean#L38)

Theorem

```lean
theorem dg_every (r : ReturnsAt K e f o) (path : dg_run K L) :
    Agree K L ∧ CoherentMove Eq (Links K) (Links L) e e K L ∧
    ∃ B, FullReply L B ∧ dg_run K B ∧ Expands L B
```

### [dg_compare](ReturnDiagonalHistory.lean#L53)

Theorem

```lean
theorem dg_compare (r : ReturnsAt K e f o) (s : ReturnsAt L a b c)
    (g : Bridge (Links K) (Links L) D) (dx : D x u) (dy : D y v) (edge : Links K x y) :
    (Corresponds D K L ↔ D e a) ∧
    (Corresponds D K L ↔ ∃ z w, ReadS K x x z ∧ ReadS L u u w ∧ D z w) ∧
    (Corresponds D K L ↔ ∃ z w, ReadQ K x y z ∧ ReadQ L u v w ∧ D z w) ∧
    (Corresponds D K L ↔ CoherentMove D (Links K) (Links L) e a K L)
```

## ReturnDiagonalBase

### [dg_base](ReturnDiagonalBase.lean#L37)

Definition

```lean
def dg_base (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    sc_read Q e o (fun M => M)
```

### [dg_start](ReturnDiagonalBase.lean#L43)

Theorem

```lean
theorem dg_start : dg_base Q e o ↔ ∃ f, Start Q e f o
```

### [dg_representation](ReturnDiagonalBase.lean#L53)

Theorem

```lean
theorem dg_representation : dg_base Q e o ↔
    Origin Q o ∧ ∃ K, Equivalent Q (Links K) ∧ WholeComparison K ∧ dg_uniform K e
```

### [dg_distinction](ReturnDiagonalBase.lean#L72)

Theorem

```lean
theorem dg_distinction :
    Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔ dg_base Q e o ∧ sc_repeat Q e o
```

## ReturnDiagonalSurplus

### [dg_twist_sum](ReturnDiagonalSurplus.lean#L37)

Theorem

```lean
theorem dg_twist_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (ne : z≠e) (ce : Cube Q e z e) (zt : Times Q e f z t e)
    (zn : Times Q e f z k a) (tn : Times Q e f t k b) :
    ∃ w, Plus Q e f a b w ∧ Plus Q e f w k o
```

### [dg_surplus](ReturnDiagonalSurplus.lean#L55)

Theorem

```lean
theorem dg_surplus (r : ReturnsAt K e f o)
    (xy : K x y u) (de : K d e u)
    (pair : Projective.pairing (Links K) e x y a)
    (fa : Adjoint (Links K) e f a b) (fd : Adjoint (Links K) e f d d)
    (prod : Times (Links K) e f a b c) (dd : Times (Links K) e f d d k)
    (bad : a≠d) :
    ∃ n l g, Plus (Links K) e f e d n ∧ Plus (Links K) e f n n l ∧
      Plus (Links K) e f l n g ∧ Plus (Links K) e f k g c
```

## ReturnDiagonalBound

### [dg_bound](ReturnDiagonalBound.lean#L39)

Theorem

```lean
theorem dg_bound (p : Spine Q e f o) (ab : Abelian Q e f)
    (bb : Times Q e f b b k) (dd : Times Q e f d d z)
    (dn : Plus Q e f d n o) (db : NormBelow Q e f d b) (nb : NormBelow Q e f n b) :
    NormBelow Q e f z k
```

## ReturnDiagonalLe

### [dg_le](ReturnDiagonalLe.lean#L39)

Theorem

```lean
theorem dg_le (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (ed : Plus Q e f e d n) (nn : Plus Q e f n n l)
    (ln : Plus Q e f l n g) (gb : NormBelow Q e f g b) : NormBelow Q e f d b
```

## ReturnDiagonalLarge

### [dg_large](ReturnDiagonalLarge.lean#L38)

Theorem

```lean
theorem dg_large (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fd : Adjoint Q e f d d) (nd : ¬ Origin Q d) (sb : SquareValue Q e f b)
    (bb : Times Q e f b b k) :
    ∃ t u v w z, Adjoint Q e f t t ∧ ¬ Origin Q t ∧ Times Q e f t t u ∧
      Cube Q e u v ∧ Times Q e f d v w ∧ Times Q e f w w z ∧ ¬ NormBelow Q e f z k
```

## ReturnDiagonalScale

### [dg_unsign](ReturnDiagonalScale.lean#L36)

Theorem

```lean
theorem dg_unsign (p : Spine Q e f o) (ab : Abelian Q e f)
    (neg : Plus Q e f e m o) (ii : Times Q e f i i m)
    (opp : Plus Q e f w a o) (vv : Times Q e f v v a) :
    ∃ l, Times Q e f l l w
```

### [dg_unscale](ReturnDiagonalScale.lean#L48)

Theorem

```lean
theorem dg_unscale (p : Spine Q e f o) (ab : Abelian Q e f)
    (nx : ¬ Origin Q x) (nt : ¬ Origin Q t) (tt : Times Q e f t t u)
    (xu : Times Q e f x u a) (aw : Cube Q e a w) (vv : Times Q e f v v w) :
    ∃ z, Times Q e f z z x
```

### [dg_scale](ReturnDiagonalScale.lean#L65)

Theorem

```lean
theorem dg_scale (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (neg : Plus (Links K) e f e m o) (ii : Times (Links K) e f i i m)
    (test : ∀ x d k z, Adjoint (Links K) e f x x → Cube (Links K) e x d →
      Times (Links K) e f b b k → Times (Links K) e f d d z → ¬ NormBelow (Links K) e f z k →
      (∃ v, Times (Links K) e f v v d) ∨
        (∃ n v, Plus (Links K) e f d n o ∧ Times (Links K) e f v v n)) :
    cl_full K
```

## ReturnDiagonalCheck

### [dg_checked](ReturnDiagonalCheck.lean#L39)

Definition

```lean
def dg_checked (K : X → X → X → Prop) (e b : X) :=
  let Q := Links K
  ∀ x d, K x e d → K e x d →
    ∃ a h s t u j c k w,
      K a h s ∧ K h a t ∧ K s t u ∧ K d e u ∧
      Projective.pairing Q e s t j ∧ Projective.pairing Q e j j c ∧
      Projective.pairing Q e d d k ∧ Projective.plus Q e k b w ∧ NormTest Q e c w
```

### [dg_alternative](ReturnDiagonalCheck.lean#L48)

Theorem

```lean
theorem dg_alternative (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (test : dg_checked K e b) (fd : Adjoint (Links K) e f d d)
    (emit : ∃ x, K x e d) :
    (∃ s, Times (Links K) e f s s d) ∨ NormBelow (Links K) e f d b
```

### [dg_pole](ReturnDiagonalCheck.lean#L72)

Theorem

```lean
theorem dg_pole (r : ReturnsAt K e f o) (test : dg_checked K e b) :
    ∃ m i, Plus (Links K) e f e m o ∧ Times (Links K) e f i i m
```

## ReturnDiagonalBudget

### [dg_budget](ReturnDiagonalBudget.lean#L37)

Definition

```lean
def dg_budget (K : X → X → X → Prop) (e : X) :=
  ∃ b y, Projective.pairing (Links K) e y y b ∧ dg_checked K e b
```

### [dg_force](ReturnDiagonalBudget.lean#L42)

Theorem

```lean
theorem dg_force (r : ReturnsAt K e f o) (test : dg_budget K e) : cl_full K
```

### [dg_zero](ReturnDiagonalBudget.lean#L69)

Theorem

```lean
theorem dg_zero (r : ReturnsAt K e f o) (full : cl_full K) : dg_checked K e o
```

### [dg_budget_iff](ReturnDiagonalBudget.lean#L85)

Theorem

```lean
theorem dg_budget_iff (r : ReturnsAt K e f o) :
    (dg_budget K e ↔ ptl_cells K) ∧ (dg_budget K e ↔ dg_checked K e o)
```

## ReturnDiagonalRecord

### [dg_inverse](ReturnDiagonalRecord.lean#L37)

Theorem

```lean
theorem dg_inverse (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ dg_budget K e
```

### [dg_record](ReturnDiagonalRecord.lean#L43)

Theorem

```lean
theorem dg_record (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    let Q := Links K
    R (dg_base Q e o) ∧ R (∀ a, dg_uniform K a ↔ a=e) ∧
    R (∀ L, dg_run K L → Agree K L ∧ CoherentMove Eq Q (Links L) e e K L ∧
      ∃ B, FullReply L B ∧ dg_run K B ∧ Expands L B) ∧
    R (∀ a z, dg_base Q a z ↔ Origin Q z ∧
      ∃ T, Equivalent Q (Links T) ∧ WholeComparison T ∧ dg_uniform T a) ∧
    R (ir_datum Q ↔ dg_budget K e) ∧ R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

## ReturnDiagonalModels

### [dg_example](ReturnDiagonalModels.lean#L36)

Theorem

```lean
theorem dg_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ dg_base (Links K) e o ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ dg_checked K e o ∧ ir_datum (Links K)
```

### [dg_gap](ReturnDiagonalModels.lean#L49)

Theorem

```lean
theorem dg_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ WholeComparison K ∧ (∃ d, ordered_products r.spine d) ∧
      dg_base (Links K) e o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      (∀ A, dg_run K A → Agree K A ∧ CoherentMove Eq (Links K) (Links A) e e K A ∧
        ∃ B, FullReply A B ∧ dg_run K B ∧ Expands A B) ∧
      (∀ n, fold_record K n (dg_base (Links K) e o)) ∧
      ¬ dg_budget K e ∧ ¬ ptl_cells K ∧ ¬ ir_datum (Links K)
```
