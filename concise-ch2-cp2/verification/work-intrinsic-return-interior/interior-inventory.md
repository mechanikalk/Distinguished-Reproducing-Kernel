# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [interior-audit.json](interior-audit.json).

## ReturnInteriorBall

### [fi_raw](ReturnInteriorBall.lean#L38)

Theorem

```lean
theorem fi_raw (r : ReturnsAt K e f o) (x : X) :
    UnitInterior (Links K) x ↔ Range.Precedes K x e ∧ ¬ Range.Precedes K e x
```

### [fi_out](ReturnInteriorBall.lean#L44)

Theorem

```lean
theorem fi_out (r : ReturnsAt K e f o) (x : X) :
    UnitExterior (Links K) x ↔ Range.Precedes K e x ∧ ¬ Range.Precedes K x e
```

### [fi_square_radius](ReturnInteriorBall.lean#L62)

Theorem

```lean
theorem fi_square_radius (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    ∃ a b, Projective.pairing (Links K) e s s a ∧ Projective.pairing (Links K) e d d b ∧
      Times (Links K) e f a a b
```

### [fi_square_order](ReturnInteriorBall.lean#L76)

Theorem

```lean
theorem fi_square_order (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d)
    (sq' : Times (Links K) e f t t h) :
    Range.Precedes K d h ↔ Range.Precedes K s t
```

### [fi_closed](ReturnInteriorBall.lean#L86)

Theorem

```lean
theorem fi_closed (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    Range.Precedes K d e ↔ Range.Precedes K s e
```

### [fi_open](ReturnInteriorBall.lean#L90)

Theorem

```lean
theorem fi_open (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    UnitInterior (Links K) d ↔ UnitInterior (Links K) s
```

### [fi_exterior](ReturnInteriorBall.lean#L95)

Theorem

```lean
theorem fi_exterior (r : ReturnsAt K e f o) (sq : Times (Links K) e f s s d) :
    UnitExterior (Links K) d ↔ UnitExterior (Links K) s
```

## ReturnInteriorEscape

### [it_surplus](ReturnInteriorEscape.lean#L40)

Theorem

```lean
theorem it_surplus (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fd : Adjoint Q e f d d) (dd : Times Q e f d d k)
    (ke : NormBelow Q e f k e) (ne : k≠e)
    (ed : Plus Q e f e d n) (nn : Plus Q e f n n l)
    (ln : Plus Q e f l n g) (kg : Plus Q e f k g c) :
    NormBelow Q e f e c ∧ c≠e
```

### [it_safe](ReturnInteriorEscape.lean#L78)

Theorem

```lean
theorem it_safe (r : ReturnsAt K e f o) {s : X} (hs : UnitInterior (Links K) s) :
    ¬ UnitExterior (Links K) s
```

### [it_escape_pair](ReturnInteriorEscape.lean#L84)

Theorem

```lean
theorem it_escape_pair (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (inside : UnitInterior (Links K) d)
    (st : K s t u) (de : K d e u)
    (pair : Projective.pairing (Links K) e s t j) (bad : j≠d) :
    UnitExterior (Links K) j
```

### [it_escape](ReturnInteriorEscape.lean#L100)

Theorem

```lean
theorem it_escape (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (inside : UnitInterior (Links K) d)
    (ah : K a h s) (ha : K h a t) (st : K s t u) (de : K d e u)
    (safe : ¬ UnitExterior (Links K) s) : Times (Links K) e f s s d
```

## ReturnInteriorMean

### [it_mean_product](ReturnInteriorMean.lean#L39)

Theorem

```lean
theorem it_mean_product (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t) :
    ∃ i j k l, Projective.pairing (Links K) e u u i ∧ Projective.pairing (Links K) e v v j ∧
      Projective.pairing (Links K) e s s k ∧ Times (Links K) e f i j l ∧
      Times (Links K) e f k k l
```

### [it_mean](ReturnInteriorMean.lean#L66)

Theorem

```lean
theorem it_mean (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le : Range.Precedes K u v) : Range.Precedes K u s ∧ Range.Precedes K s v
```

### [it_cap](ReturnInteriorMean.lean#L84)

Theorem

```lean
theorem it_cap (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le1 : Range.Precedes K u b) (le2 : Range.Precedes K v b) :
    Range.Precedes K s b
```

## ReturnInteriorStrict

### [it_cap_reflect](ReturnInteriorStrict.lean#L39)

Theorem

```lean
theorem it_cap_reflect (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le2 : Range.Precedes K v b) (ge : Range.Precedes K b s) :
    Range.Precedes K b u
```

### [it_strict](ReturnInteriorStrict.lean#L61)

Theorem

```lean
theorem it_strict (r : ReturnsAt K e f o) (xy : K x y u) (zw : K z w v)
    (ah : K a h s) (ha : K h a t) (same : SameProbes (Links K) u v s t)
    (le1 : Range.Precedes K u b) (le2 : Range.Precedes K v b) (lt1 : ¬ Range.Precedes K b u) :
    Range.Precedes K s b ∧ ¬ Range.Precedes K b s
```

## ReturnInteriorShrink

### [it_scale_inside](ReturnInteriorShrink.lean#L36)

Theorem

```lean
theorem it_scale_inside (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (fd : Adjoint Q e f d d) :
    ∃ t u v w, Adjoint Q e f t t ∧ ¬ Origin Q t ∧ Times Q e f t t u ∧
      Cube Q e u v ∧ Times Q e f d v w ∧ Adjoint Q e f w w ∧ UnitInterior Q w
```

### [it_shrink](ReturnInteriorShrink.lean#L85)

Theorem

```lean
theorem it_shrink (r : ReturnsAt K e f o)
    (test : ∀ d, Adjoint (Links K) e f d d → (∃ x, K x e d) → UnitInterior (Links K) d →
      ∃ s, Times (Links K) e f s s d) : cl_full K
```

## ReturnInteriorLocal

### [it_factor](ReturnInteriorLocal.lean#L36)

Theorem

```lean
theorem it_factor (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (nb : ¬ Origin Q b) :
    ∃ c y m k, Radial Q e c ∧ Cube Q e c m ∧ ¬ Origin Q y ∧ Times Q e f y y m ∧
      Adjoint Q e f m m ∧ Times Q e f m m k ∧ NormLess Q e k e ∧ NormLess Q e k b
```

### [it_tiny](ReturnInteriorLocal.lean#L82)

Theorem

```lean
theorem it_tiny (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b) :
    ∃ x d z, K x e d ∧ Adjoint (Links K) e f d d ∧ ¬ Origin (Links K) d ∧
      UnitInterior (Links K) d ∧ Projective.pairing (Links K) e d d z ∧
      NormLess (Links K) e z b
```

### [it_local](ReturnInteriorLocal.lean#L97)

Theorem

```lean
theorem it_local (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b)
    (test : ∀ d, Adjoint (Links K) e f d d → (∃ x, K x e d) → UnitInterior (Links K) d →
      (∃ z, Projective.pairing (Links K) e d d z ∧ NormLess (Links K) e z b) →
      ∃ s, Times (Links K) e f s s d) : cl_full K
```

## ReturnInteriorRead

### [it_read](ReturnInteriorRead.lean#L42)

Definition

```lean
def it_read (K : X → X → X → Prop) (e : X) :=
  ∀ x d, K x e d → K e x d → Range.Precedes K d e → ¬ Range.Precedes K e d →
    ∃ a h s t u, K a h s ∧ K h a t ∧ K s t u ∧ K d e u ∧
      ¬ (Range.Precedes K e s ∧ ¬ Range.Precedes K s e)
```

### [it_read_iff](ReturnInteriorRead.lean#L47)

Theorem

```lean
theorem it_read_iff (r : ReturnsAt K e f o) :
    it_read K e ↔ cl_full K
```

### [it_copy](ReturnInteriorRead.lean#L66)

Definition

```lean
def it_copy (K : X → X → X → Prop) :=
  ∀ x y z w u v b, K x y u → K z w v → Range.Precedes K u b → Range.Precedes K v b →
    ∃ a h s t c, K a h s ∧ K h a t ∧ K s t c ∧ K u v c ∧ Range.Precedes K s b
```

### [it_at_unit](ReturnInteriorRead.lean#L70)

Theorem

```lean
theorem it_at_unit (r : ReturnsAt K e f o) (h : it_copy K) : it_read K e
```

## ReturnInteriorScale

### [it_contract](ReturnInteriorScale.lean#L41)

Theorem

```lean
theorem it_contract (r : ReturnsAt K e f o) (fd : Adjoint (Links K) e f d d)
    (fv : Adjoint (Links K) e f v v) (dv : Times (Links K) e f d v u)
    (ve : Range.Precedes K v e) : Range.Precedes K u d
```

### [it_tight](ReturnInteriorScale.lean#L55)

Theorem

```lean
theorem it_tight (r : ReturnsAt K e f o) (fd : Adjoint (Links K) e f d d)
    (fv : Adjoint (Links K) e f v v) (dv : Times (Links K) e f d v u)
    (id' : UnitInterior (Links K) d) (nv : ¬ Origin (Links K) v) :
    ¬ Range.Precedes K v u
```

### [it_product](ReturnInteriorScale.lean#L72)

Theorem

```lean
theorem it_product (r : ReturnsAt K e f o) (xy : K x y d) (zw : K z w v)
    (dv : Times (Links K) e f d v u) (fu : Adjoint (Links K) e f u u) :
    ∃ a, K a e u ∧ K e a u
```

### [it_cancel](ReturnInteriorScale.lean#L86)

Theorem

```lean
theorem it_cancel (r : ReturnsAt K e f o)
    (fd : Adjoint (Links K) e f d d) (id' : UnitInterior (Links K) d)
    (fv : Adjoint (Links K) e f v v) (nv : ¬ Origin (Links K) v) (ve : Range.Precedes K v e)
    (dv : Times (Links K) e f d v u) (ah : K a h s) (ha : K h a t)
    (st : K s t c) (uv : K u v c) (safe : ¬ UnitExterior (Links K) s) :
    ∃ z, Times (Links K) e f z z d
```

## ReturnInteriorColumn

### [it_column](ReturnInteriorColumn.lean#L42)

Definition

```lean
def it_column (K : X → X → X → Prop) (e v b : X) :=
  ∀ x u, K x e u → K e x u →
    Range.Precedes K u b → ¬ Range.Precedes K b u →
    Range.Precedes K u v → ¬ Range.Precedes K v u →
    ∃ a h s t c, K a h s ∧ K h a t ∧ K s t c ∧ K u v c ∧
      ¬ (Range.Precedes K e s ∧ ¬ Range.Precedes K s e)
```

### [it_force](ReturnInteriorColumn.lean#L49)

Theorem

```lean
theorem it_force (r : ReturnsAt K e f o)
    (zw : K z w v) (wz : K w z v) (nv : ¬ Origin (Links K) v)
    (ve : Range.Precedes K v e) (nb : ¬ Origin (Links K) b)
    (test : it_column K e v b) : cl_full K
```

### [it_uniform](ReturnInteriorColumn.lean#L72)

Theorem

```lean
theorem it_uniform (r : ReturnsAt K e f o) (full : cl_full K)
    (xy : K x y u) (zw : K z w v) :
    ∃ a s t, K a e s ∧ K e a t ∧ SameProbes (Links K) u v s t ∧
      (∀ c, (K u v c ↔ K s t c) ∧ (K v u c ↔ K t s c)) ∧
      (Range.Precedes K u v → Range.Precedes K u s ∧ Range.Precedes K s v) ∧
      ∀ b, Range.Precedes K u b → Range.Precedes K v b →
        Range.Precedes K s b ∧ Range.Precedes K t b ∧
        (¬ Range.Precedes K b u → ¬ Range.Precedes K b s ∧ ¬ Range.Precedes K b t)
```

### [it_copy_iff](ReturnInteriorColumn.lean#L95)

Theorem

```lean
theorem it_copy_iff (r : ReturnsAt K e f o) : it_copy K ↔ cl_full K
```

### [it_column_iff](ReturnInteriorColumn.lean#L102)

Theorem

```lean
theorem it_column_iff (r : ReturnsAt K e f o)
    (zw : K z w v) (wz : K w z v) (nv : ¬ Origin (Links K) v)
    (ve : Range.Precedes K v e) (nb : ¬ Origin (Links K) b) :
    it_column K e v b ↔ cl_full K
```

## ReturnInteriorPatch

### [it_below](ReturnInteriorPatch.lean#L39)

Definition

```lean
def it_below (K : X → X → X → Prop) (b u : X) :=
  Range.Precedes K u b ∧ ¬ Range.Precedes K b u
```

### [it_patch](ReturnInteriorPatch.lean#L44)

Definition

```lean
def it_patch (K : X → X → X → Prop) (U : X → Prop) :=
  ∀ c, (∃ x y z w u v, K x y u ∧ K z w v ∧ U u ∧ U v ∧ K u v c) ↔
    ∃ a h s t, K a h s ∧ K h a t ∧ U s ∧ U t ∧ K s t c
```

### [it_open](ReturnInteriorPatch.lean#L48)

Theorem

```lean
theorem it_open (r : ReturnsAt K e f o) (full : cl_full K) (b : X) :
    it_patch K (it_below K b)
```

### [it_small](ReturnInteriorPatch.lean#L59)

Theorem

```lean
theorem it_small (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b) :
    ∃ v y, K y e v ∧ K e y v ∧ ¬ Origin (Links K) v ∧
      Range.Precedes K v e ∧ it_below K b v
```

### [it_near](ReturnInteriorPatch.lean#L74)

Theorem

```lean
theorem it_near (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (test : ∀ x y u v c, K x e u → K e x u → K y e v → K e y v →
      it_below K b u → it_below K b v → K u v c →
      ∃ a h s t, K a h s ∧ K h a t ∧ K s t c ∧ ¬ UnitExterior (Links K) s) :
    cl_full K
```

### [it_region](ReturnInteriorPatch.lean#L86)

Theorem

```lean
theorem it_region (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    {U : X → Prop} (small : ∀ u, it_below K b u → U u)
    (safe : ∀ u, U u → ¬ UnitExterior (Links K) u)
    (test : it_patch K U) : cl_full K
```

### [it_patch_iff](ReturnInteriorPatch.lean#L98)

Theorem

```lean
theorem it_patch_iff (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e) : it_patch K (it_below K b) ↔ cl_full K
```

### [it_ball_iff](ReturnInteriorPatch.lean#L106)

Theorem

```lean
theorem it_ball_iff (r : ReturnsAt K e f o) :
    it_patch K (UnitInterior (Links K)) ↔ cl_full K
```

## ReturnInteriorStep

### [it_step](ReturnInteriorStep.lean#L43)

Definition

```lean
def it_step (K : X → X → X → Prop) (U S T : X → Prop) :=
  (∀ x, Growth.Step K S x → T x) ∧
  ∀ c, (∃ u v, cl_emits K S u ∧ cl_emits K S v ∧ U u ∧ U v ∧ K u v c) →
    ∃ a h s t, T a ∧ T h ∧ T s ∧ T t ∧ T c ∧ K a h s ∧ K h a t ∧ U s ∧ U t ∧ K s t c
```

### [it_install](ReturnInteriorStep.lean#L50)

Theorem

```lean
theorem it_install (r : ReturnsAt K e f o) (large : cl_larger K S T) :
    ∀ b, it_step K (it_below K b) S (Growth.Step K T)
```

### [it_extend](ReturnInteriorStep.lean#L73)

Theorem

```lean
theorem it_extend (r : ReturnsAt K e f o) (full : cl_full K)
    (fs : Batch S) (live : ∃ x, S x) :
    ∃ T, cl_larger K S T ∧ ∀ b, it_step K (it_below K b) S T
```

### [it_three](ReturnInteriorStep.lean#L89)

Theorem

```lean
theorem it_three (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e)
    (step : ∀ x y, ∃ S T : X → Prop, S e ∧ S x ∧ S y ∧ it_step K (it_below K b) S T) : cl_full K
```

### [it_steps_iff](ReturnInteriorStep.lean#L99)

Theorem

```lean
theorem it_steps_iff (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e) :
    (∀ x y, ∃ T, Batch T ∧ it_step K (it_below K b)
      (fun z => (z=e ∨ z=x) ∨ z=y) T) ↔ cl_full K
```

## ReturnInteriorTrial

### [it_test](ReturnInteriorTrial.lean#L41)

Definition

```lean
def it_test (Q : X → X → Prop) (e f o : X) :=
  let K := fj_eval Q e f o
  Trial (kp_seed Q e o) e f o ∧ Equivalent Q (Links K) ∧
    (∃ x y, Q x y) ∧ ∀ x y, ∃ T, Batch T ∧
      it_step K (it_below K e) (fun z => (z=e ∨ z=x) ∨ z=y) T
```

### [it_cell](ReturnInteriorTrial.lean#L47)

Theorem

```lean
theorem it_cell (g : it_test Q e f o) : fj_cell Q e o (fj_eval Q e f o)
```

### [it_answer](ReturnInteriorTrial.lean#L54)

Theorem

```lean
theorem it_answer (h : fj_cell Q e o K) :
    ∃ f, ReturnsAt K e f o ∧ (fj_datum Q ↔ cl_full K) ∧ (fj_twice Q e o ↔ cl_full K)
```

### [it_trial](ReturnInteriorTrial.lean#L63)

Theorem

```lean
theorem it_trial : it_test Q e f o ↔ fj_test Q e f o
```

### [it_growth](ReturnInteriorTrial.lean#L78)

Theorem

```lean
theorem it_growth (h : it_test Q e f o) :
    let K := fj_eval Q e f o
    fj_datum Q ∧ fj_twice Q e o ∧ WholeComparison K ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ it_copy K ∧
      (∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → t=z) ∧
      (∀ S : X → Prop, Batch S → (∃ x, S x) →
        ∃ T, cl_larger K S T ∧ ∀ b, it_step K (it_below K b) S T) ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false)
```

## ReturnInteriorRun

### [it_run](ReturnInteriorRun.lean#L40)

Definition

```lean
def it_run (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ it_test R E F O ∧
    ir_carry G K (fj_eval R E F O) ∧ ir_carry G L (sh_table (fj_eval R E F O))
```

### [it_run_iff](ReturnInteriorRun.lean#L46)

Theorem

```lean
theorem it_run_iff : it_run Q e K L ↔ fj_run Q e K L
```

### [it_solution](ReturnInteriorRun.lean#L53)

Theorem

```lean
theorem it_solution : fj_datum Q ↔ ∃ e K L, it_run Q e K L
```

### [it_selection](ReturnInteriorRun.lean#L56)

Theorem

```lean
theorem it_selection (q : fj_datum Q) :
    it_run Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [it_again](ReturnInteriorRun.lean#L61)

Theorem

```lean
theorem it_again (h : it_run Q e K L) :
    fj_datum Q ∧ it_run (Links K) e K L ∧ it_run (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K)
```

### [it_table](ReturnInteriorRun.lean#L70)

Theorem

```lean
theorem it_table : ir_table K ↔ ∃ e L, it_run (Links K) e K L
```

## ReturnInteriorFixed

### [it_law](ReturnInteriorFixed.lean#L41)

Definition

```lean
def it_law (K : X → X → X → Prop) :=
  (∃ L, FullReply K L ∧ Expands K L) ∧ it_patch K (UnitInterior (Links K))
```

### [it_fixed](ReturnInteriorFixed.lean#L44)

Theorem

```lean
theorem it_fixed : it_law K ↔ cl_datum K
```

### [it_raw](ReturnInteriorFixed.lean#L55)

Theorem

```lean
theorem it_raw : it_law K ↔ (∃ L, FullReply K L ∧ Expands K L) ∧ it_copy K
```

### [it_link](ReturnInteriorFixed.lean#L69)

Theorem

```lean
theorem it_link : it_law K ↔ Thin (Links K) ∧ ∃ e L, it_run (Links K) e K L
```

### [it_motion](ReturnInteriorFixed.lean#L72)

Theorem

```lean
theorem it_motion (h : fj_cell Q e o K) :
    (it_law K ↔ fj_twice Q e o) ∧
    (fj_twice Q e o ↔ it_patch K (UnitInterior (Links K))) ∧
    (it_law K ↔ fj_datum Q)
```

### [it_record](ReturnInteriorFixed.lean#L81)

Theorem

```lean
theorem it_record (h : it_law K) (n : Nat) :
    fold_record K n
      (it_law K ∧ it_patch K (UnitInterior (Links K)) ∧ it_copy K ∧
       (∃ e L, it_run (Links K) e K L ∧ it_run (Links L) e K L ∧
         Agree K (Dual (Links K) e true) ∧ Agree L (Dual (Links K) e false)) ∧
       (∀ (Y : Type) (A : Y → Y → Y → Prop),
         it_law A ↔ Thin (Links A) ∧ ∃ i B, it_run (Links A) i A B) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y) (A : Y → Y → Y → Prop),
         fj_cell R i j A → (fj_twice R i j ↔ it_patch A (UnitInterior (Links A)))) ∧
       (∀ j P, fold_record K j P ↔ P))
```

## ReturnInteriorHistory

### [it_history](ReturnInteriorHistory.lean#L42)

Theorem

```lean
theorem it_history (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e) (A : Nat → X → Prop) (cover : ∀ x, ∃ n, A n x)
    (step : ∀ n, it_step K (it_below K b) (A n) (A (n+1))) : it_law K
```

### [it_two_steps](ReturnInteriorHistory.lean#L59)

Theorem

```lean
theorem it_two_steps (r : ReturnsAt K e f o)
    (one : cl_larger K S T) (two : cl_larger K T U) :
    cl_larger K S U ∧ ∀ b, it_step K (it_below K b) S U
```

### [it_even](ReturnInteriorHistory.lean#L79)

Theorem

```lean
theorem it_even (r : ReturnsAt K e f o) (A : Nat → X → Prop)
    (cover : ∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x)
    (steps : ∀ n, cl_larger K (A n) (A (n+1))) :
    ∃ B : Nat → X → Prop, B 0 = A 0 ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → B n x) ∧
      ∀ n, cl_larger K (B n) (B (n+1)) ∧ ∀ b, it_step K (it_below K b) (B n) (B (n+1))
```

## ReturnInteriorExamples

### [it_closed](ReturnInteriorExamples.lean#L42)

Theorem

```lean
theorem it_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e : X) (A : Nat → X → Prop),
      it_law K ∧ it_run (Links K) e K L ∧ it_run (Links L) e K L ∧
      (∀ b, it_patch K (it_below K b)) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧
        ∀ b, it_step K (it_below K b) (A n) (A (n+1))) ∧
      (∀ n, fold_record K n (it_law K ∧ it_copy K ∧
        (∀ (Y : Type) (B : Y → Y → Y → Prop),
          it_law B ↔ Thin (Links B) ∧ ∃ i C, it_run (Links B) i B C) ∧
        (∀ j P, fold_record K j P ↔ P)))
```

### [it_gap_closed](ReturnInteriorExamples.lean#L70)

Theorem

```lean
theorem it_gap_closed :
    ∃ (X : Type) (Q : X → X → Prop) (K : X → X → X → Prop) (e o : X),
      fj_cell Q e o K ∧ Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ Expands K K ∧ (∃ L, FullReply K L ∧ Expands K L) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      (∀ b, ¬ Origin (Links K) b → Range.Precedes K b e →
        ¬ it_patch K (it_below K b) ∧
        ¬ ∃ A : Nat → X → Prop, (∀ x, ∃ n, A n x) ∧
          ∀ n, it_step K (it_below K b) (A n) (A (n+1))) ∧
      ¬ it_patch K (UnitInterior (Links K)) ∧ ¬ it_copy K ∧ ¬ fj_twice Q e o ∧ ¬ fj_datum Q
```
