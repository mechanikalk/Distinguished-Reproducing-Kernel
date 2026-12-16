# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [language-audit.json](language-audit.json).

## ReturnLanguageSentence

### [ptl_sentence](ReturnLanguageSentence.lean#L9)

Definition

```lean
def ptl_sentence {X : Type} (Q : X → X → Prop) : Prop :=
  let empty (x : X) := ∀ y, ¬ Q x y
  let radial (x y : X) := x = y ∨ ¬ ∃ t, Q x t ∧ Q y t
  let same (k x y : X) := ∀ t, radial k t → (Q x t ↔ Q y t)
  let row (x y : X) := ∀ t, Q x t ↔ Q y t
  let aligned (x y : X) := ∃ z, radial x z ∧ row z y
  let quiet (k x : X) := ∀ t, radial k t → ¬ Q x t

  -- An arrow x → y agrees with k → a at every common neighbor.
  let link (k a x y : X) :=
    aligned x y ∧ ∀ t, Q k t → Q x t → ∃ w, aligned t w ∧ Q a w ∧ Q y w
  ∃ e o : X,
    let trace (a x y : X) :=
      (empty x → empty y) ∧ link e a x y ∧
      ∀ u, (∃ t, Q e t ∧ Q u t) → ∃ v, link e a u v ∧ link u v x y
    let line (a : X) :=
      (∀ x, ∃ y, trace a x y) ∧ (∀ y, ∃ x, trace a x y) ∧
      ∀ x y, trace a x y → ∀ k, aligned k x ↔ aligned k y
    let pair (a b : X) :=
      line a ∧ line b ∧
      ∀ x y u v, trace a x u → trace b y v → (Q x y ↔ Q u v)

    -- 1. Read edges backwards out of the reference direction.
    let reverse := ∀ a b, radial e a → Q a b → Q b a

    -- 2. Build the shift from a grid of comparisons.
    let corner (f d : X) := same e e d ∧ same f f d
    let grid (f a b z : X) :=
      radial e a ∧ radial e b ∧ same e a z ∧
      ∃ d w, corner f d ∧ radial d w ∧ same e b w ∧ same f z w
    let plus (f a b c : X) :=
      radial e c ∧ ∃ z d, grid f a b z ∧ corner f d ∧ same d z c
    let step (f x y : X) :=
      ∃ a b c d u v, grid f a b e ∧ grid f c d x ∧
        plus f a c u ∧ plus f b d v ∧ grid f u v y
    let shift :=
      ∃ f a, (∀ x, ∃ y, step f x y) ∧ (∀ y, ∃ x, step f x y) ∧
        (∀ k x y u v, ¬ empty k → step f x u → step f y v → (same k x y ↔ same k u v)) ∧
        step f a o ∧ Q a e ∧ step f o e ∧
        (∀ t, quiet e t → (∃ x, Q x t) → ∃ u v, step f u v ∧ Q u t ∧ Q v t) ∧
        ∀ x y, step f x y → Q x e ∨ ∃ t, radial e t ∧ Q y t

    -- 3. Two quiet comparisons recover the axis.
    let twice (x : X) := ∃ y, ¬ empty y ∧ quiet e y ∧ quiet y x
    let axis := twice e ∧ ∀ x, twice x → ∀ a, radial e a → radial a x

    -- 4. Compare two columns under every paired trace.
    let hit (i x k : X) := ∃ t, trace i k t ∧ Q x t
    let column (k a x y : X) := ∀ i j, pair i j → (hit i x k ↔ hit i y a)
    let directions :=
      ∃ f, ∀ x, ∃ y a b,
        let turn (u v : X) := column e a u v ∧ column f b u v
        (∀ z, ∃ v, turn z v) ∧ (∀ v, ∃ z, turn z v) ∧
        (∀ s t u v, turn s u → turn t v → (Q s t ↔ Q u v)) ∧
        turn x y ∧ radial e y ∧
        ∀ h, radial e h → h = o ∨
          ∃ i, pair h i ∧ trace h e h ∧
            ∃ s t u v, Q s t ∧ (∃ w, trace h s w ∧ turn w u) ∧
              (∃ w, turn t w ∧ trace i w v) ∧ Q u v

    -- 5. Choose two meetings together. Test a crossed edge if both final steps start at e.
    let walk (a b d : X) :=
      ∃ z k, pair z k ∧ pair d d ∧ trace z e z ∧ trace k b z ∧ trace d b a
    let meetings :=
      ∀ a h, radial e a → radial e h → a = o ∨ h = o ∨
        ∃ b k d j, walk a b d ∧ walk h k j ∧
          (b = e → k = e → ∃ x y z w, Q x y ∧
            (∃ u, trace d x u ∧ trace j u z) ∧ (∃ u, trace j y u ∧ trace d u w) ∧ Q z w)

    -- 6. Two steps of a single common action end incident to their starting point.
    let doubleStep := ∃ d x y z, pair d d ∧ trace d x y ∧ trace d y z ∧ Q z x
    reverse ∧ shift ∧ axis ∧ directions ∧ meetings ∧ doubleStep
```

## ReturnLanguageTable

### [ptl_cells](ReturnLanguageTable.lean#L7)

Definition

```lean
def ptl_cells {X : Type} (K : X → X → X → Prop) : Prop :=
  ∃ o e, (∀ x, K o x e) ∧
    ∀ x y d, K x y d → ∃ a b s t u,
      K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ (x = y → a = b)
```

## ReturnLanguageDatum

### [ptl_literal](ReturnLanguageDatum.lean#L37)

Theorem

```lean
theorem ptl_literal : ptl_sentence Q = fc_sentence Q
```

### [ptl_datum](ReturnLanguageDatum.lean#L39)

Theorem

```lean
theorem ptl_datum : ptl_sentence Q ↔ ir_datum Q
```

### [ptl_two](ReturnLanguageDatum.lean#L43)

Theorem

```lean
theorem ptl_two (g : ir_base Q e o) :
    sc_cycle Q e o ↔
      (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ sc_repeat Q e o
```

### [ptl_short](ReturnLanguageDatum.lean#L65)

Theorem

```lean
theorem ptl_short : ptl_sentence Q ↔ ∃ e o, ir_base Q e o ∧
    (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ sc_repeat Q e o
```

## ReturnLanguageLaw

### [ptl_comparison](ReturnLanguageLaw.lean#L35)

Theorem

```lean
theorem ptl_comparison (w : WholeComparison K) :
    ptl_sentence (Links K) ↔ cl_datum K
```

### [ptl_cell_iff](ReturnLanguageLaw.lean#L44)

Theorem

```lean
theorem ptl_cell_iff (r : ReturnsAt K e f o) : ptl_cells K ↔ pp_cells K e
```

### [ptl_loop](ReturnLanguageLaw.lean#L51)

Theorem

```lean
theorem ptl_loop (w : WholeComparison K) : ptl_sentence (Links K) ↔ ptl_cells K
```

### [ptl_growth](ReturnLanguageLaw.lean#L57)

Theorem

```lean
theorem ptl_growth (w : WholeComparison K) :
    ptl_cells K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

### [ptl_return](ReturnLanguageLaw.lean#L63)

Theorem

```lean
theorem ptl_return : Thin (Links K) ∧ ir_table K ↔ WholeComparison K ∧ ptl_cells K
```

## ReturnLanguageSum

### [ptl_sum](ReturnLanguageSum.lean#L39)

Definition

```lean
def ptl_sum (Q : X → X → Prop) (e x y z : X) :=
  ∃ f,
    let T := AddPoint Q e f
    (∀ a b, ∃ c, T a b c) ∧
    (∀ u, Origin Q u → ∀ a, T u a a ∧ T a u a) ∧
    (∀ k a u b v c w, ¬ Origin Q k → Same Q k a u → Same Q k b v →
      T a b c → T u v w → Same Q k c w) ∧ T x y z
```

### [ptl_sum_iff](ReturnLanguageSum.lean#L47)

Theorem

```lean
theorem ptl_sum_iff (h : fc_basis Q e o) (x y z : X) :
    ptl_sum Q e x y z ↔ IntrinsicSum Q x y z
```

## ReturnLanguageScale

### [ptl_scale](ReturnLanguageScale.lean#L37)

Definition

```lean
def ptl_scale (Q : X → X → Prop) (e a x y : X) :=
  Radial Q e a ∧ ((Origin Q a ∧ Origin Q y) ∨
    (¬ Origin Q a ∧ ∃ w, fc_trace Q e a x w ∧ SameRow Q w y))
```

### [ptl_scale_iff](ReturnLanguageScale.lean#L41)

Theorem

```lean
theorem ptl_scale_iff (h : fc_basis Q e o) (a x y : X) :
    ptl_scale Q e a x y ↔ ProjectiveScale Q e a x y
```

## ReturnLanguageArithmetic

### [ptl_plus](ReturnLanguageArithmetic.lean#L35)

Definition

```lean
def ptl_plus (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧ ptl_sum Q e x y z
```

### [ptl_times](ReturnLanguageArithmetic.lean#L38)

Definition

```lean
def ptl_times (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e y ∧ Radial Q e z ∧ ptl_scale Q e x y z
```

### [ptl_pair](ReturnLanguageArithmetic.lean#L41)

Definition

```lean
def ptl_pair (Q : X → X → Prop) (e x y z : X) :=
  Radial Q e z ∧ ∀ s v, ptl_scale Q e s y v → (Q z s ↔ Q x v)
```

### [ptl_add](ReturnLanguageArithmetic.lean#L44)

Theorem

```lean
theorem ptl_add (h : fc_basis Q e o) (x y z : X) :
    ptl_plus Q e x y z ↔ Projective.plus Q e x y z
```

### [ptl_mul](ReturnLanguageArithmetic.lean#L48)

Theorem

```lean
theorem ptl_mul (h : fc_basis Q e o) (x y z : X) :
    ptl_times Q e x y z ↔ Projective.times Q e x y z
```

### [ptl_pairing](ReturnLanguageArithmetic.lean#L59)

Theorem

```lean
theorem ptl_pairing (h : fc_basis Q e o) (x y z : X) :
    ptl_pair Q e x y z ↔ Projective.pairing Q e x y z
```

## ReturnLanguageForms

### [ptl_minus](ReturnLanguageForms.lean#L34)

Definition

```lean
def ptl_minus (Q : X → X → Prop) (e x y z : X) := ptl_plus Q e y z x
```

### [ptl_inverse](ReturnLanguageForms.lean#L36)

Definition

```lean
def ptl_inverse (Q : X → X → Prop) (e x y : X) := ptl_times Q e x y e
```

### [ptl_star](ReturnLanguageForms.lean#L38)

Definition

```lean
def ptl_star (Q : X → X → Prop) (e x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∀ w, Radial Q e w →
    (Q w x ↔ ∃ c, ptl_times Q e w y c ∧ ∃ u, Origin Q u ∧ ptl_plus Q e e c u)
```

### [ptl_positive](ReturnLanguageForms.lean#L42)

Definition

```lean
def ptl_positive (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_pair Q e x y a ∧ ptl_plus Q e e a z
```

### [ptl_negative](ReturnLanguageForms.lean#L45)

Definition

```lean
def ptl_negative (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_pair Q e x y a ∧ ptl_minus Q e e a z
```

### [ptl_sub](ReturnLanguageForms.lean#L48)

Theorem

```lean
theorem ptl_sub (h : fc_basis Q e o) (x y z : X) :
    ptl_minus Q e x y z ↔ Projective.minus Q e x y z
```

### [ptl_inv](ReturnLanguageForms.lean#L51)

Theorem

```lean
theorem ptl_inv (h : fc_basis Q e o) (x y : X) :
    ptl_inverse Q e x y ↔ Projective.inverse Q e x y
```

### [ptl_conjugate](ReturnLanguageForms.lean#L54)

Theorem

```lean
theorem ptl_conjugate (h : fc_basis Q e o) (x y : X) :
    ptl_star Q e x y ↔ Projective.star Q e x y
```

### [ptl_pos](ReturnLanguageForms.lean#L63)

Theorem

```lean
theorem ptl_pos (h : fc_basis Q e o) : Agree (ptl_positive Q e) (Projective.form Q e true)
```

### [ptl_neg](ReturnLanguageForms.lean#L66)

Theorem

```lean
theorem ptl_neg (h : fc_basis Q e o) : Agree (ptl_negative Q e) (Projective.form Q e false)
```

## ReturnLanguageDual

### [ptl_cube](ReturnLanguageDual.lean#L34)

Definition

```lean
def ptl_cube (Q : X → X → Prop) (e a z : X) :=
  ∃ b, ptl_times Q e a a b ∧ ptl_times Q e b a z
```

### [ptl_compact](ReturnLanguageDual.lean#L37)

Definition

```lean
def ptl_compact (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_positive Q e x y a ∧ ptl_cube Q e a z
```

### [ptl_hyperbolic](ReturnLanguageDual.lean#L40)

Definition

```lean
def ptl_hyperbolic (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_negative Q e x y a ∧ ∃ d, ptl_cube Q e a d ∧
    ((Origin Q d ∧ Origin Q z) ∨ ptl_inverse Q e d z)
```

### [ptl_cubic](ReturnLanguageDual.lean#L44)

Theorem

```lean
theorem ptl_cubic (h : fc_basis Q e o) (a z : X) : ptl_cube Q e a z ↔ Cube Q e a z
```

### [ptl_cp](ReturnLanguageDual.lean#L47)

Theorem

```lean
theorem ptl_cp (h : fc_basis Q e o) : Agree (ptl_compact Q e) (Dual Q e true)
```

### [ptl_ch](ReturnLanguageDual.lean#L50)

Theorem

```lean
theorem ptl_ch (h : fc_basis Q e o) : Agree (ptl_hyperbolic Q e) (Dual Q e false)
```

### [ptl_power](ReturnLanguageDual.lean#L56)

Definition

```lean
def ptl_power (Q : X → X → Prop) (e x : X) (n : Nat) (z : X) : Prop :=
  Nat.rec (motive:=fun _ => X → Prop) (fun y => Radial Q e x ∧ y=e)
    (fun _ prev b => ∃ a, prev a ∧ ptl_times Q e a x b) n z
```

### [ptl_pow](ReturnLanguageDual.lean#L60)

Theorem

```lean
theorem ptl_pow (h : fc_basis Q e o) (x : X) (n : Nat) (z : X) :
    ptl_power Q e x n z ↔ Projective.power Q e x n z
```

## ReturnLanguageMeasure

### [ptl_metric](ReturnLanguageMeasure.lean#L36)

Definition

```lean
def ptl_metric (Q : X → X → Prop) (e : X) (F : X → X → X → Prop) (x y q t : X) :=
  ∃ d, (∃ a, F x x a ∧ ∃ b, F y y b ∧ ptl_times Q e a b d) ∧
    ∃ r, ptl_inverse Q e d r ∧ ∃ a, F x y a ∧ ∃ b, ptl_star Q e a b ∧
      ∃ c, ptl_times Q e a b c ∧ ptl_times Q e c r t ∧ ptl_minus Q e e t q
```

### [ptl_metric_iff](ReturnLanguageMeasure.lean#L41)

Theorem

```lean
theorem ptl_metric_iff (h : fc_basis Q e o) {sign : Bool} {F : X → X → X → Prop}
    (form : Agree F (Projective.form Q e sign)) (x y q t : X) :
    ptl_metric Q e F x y q t ↔ Projective.metric Q e sign x y q t
```

### [ptl_cpq](ReturnLanguageMeasure.lean#L52)

Definition

```lean
def ptl_cpq (Q : X → X → Prop) (e x y q : X) :=
  ∃ t, ptl_metric Q e (ptl_positive Q e) x y q t
```

### [ptl_cps](ReturnLanguageMeasure.lean#L55)

Definition

```lean
def ptl_cps (Q : X → X → Prop) (e x y t : X) :=
  ∃ q, ptl_metric Q e (ptl_positive Q e) x y q t
```

### [ptl_chq](ReturnLanguageMeasure.lean#L58)

Definition

```lean
def ptl_chq (Q : X → X → Prop) (e x y q : X) :=
  ∃ t, ptl_metric Q e (ptl_negative Q e) x y q t
```

### [ptl_chs](ReturnLanguageMeasure.lean#L61)

Definition

```lean
def ptl_chs (Q : X → X → Prop) (e x y t : X) :=
  ∃ q, ptl_metric Q e (ptl_negative Q e) x y q t
```

### [ptl_measure](ReturnLanguageMeasure.lean#L64)

Theorem

```lean
theorem ptl_measure (h : fc_basis Q e o) :
    Agree (ptl_cpq Q e) (Projective.quadrance Q e true) ∧
    Agree (ptl_cps Q e) (Projective.spread Q e true) ∧
    Agree (ptl_chq Q e) (Projective.quadrance Q e false) ∧
    Agree (ptl_chs Q e) (Projective.spread Q e false)
```

## ReturnLanguageLogicTable

### [ptl_strip_mul](ReturnLanguageLogicTable.lean#L37)

Theorem

```lean
theorem ptl_strip_mul (s : OrbitSource K e f o) (x y z : X) :
    StripProduct (Links K) e f x y z ↔ Projective.times (Links K) e x y z
```

### [ptl_strip_add](ReturnLanguageLogicTable.lean#L42)

Theorem

```lean
theorem ptl_strip_add (s : OrbitSource K e f o) (x y z : X) :
    StripSum (Links K) e f x y z ↔ Projective.plus (Links K) e x y z
```

### [ptl_strip_sub](ReturnLanguageLogicTable.lean#L47)

Theorem

```lean
theorem ptl_strip_sub (s : OrbitSource K e f o) (x y z : X) :
    StripDifference (Links K) e f x y z ↔ Projective.minus (Links K) e x y z
```

### [ptl_table_bit](ReturnLanguageLogicTable.lean#L52)

Theorem

```lean
theorem ptl_table_bit (s : OrbitSource K e f o) (x : X) :
    AtBit K x ↔ Projective.bit (Links K) e x
```

### [ptl_logic_chart](ReturnLanguageLogicTable.lean#L58)

Theorem

```lean
theorem ptl_logic_chart (s : OrbitSource K e f o) {W : X → X → Prop} {P : Prop}
    (read : ∀ {b c}, OrbitSource K e b c → (W e b ↔ P)) :
    (∃ a b c, OrbitSource K a b c ∧ W a b) ↔ P
```

### [ptl_table_and](ReturnLanguageLogicTable.lean#L67)

Theorem

```lean
theorem ptl_table_and (s : OrbitSource K e f o) (x y z : X) :
    TableConjunction K x y z ↔ Projective.both (Links K) e x y z
```

### [ptl_table_or](ReturnLanguageLogicTable.lean#L73)

Theorem

```lean
theorem ptl_table_or (s : OrbitSource K e f o) (x y z : X) :
    TableDisjunction K x y z ↔ Projective.either (Links K) e x y z
```

### [ptl_table_not](ReturnLanguageLogicTable.lean#L81)

Theorem

```lean
theorem ptl_table_not (s : OrbitSource K e f o) (x z : X) :
    TableNegation K x z ↔
      Projective.bit (Links K) e x ∧ Projective.minus (Links K) e e x z
```

## ReturnLanguageLogicBridge

### [ptl_logic_witness](ReturnLanguageLogicBridge.lean#L39)

Theorem

```lean
theorem ptl_logic_witness (h : fc_basis Q e o) :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      ReturnsAt T E F O ∧ Bridge Q (Links T) G ∧ G e E ∧ G o O
```

### [ptl_logic_unit](ReturnLanguageLogicBridge.lean#L48)

Theorem

```lean
theorem ptl_logic_unit (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) (dx : G x U) :
    x=e ↔ AtUnit T U
```

### [ptl_logic_transport](ReturnLanguageLogicBridge.lean#L63)

Theorem

```lean
theorem ptl_logic_transport (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) :
    (∀ {x u}, G x u → (Projective.bit Q e x ↔ AtBit T u)) ∧
    ir_carry G (Projective.both Q e) (TableConjunction T) ∧
    ir_carry G (Projective.either Q e) (TableDisjunction T) ∧
    ∀ {x z u w}, G x u → G z w →
      (Projective.bit Q e x ∧ Projective.minus Q e e x z ↔ TableNegation T u w)
```

## ReturnLanguageLogic

### [ptl_bit](ReturnLanguageLogic.lean#L40)

Definition

```lean
def ptl_bit (Q : X → X → Prop) (e x : X) := ptl_times Q e x x x
```

### [ptl_both](ReturnLanguageLogic.lean#L42)

Definition

```lean
def ptl_both (Q : X → X → Prop) (e x y z : X) :=
  ptl_bit Q e x ∧ ptl_bit Q e y ∧ ptl_times Q e x y z
```

### [ptl_either](ReturnLanguageLogic.lean#L46)

Definition

```lean
def ptl_either (Q : X → X → Prop) (e x y z : X) :=
  ptl_bit Q e x ∧ ptl_bit Q e y ∧
    ∃ a b, ptl_plus Q e x y a ∧ ptl_times Q e x y b ∧ ptl_plus Q e b z a
```

### [ptl_not](ReturnLanguageLogic.lean#L50)

Definition

```lean
def ptl_not (Q : X → X → Prop) (e x z : X) :=
  ptl_bit Q e x ∧ ptl_plus Q e x z e
```

### [ptl_implies](ReturnLanguageLogic.lean#L53)

Definition

```lean
def ptl_implies (Q : X → X → Prop) (e x y z : X) :=
  ∃ u, ptl_not Q e x u ∧ ptl_either Q e u y z
```

### [ptl_bit_iff](ReturnLanguageLogic.lean#L56)

Theorem

```lean
theorem ptl_bit_iff (h : fc_basis Q e o) (x : X) :
    ptl_bit Q e x ↔ Projective.bit Q e x
```

### [ptl_both_iff](ReturnLanguageLogic.lean#L59)

Theorem

```lean
theorem ptl_both_iff (h : fc_basis Q e o) (x y z : X) :
    ptl_both Q e x y z ↔ Projective.both Q e x y z
```

### [ptl_either_iff](ReturnLanguageLogic.lean#L63)

Theorem

```lean
theorem ptl_either_iff (h : fc_basis Q e o) (x y z : X) :
    ptl_either Q e x y z ↔ Projective.either Q e x y z
```

### [ptl_not_iff](ReturnLanguageLogic.lean#L69)

Theorem

```lean
theorem ptl_not_iff (h : fc_basis Q e o) (x z : X) :
    ptl_not Q e x z ↔ Projective.bit Q e x ∧ Projective.minus Q e e x z
```

### [ptl_gates](ReturnLanguageLogic.lean#L75)

Theorem

```lean
theorem ptl_gates (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) :
    (∀ {x u}, G x u → (ptl_bit Q e x ↔ AtBit T u)) ∧
    ir_carry G (ptl_both Q e) (TableConjunction T) ∧
    ir_carry G (ptl_either Q e) (TableDisjunction T) ∧
    (∀ {x z u w}, G x u → G z w → (ptl_not Q e x z ↔ TableNegation T u w)) ∧
    ir_carry G (ptl_implies Q e) (TableImplication T)
```

## ReturnLanguageLogicMeaning

### [ptl_values](ReturnLanguageLogicMeaning.lean#L39)

Theorem

```lean
theorem ptl_values (h : fc_basis Q e o) (x : X) :
    ptl_bit Q e x ↔ x=o ∨ x=e
```

### [ptl_reads](ReturnLanguageLogicMeaning.lean#L51)

Theorem

```lean
theorem ptl_reads (h : fc_basis Q e o) (r : ReturnsAt T E F O)
    (g : Bridge Q (Links T) G) (de : G e E) (dx : G x U) (P : Prop) :
    ptl_bit Q e x ∧ (P ↔ x=e) ↔ ReadsBit T P U
```

### [ptl_readable](ReturnLanguageLogicMeaning.lean#L59)

Theorem

```lean
theorem ptl_readable (h : fc_basis Q e o) (P : Prop) :
    (∃ x, ptl_bit Q e x ∧ (P ↔ x=e)) ↔ P ∨ ¬ P
```

### [ptl_connectives](ReturnLanguageLogicMeaning.lean#L72)

Theorem

```lean
theorem ptl_connectives (h : fc_basis Q e o) {P R : Prop}
    (a : ptl_bit Q e x ∧ (P ↔ x=e)) (b : ptl_bit Q e y ∧ (R ↔ y=e)) (z : X) :
    (ptl_both Q e x y z ↔ ptl_bit Q e z ∧ (P ∧ R ↔ z=e)) ∧
    (ptl_either Q e x y z ↔ ptl_bit Q e z ∧ (P ∨ R ↔ z=e)) ∧
    (ptl_not Q e x z ↔ ptl_bit Q e z ∧ (¬ P ↔ z=e)) ∧
    (ptl_implies Q e x y z ↔ ptl_bit Q e z ∧ ((P → R) ↔ z=e))
```

## ReturnLanguageExact

### [ptl_table](ReturnLanguageExact.lean#L39)

Definition

```lean
def ptl_table (K : X → X → X → Prop) :=
  ∃ e o, fc_basis (Links K) e o ∧ Agree K (ptl_compact (Links K) e)
```

### [ptl_table_iff](ReturnLanguageExact.lean#L42)

Theorem

```lean
theorem ptl_table_iff : ptl_table K ↔ ir_table K
```

### [ptl_unit](ReturnLanguageExact.lean#L51)

Theorem

```lean
theorem ptl_unit (h : fc_basis Q e o) (k : fc_basis Q a b) :
    Agree (ptl_compact Q e) (ptl_compact Q a) ↔ a=e
```

### [ptl_fix](ReturnLanguageExact.lean#L62)

Theorem

```lean
theorem ptl_fix (h : fc_basis Q e o) :
    let K := Dual Q e true
    ptl_table K ∧ Equivalent Q (Links K) ∧ ptl_sentence (Links K) ∧
      Agree (Seed.Rebuild K) K ∧
      Agree (ptl_compact (Links K) e) (ptl_compact Q e) ∧
      Agree (ptl_hyperbolic (Links K) e) (ptl_hyperbolic Q e) ∧
      Agree (ReadQ K) (ptl_cpq Q e) ∧ Agree (ReadS K) (ptl_cps Q e)
```

## ReturnLanguageSolution

### [ptl_fold](ReturnLanguageSolution.lean#L36)

Theorem

```lean
theorem ptl_fold (h : ptl_sentence Q) :
    ∃ e o, let K := Dual Q e true
      fc_basis Q e o ∧ ptl_table K ∧ Equivalent Q (Links K) ∧
      ∀ n, fold_record K n (ptl_sentence Q ∧ ptl_sentence (Links K) ∧
        Agree (ptl_compact Q e) K ∧ Agree (ptl_hyperbolic Q e) (Dual Q e false) ∧
        Agree (ReadQ K) (ptl_cpq Q e) ∧ Agree (ReadS K) (ptl_cps Q e) ∧
        (∀ (Y : Type) (R : Y → Y → Prop), ptl_sentence R ↔ ir_datum R) ∧
        (∀ (Y : Type) (T : Y → Y → Y → Prop), ptl_table T ↔ ir_table T) ∧
        (∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
          (ptl_sentence (Links T) ↔ ptl_cells T)) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))
```

### [ptl_solution](ReturnLanguageSolution.lean#L56)

Theorem

```lean
theorem ptl_solution (h : ptl_sentence Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      Bridge Q R G ∧ Partners K L E F O ∧ WholeComparison K ∧ ptl_cells K ∧
        (∀ S : Y → Prop, Batch S → (∃ y, S y) → ∃ T, cl_larger K S T) ∧
        ct_pair (sx_dual st).1.spine ∧ ptl_sentence (Links K) ∧ ptl_table K
```

### [ptl_example](ReturnLanguageSolution.lean#L69)

Theorem

```lean
theorem ptl_example :
    ∃ (X : Type) (Q : X → X → Prop), ptl_sentence Q ∧ ¬ Thin Q ∧
      ∃ e o, fc_basis Q e o ∧ ptl_table (Dual Q e true) ∧
        (∀ a, ptl_bit Q e a ↔ a=o ∨ a=e) ∧
        (∀ P : Prop, (∃ x, ptl_bit Q e x ∧ (P ↔ x=e)) ↔ P ∨ ¬ P)
```

## ReturnLanguageGap

### [ptl_gap](ReturnLanguageGap.lean#L38)

Theorem

```lean
theorem ptl_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ WholeComparison K ∧
      (∀ A, FullReply K A → Agree K A ∧ Expands K A) ∧
      Expands K K ∧ History.Continues K e f o ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ ptl_cells K ∧ ¬ ir_table K ∧ ¬ ir_datum (Links K) ∧ ¬ ptl_sentence (Links K)
```
