# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [contact-audit.json](contact-audit.json).

## ReturnContactPath

### [ct_paths](ReturnContactPath.lean#L36)

Definition

```lean
def ct_paths (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    ∃ U V D S W z b, sc_pair Q U V ∧ sc_pair Q D D ∧ sc_run Q e S W ∧
      U e z ∧ V b z ∧ W D b a ∧ S a ∧ (∀ x, S x → Radial Q a x) ∧
      ge_cross Q e (Chain (Chain U (Reverse V)) (W D)) (Chain (Chain V (Reverse U)) (W D))
```

### [ct_target](ReturnContactPath.lean#L43)

Theorem

```lean
theorem ct_target (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (h : ct_paths Q e o) (r : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a ∧ ge_cross Q e M N) ∧
      ∀ b, SameRow Q a b → b=a
```

### [ct_axis](ReturnContactPath.lean#L58)

Definition

```lean
def ct_axis (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∀ a, Radial Q e a → a=o ∨
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [ct_first](ReturnContactPath.lean#L62)

Theorem

```lean
theorem ct_first (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (neq : e≠o)
    (h : ct_paths Q e o) : ct_axis Q e o
```

### [ct_partner](ReturnContactPath.lean#L69)

Theorem

```lean
theorem ct_partner (h : ct_axis Q e o) (r : Radial Q e x) :
    x=o ∨ ∃ M N, sc_pair Q M N ∧ M e x
```

### [ct_aligned](ReturnContactPath.lean#L72)

Theorem

```lean
theorem ct_aligned (neq : e≠o) (h : ct_axis Q e o) (al : Aligned Q e x) :
    Radial Q e x
```

## ReturnContactOrigin

### [ct_image](ReturnContactOrigin.lean#L35)

Theorem

```lean
theorem ct_image (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o) (off : sx_quiet Q e o)
    (d : rb_turn Q D) (oy : D o y) (ey : Aligned Q e y) : y=o
```

### [ct_exception](ReturnContactOrigin.lean#L53)

Theorem

```lean
theorem ct_exception (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o
```

### [ct_stationary](ReturnContactOrigin.lean#L68)

Theorem

```lean
theorem ct_stationary (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o) (fixed : rb_still Q e) :
    ge_axis Q e o
```

### [ct_origin](ReturnContactOrigin.lean#L90)

Theorem

```lean
theorem ct_origin (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Origin Q o
```

## ReturnContactTurn

### [ct_faithful](ReturnContactTurn.lean#L35)

Theorem

```lean
theorem ct_faithful {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ct_axis Q e o) (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z
```

### [ct_compare](ReturnContactTurn.lean#L44)

Theorem

```lean
theorem ct_compare (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ct_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D)
    (m : sc_pair Q M N) (xa : M x a) (xb : ir_push (Reverse D) M x b) :
    SameRow Q a b
```

### [ct_turn](ReturnContactTurn.lean#L57)

Theorem

```lean
theorem ct_turn (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ct_axis Q e o) (d : Bridge Q Q D) (cross : ge_cross Q e D D) :
    sc_turn Q D
```

### [ct_turns](ReturnContactTurn.lean#L70)

Theorem

```lean
theorem ct_turns (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) :
    ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y
```

## ReturnContactRead

### [ct_read](ReturnContactRead.lean#L36)

Theorem

```lean
theorem ct_read (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (h : ct_paths Q e o) : sc_read Q e o (fun M => M)
```

### [ct_start](ReturnContactRead.lean#L65)

Theorem

```lean
theorem ct_start (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ Same Q e x o) :
    Origin Q o ∧ (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

## ReturnContactChart

### [ct_distinct](ReturnContactChart.lean#L34)

Theorem

```lean
theorem ct_distinct (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (h : sc_read Q e o (fun M => M)) :
    DistinctAxis Q e
```

### [ct_chart](ReturnContactChart.lean#L52)

Theorem

```lean
theorem ct_chart (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (ret : sx_return Q e) (read : sc_read Q e o (fun M => M)) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Start R E F O
```

## ReturnContactEven

### [ct_even](ReturnContactEven.lean#L36)

Theorem

```lean
theorem ct_even {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (zero : Origin Q o)
    (step : sx_step Q e o) (p : sc_pair Q M N) (ea : M e a)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f)
    (run : sc_run Q e S W) (ret : ∀ x, S x → Radial Q a x)
    (d : sc_pair Q D D) : ex_half Q D (W D)
```

### [ct_halves](ReturnContactEven.lean#L49)

Theorem

```lean
theorem ct_halves (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (step : sx_step Q e o) (h : ct_paths Q e o) :
    ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)
```

## ReturnContactConverse

### [ct_local](ReturnContactConverse.lean#L36)

Theorem

```lean
theorem ct_local (g : ir_base Q e o) (c : sc_cycle Q e o) : ct_paths Q e o
```

## ReturnContactMarked

### [ct_input](ReturnContactMarked.lean#L39)

Definition

```lean
def ct_input (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ e≠o ∧ ge_shift Q e o ∧ ct_paths Q e o ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D
```

### [ct_marked](ReturnContactMarked.lean#L43)

Theorem

```lean
theorem ct_marked : ct_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [ct_global](ReturnContactMarked.lean#L62)

Theorem

```lean
theorem ct_global (h : ct_input Q e o) :
    ir_base Q e o ∧ ex_readout Q e o (fun D => Chain D D) ∧
    (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧ ex_sync Q e o
```

### [ct_binary](ReturnContactMarked.lean#L68)

Theorem

```lean
theorem ct_binary :
    (∃ e o, ct_input Q e o) ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

## ReturnContactSign

### [ct_law](ReturnContactSign.lean#L45)

Definition

```lean
def ct_law (p : Spine Q e f o) (H : Wc → Wc → Sc) (s : Bool)
    (x a y b : Wc) :=
  eqc (H a y) (cond s (ng p (H x b)) (H x b))
```

### [ct_samples](ReturnContactSign.lean#L52)

Definition

```lean
def ct_samples (p : Spine Q e f o) (A : Wc → Wc → Prop)
    (v : Sc × Sc) (s t : Bool) :=
  let y := polar_code_one Q e
  let z := Zc p
  let u := (y,z,z)
  let l := (z,y,z)
  let h := (z,z,y)
  let P := ct_law p (joint_positive p) s
  let H := ct_law p (joint_negative p) t
  ∃ b d j g, A u b ∧ ordered_eq2 b.2 v ∧ A l d ∧ A h j ∧ A (z,b.2) g ∧
    (∀ x a, A x a → P x a u b ∧ P x a l d ∧ P x a h j) ∧
    H u b u b ∧ H l d l d ∧ H l d h j ∧ H h j l d ∧ H h j h j ∧ H (z,b.2) g u b
```

### [ct_same](ReturnContactSign.lean#L67)

Theorem

```lean
theorem ct_same (r : ReturnsAt K e f o) (s : Bool) (b g : Vec3) :
    let p := r.spine
    let z := Zc p
    let u := (Ec,z,z)
    let q := (z,b.2)
    ct_law p (joint_positive p) s q g u b →
    ct_law p (joint_negative p) s q g u b →
    ordered_eq2 b.2 (z,z)
```

### [ct_cross](ReturnContactSign.lean#L90)

Theorem

```lean
theorem ct_cross (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    {v : Vec} {s t : Bool} (obs : ct_samples r.spine A v s t) :
    ordered_eq2 v (Zc r.spine,Zc r.spine) ∨ t = !s
```

## ReturnContactSignForce

### [ct_force](ReturnContactSignForce.lean#L46)

Theorem

```lean
theorem ct_force (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    {v : Vec} {s : Bool} (obs : ct_samples r.spine A v s (!s)) :
    ∀ x a, A x a → ordered_eq3 a (joint_generator r.spine s v x)
```

## ReturnContactSignClassify

### [ct_classify](ReturnContactSignClassify.lean#L46)

Theorem

```lean
theorem ct_classify (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (s t : Bool) :
    ct_samples r.spine A v s t ↔
      t = !s ∧ ∀ x a, A x a → ordered_eq3 a (joint_generator r.spine s v x)
```

### [ct_identify](ReturnContactSignClassify.lean#L75)

Theorem

```lean
theorem ct_identify (r : ReturnsAt K e f o) {v : Vec}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (s t : Bool) :
    let p := r.spine
    let q := (Zc p,v)
    ordered_eq3 (joint_generator p s v q) (joint_generator p t v q) ↔ s=t
```

### [ct_unique](ReturnContactSignClassify.lean#L94)

Theorem

```lean
theorem ct_unique (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    {s t : Bool} (obs : ct_samples r.spine A v s t) (i j : Bool) :
    ct_samples r.spine A v i j ↔ i=s ∧ j=t
```

## ReturnContactSignDual

### [ct_extend](ReturnContactSignDual.lean#L45)

Theorem

```lean
theorem ct_extend (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (s t : Bool) :
    let p := r.spine
    let z := Zc p
    ct_samples p A v s t ↔
      (∃ b, A (Ec,z,z) b ∧ ordered_eq2 b.2 v) ∧
      ∀ x a y b, A x a → A y b →
        ct_law p (joint_positive p) s x a y b ∧ ct_law p (joint_negative p) t x a y b
```

### [ct_reflect](ReturnContactSignDual.lean#L75)

Theorem

```lean
theorem ct_reflect (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    {s t : Bool} (obs : ct_samples r.spine A v s t) :
    ct_samples r.spine (fun x a => A (mi_reflect r.spine x) a) v t s
```

### [ct_duality](ReturnContactSignDual.lean#L94)

Theorem

```lean
theorem ct_duality (r : ReturnsAt K e f o) {A : Vec3 → Vec3 → Prop}
    (total : ∀ x, ∃ a, A x a) {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    {s t : Bool} (obs : ct_samples r.spine A v s t)
    {B : Vec3 → Vec3 → Prop} (full : ∀ x, ∃ b, B x b) (i j : Bool) :
    let p := r.spine
    ct_samples p B v i j ↔
      (i=s ∧ j=t ∧ ∀ x a b, A x a → B x b → ordered_eq3 a b) ∨
      (i=t ∧ j=s ∧ ∀ x a b, A (mi_reflect p x) a → B x b → ordered_eq3 a b)
```

## ReturnContactSignPair

### [ct_no_square](ReturnContactSignPair.lean#L46)

Theorem

```lean
theorem ct_no_square (r : ReturnsAt K e f o) {v w : Vec}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) :
    let p := r.spine
    let x := (Zc p,v)
    let B := ordered_boost p v
    let D := ordered_boost p w
    ¬ ordered_eq2 (D (D x)).2 (ordered_scale p (ng p Ec) (B (B x)).2)
```

### [ct_products](ReturnContactSignPair.lean#L74)

Theorem

```lean
theorem ct_products (r : ReturnsAt K e f o) {v w : Vec}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (s t : Bool) :
    let p := r.spine
    let x := (Zc p,v)
    let B := joint_generator p s v
    let C := joint_generator p t w
    let M := ordered_scale p (ng p Ec)
    ordered_eq2 (C (B x)).2 (B (C x)).2 →
    ordered_eq2 (C (C x)).2 (M (B (B x)).2) →
      t = !s ∧ ∃ a, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v)
```

## ReturnContactSignTrace

### [ct_present](ReturnContactSignTrace.lean#L46)

Theorem

```lean
theorem ct_present (r : ReturnsAt K e f o) :
    let p := r.spine
    let z := Zc p
    let v := (Ec,z)
    ¬ ordered_eq2 v (z,z) ∧
      ∀ s : Bool, ∃ A : Vec3 → Vec3 → Prop, (∀ x, ∃ a, A x a) ∧
        ct_samples p A v s (!s) ∧ ct_samples p (fun x a => A (mi_reflect p x) a) v (!s) s ∧
        ∀ a b, A (z,v) a → A (mi_reflect p (z,v)) b → ¬ ordered_eq3 a b
```

### [ct_trace](ReturnContactSignTrace.lean#L78)

Theorem

```lean
theorem ct_trace (r : ReturnsAt K e f o) {A B : Vec3 → Vec3 → Prop}
    (ta : ∀ x, ∃ a, A x a) (tb : ∀ x, ∃ b, B x b)
    {v w : Vec} (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (lw : ¬ ordered_eq2 w (Zc r.spine,Zc r.spine)) {s t i j : Bool}
    (oa : ct_samples r.spine A v s t) (ob : ct_samples r.spine B w i j)
    (read : joint_trace r.spine A B) :
    t = !s ∧ i=t ∧ j=s ∧ ∃ a, ordered_phase r.spine a ∧
      ordered_eq2 w (ordered_scale r.spine a v)
```

### [ct_cycle](ReturnContactSignTrace.lean#L115)

Theorem

```lean
theorem ct_cycle (r : ReturnsAt K e f o) :
    let p := r.spine
    let z := Zc p
    ordered_cycle K ↔ ∃ (A B : Vec3 → Vec3 → Prop) (v w : Vec) (s t i j : Bool),
      (∀ x, ∃ a, A x a) ∧ (∀ x, ∃ b, B x b) ∧
      ¬ ordered_eq2 v (z,z) ∧ ¬ ordered_eq2 w (z,z) ∧
      ct_samples p A v s t ∧ ct_samples p B w i j ∧ joint_trace p A B
```

## ReturnContactOrientation

### [ct_cancel](ReturnContactOrientation.lean#L47)

Theorem

```lean
theorem ct_cancel (r : ReturnsAt K e f o) {v : Vec} {a b : Rc}
    (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (eq : ordered_eq2 (ordered_scale r.spine a v) (ordered_scale r.spine b v)) :
    eqc a b
```

### [ct_orientation](ReturnContactOrientation.lean#L59)

Theorem

```lean
theorem ct_orientation (r : ReturnsAt K e f o) {A B : Vec3 → Vec3 → Prop}
    (ta : ∀ x, ∃ a, A x a) (tb : ∀ x, ∃ b, B x b)
    {v w : Vec} (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (lw : ¬ ordered_eq2 w (Zc r.spine,Zc r.spine)) {s t i j : Bool}
    (oa : ct_samples r.spine A v s t) (ob : ct_samples r.spine B w i j)
    (read : joint_trace r.spine A B) :
    let p := r.spine
    t = !s ∧ i=t ∧ j=s ∧
    ∃ a, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v) ∧
      ordered_products p (ordered_scale p a) ∧
      (∀ b, ordered_eq2 w (ordered_scale p b v) ↔ eqc b a) ∧
      ∀ d, ordered_products p d → (ordered_eq2 (d v) w ↔
        ∀ x, ordered_eq2 (d x) (ordered_scale p a x))
```

## ReturnContactBalance

### [ct_pair](ReturnContactBalance.lean#L48)

Definition

```lean
def ct_pair (p : Spine Q e f o) :=
  let z := Zc p
  ∃ (A B : Wc → Wc → Prop) (v w : Sc × Sc) (s t i j : Bool),
    (∀ x, ∃ a, A x a) ∧ (∀ x, ∃ b, B x b) ∧
    ¬ ordered_eq2 v (z,z) ∧ ¬ ordered_eq2 w (z,z) ∧
    ct_samples p A v s t ∧ ct_samples p B w i j ∧ joint_trace p A B
```

### [ct_quarter](ReturnContactBalance.lean#L55)

Theorem

```lean
theorem ct_quarter (r : ReturnsAt K e f o) :
    ct_pair r.spine ↔ ∃ u, mi_quarter r.spine u
```

### [ct_balance](ReturnContactBalance.lean#L61)

Theorem

```lean
theorem ct_balance (r : ReturnsAt K e f o) :
    ct_input (Links K) e o ↔
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧ ct_pair r.spine
```

### [ct_trivial](ReturnContactBalance.lean#L73)

Theorem

```lean
theorem ct_trivial (r : ReturnsAt K e f o)
    (fixed : ∀ a, eqc (polar_code_star r.spine a) a) : ¬ ct_pair r.spine
```

## ReturnContactModels

### [ct_real](ReturnContactModels.lean#L36)

Theorem

```lean
theorem ct_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let z := polar_code_zero p
      let v := (polar_code_one (Links K) e,z)
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ s : Bool, ∃ A, (∀ x, ∃ a, A x a) ∧ ct_samples p A v s (!s) ∧
        ct_samples p (fun x a => A (mi_reflect p x) a) v (!s) s) ∧
      ¬ ct_pair p ∧ ¬ ct_input (Links K) e o
```

### [ct_gap](ReturnContactModels.lean#L54)

Theorem

```lean
theorem ct_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      ct_pair r.spine ∧ Expands K K ∧ History.Continues K e f o ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧ ¬ ct_input (Links K) e o
```

## ReturnContactSolution

### [ct_solution](ReturnContactSolution.lean#L37)

Theorem

```lean
theorem ct_solution (h : ct_input Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      let p := (sx_dual st).1.spine
      Bridge Q R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
      Partners K L E F O ∧ IntrinsicChart K E F O ∧ PointLogic K ∧ cl_datum K ∧
      (∀ x, ∃ w, Temperature.Response K E F x 3 2 w) ∧
      (∃ x, mi_grow R x) ∧ mi_two R ∧ ct_pair p ∧
      ∃ I, ordered_phase p I ∧ ¬ polar_code_eq (polar_code_star p I) I ∧
        mi_quarter p (I,polar_code_zero p) ∧ ordered_products p (ordered_scale p I)
```

## ReturnContactEntry

### [ct_feedback](ReturnContactEntry.lean#L37)

Theorem

```lean
theorem ct_feedback (h : ct_input Q e o) :
    let K := Dual Q e true
    Equivalent Q (Links K) ∧ ct_input (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
    (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true) ∧
    ∀ n, fold_record K n (ct_input Q e o ∧ (ct_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o) ∧
      ct_input (Links K) e o ∧ (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))
```

### [ct_example](ReturnContactEntry.lean#L51)

Theorem

```lean
theorem ct_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let K := Dual Q e true
      ct_input Q e o ∧ Origin Q o ∧ ¬ Thin Q ∧
      Equivalent Q (Links K) ∧ ct_input (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      (∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
        let A := Dual R E true
        Bridge Q R G ∧ IntrinsicChart A E F O ∧ PointLogic A ∧ cl_datum A ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) ∧
        ct_pair (sx_dual st).1.spine ∧ ∃ u, mi_quarter (sx_dual st).1.spine u) ∧
      ∀ n, let S := Growth.Stage K n
           let T := Growth.Stage K (n+1)
           fold_record K n (ct_input Q e o ∧ (ct_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o)) ∧
           (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
           (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
           ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z
```

## ReturnContactNonzero

### [ct_live](ReturnContactNonzero.lean#L46)

Theorem

```lean
theorem ct_live (r : ReturnsAt K e f o) {v x : Vec}
    (nx : ¬ eqc (ordered_h r.spine x v) (Zc r.spine)) :
    ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)
```

### [ct_nonzero](ReturnContactNonzero.lean#L59)

Theorem

```lean
theorem ct_nonzero (r : ReturnsAt K e f o) {a b : Rc}
    (na : ¬ eqc a (Zc r.spine)) (nb : ¬ eqc b (Zc r.spine)) :
    ¬ eqc (polar_code_mul r.spine a b) (Zc r.spine)
```

### [ct_coefficient](ReturnContactNonzero.lean#L68)

Theorem

```lean
theorem ct_coefficient (r : ReturnsAt K e f o) {m n : Rc} {v w : Vec}
    (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (nz : ¬ eqc n (Zc r.spine))
    (eq : ordered_eq2 (ordered_scale r.spine m w) (ordered_scale r.spine n v)) :
    ¬ eqc m (Zc r.spine)
```

## ReturnContactProbe

### [ct_probe](ReturnContactProbe.lean#L47)

Definition

```lean
def ct_probe (p : Spine Q e f o) (v w : Sc × Sc) (x : Wc) :=
  let B := ordered_boost p v
  let C := ordered_compact p
  let S := fun z => B (B z)
  let A := fun z => C w (C v z)
  ordered_eq2 (A (A x)).2 (ordered_act p (ng p (polar_code_one Q e)) (S (S x))).2
```

### [ct_contraction](ReturnContactProbe.lean#L56)

Theorem

```lean
theorem ct_contraction (r : ReturnsAt K e f o) {v w : Vec} {n : Rc}
    (lv : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) (nz : ¬ eqc n (Zc r.spine)) :
    let p := r.spine
    let h := ordered_h p
    let scale := ordered_scale p
    ordered_eq2 (scale (h (scale n w) v) w)
      (scale (ng p Ec) (scale (h (scale n v) v) v)) →
    ∃ a, ordered_phase p a ∧ ordered_eq2 w (scale a v)
```

### [ct_extract](ReturnContactProbe.lean#L88)

Theorem

```lean
theorem ct_extract (r : ReturnsAt K e f o) {v w : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) (obs : ct_probe r.spine v w x) :
    ∃ a, ordered_phase r.spine a ∧ ordered_eq2 w (ordered_scale r.spine a v)
```

## ReturnContactPure

### [ct_pure](ReturnContactPure.lean#L47)

Theorem

```lean
theorem ct_pure (r : ReturnsAt K e f o) {v w : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let S := fun y => B (B y)
    let A := fun y => C w (C v y)
    ct_probe p v w x ↔
      (∀ y, ordered_eq3 (A (S y)) (S (A y)) ∧
        ordered_eq3 (A (A y)) (ordered_act p (ng p Ec) (S (S y)))) ∧
      ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
        ∀ y z, eqc (H (S y) z) (H y (S z)) ∧
          eqc (H (A y) z) (ng p (H y (A z)))
```

## ReturnContactMeasure

### [ct_probe_at](ReturnContactMeasure.lean#L49)

Theorem

```lean
theorem ct_probe_at (r : ReturnsAt K e f o) {v : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) :
    (∃ w, ct_probe r.spine v w x) ↔ ct_pair r.spine
```

### [ct_measure](ReturnContactMeasure.lean#L63)

Theorem

```lean
theorem ct_measure (r : ReturnsAt K e f o) {v : Vec} {x : Vec3}
    (nx : ¬ eqc (ordered_h r.spine x.2 v) (Zc r.spine)) :
    ct_input (Links K) e o ↔ (∀ y, ∃ z, Temperature.Response K e f y 3 2 z) ∧
      ∃ w, ct_probe r.spine v w x
```

### [ct_everywhere](ReturnContactMeasure.lean#L71)

Theorem

```lean
theorem ct_everywhere (r : ReturnsAt K e f o) (pair : ct_pair r.spine) :
    ∃ a, ordered_phase r.spine a ∧
      ∀ (v : Vec) (x : Vec3), ct_probe r.spine v (ordered_scale r.spine a v) x
```

### [ct_blind](ReturnContactMeasure.lean#L82)

Theorem

```lean
theorem ct_blind (r : ReturnsAt K e f o) {v : Vec} {x : Vec3}
    (z : eqc (ordered_h r.spine x.2 v) (Zc r.spine)) (w : Vec) :
    ct_probe r.spine v w x
```
