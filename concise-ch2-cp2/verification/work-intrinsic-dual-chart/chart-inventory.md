# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [chart-audit.json](chart-audit.json).

## DualChartRoot

### [dc_map](DualChartRoot.lean#L42)

Definition

```lean
def dc_map (Q : X → X → Prop) (e x u : X) :=
  ∃ a, dc_root Q e x a ∧ ProjectiveScale Q e a u x
```

### [dc_response](DualChartRoot.lean#L77)

Theorem

```lean
theorem dc_response (r : ReturnsAt K e f o) (x : X) :
    (∃ u, dc_map (Links K) e x u) ↔ ∃ w, Temperature.Response K e f x 3 2 w
```

### [dc_root](DualChartRoot.lean#L36)

Definition

```lean
def dc_root (Q : X → X → Prop) (e x a : X) :=
  (∃ z, Projective.pairing Q e z z a) ∧ ∃ h, Projective.form Q e true x x h ∧
    Projective.times Q e a a h
```

### [dc_root_iff](DualChartRoot.lean#L45)

Theorem

```lean
theorem dc_root_iff (r : ReturnsAt K e f o)
    (hx : Projective.form (Links K) e true x x h) :
    dc_root (Links K) e x a ↔ SquareValue (Links K) e f a ∧ Times (Links K) e f a a h
```

### [dc_root_live](DualChartRoot.lean#L59)

Theorem

```lean
theorem dc_root_live (r : ReturnsAt K e f o) (rx : dc_root (Links K) e x a) :
    SquareValue (Links K) e f a ∧ ¬ Origin (Links K) a
```

### [dc_root_unique](DualChartRoot.lean#L67)

Theorem

```lean
theorem dc_root_unique (r : ReturnsAt K e f o)
    (a' : dc_root (Links K) e x a) (b' : dc_root (Links K) e x b) : a=b
```

### [dc_selection](DualChartRoot.lean#L94)

Theorem

```lean
theorem dc_selection (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∃ x y u v, K x y u ∧ K y x v ∧ u≠v) ∧
      ∀ x, ∃ y, dc_map (Links K) e x y
```

## DualChartGram

### [dc_gram](DualChartGram.lean#L47)

Theorem

```lean
theorem dc_gram (p : Spine Q e f o) (ab : Abelian Q e f)
    (sx : ProjectiveScale Q e a u x) (sy : ProjectiveScale Q e b v y)
    (fb : Adjoint Q e f b b) (uv : Projective.pairing Q e u v h)
    (m : Times Q e f a b t) (th : Times Q e f t h c) :
    Projective.pairing Q e x y c
```

### [dc_image](DualChartGram.lean#L69)

Theorem

```lean
theorem dc_image (r : ReturnsAt K e f o) (g : dc_map (Links K) e x u) :
    UnitInterior (Links K) u ∧ ∀ z, K x x z ↔ Dual (Links K) e false u u z
```

### [dc_ratio](DualChartGram.lean#L56)

Theorem

```lean
theorem dc_ratio (r : ReturnsAt K e f o) (rx : dc_root (Links K) e x a)
    (sx : ProjectiveScale (Links K) e a u x) (uu : Projective.pairing (Links K) e u u b)
    (met : Projective.metric (Links K) e true o x c t) : b=c
```

### [dc_right](DualChartGram.lean#L35)

Theorem

```lean
theorem dc_right (p : Spine Q e f o) (ab : Abelian Q e f)
    (sc : ProjectiveScale Q e b y v) (fb : Adjoint Q e f b b)
    (xy : Projective.pairing Q e x y h) (mul : Times Q e f b h c) :
    Projective.pairing Q e x v c
```

## DualChartWeight

### [dc_weight](DualChartWeight.lean#L36)

Definition

```lean
def dc_weight (Q : X → X → Prop) (e b a : X) :=
  (∃ z c, Projective.star Q e z c ∧ Projective.times Q e z c a) ∧
  ∃ w t, Projective.times Q e a a w ∧ Projective.plus Q e b t e ∧ Projective.times Q e w t e
```

### [dc_weight_iff](DualChartWeight.lean#L40)

Theorem

```lean
theorem dc_weight_iff (r : ReturnsAt K e f o) :
    dc_weight (Links K) e b a ↔ SquareValue (Links K) e f a ∧
      ∃ w t, Times (Links K) e f a a w ∧ Plus (Links K) e f b t e ∧
        Times (Links K) e f w t e
```

### [dc_weight_root](DualChartWeight.lean#L61)

Theorem

```lean
theorem dc_weight_root (r : ReturnsAt K e f o)
    (sx : ProjectiveScale (Links K) e a u x) (uu : Projective.pairing (Links K) e u u b) :
    dc_root (Links K) e x a ↔ dc_weight (Links K) e b a
```

### [dc_weight_unique](DualChartWeight.lean#L51)

Theorem

```lean
theorem dc_weight_unique (r : ReturnsAt K e f o)
    (ha : dc_weight (Links K) e h a) (hb : dc_weight (Links K) e h b) : a=b
```

## DualChartInverse

### [dc_map_bridge](DualChartInverse.lean#L62)

Theorem

```lean
theorem dc_map_bridge (p : DistinctAxis Q e) (s : DistinctAxis R E)
    (d : Bridge Q R G) (de : G e E) (dx : G x A) (du : G u U) :
    dc_map Q e x u ↔ dc_map R E A U
```

### [dc_onto](DualChartInverse.lean#L34)

Theorem

```lean
theorem dc_onto (r : ReturnsAt K e f o) (hist : script_sign_history K)
    (iu : UnitInterior (Links K) u) : ∃ x, dc_map (Links K) e x u
```

### [dc_rows](DualChartInverse.lean#L52)

Theorem

```lean
theorem dc_rows (sym : ∀ x y, Q x y → Q y x) : Bridge Q Q (SameRow Q)
```

### [dc_sym](DualChartInverse.lean#L49)

Theorem

```lean
theorem dc_sym (x y : X) : Links K x y → Links K y x
```

### [dc_unique](DualChartInverse.lean#L71)

Theorem

```lean
theorem dc_unique (r : ReturnsAt K e f o)
    (g : dc_map (Links K) e x u) (j : dc_map (Links K) e y v) :
    SameRow (Links K) x y ↔ SameRow (Links K) u v
```

## DualChartSigns

### [dc_distinct](DualChartSigns.lean#L40)

Theorem

```lean
theorem dc_distinct (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    ¬ ordered_eq3 (ordered_boost p v (Z p,v)) (ordered_compact p v (Z p,v))
```

### [dc_sign_from_pair](DualChartSigns.lean#L48)

Theorem

```lean
theorem dc_sign_from_pair (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s t skew : Bool) :
    let p := r.spine
    let G := joint_generator p s v
    let H := cond t (joint_positive p) (joint_negative p)
    let check := fun x y => eqc (H (G x) y) (cond skew (neg p (H x (G y))) (H x (G y)))
    check (Z p,v) (E,Z p,Z p) ↔ ∀ x y, check x y
```

### [dc_signs](DualChartSigns.lean#L65)

Theorem

```lean
theorem dc_signs (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p v
    let P := joint_positive p
    let N := joint_negative p
    let x := (Z p,v)
    let y := (E,Z p,Z p)
    (¬ ordered_eq3 (B x) (C x)) ∧
    (¬ eqc (P (B x) y) (neg p (P x (B y)))) ∧
    (¬ eqc (N (B x) y) (N x (B y))) ∧
    (¬ eqc (P (C x) y) (P x (C y))) ∧
    (¬ eqc (N (C x) y) (neg p (N x (C y))))
```

## DualChartOperators

### [dc_actions](DualChartOperators.lean#L45)

Theorem

```lean
theorem dc_actions (r : ReturnsAt K e f o)
    {d : polar_code_carrier (Links K) e × polar_code_carrier (Links K) e →
      polar_code_carrier (Links K) e × polar_code_carrier (Links K) e}
    (law : ordered_products r.spine d) :
    let p := r.spine
    let Z := polar_code_zero p
    let E := polar_code_one (Links K) e
    (∃ i, ordered_phase p i ∧ (∀ v, ordered_eq2 (d v) (ordered_scale p i v)) ∧
      ∀ v x, ordered_eq3 (ordered_compact p (d v) x) (ordered_act p i (ordered_boost p v x))) ∧
    ∀ v, ¬ ordered_eq2 v (Z,Z) →
      (¬ ordered_eq3 (ordered_boost p v (Z,v)) (ordered_compact p v (Z,v))) ∧
      ∀ s t skew : Bool,
        let H := cond t (joint_positive p) (joint_negative p)
        let A := joint_generator p s v
        let x := (Z,v)
        let y := (E,Z,Z)
        polar_code_eq (H (A x) y)
          (cond skew (polar_code_neg p (H x (A y))) (H x (A y))) ↔
          skew = cond s t (!t)
```

### [dc_products](DualChartOperators.lean#L37)

Theorem

```lean
theorem dc_products (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ u, dc_map (Links K) e x u
```

## DualChartInterior

### [dc_contact_map](DualChartInterior.lean#L68)

Theorem

```lean
theorem dc_contact_map (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (dx : G x A) :
    ContactUnit Q x ↔ ContactUnit R A
```

### [dc_interior_map](DualChartInterior.lean#L72)

Theorem

```lean
theorem dc_interior_map (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (dx : G x A) :
    UnitInterior Q x ↔ UnitInterior R A
```

### [dc_parallel_row](DualChartInterior.lean#L35)

Theorem

```lean
theorem dc_parallel_row (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q T)
    (ab : T x y) (cd : T z w) (h : SameRow Q x z) : SameRow Q y w
```

### [dc_push_contact](DualChartInterior.lean#L62)

Theorem

```lean
theorem dc_push_contact (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (dx : G x A)
    (c : ContactUnit Q x) : ContactUnit R A
```

### [dc_push_turn](DualChartInterior.lean#L45)

Theorem

```lean
theorem dc_push_turn (d : Bridge Q R G) (sym : ∀ x y, Q x y → Q y x) (m : Turn Q T) :
    Turn R (ir_push G T)
```

## DualChartProbeScalar

### [dc_cube](DualChartProbeScalar.lean#L48)

Theorem

```lean
theorem dc_cube (p : Spine Q e f o) (rk : Radial Q e k) :
    ∃ c, Cube Q e k c
```

### [dc_decode_unique](DualChartProbeScalar.lean#L87)

Theorem

```lean
theorem dc_decode_unique (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (l : dc_reading Q e s t w a) (r : dc_reading Q e s t w b) : a = b
```

### [dc_factor](DualChartProbeScalar.lean#L61)

Theorem

```lean
theorem dc_factor (p : Spine Q e f o) (ab : Abelian Q e f) (v : dc_part Q e k z a)
    (sum : Plus Q e f a x k) (ku : Cube Q e k u) (xw : Cube Q e x w) :
    ∃ d, FlipLabel Q e d z ∧ Times Q e f u d w
```

### [dc_gap](DualChartProbeScalar.lean#L55)

Theorem

```lean
theorem dc_gap (p : Spine Q e f o) (v : dc_part Q e k z a) :
    ∃ x, Plus Q e f a x k
```

### [dc_match](DualChartProbeScalar.lean#L74)

Theorem

```lean
theorem dc_match (p : Spine Q e f o) (ab : Abelian Q e f)
    (v : dc_part Q e k z a) (w : dc_part Q e k z b)
    (ax : Plus Q e f a x k) (by' : Plus Q e f b y k) : CubeMatch Q e x y
```

### [dc_part](DualChartProbeScalar.lean#L39)

Definition

```lean
def dc_part (Q : X → X → Prop) (e k z a : X) :=
  ∃ b c d, Projective.times Q e k b a ∧ Projective.plus Q e b c e ∧
    Cube Q e c d ∧ FlipLabel Q e d z
```

### [dc_reading](DualChartProbeScalar.lean#L44)

Definition

```lean
def dc_reading (Q : X → X → Prop) (e s t w a : X) :=
  ∃ k l, Projective.plus Q e e e k ∧ Projective.plus Q e k e l ∧
    dc_part Q e e s a ∧ dc_part Q e k t a ∧ dc_part Q e l w a
```

## DualChartProbeInterior

### [dc_shrink](DualChartProbeInterior.lean#L60)

Theorem

```lean
theorem dc_shrink (r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x)
    (sj : SquareValue (Links K) e f j) (sum : Plus (Links K) e f j e k) :
    ∃ u, ProjectiveScale (Links K) e k u x ∧ UnitInterior (Links K) u
```

### [dc_smaller](DualChartProbeInterior.lean#L38)

Theorem

```lean
theorem dc_smaller (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sk : SquareValue Q e f k) (ge : NormBelow Q e f e k)
    (sc : ProjectiveScale Q e k u x) (ix : UnitInterior Q x) : UnitInterior Q u
```

## DualChartProbeMain

### [dc_probe](DualChartProbeMain.lean#L40)

Definition

```lean
def dc_probe (Q : X → X → Prop) (e x y s t w : X) :=
  ∃ k l u v, Projective.plus Q e e e k ∧ Projective.plus Q e k e l ∧
    ProjectiveScale Q e k u x ∧ ProjectiveScale Q e l v x ∧
    UnitInterior Q u ∧ UnitInterior Q v ∧
    Dual Q e false x y s ∧ Dual Q e false u y t ∧ Dual Q e false v y w
```

### [dc_probe_exists](DualChartProbeMain.lean#L46)

Theorem

```lean
theorem dc_probe_exists (r : ReturnsAt K e f o) (ix : UnitInterior (Links K) x) (y : X) :
    ∃ s t w, dc_probe (Links K) e x y s t w
```

### [dc_probe_sound](DualChartProbeMain.lean#L70)

Theorem

```lean
theorem dc_probe_sound (p : Spine Q e f o) (pr : dc_probe Q e x y s t w)
    (xy : Projective.pairing Q e x y a) : dc_reading Q e s t w a
```

### [dc_read](DualChartProbeMain.lean#L80)

Theorem

```lean
theorem dc_read (r : ReturnsAt K e f o) (pr : dc_probe (Links K) e x y s t w) :
    Projective.pairing (Links K) e x y a ↔ dc_reading (Links K) e s t w a
```

### [dc_scaled_part](DualChartProbeMain.lean#L62)

Theorem

```lean
theorem dc_scaled_part (p : Spine Q e f o) (sc : ProjectiveScale Q e k u x)
    (h : Dual Q e false u y z) (xy : Projective.pairing Q e x y a) : dc_part Q e k z a
```

## DualChartProbeMap

### [dc_part_map](DualChartProbeMap.lean#L56)

Theorem

```lean
theorem dc_part_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dk : G k U) (da : G a A) (dz : G z Z) :
    dc_part Q e k a z ↔ dc_part R E U A Z
```

### [dc_probe_map](DualChartProbeMap.lean#L40)

Theorem

```lean
theorem dc_probe_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x)
    (dx : G x U) (dy : G y V) (da : G a A) (db : G b B) (dc : G c C) :
    dc_probe Q e x y a b c ↔ dc_probe R E U V A B C
```

### [dc_reading_map](DualChartProbeMap.lean#L66)

Theorem

```lean
theorem dc_reading_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (da : G a A) (db : G b B) (dc : G c C) (dz : G z Z) :
    dc_reading Q e a b c z ↔ dc_reading R E A B C Z
```

## DualChartSixth

### [dc_label](DualChartSixth.lean#L70)

Theorem

```lean
theorem dc_label (r : ReturnsAt K e f o)
    (g : dc_map (Links K) e x u) (hu : Dual (Links K) e false u u d) :
    dc_sixth (Links K) e d a ↔ dc_root (Links K) e x a
```

### [dc_sixth](DualChartSixth.lean#L35)

Definition

```lean
def dc_sixth (Q : X → X → Prop) (e d a : X) :=
  (∃ z c, Projective.star Q e z c ∧ Projective.times Q e z c a) ∧
    ∃ w, Projective.times Q e a a w ∧ Cube Q e w d
```

### [dc_sixth_iff](DualChartSixth.lean#L39)

Theorem

```lean
theorem dc_sixth_iff (r : ReturnsAt K e f o) (kx : K x x d) :
    dc_sixth (Links K) e d a ↔ dc_root (Links K) e x a
```

## DualChartDecode

### [dc_decode](DualChartDecode.lean#L36)

Definition

```lean
def dc_decode (Q : X → X → Prop) (e d i j k l z : X) :=
  ∃ a b h t c w, dc_sixth Q e d a ∧ dc_sixth Q e i b ∧ dc_reading Q e j k l h ∧
    Projective.times Q e a b t ∧ Projective.times Q e t h c ∧
    Projective.plus Q e e c w ∧ Cube Q e w z
```

### [dc_decode_iff](DualChartDecode.lean#L41)

Theorem

```lean
theorem dc_decode_iff (r : ReturnsAt K e f o) (g : dc_map (Links K) e x u)
    (m : dc_map (Links K) e y v) (du : Dual (Links K) e false u u d)
    (dv : Dual (Links K) e false v v i) (pr : dc_probe (Links K) e u v j k l) :
    K x y z ↔ dc_decode (Links K) e d i j k l z
```

## DualChartTransfer

### [dc_decode_map](DualChartTransfer.lean#L45)

Theorem

```lean
theorem dc_decode_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dx : G x A) (dy : G y B)
    (dj : G j J) (dk : G k U) (dl : G l V) (dz : G z W) :
    dc_decode Q e x y j k l z ↔ dc_decode R E A B J U V W
```

### [dc_sixth_map](DualChartTransfer.lean#L37)

Theorem

```lean
theorem dc_sixth_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dx : G x A) (da : G a U) :
    dc_sixth Q e x a ↔ dc_sixth R E A U
```

## DualChartChart

### [dc_chart](DualChartChart.lean#L42)

Definition

```lean
def dc_chart (K : X → X → X → Prop) (e : X) :=
  let Q := Links K
  (∀ x, ∃ u, dc_map Q e x u) ∧
  (∀ u, UnitInterior Q u ↔ ∃ x, dc_map Q e x u) ∧
  (∀ x y u v, dc_map Q e x u → dc_map Q e y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
  (∀ x u, dc_map Q e x u → ∀ z, K x x z ↔ Dual Q e false u u z) ∧
  (∀ u v, UnitInterior Q u → UnitInterior Q v → ∃ a b j k l, dc_five Q e u v a b j k l) ∧
  ∀ x y u v, dc_map Q e x u → dc_map Q e y v → ∀ a b j k l, dc_five Q e u v a b j k l →
    ∀ z, K x y z ↔ dc_decode Q e a b j k l z
```

### [dc_five](DualChartChart.lean#L37)

Definition

```lean
def dc_five (Q : X → X → Prop) (e u v a b j k l : X) :=
  UnitInterior Q u ∧ UnitInterior Q v ∧ Dual Q e false u u a ∧
    Dual Q e false v v b ∧ dc_probe Q e u v j k l
```

### [dc_five_exists](DualChartChart.lean#L64)

Theorem

```lean
theorem dc_five_exists (r : ReturnsAt K e f o)
    (iu : UnitInterior (Links K) u) (iv : UnitInterior (Links K) v) :
    ∃ a b j k l, dc_five (Links K) e u v a b j k l
```

### [dc_five_map](DualChartChart.lean#L55)

Theorem

```lean
theorem dc_five_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x)
    (du : G u U) (dv : G v V) (da : G a A) (db : G b B) (dj : G j J) (dk : G k C) (dl : G l W) :
    dc_five Q e u v a b j k l ↔ dc_five R E U V A B J C W
```

### [dc_return](DualChartChart.lean#L75)

Theorem

```lean
theorem dc_return (h : ir_table K) :
    ∃ e o, ConstantRow K o e ∧ (∀ x z, ConstantRow K x z → z=e) ∧ dc_chart K e
```

## DualChartPhase

### [dc_double](DualChartPhase.lean#L35)

Definition

```lean
def dc_double (Q : X → X → Prop) (e u v i : X) :=
  ∃ a b c h t, dc_probe Q e u v a b c ∧ dc_reading Q e a b c h ∧
    Projective.plus Q e e e t ∧ Projective.times Q e t h i
```

### [dc_double_exists](DualChartPhase.lean#L45)

Theorem

```lean
theorem dc_double_exists (r : ReturnsAt K e f o) (iu : UnitInterior (Links K) u) (v : X) :
    ∃ i, dc_double (Links K) e u v i
```

### [dc_half](DualChartPhase.lean#L80)

Theorem

```lean
theorem dc_half (r : ReturnsAt K e f o) (out : Cycle.OrthogonalOutputs K i j)
    (g : dc_map (Links K) e i u) (m : dc_map (Links K) e e v)
    (pr : dc_probe (Links K) e u v a b c) :
    ∃ h t, dc_reading (Links K) e a b c h ∧ Projective.plus (Links K) e e e t ∧
      Projective.times (Links K) e t h i
```

### [dc_half_pair](DualChartPhase.lean#L106)

Theorem

```lean
theorem dc_half_pair (r : ReturnsAt K e f o) (out : Cycle.OrthogonalOutputs K i j) :
    ∃ u v w, UnitInterior (Links K) u ∧ UnitInterior (Links K) v ∧
      Projective.pairing (Links K) e u u w ∧ Projective.pairing (Links K) e v v w ∧
      Projective.plus (Links K) e w w e ∧ ProjectiveScale (Links K) e i v u ∧
      dc_double (Links K) e u v i
```

### [dc_output](DualChartPhase.lean#L70)

Theorem

```lean
theorem dc_output (r : ReturnsAt K e f o) (obs : dc_phase (Links K) e o i j) :
    Cycle.OrthogonalOutputs K i j
```

### [dc_phase](DualChartPhase.lean#L41)

Definition

```lean
def dc_phase (Q : X → X → Prop) (e o i j : X) :=
  ∃ u v, UnitInterior Q u ∧ UnitInterior Q v ∧ dc_double Q e u v i ∧ dc_double Q e v u j ∧
    Projective.times Q e i j e ∧ Projective.plus Q e i j o
```

### [dc_phase_iff](DualChartPhase.lean#L140)

Theorem

```lean
theorem dc_phase_iff (r : ReturnsAt K e f o) :
    Cycle.OrthogonalOutputs K i j ↔ dc_phase (Links K) e o i j
```

### [dc_reverse](DualChartPhase.lean#L56)

Theorem

```lean
theorem dc_reverse (r : ReturnsAt K e f o)
    (g : dc_double (Links K) e u v i) (m : dc_double (Links K) e v u j) :
    Adjoint (Links K) e f i j
```

## DualChartDirections

### [dc_directions](DualChartDirections.lean#L36)

Theorem

```lean
theorem dc_directions (r : ReturnsAt K e f o)
    (d : polar_code_carrier (Links K) e × polar_code_carrier (Links K) e →
      polar_code_carrier (Links K) e × polar_code_carrier (Links K) e) :
    ordered_products r.spine d ↔
      ∃ A : polar_code_carrier (Links K) e, ∃ i j, A.val i ∧ dc_phase (Links K) e o i j ∧
        ∀ v, ordered_eq2 (d v) (ordered_scale r.spine A v)
```

### [dc_excludes_real](DualChartDirections.lean#L60)

Theorem

```lean
theorem dc_excludes_real (r : ReturnsAt K e f o)
    (trivial : ∀ i j, Projective.star (Links K) e i j → i=j) :
    ¬ ∃ d, ordered_products r.spine d
```

### [dc_local](DualChartDirections.lean#L70)

Theorem

```lean
theorem dc_local (r : ReturnsAt K e f o) :
    script_sign_history K ↔ (∀ x, ∃ u, dc_map (Links K) e x u) ∧
      ∃ i j, dc_phase (Links K) e o i j
```

### [dc_operator_iff](DualChartDirections.lean#L55)

Theorem

```lean
theorem dc_operator_iff (r : ReturnsAt K e f o) :
    (∃ d, ordered_products r.spine d) ↔ ∃ i j, dc_phase (Links K) e o i j
```

### [dc_orientations](DualChartDirections.lean#L77)

Theorem

```lean
theorem dc_orientations (r : ReturnsAt K e f o)
    (obs : dc_phase (Links K) e o i j) :
    i≠j ∧ ∀ x, (∃ y, dc_phase (Links K) e o x y) ↔ x=i ∨ x=j
```

## DualChartAxis

### [dc_axis](DualChartAxis.lean#L58)

Theorem

```lean
theorem dc_axis (h : ir_table K) :
    ∃ e o, ConstantRow K o e ∧ Origin (Links K) o ∧ (∀ x z, ConstantRow K x z → z=e) ∧
      dc_chart K e ∧ dc_two (Links K) e o
```

### [dc_double_map](DualChartAxis.lean#L37)

Theorem

```lean
theorem dc_double_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x) (du : G u U) (dv : G v V) (di : G i A) :
    dc_double Q e u v i ↔ dc_double R E U V A
```

### [dc_phase_map](DualChartAxis.lean#L46)

Theorem

```lean
theorem dc_phase_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dz : G o O) (sym : ∀ x y, Q x y → Q y x) (di : G i A) (dj : G j B) :
    dc_phase Q e o i j ↔ dc_phase R E O A B
```

### [dc_two](DualChartAxis.lean#L55)

Definition

```lean
def dc_two (Q : X → X → Prop) (e o : X) :=
  ∃ i j, dc_phase Q e o i j ∧ i≠j ∧ ∀ x, (∃ y, dc_phase Q e o x y) ↔ x=i ∨ x=j
```

## DualChartRaw

### [dc_exact](DualChartRaw.lean#L93)

Theorem

```lean
theorem dc_exact (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let B := dc_rebuild Q e
    Equivalent Q (Links B) ∧ ir_table B
```

### [dc_outcome](DualChartRaw.lean#L66)

Theorem

```lean
theorem dc_outcome (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    ir_table A ∧ Equivalent Q (Links A) ∧ dc_chart A e ∧ dc_two Q e o ∧
      Agree A (dc_rebuild Q e)
```

### [dc_rebuild](DualChartRaw.lean#L36)

Definition

```lean
def dc_rebuild (Q : X → X → Prop) (e x y z : X) :=
  ∃ u v a b j k l, dc_map Q e x u ∧ dc_map Q e y v ∧ dc_five Q e u v a b j k l ∧
    dc_decode Q e a b j k l z
```

### [dc_rebuild_map](DualChartRaw.lean#L55)

Theorem

```lean
theorem dc_rebuild_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x)
    (dx : G x A) (dy : G y B) (dz : G z C) :
    dc_rebuild Q e x y z ↔ dc_rebuild R E A B C
```

### [dc_recovery](DualChartRaw.lean#L40)

Theorem

```lean
theorem dc_recovery (chart : dc_chart K e) : Agree K (dc_rebuild (Links K) e)
```

## DualChartEntry

### [dc_binary](DualChartEntry.lean#L37)

Theorem

```lean
theorem dc_binary :
    ir_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [dc_example](DualChartEntry.lean#L60)

Theorem

```lean
theorem dc_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      let B := dc_rebuild Q e
      ir_datum Q ∧ ¬ Thin Q ∧ dc_two Q e o ∧ dc_chart A e ∧ Agree A B ∧
      Equivalent Q (Links B) ∧ ir_table B ∧ Range.Unique A ∧
      (∀ n, ∃ m z, Growth.Stage A n m ∧ Growth.Seen A (Growth.Stage A (n+1)) m m z ∧
        ¬ Range.Hull A (Growth.Stage A n) z) ∧
      (∀ n, fold_record B n (ir_datum Q ∧ dc_two Q e o ∧ Agree A B ∧ ir_table B)) ∧
      ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
        (r : ReturnsAt L E F O), Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
        (∃ d, ordered_products r.spine d) ∧ (∃ i j, dc_phase (Links L) E O i j)
```

### [dc_record](DualChartEntry.lean#L47)

Theorem

```lean
theorem dc_record (g : ir_base Q e o) (c : sc_cycle Q e o) (n : Nat) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    fold_record B n (ir_base Q e o ∧ sc_cycle Q e o ∧ dc_two Q e o ∧ dc_chart A e ∧
      Agree A B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (ir_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P))
```
