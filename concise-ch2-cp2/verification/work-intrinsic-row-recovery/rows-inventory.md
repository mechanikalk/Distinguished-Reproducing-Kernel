# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [rows-audit.json](rows-audit.json).

## IntrinsicRowsBase

### [ir_base](IntrinsicRowsBase.lean#L36)

Definition

```lean
def ir_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
```

### [ir_datum](IntrinsicRowsBase.lean#L41)

Definition

```lean
def ir_datum (Q : X → X → Prop) :=
  ∃ e o, ir_base Q e o ∧ sc_cycle Q e o
```

### [ir_distinct](IntrinsicRowsBase.lean#L82)

Theorem

```lean
theorem ir_distinct (g : ir_base Q e o) (p : sc_repeat Q e o) : DistinctAxis Q e
```

### [ir_old](IntrinsicRowsBase.lean#L47)

Theorem

```lean
theorem ir_old : sc_datum Q ↔ Thin Q ∧ ir_datum Q
```

### [ir_relax](IntrinsicRowsBase.lean#L44)

Theorem

```lean
theorem ir_relax : sc_base Q e o ↔ Thin Q ∧ ir_base Q e o
```

### [ir_shorten](IntrinsicRowsBase.lean#L54)

Theorem

```lean
theorem ir_shorten (g : ir_base Q e o) (c : sc_cycle Q e o) :
    sx_return Q e ∧ sc_repeat Q e o
```

## IntrinsicRowsCoordinates

### [ir_axis_eq](IntrinsicRowsCoordinates.lean#L36)

Theorem

```lean
theorem ir_axis_eq (ho : Origin L o) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t) (ra : Radial L e a) (rb : Radial L e b)
    (same : Same L e a b) : a=b
```

### [ir_coord](IntrinsicRowsCoordinates.lean#L52)

Definition

```lean
def ir_coord (Q D : X → X → Prop) (e x : X) (p : X × X) :=
  Radial Q e p.1 ∧ Radial Q e p.2 ∧ Same Q e x p.1 ∧
    ∃ y, D x y ∧ Same Q e y p.2
```

### [ir_coordinates](IntrinsicRowsCoordinates.lean#L56)

Theorem

```lean
theorem ir_coordinates (ho : Origin L o) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t) (fb : D f b) (d : Bridge L L D)
    (pb : Partner K e b) (sep : rl_detect L e f)
    (cov : ∀ x, ∃ a, Radial L e a ∧ Same L e x a) :
    (∀ x, ∃ p, ir_coord L D e x p) ∧
      ∀ x y p q, ir_coord L D e x p → ir_coord L D e y q → (SameRow L x y ↔ p=q)
```

## IntrinsicRowsNames

### [ir_move_coord](IntrinsicRowsNames.lean#L34)

Theorem

```lean
theorem ir_move_coord (s : Equivalent Q (Links K)) (x : X) (p : X × X) :
    ir_coord Q D e x p ↔ ir_coord (Links K) D e x p
```

### [ir_names](IntrinsicRowsNames.lean#L40)

Theorem

```lean
theorem ir_names (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ D, sc_turn Q D ∧ (∀ x, ∃ p, ir_coord Q D e x p) ∧
      ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)
```

## IntrinsicRowsAcross

### [ir_aligned](IntrinsicRowsAcross.lean#L72)

Theorem

```lean
theorem ir_aligned (g : Bridge Q R D) (xa : D x a) (yb : D y b) :
    Aligned Q x y ↔ Aligned R a b
```

### [ir_hit](IntrinsicRowsAcross.lean#L105)

Theorem

```lean
theorem ir_hit (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (xa : D x a) (yb : D y b) :
    ProbeHit Q M x y ↔ ProbeHit R (ir_push D M) a b
```

### [ir_line](IntrinsicRowsAcross.lean#L90)

Theorem

```lean
theorem ir_line (g : Bridge Q R D) (m : LineMotion Q M) : LineMotion R (ir_push D M)
```

### [ir_onto](IntrinsicRowsAcross.lean#L44)

Theorem

```lean
theorem ir_onto (g : Bridge Q R D) (m : ∀ y, ∃ x, M x y) (b : Y) :
    ∃ a, ir_push D M a b
```

### [ir_orientation](IntrinsicRowsAcross.lean#L127)

Theorem

```lean
theorem ir_orientation (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x)
    (ea : D e a) (turn : ∀ x, ∃ y T, sc_turn Q T ∧ T x y ∧ Aligned Q e y) :
    ∀ b, ∃ c U, sc_turn R U ∧ U b c ∧ Aligned R a c
```

### [ir_pair](IntrinsicRowsAcross.lean#L96)

Theorem

```lean
theorem ir_pair (g : Bridge Q R D) (m : sc_pair Q M N) :
    sc_pair R (ir_push D M) (ir_push D N)
```

### [ir_parallel](IntrinsicRowsAcross.lean#L82)

Theorem

```lean
theorem ir_parallel (g : Bridge Q R D) (m : Generation.Parallel Q M) :
    Generation.Parallel R (ir_push D M)
```

### [ir_push](IntrinsicRowsAcross.lean#L34)

Definition

```lean
def ir_push (D : X → Y → Prop) (M : X → X → Prop) (a b : Y) :=
  ∃ x y, D x a ∧ D y b ∧ M x y
```

### [ir_push_row](IntrinsicRowsAcross.lean#L62)

Theorem

```lean
theorem ir_push_row (g : Bridge Q R D) (xa : D x a) (yb : D y b) :
    SameRow Q x y ↔ SameRow R a b
```

### [ir_push_sym](IntrinsicRowsAcross.lean#L51)

Theorem

```lean
theorem ir_push_sym (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x) :
    ∀ a b, R a b → R b a
```

### [ir_same](IntrinsicRowsAcross.lean#L58)

Theorem

```lean
theorem ir_same (g : Bridge Q R D) (kc : D k c) (xa : D x a) (yb : D y b) :
    Same Q k x y ↔ Same R c a b
```

### [ir_total](IntrinsicRowsAcross.lean#L37)

Theorem

```lean
theorem ir_total (g : Bridge Q R D) (m : ∀ x, ∃ y, M x y) (a : Y) :
    ∃ b, ir_push D M a b
```

### [ir_turn](IntrinsicRowsAcross.lean#L119)

Theorem

```lean
theorem ir_turn (g : Bridge Q R D) (sy : ∀ x y, Q x y → Q y x) (t : sc_turn Q M) :
    sc_turn R (ir_push D M)
```

## IntrinsicRowsCarryBase

### [ir_carry](IntrinsicRowsCarryBase.lean#L33)

Definition

```lean
def ir_carry (G : X → Y → Prop) (K : X → X → X → Prop) (L : Y → Y → Y → Prop) :=
  ∀ {x y z u v w}, G x u → G y v → G z w → (K x y z ↔ L u v w)
```

### [ir_carry_bit](IntrinsicRowsCarryBase.lean#L171)

Theorem

```lean
theorem ir_carry_bit (dx : G x u) : Projective.bit Q e x ↔ Projective.bit R a u
```

### [ir_carry_both](IntrinsicRowsCarryBase.lean#L174)

Theorem

```lean
theorem ir_carry_both : ir_carry G (Projective.both Q e) (Projective.both R a)
```

### [ir_carry_either](IntrinsicRowsCarryBase.lean#L178)

Theorem

```lean
theorem ir_carry_either : ir_carry G (Projective.either Q e) (Projective.either R a)
```

### [ir_carry_exponent](IntrinsicRowsCarryBase.lean#L168)

Theorem

```lean
theorem ir_carry_exponent : ir_carry G (Projective.exponent Q e) (Projective.exponent R a)
```

### [ir_carry_inverse](IntrinsicRowsCarryBase.lean#L149)

Theorem

```lean
theorem ir_carry_inverse (dx : G x u) (dy : G y v) :
    Projective.inverse Q e x y ↔ Projective.inverse R a u v
```

### [ir_carry_minus](IntrinsicRowsCarryBase.lean#L146)

Theorem

```lean
theorem ir_carry_minus : ir_carry G (Projective.minus Q e) (Projective.minus R a)
```

### [ir_carry_operations](IntrinsicRowsCarryBase.lean#L192)

Theorem

```lean
theorem ir_carry_operations : ir_carry_ops G Q R e a
```

### [ir_carry_ops](IntrinsicRowsCarryBase.lean#L36)

Definition

```lean
def ir_carry_ops (G : X → Y → Prop) (Q : X → X → Prop) (R : Y → Y → Prop) (e : X) (a : Y) :=
  ir_carry G (Projective.plus Q e) (Projective.plus R a) ∧
  ir_carry G (Projective.minus Q e) (Projective.minus R a) ∧
  ir_carry G (Projective.times Q e) (Projective.times R a) ∧
  ir_carry G (Projective.exponent Q e) (Projective.exponent R a) ∧
  ir_carry G (Projective.both Q e) (Projective.both R a) ∧
  ir_carry G (Projective.either Q e) (Projective.either R a) ∧
  ∀ {x y u v}, G x u → G y v → (Projective.inverse Q e x y ↔ Projective.inverse R a u v)
```

### [ir_carry_pairing](IntrinsicRowsCarryBase.lean#L132)

Theorem

```lean
theorem ir_carry_pairing : ir_carry G (Projective.pairing Q e) (Projective.pairing R a)
```

### [ir_carry_plus](IntrinsicRowsCarryBase.lean#L121)

Theorem

```lean
theorem ir_carry_plus : ir_carry G (Projective.plus Q e) (Projective.plus R a)
```

### [ir_carry_push_dilation](IntrinsicRowsCarryBase.lean#L70)

Theorem

```lean
theorem ir_carry_push_dilation (d : Bridge Q R G) (h : Dilation Q T) :
    Dilation R (fun u v => Radial R u v ∧ ∃ x y, G x u ∧ G y v ∧ T x y)
```

### [ir_carry_push_exponent](IntrinsicRowsCarryBase.lean#L154)

Theorem

```lean
theorem ir_carry_push_exponent (dx : G x u) (dy : G y v) (dz : G z w)
    (h : Projective.exponent Q e x y z) : Projective.exponent R a u v w
```

### [ir_carry_push_probe](IntrinsicRowsCarryBase.lean#L45)

Theorem

```lean
theorem ir_carry_push_probe (d : Bridge Q R G) (h : ProbeSum Q A) :
    ProbeSum R (fun u v w => ∃ x y z, G x u ∧ G y v ∧ G z w ∧ A x y z)
```

### [ir_carry_push_radial](IntrinsicRowsCarryBase.lean#L84)

Theorem

```lean
theorem ir_carry_push_radial (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a) (dx : G x u)
    (r : Radial Q e x) : Radial R a u
```

### [ir_carry_push_scale](IntrinsicRowsCarryBase.lean#L100)

Theorem

```lean
theorem ir_carry_push_scale (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a)
    (dx : G x u) (dy : G y v) (dz : G z w) (h : ProjectiveScale Q e x y z) :
    ProjectiveScale R a u v w
```

### [ir_carry_push_sum](IntrinsicRowsCarryBase.lean#L64)

Theorem

```lean
theorem ir_carry_push_sum (d : Bridge Q R G) (dx : G x u) (dy : G y v) (dz : G z w)
    (h : IntrinsicSum Q x y z) : IntrinsicSum R u v w
```

### [ir_carry_push_times](IntrinsicRowsCarryBase.lean#L89)

Theorem

```lean
theorem ir_carry_push_times (s : DistinctAxis R a) (d : Bridge Q R G) (m : G e a)
    (dx : G x u) (dy : G y v) (dz : G z w) (h : Projective.times Q e x y z) :
    Projective.times R a u v w
```

### [ir_carry_radial](IntrinsicRowsCarryBase.lean#L118)

Theorem

```lean
theorem ir_carry_radial (dx : G x u) : Radial Q e x ↔ Radial R a u
```

### [ir_carry_scale](IntrinsicRowsCarryBase.lean#L129)

Theorem

```lean
theorem ir_carry_scale : ir_carry G (ProjectiveScale Q e) (ProjectiveScale R a)
```

### [ir_carry_sum](IntrinsicRowsCarryBase.lean#L111)

Theorem

```lean
theorem ir_carry_sum (d : Bridge Q R G) :
    ir_carry G (IntrinsicSum Q) (IntrinsicSum R)
```

### [ir_carry_times](IntrinsicRowsCarryBase.lean#L126)

Theorem

```lean
theorem ir_carry_times : ir_carry G (Projective.times Q e) (Projective.times R a)
```

## IntrinsicRowsCarry

### [ir_carry_all](IntrinsicRowsCarry.lean#L42)

Theorem

```lean
theorem ir_carry_all (d : Bridge Q R G) {H : X → Prop} {J : Y → Prop}
    (t : ∀ {x u}, G x u → (H x ↔ J u)) : (∀ x, H x) ↔ ∀ u, J u
```

### [ir_carry_anchor](IntrinsicRowsCarry.lean#L58)

Theorem

```lean
theorem ir_carry_anchor (d : Bridge Q R G) (m : G e a) : Anchor Q e ↔ Anchor R a
```

### [ir_carry_cube](IntrinsicRowsCarry.lean#L105)

Theorem

```lean
theorem ir_carry_cube (dx : G x u) (dy : G y v) : Seed.Cube Q e x y ↔ Seed.Cube R a u v
```

### [ir_carry_denom](IntrinsicRowsCarry.lean#L126)

Theorem

```lean
theorem ir_carry_denom (sign : Bool) :
    ir_carry G (Projective.denom Q e sign) (Projective.denom R a sign)
```

### [ir_carry_domain](IntrinsicRowsCarry.lean#L133)

Theorem

```lean
theorem ir_carry_domain (sign : Bool) (dx : G x u) (dy : G y v) :
    Projective.domain Q e sign x y ↔ Projective.domain R a sign u v
```

### [ir_carry_dual](IntrinsicRowsCarry.lean#L118)

Theorem

```lean
theorem ir_carry_dual (sign : Bool) : ir_carry G (Dual Q e sign) (Dual R a sign)
```

### [ir_carry_exists](IntrinsicRowsCarry.lean#L32)

Theorem

```lean
theorem ir_carry_exists (d : Bridge Q R G) {H : X → Prop} {J : Y → Prop}
    (t : ∀ {x u}, G x u → (H x ↔ J u)) : (∃ x, H x) ↔ ∃ u, J u
```

### [ir_carry_form](IntrinsicRowsCarry.lean#L97)

Theorem

```lean
theorem ir_carry_form (sign : Bool) :
    ir_carry G (Projective.form Q e sign) (Projective.form R a sign)
```

### [ir_carry_kernel](IntrinsicRowsCarry.lean#L109)

Theorem

```lean
theorem ir_carry_kernel (sign : Bool) :
    ir_carry G (Projective.kernel Q e sign) (Projective.kernel R a sign)
```

### [ir_carry_metric](IntrinsicRowsCarry.lean#L138)

Theorem

```lean
theorem ir_carry_metric (sign : Bool) (dx : G x u) (dy : G y v) (dq : G q a') (dt : G t b) :
    Projective.metric Q e sign x y q t ↔ Projective.metric R a sign u v a' b
```

### [ir_carry_opposite](IntrinsicRowsCarry.lean#L64)

Theorem

```lean
theorem ir_carry_opposite (dx : G x u) (dy : G y v) :
    Projective.opposite Q e x y ↔ Projective.opposite R a u v
```

### [ir_carry_power](IntrinsicRowsCarry.lean#L75)

Theorem

```lean
theorem ir_carry_power (n : Nat) (dx : G x u) (dz : G z w) :
    Projective.power Q e x n z ↔ Projective.power R a u n w
```

### [ir_carry_push_anchor](IntrinsicRowsCarry.lean#L52)

Theorem

```lean
theorem ir_carry_push_anchor (d : Bridge Q R G) (m : G e a) (h : Anchor Q e) : Anchor R a
```

### [ir_carry_quadrance](IntrinsicRowsCarry.lean#L147)

Theorem

```lean
theorem ir_carry_quadrance (sign : Bool) :
    ir_carry G (Projective.quadrance Q e sign) (Projective.quadrance R a sign)
```

### [ir_carry_spread](IntrinsicRowsCarry.lean#L151)

Theorem

```lean
theorem ir_carry_spread (sign : Bool) :
    ir_carry G (Projective.spread Q e sign) (Projective.spread R a sign)
```

### [ir_carry_star](IntrinsicRowsCarry.lean#L84)

Theorem

```lean
theorem ir_carry_star (dx : G x u) (dy : G y v) :
    Projective.star Q e x y ↔ Projective.star R a u v
```

### [ir_carry_unit](IntrinsicRowsCarry.lean#L68)

Theorem

```lean
theorem ir_carry_unit (dx : G x u) : x=e ↔ u=a
```

## IntrinsicRowsMove

### [ir_at](IntrinsicRowsMove.lean#L72)

Theorem

```lean
theorem ir_at (p : DistinctAxis Q e) (d : Bridge Q R G) (m : LineMotion Q M)
    (rx : Radial Q e x) (dx : G x A) (dy : G y B) :
    ir_push G M A B ↔ M x y
```

### [ir_axis_move](IntrinsicRowsMove.lean#L67)

Theorem

```lean
theorem ir_axis_move (p : DistinctAxis Q e) (m : LineMotion Q M)
    (rx : Radial Q e x) (xy : M x y) : Radial Q e y
```

### [ir_base_map](IntrinsicRowsMove.lean#L55)

Theorem

```lean
theorem ir_base_map (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (g : ir_base Q e o) : ir_base R E O
```

### [ir_quiet](IntrinsicRowsMove.lean#L49)

Theorem

```lean
theorem ir_quiet (d : Bridge Q R G) (de : G e E) (dx : G x A)
    (h : sx_quiet Q e x) : sx_quiet R E A
```

### [ir_shift](IntrinsicRowsMove.lean#L38)

Theorem

```lean
theorem ir_shift (d : Bridge Q R G) (de : G e E) (do' : G o O) (h : sc_shift Q e o) :
    sc_shift R E O
```

## IntrinsicRowsRepeat

### [ir_next](IntrinsicRowsRepeat.lean#L71)

Theorem

```lean
theorem ir_next {S : X → Prop} {T : Y → Prop} (d : Bridge Q R G)
    (h : ∀ x y, G x y → (S x ↔ T y)) (dx : G x A) (step : sx_next Q S x) :
    sx_next R T A
```

### [ir_next_iff](IntrinsicRowsRepeat.lean#L78)

Theorem

```lean
theorem ir_next_iff (d : Bridge Q R G) (de : G e E) (dx : G x A) :
    sx_next Q (sx_quiet Q e) x ↔ sx_next R (sx_quiet R E) A
```

### [ir_repeat](IntrinsicRowsRepeat.lean#L40)

Theorem

```lean
theorem ir_repeat (p : DistinctAxis Q e) (s : DistinctAxis R E)
    (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (h : sc_repeat Q e o) : sc_repeat R E O
```

## IntrinsicRowsAngular

### [ir_angular](IntrinsicRowsAngular.lean#L37)

Theorem

```lean
theorem ir_angular (g : ir_base Q e o) (c : sc_cycle Q e o) (x : X) :
    sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x
```

### [ir_cycle_map](IntrinsicRowsAngular.lean#L60)

Theorem

```lean
theorem ir_cycle_map (d : Bridge Q R G) (de : G e E) (do' : G o O) (s : DistinctAxis R E)
    (g : ir_base Q e o) (c : sc_cycle Q e o) : sc_cycle R E O
```

### [ir_descend](IntrinsicRowsAngular.lean#L69)

Theorem

```lean
theorem ir_descend (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (sep : ∀ x y, SameRow R x y → x=y) (g : ir_base Q e o) (c : sc_cycle Q e o) :
    sc_base R E O ∧ sc_cycle R E O
```

## IntrinsicRowsSpace

### [ir_bridge](IntrinsicRowsSpace.lean#L42)

Theorem

```lean
theorem ir_bridge (sym : ∀ x y, Q x y → Q y x)
    (cov : ∀ x, ∃ p, ir_coord Q D e x p)
    (eq : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)) :
    Bridge Q (ir_graph Q D e) (fun x p => ir_coord Q D e x p.val)
```

### [ir_graph](IntrinsicRowsSpace.lean#L39)

Definition

```lean
def ir_graph (Q D : X → X → Prop) (e : X) (p q : ir_space Q D e) :=
  ∃ x y, ir_coord Q D e x p.val ∧ ir_coord Q D e y q.val ∧ Q x y
```

### [ir_space](IntrinsicRowsSpace.lean#L36)

Definition

```lean
def ir_space (Q D : X → X → Prop) (e : X) :=
  {p : X × X // ∃ x, ir_coord Q D e x p}
```

### [ir_unique](IntrinsicRowsSpace.lean#L59)

Theorem

```lean
theorem ir_unique (sym : ∀ x y, Q x y → Q y x)
    (cov : ∀ x, ∃ p, ir_coord Q D e x p)
    (eq : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)) :
    ∀ p q, SameRow (ir_graph Q D e) p q → p=q
```

## IntrinsicRowsSolve

### [ir_construct](IntrinsicRowsSolve.lean#L37)

Theorem

```lean
theorem ir_construct (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ D, sc_turn Q D ∧
      let R := ir_graph Q D e
      let G := fun x (p : ir_space Q D e) => ir_coord Q D e x p.val
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ x y p q, G x p → G y q → (SameRow Q x y ↔ p=q)) ∧
      ∃ E O, G e E ∧ G o O ∧ sc_base R E O ∧ sc_cycle R E O
```

### [ir_iff](IntrinsicRowsSolve.lean#L63)

Theorem

```lean
theorem ir_iff :
    ir_base Q e o ∧ sc_cycle Q e o ↔ DistinctAxis Q e ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
        Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ G e E ∧ G o O ∧
        Start R E F O ∧ rl_round R E O
```

### [ir_solve](IntrinsicRowsSolve.lean#L55)

Theorem

```lean
theorem ir_solve (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ G e E ∧ G o O ∧
      Start R E F O ∧ rl_round R E O
```

## IntrinsicRowsRead

### [ir_edges_map](IntrinsicRowsRead.lean#L39)

Theorem

```lean
theorem ir_edges_map (d : Bridge Q R G) (k : ir_carry G K L') (dx : G x A) (dy : G y B) :
    KernelEdges K x y ↔ KernelEdges L' A B
```

### [ir_links_map](IntrinsicRowsRead.lean#L44)

Theorem

```lean
theorem ir_links_map (d : Bridge Q R G) (k : ir_carry G K L') (dx : G x A) (dy : G y B) :
    Links K x y ↔ Links L' A B
```

### [ir_read](IntrinsicRowsRead.lean#L49)

Theorem

```lean
theorem ir_read (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    Equivalent Q (Links A) ∧ ∀ x y, AxisValue Q e (A x y)
```

## IntrinsicRowsMark

### [ir_at_unit](IntrinsicRowsMark.lean#L67)

Theorem

```lean
theorem ir_at_unit (g : ir_base Q e o) (c : sc_cycle Q e o) (U : X → Prop) :
    (∃ v j, ConstantRow (Dual Q e true) v j ∧ U j) ↔ U e
```

### [ir_mark](IntrinsicRowsMark.lean#L34)

Theorem

```lean
theorem ir_mark (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    Equivalent Q (KernelEdges A) ∧ ConstantRow A o e ∧
      (∀ x z, ConstantRow A x z → z=e) ∧ ¬ Pole A ∧ Equivalent (TableEdges A) Q
```

## IntrinsicRowsMeasure

### [ir_fixed](IntrinsicRowsMeasure.lean#L74)

Theorem

```lean
theorem ir_fixed (g : ir_base Q e o) (c : sc_cycle Q e o) :
    Agree (Seed.Rebuild (Dual Q e true)) (Dual Q e true)
```

### [ir_measure_direct](IntrinsicRowsMeasure.lean#L34)

Theorem

```lean
theorem ir_measure_direct (g : ir_base Q e o) (c : sc_cycle Q e o)
    (sign : Bool) (x y q t : X) :
    Measure Q e sign x y q t ↔ Projective.metric Q e sign x y q t
```

### [ir_readings](IntrinsicRowsMeasure.lean#L59)

Theorem

```lean
theorem ir_readings (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    Agree (ReadQ A) (Projective.quadrance Q e true) ∧
    Agree (ReadS A) (Projective.spread Q e true)
```

## IntrinsicRowsActions

### [ir_actions](IntrinsicRowsActions.lean#L47)

Theorem

```lean
theorem ir_actions (g : ir_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    (∀ D, sc_turn Q D ↔ Transport A D) ∧
      ∀ M N, sc_pair Q M N ↔ LinkedPair A M N
```

### [ir_transport_map](IntrinsicRowsActions.lean#L39)

Theorem

```lean
theorem ir_transport_map (d : Bridge Q R G) (k : ir_carry G K L') (t : Transport K D) :
    Transport L' (ir_push G D)
```

## IntrinsicRowsTable

### [ir_change](IntrinsicRowsTable.lean#L37)

Theorem

```lean
theorem ir_change (v : Equivalent Q R) (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ir_base R e o ∧ sc_cycle R e o
```

### [ir_relation](IntrinsicRowsTable.lean#L68)

Theorem

```lean
theorem ir_relation :
    ir_datum Q ↔ ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ ir_table K
```

### [ir_reproduce](IntrinsicRowsTable.lean#L62)

Theorem

```lean
theorem ir_reproduce (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ir_table (Dual Q e true)
```

### [ir_table](IntrinsicRowsTable.lean#L50)

Definition

```lean
def ir_table (K : X → X → X → Prop) :=
  ∃ e o, ir_base (Links K) e o ∧ sc_cycle (Links K) e o ∧
    Agree K (Dual (Links K) e true)
```

### [ir_table_iff](IntrinsicRowsTable.lean#L54)

Theorem

```lean
theorem ir_table_iff : cl_datum K ↔ Thin (Links K) ∧ ir_table K
```

### [ir_unit](IntrinsicRowsTable.lean#L77)

Theorem

```lean
theorem ir_unit (g : ir_base Q e o) (c : sc_cycle Q e o)
    (b : ir_base Q a x) (r : sc_cycle Q a x) (v : Agree (Dual Q e true) (Dual Q a true)) :
    a=e
```

## IntrinsicRowsUnique

### [ir_invariants](IntrinsicRowsUnique.lean#L74)

Theorem

```lean
theorem ir_invariants (d : Bridge Q R G) (h : Bridge Q S H)
    (sep : ∀ a b, SameRow R a b → a=b) (s : ∀ u v, SameRow S u v → u=v)
    {j : Z} (de : G e E) (he : H e j) :
    ∃ T : Y → Z → Prop, Bridge R S T ∧ T E j ∧
      (∀ x a u, G x a → H x u → T a u) ∧ ir_carry_ops T R S E j ∧
      ∀ b, ir_carry T (Dual R E b) (Dual S j b) ∧
        ir_carry T (Projective.quadrance R E b) (Projective.quadrance S j b) ∧
        ir_carry T (Projective.spread R E b) (Projective.spread S j b)
```

### [ir_match](IntrinsicRowsUnique.lean#L41)

Theorem

```lean
theorem ir_match (d : Bridge Q R G) (h : Bridge Q S H)
    (sep : ∀ a b, SameRow R a b → a=b) (s : ∀ u v, SameRow S u v → u=v) :
    ∃ T : Y → Z → Prop, Bridge R S T ∧
      (∀ x a u, G x a → H x u → T a u) ∧
      (∀ a u v, T a u → T a v → u=v) ∧
      (∀ u a b, T a u → T b u → a=b) ∧
      ∀ L : Y → Z → Prop, Bridge R S L → (∀ x a u, G x a → H x u → L a u) →
        ∀ a u, L a u ↔ T a u
```

## IntrinsicRowsOperators

### [ir_adjoints](IntrinsicRowsOperators.lean#L41)

Theorem

```lean
theorem ir_adjoints (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (sep : ∀ a b, SameRow R a b → a=b) (st : Start R E F O) :
    let A := Dual R E true
    let p := (sx_dual st).1.spine
    let C := polar_code_carrier (Links A) E
    let V := C × C × C
    ir_base Q e o ∧ sc_cycle Q e o ↔ DistinctAxis Q e ∧
      (∃ D T : V → V → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
        joint_tests p false D ∧ joint_tests p true T ∧ joint_trace p D T) ∧
      ∀ x, ∃ (n m : Nat) (w : Y), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A E F x (n+n+1) (m+m) w
```

### [ir_rotate](IntrinsicRowsOperators.lean#L62)

Theorem

```lean
theorem ir_rotate (g : ir_base Q e o) (c : sc_cycle Q e o)
    (d : Bridge Q R G) (de : G e E) (do' : G o O) (sep : ∀ a b, SameRow R a b → a=b) :
    ∃ (F : Y) (st : Start R E F O),
    let p := (sx_dual st).1.spine
    let P := joint_positive p
    let N := joint_negative p
    ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
      (∀ v x, ordered_eq3 (ordered_compact p (ordered_scale p i v) x)
        (ordered_act p i (ordered_boost p v x))) ∧
      (∀ x y, polar_code_eq (P (ordered_act p i x) y) (polar_code_neg p (P x (ordered_act p i y))) ∧
        polar_code_eq (N (ordered_act p i x) y) (polar_code_neg p (N x (ordered_act p i y)))) ∧
      ∀ v x y,
        let B := ordered_boost p v
        let C := ordered_compact p v
        polar_code_eq (P (B x) y) (P x (B y)) ∧
        polar_code_eq (N (B x) y) (polar_code_neg p (N x (B y))) ∧
        polar_code_eq (P (C x) y) (polar_code_neg p (P x (C y))) ∧
        polar_code_eq (N (C x) y) (N x (C y))
```

## IntrinsicRowsGrowth

### [ir_fixed_map](IntrinsicRowsGrowth.lean#L69)

Theorem

```lean
theorem ir_fixed_map (m : ∀ {x u}, G x u → (S x ↔ T u)) :
    Range.Fixed K S ↔ Range.Fixed L' T
```

### [ir_generated_map](IntrinsicRowsGrowth.lean#L65)

Theorem

```lean
theorem ir_generated_map (dx : G x A) :
    Range.Generated K x ↔ Range.Generated L' A
```

### [ir_hull_map](IntrinsicRowsGrowth.lean#L61)

Theorem

```lean
theorem ir_hull_map (m : ∀ {x u}, G x u → (S x ↔ T u)) (dx : G x A) :
    Range.Hull K S x ↔ Range.Hull L' T A
```

### [ir_precedes_map](IntrinsicRowsGrowth.lean#L54)

Theorem

```lean
theorem ir_precedes_map (dx : G x A) (dy : G y B) :
    Range.Precedes K x y ↔ Range.Precedes L' A B
```

### [ir_push_fixed](IntrinsicRowsGrowth.lean#L77)

Theorem

```lean
theorem ir_push_fixed (v : Range.Fixed K S) :
    ∃ T, Range.Fixed L' T ∧ ∀ {x u}, G x u → (S x ↔ T u)
```

### [ir_stage_map](IntrinsicRowsGrowth.lean#L46)

Theorem

```lean
theorem ir_stage_map (n : Nat) (dx : G x A) :
    Growth.Stage K n x ↔ Growth.Stage L' n A
```

### [ir_step_map](IntrinsicRowsGrowth.lean#L41)

Theorem

```lean
theorem ir_step_map (m : ∀ {x u}, G x u → (S x ↔ T u)) (dz : G z C) :
    Growth.Step K S z ↔ Growth.Step L' T C
```

### [ir_unique_map](IntrinsicRowsGrowth.lean#L97)

Theorem

```lean
theorem ir_unique_map : Range.Unique K ↔ Range.Unique L'
```

### [ir_unique_push](IntrinsicRowsGrowth.lean#L90)

Theorem

```lean
theorem ir_unique_push (v : Range.Unique L') : Range.Unique K
```

## IntrinsicRowsRecord

### [ir_fold](IntrinsicRowsRecord.lean#L62)

Theorem

```lean
theorem ir_fold (h : ir_table K) (n : Nat) (P : Prop) : fold_record K n P ↔ P
```

### [ir_present](IntrinsicRowsRecord.lean#L34)

Theorem

```lean
theorem ir_present (h : ir_table K) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ rl_round R E O ∧ ir_carry G K (Dual R E true)
```

### [ir_write](IntrinsicRowsRecord.lean#L46)

Theorem

```lean
theorem ir_write (z : Origin (Links K) o) (row : ConstantRow K o e)
    (diag : ∀ x, ∃ y, K x x y) (n : Nat) (P : Prop) (hp : P) :
    fold_record K n P
```

## IntrinsicRowsExpand

### [ir_bound](IntrinsicRowsExpand.lean#L68)

Theorem

```lean
theorem ir_bound (h : ir_table K) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      let A := Dual R E true
      Bridge (Links K) R G ∧ (∀ a b, SameRow R a b → a=b) ∧
      Start R E F O ∧ cl_datum A ∧ ir_carry G K A ∧
      (Range.Unique K ↔ ∀ z, SquareValue (Links A) E F z →
        ∃ m, Projective.Mark (Links A) E m ∧ NormBelow (Links A) E F z m)
```

### [ir_generated](IntrinsicRowsExpand.lean#L60)

Theorem

```lean
theorem ir_generated (h : ir_table K) :
    Range.Unique K ↔ ∀ x, Range.Generated K x
```

### [ir_growth](IntrinsicRowsExpand.lean#L37)

Theorem

```lean
theorem ir_growth (h : ir_table K) (n : Nat) :
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
    (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
    ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z
```

### [ir_record](IntrinsicRowsExpand.lean#L79)

Theorem

```lean
theorem ir_record (n : Nat) :
    ir_table K ↔ ∃ e o,
      let Q := Links K
      let P := fold_record K n
      P (ir_base Q e o) ∧ P (sc_cycle Q e o) ∧ P (Agree K (Dual Q e true)) ∧
      P (ir_table K) ∧ P (ir_datum Q) ∧
      P (Range.Unique K ↔ ∀ x, Range.Generated K x) ∧
      P (∀ m : Nat, ∀ B : Prop, fold_record K m B ↔ B)
```

## IntrinsicRowsEntry

### [ir_duplicate](IntrinsicRowsEntry.lean#L37)

Theorem

```lean
theorem ir_duplicate (h : cl_datum K) :
    ∃ (Q : Option X → Option X → Prop) (a b : Option X) (G : Option X → X → Prop),
      ir_base Q a b ∧ sc_cycle Q a b ∧ ¬ Thin Q ∧
      Bridge Q (Links K) G ∧ ir_carry G (Dual Q a true) K ∧
      (Range.Unique (Dual Q a true) ↔ Range.Unique K)
```

### [ir_example](IntrinsicRowsEntry.lean#L71)

Theorem

```lean
theorem ir_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      ir_base Q e o ∧ sc_cycle Q e o ∧ ¬ Thin Q ∧
      (¬ ∃ B, Equivalent Q (Links B) ∧ cl_datum B) ∧
      Equivalent Q (Links A) ∧ ir_table A ∧ Agree (Seed.Rebuild A) A ∧
      Range.Unique A ∧ (∀ x, Range.Generated A x) ∧
      (∀ n, ∃ m z, Growth.Stage A n m ∧ Growth.Seen A (Growth.Stage A (n+1)) m m z ∧
         ¬ Range.Hull A (Growth.Stage A n) z) ∧
      ∀ n, fold_record A n (ir_table A ∧ Range.Unique A)
```
