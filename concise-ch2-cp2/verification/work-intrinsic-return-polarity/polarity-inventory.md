# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [polarity-audit.json](polarity-audit.json).

## ReturnPolarityBase

### [po_neg](ReturnPolarityBase.lean#L36)

Definition

```lean
def po_neg (Q : X → X → Prop) (o x y : X) := IntrinsicSum Q x y o
```

### [po_flip](ReturnPolarityBase.lean#L39)

Definition

```lean
def po_flip (Q : X → X → Prop) (o x y : X) :=
  ∃ z, po_neg Q o y z ∧ Q x z
```

### [po_map](ReturnPolarityBase.lean#L44)

Definition

```lean
def po_map (Q : X → X → Prop) (o : X) :=
  sc_pair Q (po_neg Q o) (po_neg Q o) ∧
    ∀ {x y}, po_neg Q o x y → po_neg Q o y x
```

## ReturnPolarityNeg

### [po_neg_symm](ReturnPolarityNeg.lean#L39)

Theorem

```lean
theorem po_neg_symm (g : gr_base Q e o M) (xy : po_neg Q o x y) : po_neg Q o y x
```

### [po_neg_parallel](ReturnPolarityNeg.lean#L45)

Theorem

```lean
theorem po_neg_parallel (g : gr_base Q e o M) :
    Generation.Parallel Q (po_neg Q o) ∧ po_neg Q o o o
```

### [po_neg_partner](ReturnPolarityNeg.lean#L60)

Theorem

```lean
theorem po_neg_partner (g : gr_base Q e o M) :
    ∃ V, sc_pair Q V (po_neg Q o) ∧ ∀ {x y}, V x y → V y x
```

### [po_neg_equal](ReturnPolarityNeg.lean#L77)

Theorem

```lean
theorem po_neg_equal (g : gr_base Q e o M) (d : sc_pair Q V (po_neg Q o))
    (xy : V x y) (yx : V y x) (xz : po_neg Q o x z) : SameRow Q y z
```

### [po_opposite](ReturnPolarityNeg.lean#L98)

Theorem

```lean
theorem po_opposite (g : gr_base Q e o M) : po_map Q o
```

## ReturnPolarityRead

### [po_read](ReturnPolarityRead.lean#L37)

Theorem

```lean
theorem po_read (yz : po_neg Q o y z) : po_flip Q o x y ↔ Q x z
```

### [po_sym](ReturnPolarityRead.lean#L40)

Theorem

```lean
theorem po_sym : ∀ x y, po_flip Q o x y → po_flip Q o y x
```

### [po_org](ReturnPolarityRead.lean#L45)

Theorem

```lean
theorem po_org : Origin (po_flip Q o) x ↔ Origin Q x
```

### [po_ray](ReturnPolarityRead.lean#L53)

Theorem

```lean
theorem po_ray : Radial (po_flip Q o) x y ↔ Radial Q x y
```

### [po_rows](ReturnPolarityRead.lean#L64)

Theorem

```lean
theorem po_rows : SameRow (po_flip Q o) x y ↔ SameRow Q x y
```

### [po_ali](ReturnPolarityRead.lean#L74)

Theorem

```lean
theorem po_ali : Aligned (po_flip Q o) x y ↔ Aligned Q x y
```

### [po_radial](ReturnPolarityRead.lean#L79)

Theorem

```lean
theorem po_radial (rx : Radial Q k x) : ∃ y, po_neg Q o x y ∧ Radial Q k y
```

### [po_same](ReturnPolarityRead.lean#L90)

Theorem

```lean
theorem po_same : Same (po_flip Q o) k x y ↔ Same Q k x y
```

### [po_quiet](ReturnPolarityRead.lean#L100)

Theorem

```lean
theorem po_quiet : sx_quiet (po_flip Q o) k x ↔ sx_quiet Q k x
```

## ReturnPolaritySum

### [po_carry](ReturnPolaritySum.lean#L39)

Theorem

```lean
theorem po_carry (b : Bridge Q R G) (z : G o O) :
    Bridge (po_flip Q o) (po_flip R O) G
```

### [po_probe](ReturnPolaritySum.lean#L44)

Theorem

```lean
theorem po_probe (g : gr_base Q e o M) {T : X → X → X → Prop} :
    ProbeSum (po_flip Q o) T ↔ ProbeSum Q T
```

### [po_sum](ReturnPolaritySum.lean#L59)

Theorem

```lean
theorem po_sum (g : gr_base Q e o M) :
    IntrinsicSum (po_flip Q o) x y z ↔ IntrinsicSum Q x y z
```

### [po_twice](ReturnPolaritySum.lean#L65)

Theorem

```lean
theorem po_twice (g : gr_base Q e o M) : Equivalent (po_flip (po_flip Q o) o) Q
```

## ReturnPolarityLocal

### [po_compare](ReturnPolarityLocal.lean#L39)

Theorem

```lean
theorem po_compare (g : gr_base Q e o M) (d : sc_pair Q U V)
    (xu : U x u) (yv : V y v) (t : sc_pair Q A B) :
    ProbeHit Q A x y ↔ ProbeHit Q A u v
```

### [po_pairs](ReturnPolarityLocal.lean#L54)

Theorem

```lean
theorem po_pairs (g : gr_base Q e o M) (p : po_map Q o) :
    sc_pair (po_flip Q o) U V ↔ sc_pair Q U V
```

### [po_back](ReturnPolarityLocal.lean#L71)

Theorem

```lean
theorem po_back (g : gr_base Q e o M) (p : po_map Q o) (d : sc_pair (po_flip Q o) U V) :
    ∃ W, sc_pair Q U W
```

### [po_walk](ReturnPolarityLocal.lean#L76)

Theorem

```lean
theorem po_walk (g : gr_base Q e o M) (p : po_map Q o) (run : rb_walk Q e b U S a z) :
    ∃ T, rb_walk (po_flip Q o) e b U T a z ∧ ∀ t, T t ↔ S t
```

### [po_local](ReturnPolarityLocal.lean#L86)

Theorem

```lean
theorem po_local (g : gr_base Q e o M) (p : po_map Q o) :
    rb_local (po_flip Q o) e o
```

## ReturnPolarityMove

### [po_move_quiet](ReturnPolarityMove.lean#L36)

Theorem

```lean
theorem po_move_quiet (d : Equivalent Q R) : sx_quiet Q x y ↔ sx_quiet R x y
```

### [po_move_bridge](ReturnPolarityMove.lean#L40)

Theorem

```lean
theorem po_move_bridge (d : Equivalent Q R) (b : Bridge Q Q D) : Bridge R R D
```

### [po_move_pair](ReturnPolarityMove.lean#L43)

Theorem

```lean
theorem po_move_pair (d : Equivalent Q R) (h : sc_pair Q U V) : sc_pair R U V
```

### [po_move_cross](ReturnPolarityMove.lean#L49)

Theorem

```lean
theorem po_move_cross (d : Equivalent Q R) (h : ge_cross Q e U V) : ge_cross R e U V
```

### [po_move_walk](ReturnPolarityMove.lean#L56)

Theorem

```lean
theorem po_move_walk (d : Equivalent Q R) {S : X → Prop} (w : ge_walk Q e M S a) :
    ∃ T, ge_walk R e M T a ∧ ∀ z, S z ↔ T z
```

### [po_move_axis](ReturnPolarityMove.lean#L67)

Theorem

```lean
theorem po_move_axis (d : Equivalent Q R) (loc : ge_axis Q e o) : ge_axis R e o
```

### [po_move](ReturnPolarityMove.lean#L77)

Theorem

```lean
theorem po_move (g : gr_base Q e o M) (d : Equivalent Q R) : gr_base R e o M
```

### [po_move_return](ReturnPolarityMove.lean#L89)

Theorem

```lean
theorem po_move_return (g : gr_return Q e o M) (d : Equivalent Q R) :
    gr_return R e o M
```

## ReturnPolarityTransport

### [po_fix](ReturnPolarityTransport.lean#L35)

Theorem

```lean
theorem po_fix (g : gr_base Q e o M) (b : Bridge Q Q D) : D o o
```

### [po_bridge](ReturnPolarityTransport.lean#L39)

Theorem

```lean
theorem po_bridge (g : gr_base Q e o M) (b : Bridge Q Q D) :
    Bridge (po_flip Q o) (po_flip Q o) D
```

### [po_rotate](ReturnPolarityTransport.lean#L43)

Theorem

```lean
theorem po_rotate (g : gr_base Q e o M) (d : rb_turn Q D) :
    rb_turn (po_flip Q o) D
```

### [po_step](ReturnPolarityTransport.lean#L51)

Theorem

```lean
theorem po_step (g : gr_base Q e o M) :
    ex_shift (po_flip Q o) e o (Chain (po_neg Q o) M)
```

### [po_base](ReturnPolarityTransport.lean#L69)

Theorem

```lean
theorem po_base (g : gr_base Q e o M) :
    gr_base (po_flip Q o) e o (Chain (po_neg Q o) M)
```

## ReturnPolarityChoice

### [po_cross](ReturnPolarityChoice.lean#L36)

Theorem

```lean
theorem po_cross (g : gr_base Q e o M) :
    gr_return (po_flip Q o) e o (Chain (po_neg Q o) M) ↔ Q e e
```

### [po_calibrated](ReturnPolarityChoice.lean#L47)

Theorem

```lean
theorem po_calibrated (g : gr_base Q e o M) :
    gr_return Q e o M ↔ po_flip Q o e e
```

### [po_loop](ReturnPolarityChoice.lean#L52)

Theorem

```lean
theorem po_loop (g : gr_base Q e o M) (ra : Radial Q e a) (aa : Q a a) :
    ∃ N, gr_return (po_flip Q o) a o N
```

### [po_choose](ReturnPolarityChoice.lean#L61)

Theorem

```lean
theorem po_choose (g : gr_base Q e o M) :
    (∃ a N, Radial Q e a ∧ gr_return Q a o N ∧ po_flip Q o a a) ∨
    (∃ a N, Radial Q e a ∧ gr_return (po_flip Q o) a o N ∧ Q a a)
```

### [po_exact](ReturnPolarityChoice.lean#L69)

Theorem

```lean
theorem po_exact (g : gr_base Q e o M) :
    (uf_datum Q ↔ ∃ x, po_flip Q o x x) ∧
    (uf_datum (po_flip Q o) ↔ ∃ x, Q x x) ∧
    (uf_datum Q ∨ uf_datum (po_flip Q o)) ∧
    ¬ (uf_datum Q ∧ uf_datum (po_flip Q o))
```

### [po_separate](ReturnPolarityChoice.lean#L83)

Theorem

```lean
theorem po_separate (g : gr_base Q e o M) : ¬ ∃ D, Bridge Q (po_flip Q o) D
```

## ReturnPolarityCore

### [po_datum](ReturnPolarityCore.lean#L38)

Definition

```lean
def po_datum (Q : X → X → Prop) := ∃ e o M, gr_base Q e o M
```

### [po_other](ReturnPolarityCore.lean#L41)

Definition

```lean
def po_other (Q : X → X → Prop) (x y : X) :=
  ∃ o, Origin Q o ∧ po_flip Q o x y
```

### [po_core](ReturnPolarityCore.lean#L46)

Definition

```lean
def po_core (Q : X → X → Prop) (x y : X) :=
  (Q x y ∧ ∃ t, po_other Q t t) ∨ (po_other Q x y ∧ ∃ t, Q t t)
```

### [po_at](ReturnPolarityCore.lean#L49)

Theorem

```lean
theorem po_at (g : gr_base Q e o M) : Equivalent (po_other Q) (po_flip Q o)
```

### [po_other_map](ReturnPolarityCore.lean#L56)

Theorem

```lean
theorem po_other_map (d : Bridge Q R G) : Bridge (po_other Q) (po_other R) G
```

### [po_core_map](ReturnPolarityCore.lean#L61)

Theorem

```lean
theorem po_core_map (d : Bridge Q R G) : Bridge (po_core Q) (po_core R) G
```

### [po_other_eq](ReturnPolarityCore.lean#L68)

Theorem

```lean
theorem po_other_eq {T : X → X → Prop} (q : Equivalent Q T) :
    Equivalent (po_other Q) (po_other T)
```

### [po_core_eq](ReturnPolarityCore.lean#L74)

Theorem

```lean
theorem po_core_eq {T : X → X → Prop} (q : Equivalent Q T) :
    Equivalent (po_core Q) (po_core T)
```

### [po_reverse](ReturnPolarityCore.lean#L81)

Theorem

```lean
theorem po_reverse (g : po_datum Q) : Equivalent (po_other (po_other Q)) Q
```

### [po_unordered](ReturnPolarityCore.lean#L87)

Theorem

```lean
theorem po_unordered (g : po_datum Q) : Equivalent (po_core (po_other Q)) (po_core Q)
```

### [po_clean](ReturnPolarityCore.lean#L93)

Theorem

```lean
theorem po_clean (ok : uf_datum Q) : Equivalent (po_core Q) Q
```

### [po_dirty](ReturnPolarityCore.lean#L100)

Theorem

```lean
theorem po_dirty (g : gr_base Q e o M) (hit : ∃ a, Q a a) :
    Equivalent (po_core Q) (po_flip Q o)
```

## ReturnPolarityOps

### [po_dilation](ReturnPolarityOps.lean#L38)

Theorem

```lean
theorem po_dilation (g : gr_base Q e o M) :
    Dilation (po_flip Q o) D ↔ Dilation Q D
```

### [po_scale](ReturnPolarityOps.lean#L53)

Theorem

```lean
theorem po_scale (g : gr_base Q e o M) :
    ProjectiveScale (po_flip Q o) a x y z ↔ ProjectiveScale Q a x y z
```

### [po_plus](ReturnPolarityOps.lean#L59)

Theorem

```lean
theorem po_plus (g : gr_base Q e o M) :
    Projective.plus (po_flip Q o) a x y z ↔ Projective.plus Q a x y z
```

### [po_minus](ReturnPolarityOps.lean#L64)

Theorem

```lean
theorem po_minus (g : gr_base Q e o M) :
    Projective.minus (po_flip Q o) a x y z ↔ Projective.minus Q a x y z
```

### [po_projective_opposite](ReturnPolarityOps.lean#L68)

Theorem

```lean
theorem po_projective_opposite (g : gr_base Q e o M) :
    Projective.opposite (po_flip Q o) a x y ↔ Projective.opposite Q a x y
```

### [po_times](ReturnPolarityOps.lean#L72)

Theorem

```lean
theorem po_times (g : gr_base Q e o M) :
    Projective.times (po_flip Q o) a x y z ↔ Projective.times Q a x y z
```

### [po_inverse](ReturnPolarityOps.lean#L78)

Theorem

```lean
theorem po_inverse (g : gr_base Q e o M) :
    Projective.inverse (po_flip Q o) a x y ↔ Projective.inverse Q a x y
```

### [po_power](ReturnPolarityOps.lean#L82)

Theorem

```lean
theorem po_power (g : gr_base Q e o M) (n : Nat) :
    Projective.power (po_flip Q o) a x n z ↔ Projective.power Q a x n z
```

## ReturnPolarityOpsLogic

### [po_mark](ReturnPolarityOpsLogic.lean#L36)

Theorem

```lean
theorem po_mark (g : gr_base Q e o M) :
    Projective.Mark (po_flip Q o) a x ↔ Projective.Mark Q a x
```

### [po_rec_graph](ReturnPolarityOpsLogic.lean#L49)

Theorem

```lean
theorem po_rec_graph (g : gr_base Q e o M) {Y : Sort _}
    {init v : Y} {A B : X → Y → Y → Prop}
    (step : ∀ i j k, A i j k ↔ B i j k) :
    Projective.RecGraph (po_flip Q o) a init A x v ↔ Projective.RecGraph Q a init B x v
```

### [po_exponent](ReturnPolarityOpsLogic.lean#L62)

Theorem

```lean
theorem po_exponent (g : gr_base Q e o M) :
    Projective.exponent (po_flip Q o) a x y z ↔ Projective.exponent Q a x y z
```

### [po_bit](ReturnPolarityOpsLogic.lean#L66)

Theorem

```lean
theorem po_bit (g : gr_base Q e o M) :
    Projective.bit (po_flip Q o) a x ↔ Projective.bit Q a x
```

### [po_both](ReturnPolarityOpsLogic.lean#L70)

Theorem

```lean
theorem po_both (g : gr_base Q e o M) :
    Projective.both (po_flip Q o) a x y z ↔ Projective.both Q a x y z
```

### [po_either](ReturnPolarityOpsLogic.lean#L74)

Theorem

```lean
theorem po_either (g : gr_base Q e o M) :
    Projective.either (po_flip Q o) a x y z ↔ Projective.either Q a x y z
```

### [po_ops](ReturnPolarityOpsLogic.lean#L81)

Theorem

```lean
theorem po_ops (g : gr_base Q e o M) (a : X) : ir_carry_ops Eq (po_flip Q o) Q a a
```

## ReturnPolarityPairing

### [po_scale_neg](ReturnPolarityPairing.lean#L36)

Theorem

```lean
theorem po_scale_neg (g : gr_base Q e o M) (s : ProjectiveScale Q a x y z) :
    ∃ u v, po_neg Q o x u ∧ po_neg Q o z v ∧ ProjectiveScale Q a u y v
```

### [po_pairing](ReturnPolarityPairing.lean#L58)

Theorem

```lean
theorem po_pairing (g : gr_base Q e o M) :
    Projective.pairing (po_flip Q o) a x y z ↔ Projective.pairing Q a x y z
```

### [po_form](ReturnPolarityPairing.lean#L71)

Theorem

```lean
theorem po_form (g : gr_base Q e o M) (sign : Bool) :
    Projective.form (po_flip Q o) a sign x y z ↔ Projective.form Q a sign x y z
```

### [po_domain](ReturnPolarityPairing.lean#L78)

Theorem

```lean
theorem po_domain (g : gr_base Q e o M) (sign : Bool) :
    Projective.domain (po_flip Q o) a sign x y ↔ Projective.domain Q a sign x y
```

### [po_dual](ReturnPolarityPairing.lean#L86)

Theorem

```lean
theorem po_dual (g : gr_base Q e o M) (sign : Bool) :
    Agree (Dual (po_flip Q o) a sign) (Dual Q a sign)
```

### [po_measure](ReturnPolarityPairing.lean#L100)

Theorem

```lean
theorem po_measure (g : gr_base Q e o M) (sign : Bool) :
    Measure (po_flip Q o) a sign x y z t ↔ Measure Q a sign x y z t
```

### [po_metric](ReturnPolarityPairing.lean#L111)

Theorem

```lean
theorem po_metric (h : gr_return Q e o M) (sign : Bool) :
    Measure (po_flip Q o) e sign x y z t ↔ Projective.metric Q e sign x y z t
```

### [po_quadrance](ReturnPolarityPairing.lean#L116)

Theorem

```lean
theorem po_quadrance (h : gr_return Q e o M) (sign : Bool) :
    Agree (Distance (po_flip Q o) e sign) (Projective.quadrance Q e sign)
```

### [po_spread](ReturnPolarityPairing.lean#L120)

Theorem

```lean
theorem po_spread (h : gr_return Q e o M) (sign : Bool) :
    Agree (Angle (po_flip Q o) e sign) (Projective.spread Q e sign)
```

### [po_star_neg](ReturnPolarityPairing.lean#L126)

Theorem

```lean
theorem po_star_neg (g : gr_base Q e o M) (rx : Radial Q a x)
    (xu : po_neg Q o x u) (ru : Radial Q a u) :
    Projective.star (po_flip Q o) a x y ↔ Projective.star Q a u y
```

### [po_kernel](ReturnPolarityPairing.lean#L142)

Theorem

```lean
theorem po_kernel (g : gr_base Q e o M) (sign : Bool) :
    Agree (Projective.kernel (po_flip Q o) a sign) (Projective.kernel Q a sign)
```

## ReturnPolarityPoleRead

### [po_pole_descend](ReturnPolarityPoleRead.lean#L40)

Theorem

```lean
theorem po_pole_descend (g : gr_return Q e o M) :
    let L := Dual Q e false
    (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧
    ∀ x y b, po_neg Q o y b →
      (KernelEdges L x y ↔ Q x b) ∧ (Links L x y ↔ Q x b) ∧
      (L x y o ↔ Q x b) ∧ (L x y e ↔ Dual Q e true x b e)
```

## ReturnPolarityPole

### [po_pole_contact](ReturnPolarityPole.lean#L40)

Theorem

```lean
theorem po_pole_contact (g : gr_return Q e o M) :
    let L := Dual Q e false
    Equivalent (po_flip Q o) (KernelEdges L) ∧
    Equivalent (po_flip Q o) (Links L) ∧
    (∀ x y, po_flip Q o x y ↔ L x y o) ∧ Pole L
```

### [po_pole](ReturnPolarityPole.lean#L62)

Theorem

```lean
theorem po_pole (g : gr_return Q e o M) :
    Equivalent (po_flip Q o) (Links (Dual Q e false))
```

### [po_pole_reply](ReturnPolarityPole.lean#L68)

Theorem

```lean
theorem po_pole_reply (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Equivalent (po_flip Q o) (KernelEdges L) ∧
    Equivalent (po_flip Q o) (Links L) ∧
    (∀ x y, po_flip Q o x y ↔ L x y o) ∧
    (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧ Pole L ∧
    ∀ x y b, po_neg Q o y b → (L x y e ↔ K x b e)
```

## ReturnPolarityPoleLabel

### [po_pole_label](ReturnPolarityPoleLabel.lean#L40)

Theorem

```lean
theorem po_pole_label (g : gr_return Q e o M) (yb : po_neg Q o y b) (x z : X) :
    (Dual Q e false x y z ↔ ∃ a, Dual Q e true x b a ∧ FlipLabel Q e a z) ∧
    (Dual Q e true x b z ↔ ∃ a, Dual Q e false x y a ∧ FlipLabel Q e z a)
```

### [po_pole_exchange](ReturnPolarityPoleLabel.lean#L61)

Theorem

```lean
theorem po_pole_exchange (g : gr_return Q e o M) (r : uf_reply Q e o K L)
    (yb : po_neg Q o y b) (x z : X) :
    (L x y z ↔ ∃ a, K x b a ∧ FlipLabel Q e a z) ∧
    (K x b z ↔ ∃ a, L x y a ∧ FlipLabel Q e z a)
```

## ReturnPolarityPoleRecover

### [po_pole_edges](ReturnPolarityPoleRecover.lean#L39)

Theorem

```lean
theorem po_pole_edges (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Equivalent Q (NegativeEdges L) ∧ Equivalent Q (TableEdges L)
```

### [po_pole_recover](ReturnPolarityPoleRecover.lean#L65)

Theorem

```lean
theorem po_pole_recover (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Agree L (Seed.Rebuild L) ∧
    Agree K (fun x y z => ∃ a b, ConstantRow L a b ∧ Dual (TableEdges L) b true x y z)
```

## ReturnPolarityPoleMeter

### [po_pole_meter](ReturnPolarityPoleMeter.lean#L40)

Theorem

```lean
theorem po_pole_meter (g : gr_return Q e o M) (r : uf_reply Q e o K L) :
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
    (∀ x z, ReadS L x x z ↔ z=e) ∧ ¬ Pole K ∧ Pole L
```

## ReturnPolarityPoleSelect

### [po_pole_carry](ReturnPolarityPoleSelect.lean#L43)

Theorem

```lean
theorem po_pole_carry (g : gr_return Q e o M) (r : uf_reply Q e o K L)
    (j : gr_return R E O N') (s : uf_reply R E O A B)
    (m : ∀ x, ∃ u, G x u) (n : ∀ u, ∃ x, G x u) :
    ir_carry G L B ↔ Bridge Q R G ∧ G e E ∧ G o O ∧ ir_carry G K A
```

### [po_pole_select](ReturnPolarityPoleSelect.lean#L79)

Theorem

```lean
theorem po_pole_select (g : gr_return Q e o M) (r : uf_reply Q e o K L)
    (j : gr_return R E O N') (s : uf_reply R E O A B) :
    (∃ G, Bridge Q R G) ↔ ∃ G : X → Y → Prop,
      (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧ ir_carry G L B
```

## ReturnPolarityOrient

### [po_sides](ReturnPolarityOrient.lean#L38)

Theorem

```lean
theorem po_sides (q : po_datum Q) :
    (Equivalent (po_core Q) Q ∧ Equivalent (po_other (po_core Q)) (po_other Q)) ∨
    (Equivalent (po_core Q) (po_other Q) ∧ Equivalent (po_other (po_core Q)) Q)
```

### [po_pick](ReturnPolarityOrient.lean#L49)

Theorem

```lean
theorem po_pick (g : gr_base Q e o M) :
    ∃ a N, Radial Q e a ∧ gr_return (po_core Q) a o N
```

### [po_admits](ReturnPolarityOrient.lean#L55)

Theorem

```lean
theorem po_admits (q : po_datum Q) : uf_datum (po_core Q)
```

### [po_fixed](ReturnPolarityOrient.lean#L60)

Theorem

```lean
theorem po_fixed (q : po_datum Q) : Equivalent (po_core (po_core Q)) (po_core Q)
```

### [po_closed](ReturnPolarityOrient.lean#L63)

Theorem

```lean
theorem po_closed (q : po_datum Q) : po_datum (po_other Q)
```

### [po_core_dual](ReturnPolarityOrient.lean#L67)

Theorem

```lean
theorem po_core_dual (q : po_datum Q) (a : X) (sign : Bool) :
    Agree (Dual (po_core Q) a sign) (Dual Q a sign)
```

### [po_group](ReturnPolarityOrient.lean#L77)

Theorem

```lean
theorem po_group (q : po_datum Q) :
    Bridge (po_other Q) (po_other Q) D ↔ Bridge Q Q D
```

### [po_common_group](ReturnPolarityOrient.lean#L85)

Theorem

```lean
theorem po_common_group (q : po_datum Q) :
    Bridge (po_core Q) (po_core Q) D ↔ Bridge Q Q D
```

## ReturnPolaritySphere

### [po_sphere](ReturnPolaritySphere.lean#L36)

Theorem

```lean
theorem po_sphere (h : gr_return Q e o M) (x : X) :
    po_other Q x x ↔ ∃ D, Bridge Q Q D ∧ D e x
```

### [po_unit](ReturnPolaritySphere.lean#L56)

Theorem

```lean
theorem po_unit (h : gr_return Q e o M) (x : X) :
    (∃ b N, gr_return Q x b N) ↔ DistinctAxis Q x ∧ po_other Q x x
```

### [po_transitive](ReturnPolaritySphere.lean#L62)

Theorem

```lean
theorem po_transitive (h : gr_return Q e o M)
    (xx : po_other Q x x) (yy : po_other Q y y) :
    ∃ D, Bridge Q Q D ∧ Bridge (po_other Q) (po_other Q) D ∧ D x y
```

## ReturnPolarityUnit

### [po_unit_row](ReturnPolarityUnit.lean#L37)

Definition

```lean
def po_unit_row (Q : X → X → Prop) (x : X) := Q x x ∨ po_other Q x x
```

### [po_diag](ReturnPolarityUnit.lean#L39)

Theorem

```lean
theorem po_diag (q : po_datum Q) (x : X) :
    po_unit_row Q x ↔ po_other (po_core Q) x x
```

### [po_pin_eq](ReturnPolarityUnit.lean#L48)

Theorem

```lean
theorem po_pin_eq {R : X → X → Prop} (v : Equivalent Q R) :
    DistinctAxis Q x ↔ DistinctAxis R x
```

### [po_pin](ReturnPolarityUnit.lean#L55)

Theorem

```lean
theorem po_pin (q : po_datum Q) (x : X) :
    DistinctAxis (po_core Q) x ↔ DistinctAxis Q x
```

### [po_units](ReturnPolarityUnit.lean#L67)

Theorem

```lean
theorem po_units (q : po_datum Q) (x : X) :
    (∃ o M, gr_return (po_core Q) x o M) ↔ DistinctAxis Q x ∧ po_unit_row Q x
```

### [po_orbit](ReturnPolarityUnit.lean#L72)

Theorem

```lean
theorem po_orbit (q : po_datum Q) :
    (∃ x, po_unit_row Q x ∧ DistinctAxis Q x) ∧
    ∀ x y, po_unit_row Q x → (po_unit_row Q y ↔ ∃ D, Bridge Q Q D ∧ D x y)
```

## ReturnPolarityLift

### [po_lift_bridge](ReturnPolarityLift.lean#L39)

Theorem

```lean
theorem po_lift_bridge (r : po_datum R) (d : Bridge Q (po_other R) G) :
    Bridge (po_other Q) R G
```

### [po_lift_double](ReturnPolarityLift.lean#L44)

Theorem

```lean
theorem po_lift_double (r : po_datum R) (d : Bridge Q (po_other R) G) :
    Equivalent (po_other (po_other Q)) Q
```

### [po_lift_pin](ReturnPolarityLift.lean#L54)

Theorem

```lean
theorem po_lift_pin (g : gr_base R E O N') (d : Bridge Q (po_other R) G)
    (de : G e E) (p : DistinctAxis Q e) : DistinctAxis (po_other Q) e
```

### [po_lift_return](ReturnPolarityLift.lean#L71)

Theorem

```lean
theorem po_lift_return (h : gr_return R E O N') (d : Bridge Q (po_other R) G)
    (de : G e E) (do' : G o O) (p : DistinctAxis Q e) :
    gr_return (po_other Q) e o (ir_push (fun y x => G x y) N')
```

### [po_lift](ReturnPolarityLift.lean#L77)

Theorem

```lean
theorem po_lift (h : gr_return R E O N') (d : Bridge Q (po_other R) G)
    (de : G e E) (p : DistinctAxis Q e) : po_datum Q
```

## ReturnPolarityTrial

### [po_trial](ReturnPolarityTrial.lean#L39)

Definition

```lean
def po_trial (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  FullReply (kp_seed Q e o) L ∧ Equivalent Q (Links L) ∧
    (∃ u, ∀ z, ReadS L o o z ↔ z=u) ∧
    ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T
```

### [po_trial_return](ReturnPolarityTrial.lean#L46)

Theorem

```lean
theorem po_trial_return (t : po_trial Q e o L) :
    Thin Q ∧ (∃ M, gr_return Q e o M) ∧ uf_reply Q e o L (sh_table L)
```

### [po_trial_iff](ReturnPolarityTrial.lean#L61)

Theorem

```lean
theorem po_trial_iff : (∃ L, po_trial Q e o L) ↔ Thin Q ∧ ∃ M, gr_return Q e o M
```

## ReturnPolarityKeep

### [po_keep](ReturnPolarityKeep.lean#L39)

Definition

```lean
def po_keep (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  kp_answer Q e o L ∧ (∃ a, ∀ z, L o o z → Q a z) ∧
  ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T
```

### [po_consistency](ReturnPolarityKeep.lean#L43)

Theorem

```lean
theorem po_consistency (h : kp_answer Q e o L) (hit : ∃ a, ∀ z, L o o z → Q a z) :
    dg_base Q e o
```

### [po_keep_iff](ReturnPolarityKeep.lean#L58)

Theorem

```lean
theorem po_keep_iff : po_keep Q e o L ↔ po_trial Q e o L
```

### [po_keep_exact](ReturnPolarityKeep.lean#L79)

Theorem

```lean
theorem po_keep_exact : (∃ L, po_keep Q e o L) ↔ Thin Q ∧ ∃ M, gr_return Q e o M
```

## ReturnPolarityObservation

### [po_observe](ReturnPolarityObservation.lean#L42)

Definition

```lean
def po_observe (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y) (T : Y → Y → Y → Prop),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ po_keep R E O T ∧
    ir_carry G K T ∧ ir_carry G L (sh_table T)
```

### [po_focus](ReturnPolarityObservation.lean#L50)

Theorem

```lean
theorem po_focus (g : gr_return R E O N') (b : Bridge Q R G ∨ Bridge Q (po_other R) G) :
    Bridge (po_core Q) R G
```

### [po_start](ReturnPolarityObservation.lean#L59)

Theorem

```lean
theorem po_start (h : gr_return R E O N') (b : Bridge Q R G ∨ Bridge Q (po_other R) G)
    (de : G e E) (p : DistinctAxis Q e) : po_datum Q
```

### [po_out](ReturnPolarityObservation.lean#L66)

Theorem

```lean
theorem po_out (q : po_datum Q) (b : Bridge (po_core Q) R G) :
    Bridge Q R G ∨ Bridge Q (po_other R) G
```

### [po_sound](ReturnPolarityObservation.lean#L74)

Theorem

```lean
theorem po_sound (t : po_observe Q e K L) :
    po_datum Q ∧ ∃ o M, gr_return (po_core Q) e o M ∧ uf_reply (po_core Q) e o K L
```

## ReturnPolaritySelection

### [po_complete](ReturnPolaritySelection.lean#L37)

Theorem

```lean
theorem po_complete (q : po_datum Q) (h : gr_return (po_core Q) e o M)
    (r : uf_reply (po_core Q) e o K L) : po_observe Q e K L
```

### [po_equivalence](ReturnPolaritySelection.lean#L55)

Theorem

```lean
theorem po_equivalence : po_datum Q ↔ ∃ e K L, po_observe Q e K L
```

### [po_formula](ReturnPolaritySelection.lean#L65)

Theorem

```lean
theorem po_formula (q : po_datum Q) :
    po_observe Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [po_agreement](ReturnPolaritySelection.lean#L84)

Theorem

```lean
theorem po_agreement (t : po_observe Q e K L) (s : po_observe Q a A B) (x y : X) :
    (Agree K A ∧ Agree L B ↔ e=a) ∧
    ((∃ z, ReadS L x x z ∧ ReadS A y y z) ↔ e=a)
```

## ReturnPolarityRepeat

### [po_preserve](ReturnPolarityRepeat.lean#L38)

Theorem

```lean
theorem po_preserve (v : Equivalent Q R) (t : po_observe Q e K L) :
    po_observe R e K L
```

### [po_exchange](ReturnPolarityRepeat.lean#L47)

Theorem

```lean
theorem po_exchange (t : po_observe Q e K L) : po_observe (po_other Q) e K L
```

### [po_outputs](ReturnPolarityRepeat.lean#L58)

Theorem

```lean
theorem po_outputs (t : po_observe Q e K L) :
    Equivalent (po_core Q) (Links K) ∧ Equivalent (po_other (po_core Q)) (Links L) ∧
    ((Equivalent Q (Links K) ∧ Equivalent (po_other Q) (Links L)) ∨
     (Equivalent Q (Links L) ∧ Equivalent (po_other Q) (Links K)))
```

### [po_repeat](ReturnPolarityRepeat.lean#L73)

Theorem

```lean
theorem po_repeat (t : po_observe Q e K L) :
    po_observe (Links K) e K L ∧ po_observe (Links L) e K L
```

### [po_iterate](ReturnPolarityRepeat.lean#L81)

Theorem

```lean
theorem po_iterate (t : po_observe Q e K L) (n : Nat)
    (F : Nat → X → X → Prop) (start : Equivalent Q (F 0))
    (step : ∀ j, Equivalent (F (j+1)) (Links K) ∨ Equivalent (F (j+1)) (Links L)) :
    po_observe (F n) e K L
```

## ReturnPolarityHistory

### [po_next](ReturnPolarityHistory.lean#L38)

Theorem

```lean
theorem po_next (t : po_observe Q e K L)
    (s : po_observe (Links K) a A B ∨ po_observe (Links L) a A B) (x y : X) :
    (∃ z, ReadS L x x z ∧ ReadS A y y z) ↔ Agree K A ∧ Agree L B
```

### [po_history](ReturnPolarityHistory.lean#L51)

Theorem

```lean
theorem po_history (A B : Nat → X → X → X → Prop) (x y : Nat → X)
    (first : ∃ e, po_observe Q e (A 0) (B 0))
    (step : ∀ n, ∃ a, po_observe (Links (A n)) a (A (n+1)) (B (n+1)) ∨
      po_observe (Links (B n)) a (A (n+1)) (B (n+1))) :
    (∀ n, ∃ z, ReadS (B n) (x n) (x n) z ∧ ReadS (A (n+1)) (y n) (y n) z) ↔
    (∀ n, Agree (A 0) (A n) ∧ Agree (B 0) (B n))
```

## ReturnPolarityClass

### [po_match](ReturnPolarityClass.lean#L41)

Theorem

```lean
theorem po_match (q : po_datum Q) (r : po_datum R) :
    Bridge (po_core Q) (po_core R) G ↔ Bridge Q R G ∨ Bridge Q (po_other R) G
```

### [po_class](ReturnPolarityClass.lean#L62)

Theorem

```lean
theorem po_class (t : po_observe Q e K L) (s : po_observe R E A B) :
    let matchable := ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G
    (matchable ↔ ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
      ir_carry H K A) ∧
    (matchable ↔ ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
      ir_carry H L B) ∧
    (matchable ↔ ∃ H, (Bridge Q R H ∨ Bridge Q (po_other R) H) ∧ H e E ∧
      ir_carry H K A ∧ ir_carry H L B)
```

## ReturnPolarityRecovery

### [po_recover](ReturnPolarityRecovery.lean#L40)

Theorem

```lean
theorem po_recover (t : po_observe Q e K L) :
    Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
    (∀ x z, ReadS L x x z ↔ z=e) ∧ ¬ Pole K ∧ Pole L ∧
    Agree L (Seed.Rebuild L) ∧
    Agree K (fun x y z => ∃ a b, ConstantRow L a b ∧ Dual (TableEdges L) b true x y z)
```

### [po_powers](ReturnPolarityRecovery.lean#L51)

Theorem

```lean
theorem po_powers (t : po_observe Q e K L) :
    let P := po_core Q
    ∃ o x a b d z, Origin P o ∧ UnitInterior P x ∧ UnitInterior P a ∧ x≠o ∧
      IntrinsicSum P x a o ∧ Projective.form P e true x x b ∧
      K x x d ∧ L a x z ∧ Projective.times P e d z e ∧
      ∀ m n : Nat, (Projective.power P e b m d ∧
        ∃ u, Projective.power P e b n u ∧ Projective.times P e u z e) ↔
        (m=3 ∧ n=3)
```

### [po_operations](ReturnPolarityRecovery.lean#L66)

Theorem

```lean
theorem po_operations (t : po_observe Q e K L) :
    let P := po_core Q
    ∃ o M, gr_return P e o M ∧
      (∀ x, Projective.bit P e x ↔ x=o ∨ x=e) ∧
      ir_carry_ops Eq (po_flip P o) P e e ∧
      (∀ s, Agree (Distance (po_flip P o) e s) (Projective.quadrance P e s) ∧
        Agree (Angle (po_flip P o) e s) (Projective.spread P e s)) ∧
      (∀ x y b z, po_neg P o y b →
        (L x y z ↔ ∃ a, K x b a ∧ FlipLabel P e a z) ∧
        (K x b z ↔ ∃ a, L x y a ∧ FlipLabel P e z a)) ∧
      ∀ x n, ∃ y, gr_past P M x (n+1) y ∧ ¬ gr_past P M x n y
```

## ReturnPolarityRecord

### [po_total](ReturnPolarityRecord.lean#L36)

Theorem

```lean
theorem po_total (t : po_observe Q e K L) (x y : X) :
    (∃ z, K x y z) ∧ ∃ z, L x y z
```

### [po_fold](ReturnPolarityRecord.lean#L54)

Theorem

```lean
theorem po_fold (t : po_observe Q e K L) (n : Nat) (P : Prop) :
    (fold_record K n P ↔ P) ∧ (fold_record L n P ↔ P)
```

### [po_record](ReturnPolarityRecord.lean#L69)

Theorem

```lean
theorem po_record (t : po_observe Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (po_datum Q ∧ po_observe Q e K L ∧ po_observe (Links K) e K L ∧
        po_observe (Links L) e K L ∧
        (∀ (Y : Type) (R : Y → Y → Prop), po_datum R ↔ ∃ i A B, po_observe R i A B) ∧
        (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnPolarityExample

### [po_distinct](ReturnPolarityExample.lean#L40)

Theorem

```lean
theorem po_distinct (t : po_observe Q e K L) :
    (∀ D, Bridge (Links K) (Links K) D ↔ Bridge (Links L) (Links L) D) ∧
    ¬ ∃ D, Bridge (Links K) (Links L) D
```

### [po_rescue_closed](ReturnPolarityExample.lean#L67)

Theorem

```lean
theorem po_rescue_closed :
    ∃ (X : Type) (Q : X → X → Prop) (a o e b : X) (M : X → X → Prop) (K L : X → X → X → Prop),
      gr_base Q a o M ∧ Q e e ∧ (¬ ∃ u v T, gr_return Q u v T) ∧
      po_observe Q b K L ∧ Equivalent Q (Links L) ∧
      ¬ ∃ D, Bridge (Links K) (Links L) D
```

### [po_size_closed](ReturnPolarityExample.lean#L82)

Theorem

```lean
theorem po_size_closed :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop), po_observe Q e K L ∧
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop), po_observe R E A B →
        ∀ (S : Y → Prop) (read : Y → Nat → Prop),
        (∀ u v, S u → S v → SameRow (po_core R) u v → ∀ n, read u n ↔ read v n) →
        (∀ P : Nat → Prop, ∃ y, S y ∧ ∀ n, read y n ↔ P n) →
        ¬ ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
          (ir_carry H K A ∨ ir_carry H L B)
```
