# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [mid-audit.json](mid-audit.json).

## ReturnMidExchange

### [mi_adjoint](ReturnMidExchange.lean#L57)

Theorem

```lean
theorem mi_adjoint (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ea : M e a) (be : N b e) : Adjoint (Links K) e f a b
```

### [mi_contact](ReturnMidExchange.lean#L43)

Definition

```lean
def mi_contact (K : X → X → X → Prop) (o : X) (M N : X → X → Prop) :=
  ∃ x y, M x y ∧ N y x ∧ K x y o
```

### [mi_fixed](ReturnMidExchange.lean#L65)

Theorem

```lean
theorem mi_fixed (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a) :
    mi_swap (Links K) M N ↔ Adjoint (Links K) e f a a
```

### [mi_lift](ReturnMidExchange.lean#L50)

Theorem

```lean
theorem mi_lift (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N) :
    LinkedPair K M N
```

### [mi_swap](ReturnMidExchange.lean#L38)

Definition

```lean
def mi_swap (Q M N : X → X → Prop) :=
  ∃ x y, ¬ Origin Q x ∧ M x y ∧ N y x
```

### [mi_test](ReturnMidExchange.lean#L46)

Definition

```lean
def mi_test (K L : X → X → X → Prop) (o : X) :=
  ∀ M N, sc_pair (Links K) M N → mi_swap (Links K) M N →
    mi_contact K o M N ∨ mi_contact L o M N
```

## ReturnMidMeasure

### [mi_inverse](ReturnMidMeasure.lean#L39)

Theorem

```lean
theorem mi_inverse (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (h : mi_swap (Links K) M N) (xy : M x y) (yz : N y z) :
    SameRow (Links K) z x
```

### [mi_norm](ReturnMidMeasure.lean#L48)

Theorem

```lean
theorem mi_norm (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a)
    (xy : M x y) (read : Projective.pairing (Links K) e x y t)
    (prod : Times (Links K) e f a t b) : SquareValue (Links K) e f b
```

### [mi_realize](ReturnMidMeasure.lean#L56)

Theorem

```lean
theorem mi_realize (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a)
    (fa : Adjoint (Links K) e f a a) (prod : Times (Links K) e f a t b)
    (sb : SquareValue (Links K) e f b) :
    ∃ x y, M x y ∧ N y x ∧ Projective.pairing (Links K) e x y t
```

## ReturnMidPoles

### [mi_compact](ReturnMidPoles.lean#L53)

Theorem

```lean
theorem mi_compact (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a) :
    mi_contact K o M N ↔ ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b
```

### [mi_exclusive](ReturnMidPoles.lean#L78)

Theorem

```lean
theorem mi_exclusive (du : Partners K L e f o) (m : sc_pair (Links K) M N) :
    ¬(mi_contact K o M N ∧ mi_contact L o M N)
```

### [mi_hyperbolic](ReturnMidPoles.lean#L38)

Theorem

```lean
theorem mi_hyperbolic (du : Partners K L e f o) (m : LinkedPair K M N) (ea : M e a) :
    mi_contact L o M N ↔ SquareValue (Links K) e f a
```

## ReturnMidSigns

### [mi_comparison](ReturnMidSigns.lean#L59)

Theorem

```lean
theorem mi_comparison (du : Partners K L e f o) :
    mi_test K L o ↔ NormComparison (Links K) e f
```

### [mi_complete](ReturnMidSigns.lean#L69)

Theorem

```lean
theorem mi_complete (du : Partners K L e f o) :
    nx_return K L ↔ (∃ x, ordered_grows K x) ∧ mi_test K L o
```

### [mi_positive](ReturnMidSigns.lean#L63)

Theorem

```lean
theorem mi_positive (du : Partners K L e f o) :
    ro_law (Links K) ↔ (∃ x, ordered_grows K x) ∧ mi_test K L o
```

### [mi_signs](ReturnMidSigns.lean#L40)

Theorem

```lean
theorem mi_signs (du : Partners K L e f o) :
    mi_test K L o ↔ ∀ a, Adjoint (Links K) e f a a → SquareValue (Links K) e f a ∨
      ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b
```

### [mi_unmarked](ReturnMidSigns.lean#L74)

Theorem

```lean
theorem mi_unmarked :
    cl_datum K ↔ ∃ L e f o, Partners K L e f o ∧ (∃ x, ordered_grows K x) ∧ mi_test K L o
```

## ReturnMidForms

### [mi_flip](ReturnMidForms.lean#L77)

Theorem

```lean
theorem mi_flip (h : mi_same Q M N) : mi_same Q N M
```

### [mi_read](ReturnMidForms.lean#L50)

Theorem

```lean
theorem mi_read (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (yz : M y z) :
    ProbeHit Q M x y ↔ Q x z
```

### [mi_same](ReturnMidForms.lean#L41)

Definition

```lean
def mi_same (Q M N : X → X → Prop) :=
  ∃ D, Bridge (ProbeHit Q M) (ProbeHit Q N) D
```

### [mi_self](ReturnMidForms.lean#L56)

Theorem

```lean
theorem mi_self (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (h : mi_swap (Links K) M N) : sc_pair (Links K) M (Reverse M)
```

### [mi_symmetry](ReturnMidForms.lean#L65)

Theorem

```lean
theorem mi_symmetry (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    sc_pair Q M (Reverse M) ↔ ∀ x y, ProbeHit Q M x y → ProbeHit Q M y x
```

### [mi_then](ReturnMidForms.lean#L81)

Theorem

```lean
theorem mi_then (a : mi_same Q M N) (b : mi_same Q N T) : mi_same Q M T
```

### [mi_two](ReturnMidForms.lean#L46)

Definition

```lean
def mi_two (Q : X → X → Prop) :=
  ∀ M N T, sc_pair Q M (Reverse M) → sc_pair Q N (Reverse N) →
    sc_pair Q T (Reverse T) → mi_same Q M N ∨ mi_same Q N T ∨ mi_same Q T M
```

## ReturnMidAddition

### [mi_col](ReturnMidAddition.lean#L59)

Theorem

```lean
theorem mi_col (sym : ∀ x y, Q x y → Q y x) (h : SameRow Q t z) (x : X) :
    Q x t ↔ Q x z
```

### [mi_origin](ReturnMidAddition.lean#L39)

Theorem

```lean
theorem mi_origin (m : sc_pair Q M N) : Origin (ProbeHit Q M) x ↔ Origin Q x
```

### [mi_parallel](ReturnMidAddition.lean#L65)

Theorem

```lean
theorem mi_parallel (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Same (ProbeHit Q M) k x y ↔ Same Q k x y
```

### [mi_ray](ReturnMidAddition.lean#L47)

Theorem

```lean
theorem mi_ray (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Radial (ProbeHit Q M) x y ↔ Radial Q x y
```

### [mi_sum](ReturnMidAddition.lean#L85)

Theorem

```lean
theorem mi_sum (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z
```

## ReturnMidObservable

### [mi_anti](ReturnMidObservable.lean#L64)

Theorem

```lean
theorem mi_anti (du : Partners K L e f o) (m : sc_pair (Links K) M N) :
    mi_antipodal (ProbeHit (Links K) M) ↔ mi_contact L o M (Reverse M)
```

### [mi_antipodal](ReturnMidObservable.lean#L41)

Definition

```lean
def mi_antipodal (Q : X → X → Prop) :=
  ∃ x y z, Origin Q z ∧ IntrinsicSum Q x y z ∧ Q y x
```

### [mi_antipodal_map](ReturnMidObservable.lean#L44)

Theorem

```lean
theorem mi_antipodal_map (d : Bridge Q R T) (h : mi_antipodal Q) : mi_antipodal R
```

### [mi_diagonal_map](ReturnMidObservable.lean#L51)

Theorem

```lean
theorem mi_diagonal_map (d : Bridge Q R T) (h : ∃ x, Q x x) : ∃ y, R y y
```

### [mi_id](ReturnMidObservable.lean#L82)

Theorem

```lean
theorem mi_id (Q : X → X → Prop) : sc_pair Q Eq (Reverse Eq)
```

### [mi_loop](ReturnMidObservable.lean#L56)

Theorem

```lean
theorem mi_loop (r : ReturnsAt K e f o) :
    (∃ x, ProbeHit (Links K) M x x) ↔ mi_contact K o M (Reverse M)
```

## ReturnMidTransport

### [mi_scale](ReturnMidTransport.lean#L40)

Theorem

```lean
theorem mi_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    (sc : ProjectiveScale Q e c x u) (tc : ProjectiveScale Q e c y v)
    (sa : ProjectiveScale Q e a x z) (sb : ProjectiveScale Q e b u w)
    (cj : Adjoint Q e f c j) (cj' : Times Q e f c j k) (bk : Times Q e f b k a) :
    SameProbes Q z y w v
```

### [mi_transport](ReturnMidTransport.lean#L57)

Theorem

```lean
theorem mi_transport (du : Partners K L e f o)
    (m : LinkedPair K M N) (s : LinkedPair K R S)
    (ea : M e a) (eb : R e b)
    (norm : SquareValue (Links K) e f k) (bk : Times (Links K) e f b k a) :
    ∃ U V, LinkedPair K U V ∧ Bridge (ProbeHit (Links K) M) (ProbeHit (Links K) R) U ∧
      ∀ {x y z u v w}, U x u → U y v → M x z → R u w → ∀ d,
        (K z y d ↔ K w v d) ∧ (L z y d ↔ L w v d)
```

## ReturnMidRepresentatives

### [mi_minus](ReturnMidRepresentatives.lean#L49)

Theorem

```lean
theorem mi_minus (du : Partners K L e f o) :
    ∃ S s, sc_pair (Links K) S (Reverse S) ∧ S e s ∧ Plus (Links K) e f e s o ∧
      (∃ x, ProbeHit (Links K) S x x) ∧ ¬ mi_antipodal (ProbeHit (Links K) S) ∧
      ¬ mi_same (Links K) Eq S
```

### [mi_plus](ReturnMidRepresentatives.lean#L42)

Theorem

```lean
theorem mi_plus (du : Partners K L e f o) :
    mi_antipodal (ProbeHit (Links K) Eq) ∧ ¬ ∃ x, ProbeHit (Links K) Eq x x
```

### [mi_to_minus](ReturnMidRepresentatives.lean#L78)

Theorem

```lean
theorem mi_to_minus (du : Partners K L e f o) (m : sc_pair (Links K) M (Reverse M))
    (s : sc_pair (Links K) S (Reverse S)) (es : S e b)
    (neg : Plus (Links K) e f e b o)
    (hit : ∃ x, ProbeHit (Links K) M x x) : mi_same (Links K) M S
```

### [mi_to_plus](ReturnMidRepresentatives.lean#L68)

Theorem

```lean
theorem mi_to_plus (du : Partners K L e f o) (m : sc_pair (Links K) M (Reverse M))
    (hit : mi_antipodal (ProbeHit (Links K) M)) : mi_same (Links K) M Eq
```

## ReturnMidClassify

### [mi_classify](ReturnMidClassify.lean#L83)

Theorem

```lean
theorem mi_classify (du : Partners K L e f o) :
    mi_two (Links K) ↔ mi_visible (Links K)
```

### [mi_count](ReturnMidClassify.lean#L94)

Theorem

```lean
theorem mi_count (du : Partners K L e f o) : mi_two (Links K) ↔ mi_test K L o
```

### [mi_cover](ReturnMidClassify.lean#L53)

Theorem

```lean
theorem mi_cover (du : Partners K L e f o) : mi_visible (Links K) ↔ mi_test K L o
```

### [mi_observe](ReturnMidClassify.lean#L45)

Theorem

```lean
theorem mi_observe (du : Partners K L e f o) : mi_two (Links K) → mi_visible (Links K)
```

### [mi_pigeon](ReturnMidClassify.lean#L68)

Theorem

```lean
theorem mi_pigeon (a : mi_same Q M R ∨ mi_same Q M S)
    (b : mi_same Q N R ∨ mi_same Q N S) (c : mi_same Q T R ∨ mi_same Q T S) :
    mi_same Q M N ∨ mi_same Q N T ∨ mi_same Q T M
```

### [mi_visible](ReturnMidClassify.lean#L41)

Definition

```lean
def mi_visible (Q : X → X → Prop) :=
  ∀ M, sc_pair Q M (Reverse M) →
    (∃ x, ProbeHit Q M x x) ∨ mi_antipodal (ProbeHit Q M)
```

## ReturnMidCentral

### [mi_central](ReturnMidCentral.lean#L41)

Theorem

```lean
theorem mi_central (r : ReturnsAt K e f o) :
    sc_pair (Links K) D D ↔ CentralMotion K D
```

### [mi_grow](ReturnMidCentral.lean#L61)

Definition

```lean
def mi_grow (Q : X → X → Prop) (x : X) :=
  ∀ A : X → Prop, Batch A → (∃ y, A y) →
    (∀ y, A y → ∃ D, sc_pair Q D D ∧ D x y) →
    ∃ M z y, sc_pair Q M M ∧ M x z ∧ M z y ∧ A y ∧
      ∀ w, A w → ¬ SameRow Q z w
```

### [mi_grow_iff](ReturnMidCentral.lean#L67)

Theorem

```lean
theorem mi_grow_iff (r : ReturnsAt K e f o) :
    mi_grow (Links K) x ↔ ordered_grows K x
```

### [mi_joint](ReturnMidCentral.lean#L81)

Theorem

```lean
theorem mi_joint (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ (∃ x, mi_grow (Links K) x) ∧ mi_two (Links K)
```

## ReturnMidCommon

### [mi_common](ReturnMidCommon.lean#L41)

Definition

```lean
def mi_common (Q : X → X → Prop) :=
  ∀ S, ro_blind Q S → ∀ M, sc_pair Q M M → ∀ x y, M x y → S x → S y
```

### [mi_common_iff](ReturnMidCommon.lean#L46)

Theorem

```lean
theorem mi_common_iff (r : ReturnsAt K e f o) :
    mi_common (Links K) ↔ ∃ x, mi_grow (Links K) x
```

### [mi_common_steps](ReturnMidCommon.lean#L70)

Theorem

```lean
theorem mi_common_steps (r : ReturnsAt K e f o) :
    mi_common (Links K) ↔
      ∀ M, sc_pair (Links K) M M → ∃ T, sc_pair (Links K) T T ∧
        ∀ x y, M x y → ∃ z, T x z ∧ T z y
```

### [mi_common_two](ReturnMidCommon.lean#L66)

Theorem

```lean
theorem mi_common_two (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ mi_common (Links K) ∧ mi_two (Links K)
```

## ReturnMidBinary

### [mi_binary](ReturnMidBinary.lean#L60)

Theorem

```lean
theorem mi_binary (st : Start Q e f o) :
    ro_law Q ↔ (∃ x, mi_grow Q x) ∧ mi_two Q
```

### [mi_datum](ReturnMidBinary.lean#L70)

Theorem

```lean
theorem mi_datum :
    sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ (∃ x, mi_grow Q x) ∧ mi_two Q
```

### [mi_exact](ReturnMidBinary.lean#L79)

Theorem

```lean
theorem mi_exact :
    cl_datum K ↔ WholeComparison K ∧ (∃ x, mi_grow (Links K) x) ∧ mi_two (Links K)
```

### [mi_grow_move](ReturnMidBinary.lean#L52)

Theorem

```lean
theorem mi_grow_move (s : Equivalent Q R) (h : mi_grow Q x) : mi_grow R x
```

### [mi_same_move](ReturnMidBinary.lean#L39)

Theorem

```lean
theorem mi_same_move (s : Equivalent Q R) (h : mi_same Q M N) : mi_same R M N
```

### [mi_two_move](ReturnMidBinary.lean#L46)

Theorem

```lean
theorem mi_two_move (s : Equivalent Q R) (h : mi_two Q) : mi_two R
```

## ReturnMidMissing

### [mi_missing](ReturnMidMissing.lean#L42)

Theorem

```lean
theorem mi_missing (du : Partners K L e f o) (grow : ordered_grows K e)
    (cell : K x x d) (no : ∀ w, ¬ Temperature.Response K e f x 3 2 w) :
    ∃ M t, sc_pair (Links K) M (Reverse M) ∧ M e t ∧ M t d ∧
      (¬ ∃ z, ProbeHit (Links K) M z z) ∧ ¬ mi_antipodal (ProbeHit (Links K) M)
```

### [mi_three](ReturnMidMissing.lean#L68)

Theorem

```lean
theorem mi_three (du : Partners K L e f o) (grow : ordered_grows K e)
    (cell : K x x d) (no : ∀ w, ¬ Temperature.Response K e f x 3 2 w) :
    let Q := Links K
    ∃ M S t, sc_pair Q Eq (Reverse Eq) ∧ sc_pair Q M (Reverse M) ∧
      sc_pair Q S (Reverse S) ∧ M e t ∧ M t d ∧
      ¬ mi_same Q Eq M ∧ ¬ mi_same Q M S ∧ ¬ mi_same Q S Eq
```

## ReturnMidReindex

### [mi_align](ReturnMidReindex.lean#L49)

Theorem

```lean
theorem mi_align (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    Aligned (ProbeHit Q M) x y ↔ Aligned Q x y
```

### [mi_conjugate](ReturnMidReindex.lean#L78)

Theorem

```lean
theorem mi_conjugate (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N)
    (t : sc_pair (ProbeHit Q M) U V) :
    sc_pair Q U (Chain (Chain (Reverse M) V) M)
```

### [mi_line](ReturnMidReindex.lean#L53)

Theorem

```lean
theorem mi_line (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    LineMotion (ProbeHit Q M) T ↔ LineMotion Q T
```

### [mi_line_join](ReturnMidReindex.lean#L63)

Theorem

```lean
theorem mi_line_join (a : LineMotion Q R) (b : LineMotion Q S) :
    LineMotion Q (Chain R S)
```

### [mi_pairs](ReturnMidReindex.lean#L89)

Theorem

```lean
theorem mi_pairs (st : Start Q e f o) (m : sc_pair Q M N) :
    sc_pair (ProbeHit Q M) U V ↔ sc_pair Q U V
```

### [mi_rows](ReturnMidReindex.lean#L39)

Theorem

```lean
theorem mi_rows (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) :
    SameRow (ProbeHit Q M) x y ↔ SameRow Q x y
```

## ReturnMidInvariants

### [mi_chain](ReturnMidInvariants.lean#L40)

Theorem

```lean
theorem mi_chain (Q M U : X → X → Prop) (x y : X) :
    ProbeHit (ProbeHit Q M) U x y ↔ ProbeHit Q (Chain U M) x y
```

### [mi_shared](ReturnMidInvariants.lean#L69)

Theorem

```lean
theorem mi_shared (st : Start Q e f o) (m : sc_pair Q M N) :
    (∀ U V, sc_pair (ProbeHit Q M) U V ↔ sc_pair Q U V) ∧
    (∀ D, sc_turn (ProbeHit Q M) D ↔ sc_turn Q D) ∧
    (∀ x y z, IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z) ∧
    ∀ x, mi_grow (ProbeHit Q M) x ↔ mi_grow Q x
```

### [mi_turns](ReturnMidInvariants.lean#L54)

Theorem

```lean
theorem mi_turns (st : Start Q e f o) (m : sc_pair Q M N) :
    sc_turn (ProbeHit Q M) D ↔ sc_turn Q D
```

### [mi_undo](ReturnMidInvariants.lean#L45)

Theorem

```lean
theorem mi_undo (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (U : X → X → Prop)
    (x y : X) : ProbeHit (ProbeHit Q M) (Chain U (Reverse M)) x y ↔ ProbeHit Q U x y
```

## ReturnMidSurjFrame

### [mi_surj_frame](ReturnMidSurjFrame.lean#L45)

Theorem

```lean
theorem mi_surj_frame (p : Spine Q e f o) (nu : ¬ Origin Q u) (nv : ¬ Origin Q v)
    (uv : Projective.pairing Q e u v o)
    (xu : Projective.pairing Q e x u a) (xv : Projective.pairing Q e x v b)
    (yu : Projective.pairing Q e y u a) (yv : Projective.pairing Q e y v b) :
    SameRow Q x y
```

### [mi_surj_live](ReturnMidSurjFrame.lean#L37)

Theorem

```lean
theorem mi_surj_live (p : Spine Q e f o) (xx : Projective.pairing Q e x x e) :
    ¬ Origin Q x
```

### [mi_surj_onto](ReturnMidSurjFrame.lean#L86)

Theorem

```lean
theorem mi_surj_onto (du : Partners K L e f o) (m : ro_sign_motion K L D) (z : X) :
    ∃ x y, D x y ∧ SameRow (Links K) y z
```

### [mi_surj_ordered](ReturnMidSurjFrame.lean#L63)

Theorem

```lean
theorem mi_surj_ordered (p : Spine Q e f o) (anc : Anchor Q e)
    (tot : ∀ x, ∃ u, D x u)
    (keep : ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v) (z : X) :
    ∃ x y, D x y ∧ SameRow Q y z
```

## ReturnMidSurjBridge

### [mi_surj_bridge](ReturnMidSurjBridge.lean#L57)

Theorem

```lean
theorem mi_surj_bridge (du : Partners K L e f o) (m : ro_sign_motion K L D) :
    Bridge (Links K) (Links K) (SaturateRows (Links K) D)
```

### [mi_surj_chain](ReturnMidSurjBridge.lean#L85)

Theorem

```lean
theorem mi_surj_chain (du : Partners K L e f o) (m : ro_sign_motion K L M)
    (n : ro_sign_motion K L N) : ro_sign_motion K L (Chain M N)
```

### [mi_surj_edge](ReturnMidSurjBridge.lean#L37)

Theorem

```lean
theorem mi_surj_edge (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x u) (dy : D y v) : Links K x y ↔ Links K u v
```

### [mi_surj_inverse](ReturnMidSurjBridge.lean#L76)

Theorem

```lean
theorem mi_surj_inverse (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (onto : ∀ z, ∃ x, D x z) : ro_sign_motion K L (Reverse D)
```

### [mi_surj_rows](ReturnMidSurjBridge.lean#L62)

Theorem

```lean
theorem mi_surj_rows (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x u) (dy : D y v) : SameRow (Links K) x y ↔ SameRow (Links K) u v
```

### [mi_surj_sat](ReturnMidSurjBridge.lean#L43)

Theorem

```lean
theorem mi_surj_sat (du : Partners K L e f o) (m : ro_sign_motion K L D) :
    ro_sign_motion K L (SaturateRows (Links K) D)
```

## ReturnMidSurjAction

### [mi_surj_action](ReturnMidSurjAction.lean#L39)

Definition

```lean
def mi_surj_action (K L : X → X → X → Prop) (D : X → X → Prop) :=
  ro_sign_motion K L D ∧ ∀ {x y z}, D x y → SameRow (Links K) y z → D x z
```

### [mi_surj_action_cancel](ReturnMidSurjAction.lean#L76)

Theorem

```lean
theorem mi_surj_action_cancel (du : Partners K L e f o) (d : mi_surj_action K L D) :
    Chain D (Reverse D) x y ↔ SameRow (Links K) x y
```

### [mi_surj_action_chain](ReturnMidSurjAction.lean#L69)

Theorem

```lean
theorem mi_surj_action_chain (du : Partners K L e f o)
    (m : mi_surj_action K L M) (n : mi_surj_action K L N) :
    mi_surj_action K L (Chain M N)
```

### [mi_surj_action_onto](ReturnMidSurjAction.lean#L53)

Theorem

```lean
theorem mi_surj_action_onto (du : Partners K L e f o) (d : mi_surj_action K L D)
    (z : X) : ∃ x, D x z
```

### [mi_surj_action_pre](ReturnMidSurjAction.lean#L58)

Theorem

```lean
theorem mi_surj_action_pre (du : Partners K L e f o) (d : mi_surj_action K L D)
    (xy : D x y) (xz : SameRow (Links K) x z) : D z y
```

### [mi_surj_action_reverse](ReturnMidSurjAction.lean#L64)

Theorem

```lean
theorem mi_surj_action_reverse (du : Partners K L e f o) (d : mi_surj_action K L D) :
    mi_surj_action K L (Reverse D)
```

### [mi_surj_close](ReturnMidSurjAction.lean#L42)

Theorem

```lean
theorem mi_surj_close (du : Partners K L e f o) (m : ro_sign_motion K L D) :
    mi_surj_action K L (SaturateRows (Links K) D)
```

### [mi_surj_identity](ReturnMidSurjAction.lean#L48)

Theorem

```lean
theorem mi_surj_identity (du : Partners K L e f o) :
    mi_surj_action K L (SameRow (Links K))
```

### [mi_surj_laws](ReturnMidSurjAction.lean#L87)

Theorem

```lean
theorem mi_surj_laws (du : Partners K L e f o) (d : mi_surj_action K L D) :
    let R := SameRow (Links K)
    (Chain D (Reverse D) x y ↔ R x y) ∧ (Chain (Reverse D) D x y ↔ R x y) ∧
    (Chain R D x y ↔ D x y) ∧ (Chain D R x y ↔ D x y)
```

## ReturnMidSurjNames

### [mi_surj_iff](ReturnMidSurjNames.lean#L62)

Theorem

```lean
theorem mi_surj_iff (du : Partners K L e f o) :
    (∀ D, ro_sign_motion K L D → ∀ z, ∃ x, D x z) ↔ SeparatedRows (Links K)
```

### [mi_surj_list](ReturnMidSurjNames.lean#L94)

Theorem

```lean
theorem mi_surj_list (du : Partners K L e f o) {put : Nat → X}
    (idx : X → Nat) (back : ∀ x, put (idx x)=x) :
    ∀ D, ro_sign_motion K L D → ∀ z, ∃ x, D x z
```

### [mi_surj_points](ReturnMidSurjNames.lean#L48)

Theorem

```lean
theorem mi_surj_points (du : Partners K L e f o) (sep : SeparatedRows (Links K))
    (m : ro_sign_motion K L D) :
    Bridge (Links K) (Links K) D ∧ ro_sign_motion K L (Reverse D) ∧
      RigidMap D ∧ (∀ x y, Chain D (Reverse D) x y ↔ x=y) ∧
      (∀ x y, Chain (Reverse D) D x y ↔ x=y)
```

### [mi_surj_row_dec](ReturnMidSurjNames.lean#L37)

Theorem

```lean
theorem mi_surj_row_dec (p : Spine Q e f o) (x y : X) : SameRow Q x y ∨ ¬ SameRow Q x y
```

### [mi_surj_split](ReturnMidSurjNames.lean#L84)

Theorem

```lean
theorem mi_surj_split (r : ReturnsAt K e f o) :
    SeparatedRows (Links K) ↔ ∀ x y : X, x=y ∨ x≠y
```

## ReturnMidRestart

### [mi_anchor](ReturnMidRestart.lean#L46)

Theorem

```lean
theorem mi_anchor (st : Start Q e f o) : mi_antipodal Q
```

### [mi_restart](ReturnMidRestart.lean#L50)

Theorem

```lean
theorem mi_restart (du : Partners K L e f o) (m : sc_pair (Links K) M (Reverse M))
    (hit : mi_antipodal (ProbeHit (Links K) M)) :
    ∃ g i, Start (ProbeHit (Links K) M) g i o
```

### [mi_returns](ReturnMidRestart.lean#L42)

Definition

```lean
def mi_returns (Q : X → X → Prop) : Prop :=
  ∀ M, sc_pair Q M (Reverse M) →
    (∃ x, ProbeHit Q M x x) ∨ ∃ e f o, Start (ProbeHit Q M) e f o
```

### [mi_start_iff](ReturnMidRestart.lean#L78)

Theorem

```lean
theorem mi_start_iff (du : Partners K L e f o) : mi_two (Links K) ↔ mi_returns (Links K)
```

## ReturnMidCycle

### [mi_binary_cycle](ReturnMidCycle.lean#L79)

Theorem

```lean
theorem mi_binary_cycle (h : sc_datum Q) (m : sc_pair Q M (Reverse M)) :
    (∃ x, ProbeHit Q M x x) ∨ sc_datum (ProbeHit Q M)
```

### [mi_cycle](ReturnMidCycle.lean#L57)

Theorem

```lean
theorem mi_cycle (d : cl_datum K) :
    ∀ M, sc_pair (Links K) M (Reverse M) →
      (∃ x, ProbeHit (Links K) M x x) ∨ sc_datum (ProbeHit (Links K) M)
```

### [mi_cycle_iff](ReturnMidCycle.lean#L69)

Theorem

```lean
theorem mi_cycle_iff :
    cl_datum K ↔ WholeComparison K ∧
      ∀ M, sc_pair (Links K) M (Reverse M) →
        (∃ x, ProbeHit (Links K) M x x) ∨ sc_datum (ProbeHit (Links K) M)
```

### [mi_law](ReturnMidCycle.lean#L51)

Theorem

```lean
theorem mi_law (st : Start Q e f o) (m : sc_pair Q M N) (law : ro_law Q) :
    ro_law (ProbeHit Q M)
```

### [mi_recovery](ReturnMidCycle.lean#L40)

Theorem

```lean
theorem mi_recovery :
    cl_datum K ↔ WholeComparison K ∧ (∃ x, mi_grow (Links K) x) ∧ mi_returns (Links K)
```

## ReturnMidReflection

### [mi_forms](ReturnMidReflection.lean#L65)

Theorem

```lean
theorem mi_forms (r : ReturnsAt K e f o) (x y : Vec3) :
    let p := r.spine
    let J := mi_reflect p
    let P := joint_positive p
    let H := joint_negative p
    eqc (P (J x) y) (H x y) ∧ eqc (P x (J y)) (H x y) ∧
      eqc (H (J x) y) (P x y) ∧ eqc (H x (J y)) (P x y)
```

### [mi_generators](ReturnMidReflection.lean#L88)

Theorem

```lean
theorem mi_generators (r : ReturnsAt K e f o) (v : Vec) (x : Vec3) :
    let p := r.spine
    let J := mi_reflect p
    let B := ordered_boost p v
    let C := ordered_compact p v
    ordered_eq3 (B (J x)) (C x) ∧ ordered_eq3 (C (J x)) (B x)
```

### [mi_involution](ReturnMidReflection.lean#L52)

Theorem

```lean
theorem mi_involution (r : ReturnsAt K e f o) (x : Vec3) :
    ordered_eq3 (mi_reflect r.spine (mi_reflect r.spine x)) x
```

### [mi_reflect](ReturnMidReflection.lean#L45)

Definition

```lean
def mi_reflect (p : Spine Q e f o) (x : Sc × Sc × Sc) :=
  (x.1, ng p x.2.1, ng p x.2.2)
```

### [mi_reflect_congr](ReturnMidReflection.lean#L48)

Theorem

```lean
theorem mi_reflect_congr (p : Spine Q e f o) {x y : Sc × Sc × Sc} (h : ordered_eq3 x y) :
    ordered_eq3 (mi_reflect p x) (mi_reflect p y)
```

### [mi_reflection](ReturnMidReflection.lean#L101)

Theorem

```lean
theorem mi_reflection (r : ReturnsAt K e f o) (x z : Vec3) :
    let p := r.spine
    (∀ y, eqc (joint_positive p z y) (joint_negative p x y)) ↔ ordered_eq3 z (mi_reflect p x)
```

### [mi_spatial](ReturnMidReflection.lean#L56)

Theorem

```lean
theorem mi_spatial (r : ReturnsAt K e f o) (x : Vec3) (v : Vec) :
    let p := r.spine
    eqc (ordered_h p (mi_reflect p x).2 v) (ng p (ordered_h p x.2 v))
```

## ReturnMidSquare

### [mi_root](ReturnMidSquare.lean#L43)

Theorem

```lean
theorem mi_root (r : ReturnsAt K e f o) {a : Rc}
    (sq : eqc (polar_code_mul r.spine a a) (ng r.spine Ec)) :
    ordered_phase r.spine a
```

### [mi_square](ReturnMidSquare.lean#L57)

Theorem

```lean
theorem mi_square (r : ReturnsAt K e f o) (u : Vec) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let A := fun x => ordered_compact p u (ordered_compact p U x)
    ordered_eq2 (A (A z)).2 (ordered_scale p u.1 u)
```

### [mi_unit_square](ReturnMidSquare.lean#L80)

Theorem

```lean
theorem mi_unit_square (r : ReturnsAt K e f o) :
    let p := r.spine
    let U := (Ec,Zc p)
    let z := (Zc p,U)
    let B := ordered_boost p U
    let S := fun x => B (B x)
    ordered_eq2 (S (S z)).2 U
```

## ReturnMidTurn

### [mi_quarter](ReturnMidTurn.lean#L44)

Definition

```lean
def mi_quarter (p : Spine Q e f o) (u : polar_code_carrier Q e × polar_code_carrier Q e) :=
  let E := polar_code_one Q e
  let U := (E,Zc p)
  let z := (Zc p,U)
  let B := ordered_boost p U
  let S := fun x => B (B x)
  let A := fun x => ordered_compact p u (ordered_compact p U x)
  ordered_eq2 (A (A z)).2 (ordered_act p (ng p E) (S (S z))).2
```

### [mi_quarter_full](ReturnMidTurn.lean#L74)

Theorem

```lean
theorem mi_quarter_full (r : ReturnsAt K e f o) :
    (∃ u, mi_quarter r.spine u) ↔ ∃ d, ordered_products r.spine d
```

### [mi_quarter_iff](ReturnMidTurn.lean#L55)

Theorem

```lean
theorem mi_quarter_iff (r : ReturnsAt K e f o) (u : Vec) :
    mi_quarter r.spine u ↔ ordered_phase r.spine u.1 ∧ eqc u.2 (Zc r.spine)
```

## ReturnMidWords

### [mi_word_square](ReturnMidWords.lean#L66)

Theorem

```lean
theorem mi_word_square (r : ReturnsAt K e f o) (u v : Vec) (x : Vec3) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let T := fun y => C u (B y)
    let A := fun y => C u (C v y)
    ordered_eq3 (A (A x)) (T (T x))
```

### [mi_words](ReturnMidWords.lean#L44)

Theorem

```lean
theorem mi_words (r : ReturnsAt K e f o) (u v : Vec) (x : Vec3) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let J := mi_reflect p
    let T := fun y => C u (B y)
    let A := fun y => C u (C v y)
    let S := fun y => B (B y)
    ordered_eq3 (A x) (J (T x)) ∧ ordered_eq3 (T (J x)) (A x) ∧
      ordered_eq3 (S (J x)) (J (S x))
```

## ReturnMidPure

### [mi_pure](ReturnMidPure.lean#L46)

Theorem

```lean
theorem mi_pure (r : ReturnsAt K e f o) {F : Vec → Vec}
    (law : ordered_products r.spine F) (v : Vec) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p
    let S := fun x => B (B x)
    let A := fun x => C (F v) (C v x)
    (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
      ordered_eq3 (A (A x)) (ordered_act p (ng p Ec) (S (S x)))) ∧
    ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
      ∀ x y, eqc (H (S x) y) (H x (S y)) ∧
        eqc (H (A x) y) (ng p (H x (A y)))
```

### [mi_ratio](ReturnMidPure.lean#L83)

Theorem

```lean
theorem mi_ratio (r : ReturnsAt K e f o) {I : Rc} (ph : ordered_phase r.spine I)
    {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    let B := ordered_boost p v
    let C := ordered_compact p
    let s := (B (B base)).1
    let a := (C (ordered_scale p I v) (C v base)).1
    ¬ eqc s (Zc p) ∧ ¬ eqc a (Zc p) ∧
      ∀ j, eqc a (polar_code_mul p j s) ↔ eqc j I
```

## ReturnMidOperators

### [mi_growth_split](ReturnMidOperators.lean#L45)

Theorem

```lean
theorem mi_growth_split (r : ReturnsAt K e f o) :
    (∃ x, mi_grow (Links K) x) ↔
      FixedRoots (Links K) e f ∧ ∃ u, mi_quarter r.spine u
```

### [mi_operators](ReturnMidOperators.lean#L54)

Theorem

```lean
theorem mi_operators (r : ReturnsAt K e f o) (growth : ∃ x, mi_grow (Links K) x) :
    let p := r.spine
    ∃ I, ordered_phase p I ∧ ¬ eqc (polar_code_star p I) I ∧
      mi_quarter p (I,Zc p) ∧ ordered_products p (ordered_scale p I) ∧
      ∀ v : Vec,
        let B := ordered_boost p v
        let C := ordered_compact p
        let S := fun x => B (B x)
        let A := fun x => C (ordered_scale p I v) (C v x)
        let base := (Ec,Zc p,Zc p)
        (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
          ordered_eq3 (A (A x)) (ordered_act p (ng p Ec) (S (S x)))) ∧
        (∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
          ∀ x y, eqc (H (S x) y) (H x (S y)) ∧
            eqc (H (A x) y) (ng p (H x (A y)))) ∧
        (¬ ordered_eq2 v (Zc p,Zc p) →
          ¬ eqc (S base).1 (Zc p) ∧ ¬ eqc (A base).1 (Zc p) ∧
          ∀ j, eqc (A base).1 (polar_code_mul p j (S base).1) ↔ eqc j I)
```

## ReturnMidGap

### [mi_gap](ReturnMidGap.lean#L38)

Theorem

```lean
theorem mi_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      Partners K L e f o ∧ Expands K K ∧ History.Continues K e f o ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      Start Q e f o ∧ mi_grow Q e ∧ ¬ mi_two Q ∧ ¬ cl_datum K ∧ ¬ sc_datum Q ∧
      (∀ M, sc_pair Q M (Reverse M) →
        (∀ x y, ProbeHit Q M x y → ProbeHit Q M y x) ∧
        (∀ U V, sc_pair (ProbeHit Q M) U V ↔ sc_pair Q U V) ∧
        (∀ D, sc_turn (ProbeHit Q M) D ↔ sc_turn Q D) ∧
        (∀ x y z, IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z) ∧
        ∀ x, mi_grow (ProbeHit Q M) x ↔ mi_grow Q x) ∧
      ∃ M S t d, sc_pair Q Eq (Reverse Eq) ∧ sc_pair Q M (Reverse M) ∧
        sc_pair Q S (Reverse S) ∧ K e e d ∧ M e t ∧ M t d ∧
        ¬ mi_same Q Eq M ∧ ¬ mi_same Q M S ∧ ¬ mi_same Q S Eq ∧
        (¬ ∃ z, ProbeHit Q M z z) ∧ ¬ mi_antipodal (ProbeHit Q M) ∧
        ¬ ∃ a b c, Start (ProbeHit Q M) a b c
```

## ReturnMidEntry

### [mi_example](ReturnMidEntry.lean#L59)

Theorem

```lean
theorem mi_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      Partners K L e f o ∧ cl_datum K ∧ (∃ x, mi_grow Q x) ∧ mi_two Q ∧
      (∃ I, ordered_phase r.spine I ∧ ¬ polar_code_eq (polar_code_star r.spine I) I ∧
        mi_quarter r.spine (I,polar_code_zero r.spine) ∧
        ordered_products r.spine (ordered_scale r.spine I)) ∧
      (∀ M, sc_pair Q M (Reverse M) →
        (∃ x, ProbeHit Q M x x) ∨ sc_datum (ProbeHit Q M)) ∧
      (∀ n, fold_record K n (∃ u, mi_quarter r.spine u)) ∧
      ∀ D, ro_sign_motion K L D → Bridge Q Q D ∧ ro_sign_motion K L (Reverse D) ∧
        RigidMap D ∧ (∀ x y, Chain D (Reverse D) x y ↔ x=y) ∧
        (∀ x y, Chain (Reverse D) D x y ↔ x=y)
```

### [mi_fold](ReturnMidEntry.lean#L39)

Theorem

```lean
theorem mi_fold (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    let Q := Links K
    cl_datum K ↔ R (∃ x, mi_grow Q x) ∧ R (mi_returns Q) ∧
      R (∃ u, mi_quarter r.spine u) ∧
      R ((∃ u, mi_quarter r.spine u) ↔ ∃ d, ordered_products r.spine d) ∧
      R (cl_datum K ↔ WholeComparison K ∧ (∃ x, mi_grow Q x) ∧ mi_returns Q) ∧
      R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```
