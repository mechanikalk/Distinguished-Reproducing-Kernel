# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [reflex-audit.json](reflex-audit.json).

## ReturnReflexOffset

### [rf_axis](ReturnReflexOffset.lean#L40)

Definition

```lean
def rf_axis (Q M : X → X → Prop) (w : X) :=
  (∀ x, ∃ u, M x u) ∧ (∀ {x u}, Origin Q x → M x u → SameRow Q w u) ∧
  ∀ {k x y u v}, ¬ Origin Q k → Same Q k x y → M x u → M y v → Same Q k u v
```

### [rf_offset](ReturnReflexOffset.lean#L44)

Theorem

```lean
theorem rf_offset (p : Spine Q e f o) (h : rf_axis Q M w) (mx : M x u) :
    ev_step Q w x u
```

### [rf_affine](ReturnReflexOffset.lean#L57)

Theorem

```lean
theorem rf_affine (p : Spine Q e f o) (h : rf_axis Q M w) :
    ∃ a, Radial Q e a ∧ ∀ {x u}, M x u →
      ∃ v, ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u
```

## ReturnReflexCanonical

### [rf_total](ReturnReflexCanonical.lean#L38)

Theorem

```lean
theorem rf_total (p : Spine Q e f o) (x y w : X) : ∃ u, Deflect Q e x y w u
```

### [rf_neutral](ReturnReflexCanonical.lean#L44)

Theorem

```lean
theorem rf_neutral (p : Spine Q e f o) (r : Origin Q x) (h : Deflect Q e x y w u) :
    SameRow Q w u
```

### [rf_parallel](ReturnReflexCanonical.lean#L52)

Theorem

```lean
theorem rf_parallel (p : Spine Q e f o) (nk : ¬ Origin Q k) (same : Same Q k x t)
    (h : Deflect Q e x y w u) (j : Deflect Q e t y w v) : Same Q k u v
```

### [rf_collapse](ReturnReflexCanonical.lean#L63)

Theorem

```lean
theorem rf_collapse (p : Spine Q e f o) (anc : Anchor Q e) (hit : Q w y)
    (h : Deflect Q e w y w u) : Origin Q u
```

### [rf_adjoint](ReturnReflexCanonical.lean#L70)

Theorem

```lean
theorem rf_adjoint (p : Spine Q e f o) (h : Deflect Q e x y w u)
    (j : Deflect Q e y x k v) : Q u k ↔ Q w v
```

## ReturnReflexRule

### [rf_rule](ReturnReflexRule.lean#L46)

Definition

```lean
def rf_rule (Q : X → X → Prop) (A : X → X → X → X → Prop) :=
  (∀ y w, rf_axis Q (fun x u => A x y w u) w) ∧
  (∀ x y, Q x y → ∃ u, A x y x u ∧ Origin Q u) ∧
  ∀ {x y w k u v}, A x y w u → A y x k v → Q w v → Q u k
```

### [rf_example](ReturnReflexRule.lean#L51)

Theorem

```lean
theorem rf_example (p : Spine Q e f o) (anc : Anchor Q e) :
    rf_rule Q (Deflect Q e)
```

### [rf_take](ReturnReflexRule.lean#L60)

Theorem

```lean
theorem rf_take (r : rf_rule Q A) (x y w : X) : ∃ u, A x y w u
```

### [rf_raw](ReturnReflexRule.lean#L62)

Theorem

```lean
theorem rf_raw (sym : ∀ x y, Q x y → Q y x) (r : rf_rule Q A)
    (h : A x y w u) (t : A y x k v) : Q u k ↔ Q w v
```

### [rf_at_contact](ReturnReflexRule.lean#L66)

Theorem

```lean
theorem rf_at_contact (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (hit : Q w y) (h : A x y w u) : Deflect Q e x y w u
```

## ReturnReflexWitness

### [rf_minus](ReturnReflexWitness.lean#L41)

Theorem

```lean
theorem rf_minus (p : Spine Q e f o) (anc : Anchor Q e)
    (ra : Radial Q e a) (rb : Radial Q e b) (ha : Q e a) (hb : Q e b) : a=b
```

### [rf_live](ReturnReflexWitness.lean#L48)

Theorem

```lean
theorem rf_live (p : Spine Q e f o) (nw : ¬ Origin Q w) (ra : Radial Q e a) :
    ∃ k, ¬ Origin Q k ∧ Projective.pairing Q e w k a
```

### [rf_detector](ReturnReflexWitness.lean#L63)

Theorem

```lean
theorem rf_detector (p : Spine Q e f o) (anc : Anchor Q e)
    (nw : ¬ Origin Q w) (rb : Radial Q e b) :
    ∃ x k, Q x k ∧ ∀ {a v u}, ProjectiveScale Q e a x v → IntrinsicSum Q w v u →
      (Q u k ↔ a=b)
```

## ReturnReflexForce

### [rf_force](ReturnReflexForce.lean#L44)

Theorem

```lean
theorem rf_force (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (h : A x y w u) : Deflect Q e x y w u
```

### [rf_unique](ReturnReflexForce.lean#L73)

Theorem

```lean
theorem rf_unique (p : Spine Q e f o) (anc : Anchor Q e)
    (r : rf_rule Q A) (s : rf_rule Q B) (h : A x y w u) (t : B x y w v) :
    SameRow Q u v
```

### [rf_all_probes](ReturnReflexForce.lean#L82)

Theorem

```lean
theorem rf_all_probes (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (h : A x y w u) (t : A y x k v) : SameProbes Q u k w v
```

### [rf_map](ReturnReflexForce.lean#L88)

Theorem

```lean
theorem rf_map (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (x y : X) : ev_pull Q (A x y)
```

## ReturnReflexFactor

### [rf_witness](ReturnReflexFactor.lean#L41)

Theorem

```lean
theorem rf_witness (p : Spine Q e f o) (anc : Anchor Q e) (nx : ¬ Origin Q x) :
    ∃ k z, Area Q e f x k z ∧ ¬ Origin Q z
```

### [rf_factor](ReturnReflexFactor.lean#L61)

Theorem

```lean
theorem rf_factor (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) (mi : A x y e i) (mj : A x y f j)
    (form : Projective.form Q e true x y t) : Area Q e f i j t
```

### [rf_readout](ReturnReflexFactor.lean#L91)

Theorem

```lean
theorem rf_readout (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    ev_measure Q (A x y) e z ↔ Projective.form Q e true x y z
```

## ReturnReflexRead

### [rf_reproduce](ReturnReflexRead.lean#L43)

Definition

```lean
def rf_reproduce (Q M : X → X → Prop) (w z : X) :=
  ∀ {k u v}, M w u → M k v → ev_link Q z k u v
```

### [rf_separate](ReturnReflexRead.lean#L46)

Theorem

```lean
theorem rf_separate (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (same : ∀ k, ev_link Q x k y k) : SameRow Q x y
```

### [rf_reproduce_iff](ReturnReflexRead.lean#L67)

Theorem

```lean
theorem rf_reproduce_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) (v : ev_measure Q M e a) :
    rf_reproduce Q M w z ↔ ProjectiveScale Q e a w z
```

### [rf_unit](ReturnReflexRead.lean#L83)

Theorem

```lean
theorem rf_unit (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) : rf_reproduce Q M e z ↔ ev_measure Q M e z
```

## ReturnReflexContact

### [rf_silent_image](ReturnReflexContact.lean#L43)

Definition

```lean
def rf_silent_image (Q M : X → X → Prop) :=
  ∀ {w k u v}, M w u → M k v → ev_link Q u v w w
```

### [rf_exact](ReturnReflexContact.lean#L46)

Definition

```lean
def rf_exact (Q : X → X → Prop) (A : X → X → X → X → Prop) :=
  (∀ y w, rf_axis Q (fun x u => A x y w u) w) ∧
  (∀ {x y w k u v}, A x y w u → A y x k v → Q w v → Q u k) ∧
  ∀ x y, Q x y → rf_silent_image Q (A x y)
```

### [rf_null](ReturnReflexContact.lean#L51)

Theorem

```lean
theorem rf_null (Q : X → X → Prop) (ho : Origin Q o) (k w : X) :
    ev_link Q o k w w
```

### [rf_stationary](ReturnReflexContact.lean#L61)

Theorem

```lean
theorem rf_stationary (p : Spine Q e f o) (ab : Abelian Q e f)
    (axis : ∀ y w, rf_axis Q (fun i v => A i y w v) w)
    (mx : A x y x u) (mk : A x y k v) : ev_link Q u k u v
```

### [rf_vanish](ReturnReflexContact.lean#L76)

Theorem

```lean
theorem rf_vanish (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (axis : ∀ y w, rf_axis Q (fun i v => A i y w v) w)
    (silent : rf_silent_image Q (A x y)) (mx : A x y x u) : Origin Q u
```

### [rf_rule_of](ReturnReflexContact.lean#L87)

Theorem

```lean
theorem rf_rule_of (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (h : rf_exact Q A) : rf_rule Q A
```

### [rf_contact](ReturnReflexContact.lean#L94)

Theorem

```lean
theorem rf_contact (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Q x y ↔ rf_silent_image Q (A x y)
```

### [rf_exact_iff](ReturnReflexContact.lean#L116)

Theorem

```lean
theorem rf_exact_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f) :
    rf_exact Q A ↔ rf_rule Q A
```

## ReturnReflexAction

### [rf_action](ReturnReflexAction.lean#L43)

Definition

```lean
def rf_action (Q : X → X → Prop) (A : X → X → X → X → Prop) (x y w z : X) :=
  ∃ u, A x y w u ∧ rf_reproduce Q (A x y) u z
```

### [rf_returns](ReturnReflexAction.lean#L46)

Theorem

```lean
theorem rf_returns (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    rf_action Q A x y w z ↔ ev_relay Q x y w z
```

### [rf_value](ReturnReflexAction.lean#L64)

Definition

```lean
def rf_value (Q : X → X → Prop) (A : X → X → X → X → Prop) (e x y z : X) :=
  rf_reproduce Q (rf_action Q A x y) e z
```

### [rf_kernel](ReturnReflexAction.lean#L67)

Theorem

```lean
theorem rf_kernel (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Agree (rf_value Q A e) (ev_kernel Q e)
```

## ReturnReflexCycle

### [rf_cycle](ReturnReflexCycle.lean#L43)

Definition

```lean
def rf_cycle (Q : X → X → Prop) (A : X → X → X → X → Prop) (x t : X) :=
  ∃ k w u v, Q w k ∧ Q u k ∧ A x k w u ∧ A t k u v ∧ SameRow Q v w
```

### [rf_shift](ReturnReflexCycle.lean#L46)

Theorem

```lean
theorem rf_shift (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A)
    (hw : Q w k) (act : A x k w u) : IntrinsicSum Q u x w
```

### [rf_cycle_test](ReturnReflexCycle.lean#L58)

Theorem

```lean
theorem rf_cycle_test (p : Spine Q e f o) (ux : IntrinsicSum Q u x w)
    (vt : IntrinsicSum Q v t u) : SameRow Q v w ↔ IntrinsicSum Q x t o
```

### [rf_cycle_iff](ReturnReflexCycle.lean#L75)

Theorem

```lean
theorem rf_cycle_iff (p : Spine Q e f o) (anc : Anchor Q e) (r : rf_rule Q A) :
    rf_cycle Q A x t ↔ IntrinsicSum Q x t o
```

## ReturnReflexReverse

### [rf_inverse](ReturnReflexReverse.lean#L44)

Definition

```lean
def rf_inverse (Q M : X → X → Prop) (e z : X) :=
  (Origin Q z ∧ rf_reproduce Q M e z) ∨ rf_reproduce Q M z e
```

### [rf_partner](ReturnReflexReverse.lean#L47)

Definition

```lean
def rf_partner (Q : X → X → Prop) (A : X → X → X → X → Prop) (e x y z : X) :=
  ∃ t, rf_cycle Q A x t ∧ rf_inverse Q (rf_action Q A t y) e z
```

### [rf_transfer](ReturnReflexReverse.lean#L50)

Theorem

```lean
theorem rf_transfer (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) :
    rf_reproduce Q (rf_action Q A x y) w z ↔ rf_reproduce Q (ev_relay Q x y) w z
```

### [rf_inverse_iff](ReturnReflexReverse.lean#L56)

Theorem

```lean
theorem rf_inverse_iff (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (m : ev_pull Q M) : rf_inverse Q M e z ↔ ev_undo Q M e z
```

### [rf_dual](ReturnReflexReverse.lean#L73)

Theorem

```lean
theorem rf_dual (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : rf_rule Q A) : Agree (rf_partner Q A e) (ev_partner Q e)
```

## ReturnReflexProbes

### [rf_test](ReturnReflexProbes.lean#L40)

Definition

```lean
def rf_test (Q M : X → X → Prop) (x : X) :=
  ∀ {u}, M x u → ∀ D, Dilation Q D →
    ∃ a v b, D x a ∧ M a v ∧ D u b ∧ SameRow Q v b
```

### [rf_pull](ReturnReflexProbes.lean#L46)

Definition

```lean
def rf_pull (Q M : X → X → Prop) (e b : X) :=
  (∀ x, ∃ u, M x u) ∧ (∀ k, ∃ j, ∀ {x u}, M x u → (Q x j ↔ Q u k)) ∧
    rf_test Q M e ∧ rf_test Q M b
```

### [rf_cross](ReturnReflexProbes.lean#L50)

Theorem

```lean
theorem rf_cross (p : Spine Q e f o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) : ¬ Aligned Q e b
```

### [rf_read](ReturnReflexProbes.lean#L65)

Theorem

```lean
theorem rf_read (p : Spine Q e f o) (t : rf_test Q M x)
    (h : ∀ {w v}, M w v → (Q w j ↔ Q v k)) (m : M x u) :
    SameProbes Q x j u k
```

### [rf_move](ReturnReflexProbes.lean#L74)

Theorem

```lean
theorem rf_move (p : Spine Q e f o) (s : SameProbes Q x j u k)
    (d : Dilation Q D) (ja : D j a) (kc : D k c) : SameProbes Q x a u c
```

### [rf_test_of](ReturnReflexProbes.lean#L85)

Theorem

```lean
theorem rf_test_of (p : Spine Q e f o) (m : ev_pull Q M) (x : X) : rf_test Q M x
```

### [rf_pull_of](ReturnReflexProbes.lean#L95)

Theorem

```lean
theorem rf_pull_of (p : Spine Q e f o) (m : ev_pull Q M) : rf_pull Q M e b
```

### [rf_pull_iff](ReturnReflexProbes.lean#L104)

Theorem

```lean
theorem rf_pull_iff (p : Spine Q e f o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) :
    rf_pull Q M e b ↔ ev_pull Q M
```

## ReturnReflexComparison

### [rf_standard](ReturnReflexComparison.lean#L44)

Definition

```lean
def rf_standard (Q : X → X → Prop) (A : X → X → X → X → Prop) (e b : X) :=
  (∀ x y, A x y x y) ∧ (∀ {x y u v}, A x y u v → A u v x y) ∧
  (∀ {x y u v w z}, A x y u v → A u v w z → A x y w z) ∧
  (∀ x y, ev_test Q (A x y)) ∧
  (∀ M, rf_pull Q M e b → ∀ {x y u v i j k l}, A x y u v →
    M x i → M y j → M u k → M v l → A i j k l) ∧
  ∀ z, Radial Q e z → A e b z b → z=e
```

### [rf_least](ReturnReflexComparison.lean#L52)

Theorem

```lean
theorem rf_least (r : rf_standard Q A e b) (h : ev_link Q x y u v) : A x y u v
```

### [rf_standard_of](ReturnReflexComparison.lean#L55)

Theorem

```lean
theorem rf_standard_of (p : Spine Q e f o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) :
    rf_standard Q (ev_link Q) e b
```

### [rf_normalize](ReturnReflexComparison.lean#L68)

Theorem

```lean
theorem rf_normalize (p : Spine Q e f o) (ab : Abelian Q e f)
    (r : rf_standard Q A e b) (ra : Radial Q e a) (rc : Radial Q e c)
    (na : ¬ Origin Q a) (h : A a f c f) : a=c
```

### [rf_comparison](ReturnReflexComparison.lean#L82)

Theorem

```lean
theorem rf_comparison (p : Spine Q e f o) (r : rf_standard Q A e b) :
    A x y u v ↔ ev_link Q x y u v
```

## ReturnReflexGauge

### [rf_gauge](ReturnReflexGauge.lean#L43)

Definition

```lean
def rf_gauge (Q : X → X → Prop) (e b : X) :=
  (∀ z, Radial Q e z → ev_link Q e b z b → z=e) ∧
  ∀ x y, ∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q x y u v
```

### [rf_law](ReturnReflexGauge.lean#L47)

Definition

```lean
def rf_law (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ ∃ b, rf_gauge Q e b
```

### [rf_silent](ReturnReflexGauge.lean#L50)

Theorem

```lean
theorem rf_silent (g : sc_base Q e o) (ax : pj_axis Q e o) (gauge : rf_gauge Q e b)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y
```

### [rf_input](ReturnReflexGauge.lean#L62)

Theorem

```lean
theorem rf_input (g : sc_base Q e o) (ax : pj_axis Q e o) (gauge : rf_gauge Q e b) :
    ev_input Q e o
```

### [rf_shared](ReturnReflexGauge.lean#L77)

Theorem

```lean
theorem rf_shared (h : ev_input Q e o) (gauge : rf_gauge Q e b) : ev_shared Q
```

### [rf_forward](ReturnReflexGauge.lean#L89)

Theorem

```lean
theorem rf_forward (h : rf_law Q e o) : ev_input Q e o ∧ ev_shared Q
```

## ReturnReflexEquivalence

### [rf_any](ReturnReflexEquivalence.lean#L43)

Theorem

```lean
theorem rf_any (h : ev_input Q e o) (shared : ev_shared Q)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) : rf_gauge Q e b
```

### [rf_law_iff](ReturnReflexEquivalence.lean#L65)

Theorem

```lean
theorem rf_law_iff : rf_law Q e o ↔ ev_law Q e o
```

### [rf_old](ReturnReflexEquivalence.lean#L75)

Theorem

```lean
theorem rf_old : rf_law Q e o ↔ Thin Q ∧ ∃ M, gr_return Q e o M
```

### [rf_grow](ReturnReflexEquivalence.lean#L78)

Theorem

```lean
theorem rf_grow (h : ev_input Q e o) :
    rf_law Q e o ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) →
      ∃ T, cl_larger (ev_kernel Q e) S T
```

## ReturnReflexSquare

### [rf_square](ReturnReflexSquare.lean#L43)

Theorem

```lean
theorem rf_square (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) (ra : Radial Q e a) :
    (∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q a b u v) ↔
      ∃ s, Times Q e f s s a
```

### [rf_axial](ReturnReflexSquare.lean#L72)

Theorem

```lean
theorem rf_axial (h : ev_input Q e o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) :
    rf_law Q e o ↔ ∀ a, Radial Q e a →
      ∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q a b u v
```

## ReturnReflexSigned

### [rf_observe](ReturnReflexSigned.lean#L45)

Definition

```lean
def rf_observe (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  ∃ A, rf_exact Q A ∧ Agree K (rf_value Q A e) ∧ Agree L (rf_partner Q A e)
```

### [rf_conditions](ReturnReflexSigned.lean#L48)

Theorem

```lean
theorem rf_conditions (h : ev_input Q e o) : rf_exact Q A ↔ rf_rule Q A
```

### [rf_edges](ReturnReflexSigned.lean#L52)

Theorem

```lean
theorem rf_edges (h : ev_input Q e o) (r : rf_exact Q A) :
    Q x y ↔ rf_silent_image Q (A x y)
```

### [rf_exists](ReturnReflexSigned.lean#L58)

Theorem

```lean
theorem rf_exists (h : ev_input Q e o) : ∃ A, rf_exact Q A
```

### [rf_agrees](ReturnReflexSigned.lean#L62)

Theorem

```lean
theorem rf_agrees (h : ev_input Q e o) (r : rf_exact Q A) :
    Agree (rf_value Q A e) (ev_kernel Q e) ∧ Agree (rf_partner Q A e) (ev_partner Q e)
```

### [rf_seen](ReturnReflexSigned.lean#L70)

Theorem

```lean
theorem rf_seen (h : ev_input Q e o) :
    rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [rf_signed](ReturnReflexSigned.lean#L89)

Theorem

```lean
theorem rf_signed (h : rf_law Q e o) :
    (∃ A, rf_exact Q A) ∧
    (∀ A B, rf_exact Q A → rf_exact Q B → ∀ x y w u v, A x y w u → B x y w v → SameRow Q u v) ∧
    ev_shared Q ∧ (∃ K L, rf_observe Q e K L) ∧
    ∀ K L, rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [rf_labels](ReturnReflexSigned.lean#L102)

Theorem

```lean
theorem rf_labels (h : ev_input Q e o) (r : rf_observe Q e K L) (x y : X) :
    AxisValue Q e (K x y) ∧ AxisValue Q e (L x y)
```

## ReturnReflexDegree

### [rf_degree](ReturnReflexDegree.lean#L44)

Theorem

```lean
theorem rf_degree (h : ev_input Q e o) (obs : rf_observe Q e K L)
    (nx : x≠o) (xa : IntrinsicSum Q x a o) :
    ∃ t d z, Projective.form Q e true x x t ∧ K x x d ∧ L a x z ∧
      Projective.times Q e d z e ∧ ∀ m n : Nat,
      (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔ (m=3 ∧ n=3)
```

## ReturnReflexRigidity

### [rf_rigid](ReturnReflexRigidity.lean#L45)

Theorem

```lean
theorem rf_rigid (h : rf_law Q e o) :
    (∃ b, rf_standard Q (ev_link Q) e b) ∧
    (∀ b R, rf_standard Q R e b →
      rf_gauge Q e b ∧ (∀ x y u v, R x y u v ↔ ev_link Q x y u v) ∧
      ∀ M, rf_pull Q M e b ↔ ev_pull Q M) ∧
    (∀ A, rf_exact Q A → ∀ x y, (Q x y ↔ rf_silent_image Q (A x y)) ∧ ev_pull Q (A x y) ∧
      ∀ w k u v, A x y w u → A y x k v → SameProbes Q u k w v) ∧
    ∀ K L, rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [rf_judgment](ReturnReflexRigidity.lean#L68)

Theorem

```lean
theorem rf_judgment (h : ev_input Q e o) (r : rf_standard Q B e b) :
    (∀ {k i j}, M w i → M k j → B z k i j) ↔ rf_reproduce Q M w z
```

## ReturnReflexSolution

### [rf_other](ReturnReflexSolution.lean#L43)

Definition

```lean
def rf_other (Q : X → X → Prop) (A : X → X → X → X → Prop) (x y : X) :=
  ∃ t, rf_cycle Q A y t ∧ Q x t
```

### [rf_solution](ReturnReflexSolution.lean#L48)

Definition

```lean
def rf_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y)
    (A : Y → Y → Y → Y → Prop),
    (Bridge Q R G ∨ Bridge Q (rf_other R A) G) ∧ G e E ∧ rf_law R E O ∧ rf_exact R A ∧
    ir_carry G K (rf_value R A E) ∧ ir_carry G L (rf_partner R A E)
```

### [rf_flip](ReturnReflexSolution.lean#L55)

Theorem

```lean
theorem rf_flip (g : ev_input Q e o) (r : rf_exact Q A) :
    Equivalent (rf_other Q A) (po_other Q)
```

### [rf_side](ReturnReflexSolution.lean#L69)

Theorem

```lean
theorem rf_side {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
    {i j : Y} {C : Y → Y → Y → Y → Prop} (g : ev_input R i j) (r : rf_exact R C) :
    Bridge Q (rf_other R C) G ↔ Bridge Q (po_other R) G
```

### [rf_solution_iff](ReturnReflexSolution.lean#L75)

Theorem

```lean
theorem rf_solution_iff : rf_solution Q e K L ↔ ev_solution Q e K L
```

### [rf_exist](ReturnReflexSolution.lean#L91)

Theorem

```lean
theorem rf_exist : pj_datum Q ↔ ∃ e K L, rf_solution Q e K L
```

### [rf_selection](ReturnReflexSolution.lean#L95)

Theorem

```lean
theorem rf_selection (q : pj_datum Q) :
    rf_solution Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [rf_again](ReturnReflexSolution.lean#L100)

Theorem

```lean
theorem rf_again (h : rf_solution Q e K L) :
    rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K)
```

## ReturnReflexRecord

### [rf_record](ReturnReflexRecord.lean#L44)

Theorem

```lean
theorem rf_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (rf_solution Q e K L ∧ rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
       Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), rf_law R i j ↔ ev_law R i j) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), rf_law R i j →
         (∃ A, rf_exact R A) ∧
         (∀ A, rf_exact R A → ∀ x y, R x y ↔ rf_silent_image R (A x y)) ∧
         (∀ b T, rf_standard R T i b → ∀ x y u v, T x y u v ↔ ev_link R x y u v) ∧
         (∀ B C, rf_observe R i B C ↔ Agree B (Dual R i true) ∧ Agree C (Dual R i false))) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnReflexExamples

### [rf_closed](ReturnReflexExamples.lean#L43)

Theorem

```lean
theorem rf_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e o : X) (S : Nat → X → Prop),
      rf_law (Links K) e o ∧ rf_observe (Links K) e K L ∧
      rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
      (∀ A, rf_exact (Links K) A → ∀ x y, Links K x y ↔ rf_silent_image (Links K) (A x y)) ∧
      (∀ U : X → Prop, Batch U → ∃ m, ∀ n, m ≤ n → ∀ x, U x → S n x) ∧
      (∀ n, Batch (S n) ∧ cl_larger K (S n) (S (n+1)))
```

### [rf_real_closed](ReturnReflexExamples.lean#L60)

Theorem

```lean
theorem rf_real_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o a : X),
      ev_input (Links K) e o ∧ rf_observe (Links K) e K L ∧ Expands K K ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ y, ∃ w, Temperature.Response K e f y 3 2 w) ∧
      Plus (Links K) e f e a o ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ∃ D u v, Dilation (Links K) D ∧ D e u ∧ D b v ∧ ev_link (Links K) a b u v) ∧
      ¬ rf_law (Links K) e o
```

### [rf_gap_closed](ReturnReflexExamples.lean#L83)

Theorem

```lean
theorem rf_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o a d : X) (r : ReturnsAt K e f o),
      ev_input (Links K) e o ∧ rf_observe (Links K) e K L ∧ Expands K K ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      Plus (Links K) e f e e d ∧ Times (Links K) e f a a d ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ∃ D u v, Dilation (Links K) D ∧ D e u ∧ D b v ∧ ev_link (Links K) a b u v) ∧
      ¬ rf_law (Links K) e o
```
