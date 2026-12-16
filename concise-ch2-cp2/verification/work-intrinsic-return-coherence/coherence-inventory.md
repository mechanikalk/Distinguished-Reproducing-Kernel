# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [coherence-audit.json](coherence-audit.json).

## ReturnCoTest

### [co_overlap](ReturnCoTest.lean#L37)

Definition

```lean
def co_overlap (Q D H : X → X → Prop) :=
  ∃ x y z k, Chain (Chain D H) (Chain D H) x y ∧
    Chain (Chain D D) (Chain H H) x z ∧ Q y k ∧ Q z k
```

### [co_trials](ReturnCoTest.lean#L43)

Definition

```lean
def co_trials (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ (∀ z, S z → Q z k → z=a) ∧ co_overlap Q D H
```

### [co_turns](ReturnCoTest.lean#L49)

Definition

```lean
def co_turns (Q : X → X → Prop) (e o : X) :=
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D
```

### [co_process](ReturnCoTest.lean#L53)

Definition

```lean
def co_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ er_fresh Q e M ∧
  (∀ x, ∃ t, Radial Q e t ∧ Radial Q x t) ∧ co_turns Q e o ∧
  ∀ D, sc_pair Q D D → co_trials Q e o D
```

### [co_trace](ReturnCoTest.lean#L58)

Theorem

```lean
theorem co_trace (m : sc_pair Q H J) (w : ge_walk Q e H S a) :
    ∃ W, sc_run Q e S W ∧ W H e a
```

### [co_axis](ReturnCoTest.lean#L64)

Theorem

```lean
theorem co_axis (t : co_trials Q e o D) : pj_axis Q e o
```

### [co_ref](ReturnCoTest.lean#L72)

Theorem

```lean
theorem co_ref (t : co_trials Q e o D) (ne : e≠o) :
    ∃ S k, sx_layer Q e S ∧ S e ∧ Q e k ∧ ∀ z, S z → Q z k → z=e
```

### [co_outside](ReturnCoTest.lean#L78)

Theorem

```lean
theorem co_outside (sy : ∀ x y, Q x y → Q y x) (t : co_trials Q e o D)
    (ne : e≠o) : ¬ ∀ y, Aligned Q e y
```

## ReturnCoAxis

### [co_radial](ReturnCoAxis.lean#L35)

Theorem

```lean
theorem co_radial (axis : pj_axis Q e o) (ne : e≠o)
    (al : Aligned Q e x) : Radial Q e x
```

### [co_common](ReturnCoAxis.lean#L44)

Theorem

```lean
theorem co_common (axis : pj_axis Q e o)
    (meet : ∀ x, ∃ t, Radial Q e t ∧ Radial Q x t) (x : X) : Aligned Q x o
```

### [co_only](ReturnCoAxis.lean#L62)

Theorem

```lean
theorem co_only (axis : pj_axis Q e o) (ne : e≠o)
    (out : ¬ ∀ y, Aligned Q e y) (all : ∀ x, Aligned Q x a) : a=o
```

### [co_fixed](ReturnCoAxis.lean#L68)

Theorem

```lean
theorem co_fixed (sy : ∀ x y, Q x y → Q y x) (t : co_trials Q e o H) (ne : e≠o)
    (meet : ∀ x, ∃ t, Radial Q e t ∧ Radial Q x t) (d : Bridge Q Q D) :
    ∀ z, D o z → z=o
```

## ReturnCoOrigin

### [co_id](ReturnCoOrigin.lean#L37)

Theorem

```lean
theorem co_id (g : co_process Q e o M₀) : co_trials Q e o Eq
```

### [co_ne](ReturnCoOrigin.lean#L40)

Theorem

```lean
theorem co_ne (g : co_process Q e o M₀) : e≠o
```

### [co_all](ReturnCoOrigin.lean#L43)

Theorem

```lean
theorem co_all (g : co_process Q e o M₀) (x : X) : Aligned Q x o
```

### [co_rotate](ReturnCoOrigin.lean#L46)

Theorem

```lean
theorem co_rotate (g : co_process Q e o M₀) (x : X) :
    ∃ y D, Bridge Q Q D ∧ D o o ∧ D x y ∧ Aligned Q e y
```

### [co_row](ReturnCoOrigin.lean#L52)

Theorem

```lean
theorem co_row (g : co_process Q e o M₀) (ok : Q o k) (xk : Q x k) :
    SameRow Q x o
```

### [co_rich](ReturnCoOrigin.lean#L62)

Theorem

```lean
theorem co_rich (g : co_process Q e o M₀) :
    ¬ (∀ x y, Q e x → Q e y → SameRow Q x y)
```

### [co_off](ReturnCoOrigin.lean#L86)

Theorem

```lean
theorem co_off (g : co_process Q e o M₀) (p : sc_pair Q M N) (ea : M e a) : ¬ Q o a
```

### [co_loop](ReturnCoOrigin.lean#L96)

Theorem

```lean
theorem co_loop (g : co_process Q e o M₀) : ¬ Q o o
```

### [co_origin](ReturnCoOrigin.lean#L117)

Theorem

```lean
theorem co_origin (g : co_process Q e o M₀) : Origin Q o
```

## ReturnCoProduct

### [co_cancel](ReturnCoProduct.lean#L37)

Theorem

```lean
theorem co_cancel (d : Bridge Q Q D) (m : sc_pair Q H J) (h : co_overlap Q D H) :
    rs_edge Q H J D
```

### [co_expand](ReturnCoProduct.lean#L48)

Theorem

```lean
theorem co_expand (d : Bridge Q Q D) (m : sc_pair Q H J) (h : rs_edge Q H J D) :
    co_overlap Q D H
```

### [co_product_iff](ReturnCoProduct.lean#L60)

Theorem

```lean
theorem co_product_iff (d : Bridge Q Q D) (m : sc_pair Q H J) :
    co_overlap Q D H ↔ rs_edge Q H J D
```

### [co_of_natural](ReturnCoProduct.lean#L63)

Theorem

```lean
theorem co_of_natural (d : Bridge Q Q D) (m : sc_pair Q H J)
    (r : rs_natural Q D H) (ek : Q e k) : co_overlap Q D H
```

### [co_iterate](ReturnCoProduct.lean#L74)

Theorem

```lean
theorem co_iterate {W : (X → X → Prop) → X → X → Prop}
    (d : Bridge Q Q D) (m : sc_pair Q H J) (r : rs_natural Q D H)
    (run : sc_run Q e S W) : rs_natural Q D (W H)
```

## ReturnCoRigid

### [co_faithful](ReturnCoRigid.lean#L36)

Theorem

```lean
theorem co_faithful (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (axis : pj_axis Q e o) (out : ¬ ∀ y, Aligned Q e y)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P T) (nx : ¬ Origin Q x)
    (xa : M x a) (xb : P x b) (row : SameRow Q a b)
    (yu : M y u) (yv : P y v) : SameRow Q u v
```

### [co_natural](ReturnCoRigid.lean#L58)

Theorem

```lean
theorem co_natural (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (axis : pj_axis Q e o) (out : ¬ ∀ y, Aligned Q e y)
    (rot : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (d : Bridge Q Q D) (m : sc_pair Q M N) (test : co_overlap Q D M) :
    rs_natural Q D M
```

### [co_every](ReturnCoRigid.lean#L78)

Theorem

```lean
theorem co_every (g : co_process Q e o G) (d : Bridge Q Q D)
    (t : co_trials Q e o D) (m : sc_pair Q M N) : rs_natural Q D M
```

### [co_probes](ReturnCoRigid.lean#L98)

Theorem

```lean
theorem co_probes (g : co_process Q e o G) (d : Bridge Q Q D)
    (t : co_trials Q e o D) : sc_turn Q D
```

### [co_one](ReturnCoRigid.lean#L111)

Theorem

```lean
theorem co_one (g : co_process Q e o G) :
    ∃ f D, ¬ Origin Q f ∧ sx_quiet Q e f ∧ sc_turn Q D ∧ D f e
```

## ReturnCoDirection

### [co_stage](ReturnCoDirection.lean#L36)

Definition

```lean
def co_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

### [co_stage_of](ReturnCoDirection.lean#L40)

Theorem

```lean
theorem co_stage_of (g : co_process Q e o G) : co_stage Q e o
```

### [co_axes](ReturnCoDirection.lean#L43)

Theorem

```lean
theorem co_axes (g : co_stage Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [co_distinct](ReturnCoDirection.lean#L54)

Theorem

```lean
theorem co_distinct (g : co_stage Q e o) : DistinctAxis Q e
```

### [co_split](ReturnCoDirection.lean#L68)

Theorem

```lean
theorem co_split (g : co_stage Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x
```

### [co_resolve](ReturnCoDirection.lean#L79)

Theorem

```lean
theorem co_resolve (g : co_stage Q e o) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y
```

## ReturnCoRank

### [co_reverse](ReturnCoRank.lean#L35)

Theorem

```lean
theorem co_reverse (g : co_stage Q e o) (ny : ¬ Origin Q y)
    (xy : sx_quiet Q x y) : sx_quiet Q y x
```

### [co_line_test](ReturnCoRank.lean#L43)

Theorem

```lean
theorem co_line_test (g : co_stage Q e o) (nx : ¬ Origin Q x) (k : X) :
    (∃ t, Radial Q x t ∧ Q k t) ∨ sx_quiet Q x k
```

### [co_along](ReturnCoRank.lean#L60)

Theorem

```lean
theorem co_along (g : co_stage Q e o) (nx : ¬ Origin Q x)
    (nt : ¬ Origin Q t) (xt : Radial Q x t) (q : sx_quiet Q f x) : sx_quiet Q f t
```

### [co_one_line](ReturnCoRank.lean#L74)

Theorem

```lean
theorem co_one_line (g : co_stage Q e o) (ek : Q e k)
    (nf : ¬ Origin Q f) (fe : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z k → z=e) :
    ∀ z, sx_quiet Q f z → Aligned Q e z
```

### [co_on_line](ReturnCoRank.lean#L101)

Theorem

```lean
theorem co_on_line (g : co_stage Q e o) (x y : X)
    (ex : Aligned Q e x) (ey : Aligned Q e y) : Aligned Q x y
```

### [co_turn_quiet](ReturnCoRank.lean#L112)

Theorem

```lean
theorem co_turn_quiet (g : co_stage Q e o) (nf : ¬ Origin Q f) :
    ∃ D, Bridge Q Q D ∧ ∀ x u, D x u → (sx_quiet Q f x ↔ sx_quiet Q e u)
```

### [co_propagate](ReturnCoRank.lean#L128)

Theorem

```lean
theorem co_propagate (g : co_stage Q e o) (nf : ¬ Origin Q f)
    (only : ∀ z, sx_quiet Q f z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

### [co_one_time](ReturnCoRank.lean#L143)

Theorem

```lean
theorem co_one_time (g : co_stage Q e o) {S : X → Prop}
    (r : sx_layer Q e S) (se : S e) (ek : Q e k)
    (pin : ∀ z, S z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

## ReturnCoChart

### [co_angles](ReturnCoChart.lean#L35)

Theorem

```lean
theorem co_angles (g : co_process Q e o G) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

### [co_initial](ReturnCoChart.lean#L40)

Theorem

```lean
theorem co_initial (g : co_process Q e o G) : ct_axis Q e o
```

### [co_step](ReturnCoChart.lean#L47)

Theorem

```lean
theorem co_step (g : co_process Q e o G) : tr_step Q e o G
```

### [co_away](ReturnCoChart.lean#L53)

Theorem

```lean
theorem co_away (g : co_process Q e o G) (nx : ¬ Origin Q x) (q : sx_quiet Q e x) :
    ¬ Aligned Q e x
```

### [co_next](ReturnCoChart.lean#L60)

Theorem

```lean
theorem co_next (g : co_process Q e o G) (ny : ¬ Origin Q y) (ey : Aligned Q e y)
    (yx : sx_quiet Q y x) : sx_quiet Q e x
```

### [co_factor](ReturnCoChart.lean#L69)

Theorem

```lean
theorem co_factor (g : co_process Q e o G) {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a)
    (m : sc_pair Q M N) : sc_factor Q M (W M)
```

### [co_units](ReturnCoChart.lean#L86)

Theorem

```lean
theorem co_units (g : co_process Q e o G) :
    ∀ D M N, sc_pair Q D D → sc_pair Q M N → rs_natural Q D M
```

### [co_square](ReturnCoChart.lean#L92)

Theorem

```lean
theorem co_square (g : co_process Q e o G) (ra : Radial Q e a) :
    a=o ∨ ∃ H J t, sc_pair Q H J ∧ H e t ∧ H t a
```

### [co_roots](ReturnCoChart.lean#L102)

Theorem

```lean
theorem co_roots (g : co_process Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) {a : Y} (ra : Radial R E a) :
    ∃ t, Times R E I t t a
```

## ReturnCoPlane

### [co_plane](ReturnCoPlane.lean#L37)

Theorem

```lean
theorem co_plane (g : co_process Q e o M) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E I O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Spine R E I O ∧ Anchor R E
```

## ReturnCoAlgebra

### [co_unit](ReturnCoAlgebra.lean#L37)

Theorem

```lean
theorem co_unit (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (test : ∀ D M N, sc_pair Q D D → sc_pair Q M N → rs_natural Q D M)
    (rt : Radial Q e t) (ua : UnitFactor Q e f a) : CommutesAt Q e f t a
```

### [co_abelian](ReturnCoAlgebra.lean#L51)

Theorem

```lean
theorem co_abelian (p : Spine Q e f o)
    (h : ∀ {t a}, Radial Q e t → UnitFactor Q e f a → CommutesAt Q e f t a) :
    Abelian Q e f
```

### [co_transfer](ReturnCoAlgebra.lean#L70)

Theorem

```lean
theorem co_transfer (d : Bridge Q R F)
    (test : ∀ D M N, sc_pair Q D D → sc_pair Q M N → rs_natural Q D M) :
    ∀ D M N, sc_pair R D D → sc_pair R M N → rs_natural R D M
```

## ReturnCoRecover

### [co_start](ReturnCoRecover.lean#L36)

Theorem

```lean
theorem co_start (g : co_process Q e o G) (d : Bridge Q R F)
    (de : F e E) (dz : F o O) (sep : ∀ a b, SameRow R a b → a=b)
    (p : Spine R E I O) (anc : Anchor R E) :
    Start R E I O ∧ rl_round R E O
```

### [co_return](ReturnCoRecover.lean#L56)

Theorem

```lean
theorem co_return (g : co_process Q e o G) : ir_base Q e o ∧ sc_cycle Q e o
```

### [co_answers](ReturnCoRecover.lean#L62)

Theorem

```lean
theorem co_answers (g : co_process Q e o G) : er_answers Q e o
```

### [co_forward](ReturnCoRecover.lean#L65)

Theorem

```lean
theorem co_forward (g : co_process Q e o G) : er_process Q e o G
```

### [co_trials_of](ReturnCoRecover.lean#L68)

Theorem

```lean
theorem co_trials_of (h : er_answers Q e o) (d : Bridge Q Q D)
    (cross : ge_cross Q e D D) : co_trials Q e o D
```

### [co_backward](ReturnCoRecover.lean#L78)

Theorem

```lean
theorem co_backward (g : er_process Q e o G) : co_process Q e o G
```

### [co_equivalent](ReturnCoRecover.lean#L97)

Theorem

```lean
theorem co_equivalent : co_process Q e o G ↔ er_process Q e o G
```

### [co_motion](ReturnCoRecover.lean#L100)

Theorem

```lean
theorem co_motion : co_process Q e o G ↔ gr_return Q e o G
```

## ReturnCoSingle

### [co_single](ReturnCoSingle.lean#L36)

Definition

```lean
def co_single (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ ∀ z, S z → Q z k → z=a
```

### [co_erase](ReturnCoSingle.lean#L40)

Theorem

```lean
theorem co_erase (h : co_trials Q e o D) : co_single Q e o
```

### [co_all_products](ReturnCoSingle.lean#L46)

Theorem

```lean
theorem co_all_products (st : Start Q e f o) (d : sc_pair Q D D)
    (m : sc_pair Q M N) : co_overlap Q D M
```

### [co_single_roots](ReturnCoSingle.lean#L62)

Theorem

```lean
theorem co_single_roots (st : Start Q e f o) (h : co_single Q e o)
    (a : X) (ra : Radial Q e a) : ∃ t, Times Q e f t t a
```

### [co_of_roots](ReturnCoSingle.lean#L77)

Theorem

```lean
theorem co_of_roots (st : Start Q e f o)
    (roots : ∀ a, Radial Q e a → ∃ t, Times Q e f t t a) : lm_law Q e o
```

### [co_single_iff](ReturnCoSingle.lean#L93)

Theorem

```lean
theorem co_single_iff (st : Start Q e f o) :
    co_single Q e o ↔ ∃ M, co_process Q e o M
```

### [co_single_iff_roots](ReturnCoSingle.lean#L102)

Theorem

```lean
theorem co_single_iff_roots (st : Start Q e f o) :
    co_single Q e o ↔ ∀ a, Radial Q e a → ∃ t, Times Q e f t t a
```

## ReturnCoDatum

### [co_test](ReturnCoDatum.lean#L35)

Definition

```lean
def co_test (Q : X → X → Prop) (e o : X) (D M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧ co_process (ProbeHit Q D) e o M
```

### [co_datum](ReturnCoDatum.lean#L38)

Definition

```lean
def co_datum (Q : X → X → Prop) := ∃ e o D M, co_test Q e o D M
```

### [co_marked](ReturnCoDatum.lean#L42)

Theorem

```lean
theorem co_marked : co_test Q e o D M ↔ er_test Q e o D M
```

### [co_exact](ReturnCoDatum.lean#L45)

Theorem

```lean
theorem co_exact : co_datum Q ↔ er_datum Q
```

### [co_projective](ReturnCoDatum.lean#L49)

Theorem

```lean
theorem co_projective : co_datum Q ↔ pj_datum Q
```

### [co_solution](ReturnCoDatum.lean#L51)

Theorem

```lean
theorem co_solution : co_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

### [co_equation](ReturnCoDatum.lean#L54)

Theorem

```lean
theorem co_equation :
    rf_solution Q e K L ↔ (∃ o D M, co_test Q e o D M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [co_respond](ReturnCoDatum.lean#L60)

Theorem

```lean
theorem co_respond (h : co_test Q e o D M) :
    rf_solution Q e (Dual Q e true) (Dual Q e false)
```

### [co_invert](ReturnCoDatum.lean#L64)

Theorem

```lean
theorem co_invert (h : rf_solution Q e K L) : ∃ o D M, co_test Q e o D M
```

### [co_unique](ReturnCoDatum.lean#L67)

Theorem

```lean
theorem co_unique (p : co_test Q e o D M) (q : co_test Q a b H J) :
    o=b ∧ (∃ T, Bridge Q Q T ∧ T e a) ∧
    ∀ x y z, D x y → H x z → SameRow Q y z
```

## ReturnCoRecord

### [co_exact_product](ReturnCoRecord.lean#L36)

Theorem

```lean
theorem co_exact_product (p : sc_pair Q H J) (d : Bridge Q Q D)
    (n : rs_natural Q D H) (a : Chain (Chain D H) (Chain D H) x y)
    (b : Chain (Chain D D) (Chain H H) x z) : SameRow Q y z
```

### [co_universal](ReturnCoRecord.lean#L50)

Theorem

```lean
theorem co_universal (g : co_process Q e o G) (d : Bridge Q Q D)
    (s : co_trials Q e o D) (p : sc_pair Q H J)
    (a : Chain (Chain D H) (Chain D H) x y)
    (b : Chain (Chain D D) (Chain H H) x z) :
    ∀ k, Q y k ↔ Q z k
```

### [co_two_pairs](ReturnCoRecord.lean#L58)

Theorem

```lean
theorem co_two_pairs (g : co_process Q e o G) (d : sc_pair Q D T) (p : sc_pair Q H J)
    (a : Chain (Chain D H) (Chain D H) x y)
    (b : Chain (Chain D D) (Chain H H) x z) : SameRow Q y z
```

### [co_record](ReturnCoRecord.lean#L74)

Theorem

```lean
theorem co_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∃ o D M, co_test Q e o D M ∧ Equivalent (ProbeHit Q D) (Links K) ∧
        tr_step (ProbeHit Q D) e o M ∧ sc_read (ProbeHit Q D) e o (fun H => Chain H H) ∧
        ∀ x i, ∃ j y t, (j=i+1 ∨ j=i+2) ∧ gr_path M x j y ∧ Radial (ProbeHit Q D) e t ∧
          ProbeHit Q D y t ∧ ∀ z, gr_past (ProbeHit Q D) M x i z → ¬ ProbeHit Q D z t) ∧
      (∃ a D M, co_test (Links K) e a D M) ∧ (∃ b D M, co_test (Links L) e b D M) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), co_datum R ↔ pj_datum R) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
        rf_solution R E A B ↔ (∃ O D M, co_test R E O D M) ∧
          Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (M : Y → Y → Prop),
        co_process R E O M ↔ er_process R E O M) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnCoTarget

### [co_target](ReturnCoTarget.lean#L37)

Definition

```lean
def co_target (Q : X → X → Prop) (e o a : X) :=
  a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ ∀ z, S z → Q z k → z=a
```

### [co_target_iff](ReturnCoTarget.lean#L41)

Theorem

```lean
theorem co_target_iff (st : Start Q e f o) (ra : Radial Q e a) :
    co_target Q e o a ↔ ∃ t, Times Q e f t t a
```

### [co_negative](ReturnCoTarget.lean#L73)

Theorem

```lean
theorem co_negative (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    co_target (Links K) e o a ↔ ordered_cycle K
```

### [co_balance](ReturnCoTarget.lean#L82)

Theorem

```lean
theorem co_balance (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    (∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

## ReturnCoThermal

### [co_closure](ReturnCoThermal.lean#L35)

Theorem

```lean
theorem co_closure (r : ReturnsAt K e f o) :
    (∃ M, co_process (Links K) e o M) ↔ cl_full K
```

### [co_at_ceiling](ReturnCoThermal.lean#L42)

Theorem

```lean
theorem co_at_ceiling (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    (∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

### [co_thermal](ReturnCoThermal.lean#L51)

Theorem

```lean
theorem co_thermal (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    (∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w
```

### [co_phase](ReturnCoThermal.lean#L59)

Theorem

```lean
theorem co_phase (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o)
    (h : co_target (Links K) e o a) :
    ∃ i, AxialPhase (Links K) e f o i
```

### [co_balance_record](ReturnCoThermal.lean#L65)

Theorem

```lean
theorem co_balance_record (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) (n : Nat) :
    fold_record K n (
      ((∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
        ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ((∃ M, co_process (Links K) e o M) ↔ cl_full K) ∧
      (co_target (Links K) e o a → ∃ i, AxialPhase (Links K) e f o i))
```

## ReturnCoExamples

### [co_real_gap](ReturnCoExamples.lean#L37)

Theorem

```lean
theorem co_real_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a : X) (M : X → X → Prop),
      ReturnsAt K e f o ∧ Plus (Links K) e f e a o ∧
      ex_shift (Links K) e o M ∧ er_fresh (Links K) e M ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ D H J, sc_pair (Links K) D D → sc_pair (Links K) H J → co_overlap (Links K) D H) ∧
      ¬ co_target (Links K) e o a ∧ ¬ ∃ M, co_process (Links K) e o M
```

### [co_skew_gap](ReturnCoExamples.lean#L58)

Theorem

```lean
theorem co_skew_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a i : X) (M : X → X → Prop),
      ReturnsAt K e f o ∧ Plus (Links K) e f e a o ∧
      ex_shift (Links K) e o M ∧ er_fresh (Links K) e M ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ D H J, sc_pair (Links K) D D → sc_pair (Links K) H J → co_overlap (Links K) D H) ∧
      co_target (Links K) e o a ∧ AxialPhase (Links K) e f o i ∧
      (∀ n m, Temperature.Decays K e f n m ↔ m < n) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w) ∧
      ¬ ∃ M, co_process (Links K) e o M
```

### [co_missing](ReturnCoExamples.lean#L82)

Theorem

```lean
theorem co_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      co_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o)
```

### [co_examples](ReturnCoExamples.lean#L89)

Theorem

```lean
theorem co_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      co_datum (Links K) ∧ co_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b
```
