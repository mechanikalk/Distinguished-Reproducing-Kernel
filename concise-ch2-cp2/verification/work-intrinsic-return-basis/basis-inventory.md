# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [basis-audit.json](basis-audit.json).

## ReturnBasisWalk

### [rb_layer_row](ReturnBasisWalk.lean#L60)

Theorem

```lean
theorem rb_layer_row (h : sx_layer Q e S) (row : SameRow Q x y) (sx : S x) : S y
```

### [rb_local](ReturnBasisWalk.lean#L46)

Definition

```lean
def rb_local (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨
    ∃ M N U V S z, sc_pair Q M N ∧ sc_pair Q U V ∧ U e b ∧ U a z ∧
      rb_walk Q e b M S a z ∧ S a ∧ ∀ x, S x → Radial Q a x
```

### [rb_orbit](ReturnBasisWalk.lean#L82)

Theorem

```lean
theorem rb_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : rb_local Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [rb_return](ReturnBasisWalk.lean#L92)

Theorem

```lean
theorem rb_return (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : rb_local Q e o) : sx_return Q e
```

### [rb_target](ReturnBasisWalk.lean#L69)

Theorem

```lean
theorem rb_target (ne : ¬ Origin Q e) (h : rb_local Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N, sc_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a
```

### [rb_trace](ReturnBasisWalk.lean#L51)

Theorem

```lean
theorem rb_trace (w : rb_walk Q e b M S a z) :
    ∃ W, sc_run Q e S W ∧ W M e a ∧ W M b z
```

### [rb_walk](ReturnBasisWalk.lean#L38)

Definition

```lean
def rb_walk (Q : X → X → Prop) (e b : X) (M : X → X → Prop)
    (S : X → Prop) (a z : X) :=
  ∀ P : (X → Prop) → X → X → Prop,
    (∀ x y, M e x → M b y → P (sx_quiet Q e) x y) →
    (∀ A x y u v, P A x y → M x u → M y v → P (sx_next Q A) u v) → P S a z
```

## ReturnBasisSquare

### [rb_axis](ReturnBasisSquare.lean#L61)

Theorem

```lean
theorem rb_axis (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : rb_local Q e o) : DistinctAxis Q e
```

### [rb_commute](ReturnBasisSquare.lean#L71)

Theorem

```lean
theorem rb_commute (p : Spine Q e f o) (h : rb_square Q e o) : Abelian Q e f
```

### [rb_roots](ReturnBasisSquare.lean#L85)

Theorem

```lean
theorem rb_roots (p : Spine Q e f o) (h : rb_square Q e o) (ra : Radial Q e a) :
    ∃ t, Times Q e f t t a
```

### [rb_shorten](ReturnBasisSquare.lean#L41)

Theorem

```lean
theorem rb_shorten (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o) (h : rb_local Q e o) :
    rb_square Q e o
```

### [rb_square](ReturnBasisSquare.lean#L36)

Definition

```lean
def rb_square (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨
    ∃ H J U V t v z, sc_pair Q H J ∧ sc_pair Q U V ∧ U e b ∧ U a z ∧
      H e t ∧ H t a ∧ H b v ∧ H v z
```

## ReturnBasisBack

### [rb_local_of](ReturnBasisBack.lean#L36)

Theorem

```lean
theorem rb_local_of (g : ir_base Q e o) (c : sc_cycle Q e o) : rb_local Q e o
```

## ReturnBasisContact

### [rb_address](ReturnBasisContact.lean#L120)

Theorem

```lean
theorem rb_address (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (step : sx_step Q e o) (r : sx_return Q e)
    (hit : ∀ D, sc_turn Q D → ∃ x a, D e x ∧ Radial Q e a ∧ Same Q e x a) :
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

### [rb_address_of](ReturnBasisContact.lean#L131)

Theorem

```lean
theorem rb_address_of (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∀ D, sc_turn Q D → ∃ x a, D e x ∧ Radial Q e a ∧ Same Q e x a
```

### [rb_contact](ReturnBasisContact.lean#L85)

Theorem

```lean
theorem rb_contact (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (hit : ∀ D, sc_turn Q D → ∃ x, D e x ∧ ((∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)) :
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

### [rb_contact_move](ReturnBasisContact.lean#L39)

Theorem

```lean
theorem rb_contact_move (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (xy : M x y) :
    (∃ t, Radial Q e t ∧ Q x t) ↔ ∃ t, Radial Q e t ∧ Q y t
```

### [rb_contact_of_same](ReturnBasisContact.lean#L108)

Theorem

```lean
theorem rb_contact_of_same (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (base : ∃ t, Radial Q e t ∧ Q e t) (ra : Radial Q e a) (same : Same Q e x a) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

### [rb_contact_reverse](ReturnBasisContact.lean#L34)

Theorem

```lean
theorem rb_contact_reverse (h : sc_turn Q D) : sc_turn Q (fun x y => D y x)
```

### [rb_contact_selected](ReturnBasisContact.lean#L54)

Theorem

```lean
theorem rb_contact_selected (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u, D u e ∧ ((∃ t, Radial Q e t ∧ Q u t) ∨ sx_quiet Q e u)) :
    ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x
```

### [rb_reference](ReturnBasisContact.lean#L97)

Theorem

```lean
theorem rb_reference (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o) (r : sx_return Q e) :
    ∃ t, Radial Q e t ∧ Q e t
```

## ReturnBasisShift

### [rb_shift](ReturnBasisShift.lean#L36)

Definition

```lean
def rb_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t
```

### [rb_shift_live](ReturnBasisShift.lean#L40)

Theorem

```lean
theorem rb_shift_live (sym : ∀ x y, Q x y → Q y x) (sh : rb_shift Q e o) :
    ¬ Origin Q e
```

### [rb_shift_meet](ReturnBasisShift.lean#L46)

Theorem

```lean
theorem rb_shift_meet (sym : ∀ x y, Q x y → Q y x)
    (xt : Q x t) (yt : Q y t) : Same Q t x y
```

### [rb_shift_of](ReturnBasisShift.lean#L91)

Theorem

```lean
theorem rb_shift_of (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) : rb_shift Q e o
```

### [rb_shift_row](ReturnBasisShift.lean#L54)

Theorem

```lean
theorem rb_shift_row (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q M)
    (hit : (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t)
    (xy : M x y) : Q x t ↔ Q y t
```

### [rb_shift_step](ReturnBasisShift.lean#L68)

Theorem

```lean
theorem rb_shift_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : rb_shift Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (ax : AxisOrbit (sx_edges Q e o) e o) : sx_step Q e o
```

## ReturnBasisTurn

### [rb_hit](ReturnBasisTurn.lean#L41)

Theorem

```lean
theorem rb_hit (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (yw : M y w) (x : X) : ProbeHit Q M x y ↔ Q x w
```

### [rb_saturate](ReturnBasisTurn.lean#L61)

Theorem

```lean
theorem rb_saturate (sym : ∀ x y, Q x y → Q y x) (g : sc_turn Q D) :
    ∃ T, rb_turn Q T ∧ ∀ x y, D x y → T x y
```

### [rb_turn](ReturnBasisTurn.lean#L36)

Definition

```lean
def rb_turn (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
  (∀ {x y u v}, D x u → D y v → (Q x y ↔ Q u v)) ∧
  ∀ M N, sc_pair Q M N → ∀ y v, D y v → ∃ w t, M y w ∧ M v t ∧ D w t
```

### [rb_turn_edge](ReturnBasisTurn.lean#L54)

Theorem

```lean
theorem rb_turn_edge (sym : ∀ x y, Q x y → Q y x) (g : sc_turn Q D)
    (xu : D x u) (yv : D y v) : Q x y ↔ Q u v
```

### [rb_turn_of](ReturnBasisTurn.lean#L48)

Theorem

```lean
theorem rb_turn_of (sym : ∀ x y, Q x y → Q y x) (g : rb_turn Q D) : sc_turn Q D
```

## ReturnBasisRows

### [rb_rows](ReturnBasisRows.lean#L36)

Theorem

```lean
theorem rb_rows (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (nf : ¬ Origin Q f) (sl : Slide Q f M) (ao : M a o) (oe : M o e) (ae : Q a e)
    (reach : sx_reach Q e f) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
      Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v
```

## ReturnBasisTransfer

### [rb_reach_map](ReturnBasisTransfer.lean#L60)

Theorem

```lean
theorem rb_reach_map (d : Bridge Q R G) (de : G e E) (df : G f F)
    (reach : sx_reach Q e f) : sx_reach R E F
```

### [rb_row_orbit](ReturnBasisTransfer.lean#L69)

Theorem

```lean
theorem rb_row_orbit (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (sep : ∀ x y, SameRow Q x y → x=y)
    (h : rb_square Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [rb_slide_map](ReturnBasisTransfer.lean#L54)

Theorem

```lean
theorem rb_slide_map (d : Bridge Q R G) (df : G f F) (sl : Slide Q f M) :
    Slide R F (ir_push G M)
```

### [rb_square_map](ReturnBasisTransfer.lean#L37)

Theorem

```lean
theorem rb_square_map (d : Bridge Q R G) (de : G e E) (dz : G o O)
    (sep : ∀ x y, SameRow R x y → x=y) (h : rb_square Q e o) : rb_square R E O
```

## ReturnBasisSolve

### [rb_complete](ReturnBasisSolve.lean#L36)

Theorem

```lean
theorem rb_complete (p : Spine Q e f o) (unit : Anchor Q e) (sq : rb_square Q e o) :
    Start Q e f o ∧ rl_round Q e o
```

### [rb_solve](ReturnBasisSolve.lean#L51)

Theorem

```lean
theorem rb_solve (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (step : sx_step Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)
    (test : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (h : rb_local Q e o) : ir_base Q e o ∧ sc_cycle Q e o
```

## ReturnBasisShiftAxis

### [rb_shift_aligned](ReturnBasisShiftAxis.lean#L50)

Theorem

```lean
theorem rb_shift_aligned (ne : ¬ Origin Q e) (notEq : e≠o) (loc : rb_local Q e o)
    (h : Aligned Q e x) : Radial Q e x
```

### [rb_shift_exception](ReturnBasisShiftAxis.lean#L97)

Theorem

```lean
theorem rb_shift_exception (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) :
    Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o
```

### [rb_shift_lost](ReturnBasisShiftAxis.lean#L71)

Theorem

```lean
theorem rb_shift_lost (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) :
    ¬ ∀ a, Radial Q e a → ∃ M N, sc_pair Q M N ∧ M e a
```

### [rb_shift_off](ReturnBasisShiftAxis.lean#L36)

Theorem

```lean
theorem rb_shift_off (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) :
    e≠o ∧ ¬ Q o e ∧ ¬ sx_quiet Q e e
```

### [rb_shift_partner](ReturnBasisShiftAxis.lean#L58)

Theorem

```lean
theorem rb_shift_partner (ne : ¬ Origin Q e) (loc : rb_local Q e o)
    (r : Radial Q e x) : x=o ∨ ∃ M N, sc_pair Q M N ∧ M e x
```

### [rb_shift_quiet](ReturnBasisShiftAxis.lean#L62)

Theorem

```lean
theorem rb_shift_quiet (ne : ¬ Origin Q e) (notEq : e≠o) (loc : rb_local Q e o) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

## ReturnBasisShiftStill

### [rb_shift_back](ReturnBasisShiftStill.lean#L38)

Theorem

```lean
theorem rb_shift_back (p : sc_pair Q M N) :
    sc_pair Q (fun x z => M z x) (fun x z => N z x)
```

### [rb_still](ReturnBasisShiftStill.lean#L35)

Definition

```lean
def rb_still (Q : X → X → Prop) (x : X) :=
  ∀ M N, sc_pair Q M N → ∀ z, M x z → SameRow Q x z
```

### [rb_still_mark](ReturnBasisShiftStill.lean#L44)

Theorem

```lean
theorem rb_still_mark (ne : ¬ Origin Q e) (notEq : e≠o) (loc : rb_local Q e o)
    (ro : Radial Q e o) (lost : ¬ ∃ M N, sc_pair Q M N ∧ M e o) : rb_still Q o
```

### [rb_still_next](ReturnBasisShiftStill.lean#L54)

Theorem

```lean
theorem rb_still_next (sym : ∀ x y, Q x y → Q y x) (fixed : rb_still Q x)
    (xy : Q x y) : rb_still Q y
```

### [rb_still_only](ReturnBasisShiftStill.lean#L63)

Theorem

```lean
theorem rb_still_only (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (fixed : rb_still Q x) : x=o
```

## ReturnBasisShiftOrigin

### [rb_origin](ReturnBasisShiftOrigin.lean#L89)

Theorem

```lean
theorem rb_origin (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) : Origin Q o
```

### [rb_shift_no_loop](ReturnBasisShiftOrigin.lean#L60)

Theorem

```lean
theorem rb_shift_no_loop (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (ro : Radial Q e o) (alone : ∀ u, Q o u → u=o) : ¬ Q o o
```

### [rb_shift_single](ReturnBasisShiftOrigin.lean#L37)

Theorem

```lean
theorem rb_shift_single (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (ro : Radial Q e o) (loop : Q o o) (alone : ∀ u, Q o u → u=o)
    (m : sc_pair Q M N) (ms : M e t) (et : Q e t) (xt : Q x t) : x=e
```

## ReturnBasisConditions

### [rb_at_origin](ReturnBasisConditions.lean#L72)

Theorem

```lean
theorem rb_at_origin (h : rb_constraints Q e o) (zero : Origin Q o) :
    ir_base Q e o ∧ sc_cycle Q e o
```

### [rb_clean](ReturnBasisConditions.lean#L65)

Theorem

```lean
theorem rb_clean (g : ir_base Q e o) (c : sc_cycle Q e o) (x : X) : ¬ Q x x
```

### [rb_conditions](ReturnBasisConditions.lean#L52)

Theorem

```lean
theorem rb_conditions (g : ir_base Q e o) (c : sc_cycle Q e o) :
    rb_constraints Q e o
```

### [rb_constraints](ReturnBasisConditions.lean#L40)

Definition

```lean
def rb_constraints (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧
    ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a
```

### [rb_selected](ReturnBasisConditions.lean#L45)

Theorem

```lean
theorem rb_selected (h : rb_constraints Q e o) :
    ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a
```

## ReturnBasisMotion

### [rb_axis_still](ReturnBasisMotion.lean#L37)

Theorem

```lean
theorem rb_axis_still (ne : ¬ Origin Q e) (loc : rb_local Q e o) (fixed : rb_still Q e)
    (al : Aligned Q e x) : rb_still Q x
```

### [rb_transverse](ReturnBasisMotion.lean#L73)

Theorem

```lean
theorem rb_transverse (h : rb_constraints Q e o)
    (none : ∀ f, sx_quiet Q e f → False) : ∀ x, rb_still Q x
```

### [rb_uniform](ReturnBasisMotion.lean#L60)

Theorem

```lean
theorem rb_uniform (h : rb_constraints Q e o) (fixed : rb_still Q e) :
    ∀ x, rb_still Q x
```

## ReturnBasisFixed

### [rb_exception](ReturnBasisFixed.lean#L36)

Theorem

```lean
theorem rb_exception (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    Radial Q e o ∧ e≠o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o
```

### [rb_unique_still](ReturnBasisFixed.lean#L83)

Theorem

```lean
theorem rb_unique_still (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    ∀ x, rb_still Q x ↔ x=o
```

## ReturnBasisActive

### [rb_apart](ReturnBasisActive.lean#L36)

Theorem

```lean
theorem rb_apart (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x)
    (ee : Q e e) : Origin Q o
```

### [rb_no_loop](ReturnBasisActive.lean#L72)

Theorem

```lean
theorem rb_no_loop (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) (x : X) :
    ¬ Q x x
```

### [rb_previous](ReturnBasisActive.lean#L69)

Theorem

```lean
theorem rb_previous (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    ir_base Q e o ∧ sc_cycle Q e o := rb_at_origin h (rb_zero h moves)

theorem rb_no_loop (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) (x : X) :
    ¬ Q x x
```

### [rb_zero](ReturnBasisActive.lean#L64)

Theorem

```lean
theorem rb_zero (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) : Origin Q o
```

## ReturnBasisDiagonal

### [rb_cover](ReturnBasisDiagonal.lean#L37)

Theorem

```lean
theorem rb_cover (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (loop : Q e e) : ∀ x, ∃ u, Radial Q x u ∧ Q u u
```

### [rb_zero_of_gap](ReturnBasisDiagonal.lean#L51)

Theorem

```lean
theorem rb_zero_of_gap (h : rb_constraints Q e o)
    (gap : ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) : Origin Q o
```

## ReturnBasisNull

### [rb_null_address](ReturnBasisNull.lean#L165)

Theorem

```lean
theorem rb_null_address :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      (∀ x y, Q x y → Q y x) ∧ rb_shift Q e o ∧ rb_local Q e o ∧
      (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y ∧
        ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a) ∧
      sc_shift Q e o ∧ e=o ∧ (∀ x y, Q x y) ∧ (∀ z, ¬ Origin Q z) ∧ ¬ ir_datum Q
```

### [rb_null_aligned](ReturnBasisNull.lean#L81)

Theorem

```lean
theorem rb_null_aligned {x y : RBPt} (h : Aligned rb_null_edge x y) : x=y
```

### [rb_null_contact](ReturnBasisNull.lean#L141)

Theorem

```lean
theorem rb_null_contact :
    let A := rb_null_edge
    let e : RBPt := (false,false)
    (∀ x y, A x y → A y x) ∧ rb_shift A e e ∧ rb_local A e e ∧ sc_cycle A e e ∧
    (∀ x, ∃ y D, sc_turn A D ∧ D x y ∧ Aligned A e y ∧
      ∃ u, D u e ∧ ((∃ a, Radial A e a ∧ A u a) ∨ sx_quiet A e u)) ∧
    (∀ z, ¬ Origin A z) ∧ ¬ ir_datum A
```

### [rb_null_edge](ReturnBasisNull.lean#L38)

Definition

```lean
def rb_null_edge (x y : RBPt) := x.1 = y.1 ∨ x.2 ≠ y.2
```

### [rb_null_hit](ReturnBasisNull.lean#L90)

Theorem

```lean
theorem rb_null_hit {H J : RBPt → RBPt → Prop}
    (m : sc_pair rb_null_edge H J) (x y : RBPt) :
    ProbeHit rb_null_edge H x y ↔ rb_null_edge x y
```

### [rb_null_ne](ReturnBasisNull.lean#L40)

Theorem

```lean
theorem rb_null_ne (b : Bool) : b ≠ !b
```

### [rb_null_parallel](ReturnBasisNull.lean#L130)

Theorem

```lean
theorem rb_null_parallel (Q : X → X → Prop) : Generation.Parallel Q Eq
```

### [rb_null_quiet](ReturnBasisNull.lean#L46)

Theorem

```lean
theorem rb_null_quiet (x y : RBPt) : sx_quiet rb_null_edge x y ↔ y=(!x.1,x.2)
```

### [rb_null_radial](ReturnBasisNull.lean#L43)

Theorem

```lean
theorem rb_null_radial {x y : RBPt} (r : Radial rb_null_edge x y) : x=y
```

### [rb_null_shift](ReturnBasisNull.lean#L136)

Theorem

```lean
theorem rb_null_shift (h : Q e e) : rb_shift Q e e
```

### [rb_null_turn](ReturnBasisNull.lean#L102)

Theorem

```lean
theorem rb_null_turn (x : RBPt) :
    let e : RBPt := (false,false)
    ∃ y D, sc_turn rb_null_edge D ∧ D x y ∧ Aligned rb_null_edge e y ∧
      ∃ u, D u e ∧ ((∃ a, Radial rb_null_edge e a ∧ rb_null_edge u a) ∨ sx_quiet rb_null_edge e u)
```

### [rb_null_two](ReturnBasisNull.lean#L68)

Theorem

```lean
theorem rb_null_two (x y : RBPt) : sx_next rb_null_edge (sx_quiet rb_null_edge x) y ↔ x=y
```

## ReturnBasisCriterion

### [rb_datum](ReturnBasisCriterion.lean#L37)

Definition

```lean
def rb_datum (Q : X → X → Prop) :=
  (¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ∧ ∃ e o, rb_constraints Q e o
```

### [rb_degenerate](ReturnBasisCriterion.lean#L109)

Theorem

```lean
theorem rb_degenerate :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X), rb_constraints Q e o ∧
      e=o ∧ (∀ x, rb_still Q x) ∧ (∀ z, ¬ Origin Q z) ∧ ¬ rb_datum Q
```

### [rb_equiv](ReturnBasisCriterion.lean#L86)

Theorem

```lean
theorem rb_equiv : rb_datum Q ↔ ir_datum Q
```

### [rb_gap](ReturnBasisCriterion.lean#L64)

Theorem

```lean
theorem rb_gap (h : rb_constraints Q e o) :
    ((¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ↔ ¬ ∀ x, rb_still Q x) ∧
    ((¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ↔ ∃ x, ∀ y, Radial Q x y → ¬ Q y y)
```

### [rb_marked](ReturnBasisCriterion.lean#L58)

Theorem

```lean
theorem rb_marked :
    (¬ ∀ x, rb_still Q x) ∧ rb_constraints Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o
```

### [rb_motion](ReturnBasisCriterion.lean#L79)

Theorem

```lean
theorem rb_motion : rb_datum Q ↔ (¬ ∀ x, rb_still Q x) ∧ ∃ e o, rb_constraints Q e o
```

### [rb_moves](ReturnBasisCriterion.lean#L54)

Theorem

```lean
theorem rb_moves (g : ir_base Q e o) (c : sc_cycle Q e o) : ¬ ∀ x, rb_still Q x
```

### [rb_tests](ReturnBasisCriterion.lean#L94)

Theorem

```lean
theorem rb_tests (h : rb_constraints Q e o) :
    ((¬ ∀ x, rb_still Q x) ↔ ¬ Q e e) ∧
    ((¬ ∀ x, rb_still Q x) ↔ Origin Q o) ∧
    ((¬ ∀ x, rb_still Q x) ↔ ∃ M N t, sc_pair Q M N ∧ M e t ∧ Q t e ∧ ¬ Q e e)
```

### [rb_witness](ReturnBasisCriterion.lean#L42)

Theorem

```lean
theorem rb_witness (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ M N t, sc_pair Q M N ∧ M e t ∧ Q t e ∧ ¬ Q e e
```

## ReturnBasisConsequences

### [rb_actions](ReturnBasisConsequences.lean#L50)

Theorem

```lean
theorem rb_actions (h : rb_constraints Q e o)
    (gap : ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) :
    let B := dc_rebuild Q e
    ∃ (Y : Type) (L : Y → Y → Y → Prop) (G : X → Y → Prop) (E F O : Y)
      (r : ReturnsAt L E F O),
      let p := r.spine
      let Z := polar_code_zero p
      Bridge (Links B) (Links L) G ∧ ir_carry G B L ∧
      (∃ d, ordered_products p d) ∧
      (¬ ∀ i j, Projective.star (Links L) E i j → i=j) ∧
      (∀ x, ∃ w, Temperature.Response L E F x 3 2 w) ∧
      (∃ v, (¬ ordered_eq2 v (Z,Z)) ∧
        ¬ ordered_eq3 (ordered_boost p v (Z,v)) (ordered_compact p v (Z,v))) ∧
      ∀ v, ¬ ordered_eq2 v (Z,Z) → ∀ s t skew : Bool,
        let H := cond t (joint_positive p) (joint_negative p)
        let A := joint_generator p s v
        (∀ x y, polar_code_eq (H (A x) y)
          (cond skew (polar_code_neg p (H x (A y))) (H x (A y)))) ↔
          skew = cond s t (!t)
```

### [rb_joint](ReturnBasisConsequences.lean#L36)

Theorem

```lean
theorem rb_joint (h : rb_constraints Q e o) (moves : ¬ ∀ x, rb_still Q x) :
    let A := Dual Q e true
    let B := dc_rebuild Q e
    Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ (∀ x, ¬ Q x x) ∧
    sc_repeat Q e o ∧ (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    dc_two Q e o ∧ dc_chart A e ∧ Agree A B ∧ Equivalent Q (Links B) ∧ ir_table B
```

## ReturnBasisEntry

### [rb_binary](ReturnBasisEntry.lean#L36)

Theorem

```lean
theorem rb_binary :
    rb_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [rb_example](ReturnBasisEntry.lean#L57)

Theorem

```lean
theorem rb_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      let B := dc_rebuild Q e
      rb_datum Q ∧ rb_constraints Q e o ∧ ¬ Thin Q ∧
      (∃ M N t, sc_pair Q M N ∧ M e t ∧ Q t e ∧ ¬ Q e e) ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ dc_two Q e o ∧
      dc_chart A e ∧ Agree A B ∧ Equivalent Q (Links B) ∧ ir_table B ∧ Range.Unique A ∧
      (∀ n, ∃ m z, Growth.Stage A n m ∧ Growth.Seen A (Growth.Stage A (n+1)) m m z ∧
        ¬ Range.Hull A (Growth.Stage A n) z) ∧
      (∀ n, fold_record B n (rb_datum Q ∧ Origin Q o ∧ dc_two Q e o ∧ ir_table B))
```

### [rb_fold](ReturnBasisEntry.lean#L40)

Theorem

```lean
theorem rb_fold (h : rb_constraints Q e o)
    (gap : ¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) (n : Nat) :
    let B := dc_rebuild Q e
    fold_record B n (rb_datum Q ∧ rb_constraints Q e o ∧ (¬ ∀ x, ∃ y, Radial Q x y ∧ Q y y) ∧
      (¬ ∀ x, rb_still Q x) ∧
      Origin Q o ∧ (∀ x, rb_still Q x ↔ x=o) ∧ (∀ x, ¬ Q x x) ∧
      sc_cycle Q e o ∧ sc_repeat Q e o ∧ dc_two Q e o ∧
      Agree (Dual Q e true) B ∧ Equivalent Q (Links B) ∧ ir_table B ∧
      (rb_datum Q ↔ ∃ a, Equivalent Q (Links (dc_rebuild Q a)) ∧ ir_table (dc_rebuild Q a)) ∧
      (∀ m : Nat, ∀ P : Prop, fold_record B m P ↔ P))
```
