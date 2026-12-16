# Local declarations

The 100 named theorems and 20 definitions in the new modules are listed here. The [additional proof](extra.tsv) from the earlier project is also included in the graph. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## ReturnBareAxis

### [wa_square](ReturnBareAxis.lean#L36)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [wa_axis](ReturnBareAxis.lean#L39)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [wa_saturate](ReturnBareAxis.lean#L43)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, From local repetitions to all paired readings, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q H J : X → X → Prop},
  pmv_pair
      Q H J →
    pmv_pair
      Q
      (State.Chain
        H (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q))
      J
```

### [wa_square_of](ReturnBareAxis.lean#L58)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e a i x u v : X} {D H J : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    pmv_pair
        Q H J →
      H e i →
        H i a →
          Q i x →
            D e u →
              D x v →
                State.Chain
                    H Q u v →
                  wa_square
                    Q e a D
                    (State.Chain
                      H (Concise.NativeIncidenceDiagram.LocalBook.SameRow Q))
```

### [wa_forward](ReturnBareAxis.lean#L70)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  State.DistinctAxis
      Q e →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      wt_axis
          Q e o D →
        wa_axis
          Q e o D
```

### [wa_backward](ReturnBareAxis.lean#L79)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {D : X → X → Prop},
  Q e k →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      wa_axis
          Q e o D →
        wt_axis
          Q e o D
```

### [wa_stage](ReturnBareAxis.lean#L90)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        wa_axis
            Q e o D →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ws_step
                    Q e f M →
                  cpx_base
                    Q e o M
```

## ReturnBareCycle

### [ls_cycle](ReturnBareCycle.lean#L38)

Def · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → Prop
```

### [ls_orders](ReturnBareCycle.lean#L42)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M A B P T : X → X → Prop},
  cpx_base
      Q e o M →
    ls_cycle
        Q e o →
      sc_pair
          Q A B →
        sc_pair
            Q P T →
          rs_natural
            Q A P
```

### [ls_every](ReturnBareCycle.lean#L52)

Theorem · From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o x y u v : X} {M A B : X → X → Prop},
  cpx_base
      Q e o M →
    ls_cycle
        Q e o →
      pmv_pair
          Q A B →
        A x u →
          B y v →
            ent_same
              Q x y u v
```

### [ls_repeat_of_orders](ReturnBareCycle.lean#L62)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    (∀ (A B P T : X → X → Prop),
        sc_pair
            Q A B →
          sc_pair
              Q P T →
            rs_natural
              Q A P) →
      pmv_pair
          Q H J →
        H e i →
          ls_repeat
            Q e o i H
```

### [ls_repeat_all](ReturnBareCycle.lean#L74)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    ls_cycle
        Q e o →
      pmv_pair
          Q H J →
        H e i →
          ls_repeat
            Q e o i H
```

### [ls_repeat_of_datum](ReturnBareCycle.lean#L78)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    Concise.ContactInput.datum Q →
      pmv_pair
          Q H J →
        H e i →
          ls_repeat
            Q e o i H
```

### [ls_cycle_iff](ReturnBareCycle.lean#L85)

Theorem · Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    (ls_cycle
        Q e o ↔
      Concise.ContactInput.datum Q)
```

## ReturnBareDifference

### [ls_laws](ReturnBareDifference.lean#L36)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    State.SumLaws
      Q o
```

### [ls_add_radial](ReturnBareDifference.lean#L39)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e b →
      ls_add
          Q e o M a b z →
        Concise.NativeIncidencePlane.Radial Q e z
```

### [ls_sum](ReturnBareDifference.lean#L45)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e b →
        ∃ z,
          Concise.NativeIncidencePlane.Radial Q e z ∧
            ls_add
                Q e o M a b z ∧
              ∀ (t : X),
                ls_add
                    Q e o M a b t →
                  t = z
```

### [ls_neg](ReturnBareDifference.lean#L63)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e b →
      ∃ i,
        Concise.NativeIncidencePlane.Radial Q e i ∧
          mg_opposite
              Q b i ∧
            ls_add
                Q e o M b i o ∧
              ls_add
                  Q e o M i b o ∧
                ∀ (j : X),
                  mg_opposite
                      Q b j →
                    j = i
```

### [ls_sub](ReturnBareDifference.lean#L76)

Def · Motion definitions for scalar operations, Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → X → X → X → Prop
```

### [ls_difference](ReturnBareDifference.lean#L80)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e b →
        ∃ z,
          Concise.NativeIncidencePlane.Radial Q e z ∧
            ls_sub
                Q e o M a b z ∧
              ls_add
                  Q e o M z b a ∧
                (∀ (t : X),
                    ls_sub
                        Q e o M a b t →
                      t = z) ∧
                  ∀ (t : X),
                    Concise.NativeIncidencePlane.Radial Q e t →
                      ls_add
                          Q e o M t b a →
                        t = z
```

## ReturnBareExchange

### [ws_motion_reverse](ReturnBareExchange.lean#L42)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {M G : X → X → Prop},
  cpx_base
      Q e o M →
    M k o →
      pmv_pair
          Q G G →
        G e k → G k e
```

### [ws_motion_square](ReturnBareExchange.lean#L56)

Theorem · Calibration by four applications of one motion, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k x y z : X} {M G J : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q G J →
      G e k → G k e → G x y → G y z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z x
```

### [ws_exchange_iff](ReturnBareExchange.lean#L69)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ((∃ k G J,
        M k o ∧
          pmv_pair
              Q G J ∧
            G e k ∧ G k e) ↔
      ws_motion
        Q e o M)
```

## ReturnBareGrid

### [ls_grid](ReturnBareGrid.lean#L39)

Def · Separating and combining the local conditions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [ls_axis](ReturnBareGrid.lean#L46)

Theorem · Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  ls_grid
      Q e o M D →
    wa_axis
      Q e o D
```

### [ls_tests](ReturnBareGrid.lean#L53)

Theorem · Separating and combining the local conditions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  ls_grid
      Q e o M D →
    ls_cycle
      Q e o
```

### [ls_recur](ReturnBareGrid.lean#L59)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  cpx_base
      Q e o M →
    ls_grid
        Q e o M D →
      rg_recur
        Q M
```

### [ls_grid_of](ReturnBareGrid.lean#L66)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  sgl_frame
      Q e o M →
    Concise.ContactInput.datum Q →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
        sgl_row
            Q e D →
          ls_grid
            Q e o M D
```

### [ls_step](ReturnBareGrid.lean#L77)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      ws_step
          Q e f M →
        sgl_step
          Q e f M
```

## ReturnBareIncrement

### [ls_increment](ReturnBareIncrement.lean#L38)

Def · Motion definitions for scalar operations, Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → X → X → Prop
```

### [ls_no_loop](ReturnBareIncrement.lean#L42)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine Q e f o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor Q e → ¬Q e e
```

### [ls_increment_normal](ReturnBareIncrement.lean#L51)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M N A : X → X → Prop},
  ls_marked
      Q e o f M D →
    A = Eq ∧ N = M ∨
        Q e e ∧
          A =
              po_neg
                Q o ∧
            N =
              State.Chain
                (po_neg
                  Q o)
                M →
      uc_base
          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q A) e o N →
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (ls_increment
            Q e M)
          N
```

### [ls_increment_iff](ReturnBareIncrement.lean#L72)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x y : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e y →
      (ls_increment
          Q e M x y ↔
        Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q e x y)
```

## ReturnBareInput

### [squares](ReturnBareInput.lean#L8)

Def · New standalone input, Equivalence at fixed marks and fixed motions, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → Prop
```

## ReturnBareInverse

### [ls_inv_live](ReturnBareInverse.lean#L36)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ls_inverse
        Q e a b →
      Concise.NativeIncidencePlane.Radial Q e a ∧ a ≠ o ∧ Concise.NativeIncidencePlane.Radial Q e b ∧ b ≠ o
```

### [ls_inv_reverse](ReturnBareInverse.lean#L43)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ls_inverse
        Q e a b →
      ls_inverse
        Q e b a
```

### [ls_inv_iff](ReturnBareInverse.lean#L48)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    (ls_inverse
        Q e a b ↔
      ls_mul
        Q e o a b e)
```

### [ls_inv_unique](ReturnBareInverse.lean#L56)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b c : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ls_inverse
        Q e a b →
      ls_inverse
          Q e a c →
        b = c
```

### [ls_reversals](ReturnBareInverse.lean#L70)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      a ≠ o →
        ∃ H J b c,
          pmv_pair
              Q H J ∧
            H e a ∧
              H b e ∧
                J c e ∧
                  Concise.NativeIncidencePlane.Radial Q e b ∧
                    b ≠ o ∧
                      Concise.NativeIncidencePlane.Radial Q e c ∧
                        c ≠ o ∧
                          ls_inverse
                              Q e a b ∧
                            ls_inverse
                                Q e b a ∧
                              ls_mul
                                  Q e o a b e ∧
                                ls_mul
                                    Q e o b a e ∧
                                  ls_star
                                      Q e o a c ∧
                                    ls_star
                                        Q e o c a ∧
                                      (∀ (z : X),
                                          ls_mul
                                              Q e o a z e →
                                            z = b) ∧
                                        (∀ (z : X),
                                            ls_mul
                                                Q e o z a e →
                                              z = b) ∧
                                          ∀ (z : X),
                                            ls_star
                                                Q e o a z →
                                              z = c
```

## ReturnBareLiteral

### [ls_literal](ReturnBareLiteral.lean#L39)

Theorem · Equivalence at fixed marks and fixed motions, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q ↔
    ∃ e o M f D,
      ls_marked
        Q e o f M D
```

### [ls_equivalent](ReturnBareLiteral.lean#L57)

Theorem · Equivalence at fixed marks and fixed motions, Both polarities, solutions and recording, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.squares Q ↔ Concise.ContactInput.datum Q
```

### [ls_solution](ReturnBareLiteral.lean#L61)

Theorem · Both polarities, solutions and recording

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q ↔
    ∃ e K L,
      rf_solution
        Q e K L
```

### [ls_strength](ReturnBareLiteral.lean#L65)

Theorem · Both polarities, solutions and recording, Concrete existence and recording of the local input

```lean
∀ {X : Type} {Q : X → X → Prop} {Z : Prop},
  (∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L Z)) ↔
    Concise.ContactInput.squares Q ∧ Z
```

### [ls_register](ReturnBareLiteral.lean#L70)

Theorem · Both polarities, solutions and recording, Concrete existence and recording of the local input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q ↔
    ∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L (Concise.ContactInput.squares Q))
```

### [ls_duality](ReturnBareLiteral.lean#L78)

Theorem · Both polarities, solutions and recording

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q →
    Concise.ContactInput.squares
        (mg_other
          Q) ∧
      ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent Q
            (mg_other
              Q) ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
            (mg_other
              (mg_other
                Q))
            Q ∧
          (∀ (D : X → X → Prop),
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
                  (mg_other
                    Q)
                  (mg_other
                    Q)
                  D ↔
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D) ∧
            (∀ (e : X) (K L : X → X → X → Prop),
                rf_solution
                    Q e K L ↔
                  rf_solution
                    (mg_other
                      Q)
                    e K L) ∧
              ∃ e K L,
                rf_solution
                    Q e K L ∧
                  ∀ (R : X → X → Prop),
                    rf_solution
                        R e K L ↔
                      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R Q ∨
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R
                          (mg_other
                            Q)
```

## ReturnBareMarked

### [ls_marked](ReturnBareMarked.lean#L38)

Def · Separating and combining the local conditions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [ls_base](ReturnBareMarked.lean#L42)

Theorem · Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    cpx_base
      Q e o M
```

### [ls_universal](ReturnBareMarked.lean#L48)

Theorem · Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    (∀ (x y u v : X),
        D x u →
          D y v →
            ent_same
              Q x y u v) ∧
      ∀ (A B : X → X → Prop),
        pmv_pair
            Q A B →
          ∀ (x y u v : X),
            A x u →
              B y v →
                ent_same
                  Q x y u v
```

### [ls_fixed](ReturnBareMarked.lean#L58)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D ↔
    (∀ (x y : X), Q x y → Q y x) ∧
      pmx_map
          Q M ∧
        M o e ∧
          sgl_axis
              Q e o ∧
            sx_quiet
                Q e f ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D f e ∧
                  sgl_row
                      Q e D ∧
                    sgl_step
                        Q e f M ∧
                      ∀ (A : X → X → Prop),
                        pmv_pair
                            Q A A →
                          sgl_row
                            Q e A
```

### [ls_frame](ReturnBareMarked.lean#L74)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∃ f D,
      ls_marked
        Q e o f M D) ↔
    sgl_frame
        Q e o M ∧
      ∀ (A : X → X → Prop),
        pmv_pair
            Q A A →
          sgl_row
            Q e A
```

### [ls_pointed](ReturnBareMarked.lean#L84)

Theorem · Equivalence at fixed marks and fixed motions, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e : X},
  (∃ o M f D,
      ls_marked
        Q e o f M D) ↔
    ∃ K L,
      rf_solution
        Q e K L
```

### [ls_input](ReturnBareMarked.lean#L88)

Theorem · Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop},
  (∃ e o M f D,
      ls_marked
        Q e o f M D) ↔
    Concise.ContactInput.datum Q
```

### [ls_back](ReturnBareMarked.lean#L93)

Theorem · Equivalence at fixed marks and fixed motions

```lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∃ o M f D,
      ls_marked
        Q e o f M D
```

## ReturnBareModels

### [ls_exists](ReturnBareModels.lean#L39)

Theorem · Concrete existence and recording of the local input

```lean
∃ X Q,
  Concise.ContactInput.squares Q ∧
    ∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L (Concise.ContactInput.squares Q))
```

### [ls_failure](ReturnBareModels.lean#L49)

Theorem · Growing model without the last repetition test

```lean
∃ X Q e o f M D,
  ls_partial
      Q e o f M D ∧
    ¬ls_cycle
          Q e o ∧
      ¬Concise.ContactInput.squares Q ∧
        (∀ (a : X) (K L : X → X → X → Prop),
            ¬rf_solution
                Q a K L) ∧
          ∃ x y S,
            x 0 = o ∧
              (∀ (n : Nat), M (x n) (x (n + 1))) ∧
                (∀ (j n : Nat), x j = x n → j = n) ∧
                  (∀ (j n : Nat), y j = y n → j = n) ∧
                    (∀ (j n : Nat), x j ≠ y n) ∧
                      (∀ (j n : Nat), Q (x j) (y n) ↔ j = n + 1) ∧
                        (∀ (n : Nat) (z : X), S n z ↔ ∃ j, j ≤ n ∧ (z = x j ∨ z = y j)) ∧
                          ∀ (n : Nat),
                            (∀ (z : X), S n z → S (n + 1) z) ∧
                              (∀ (z : X), S (n + 1) z ∧ ¬S n z ↔ z = x (n + 1) ∨ z = y (n + 1)) ∧
                                (∀ (v w : X),
                                    S n v →
                                      S n w → (S (n + 1) v ∧ S (n + 1) w ∧ Q v w ↔ S n v ∧ S n w ∧ Q v w)) ∧
                                  ¬S n (x (n + 1)) ∧ S n (y n) ∧ Q (x (n + 1)) (y n)
```

## ReturnBareMotion

### [ws_motion](ReturnBareMotion.lean#L40)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [ws_motion_at](ReturnBareMotion.lean#L43)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    M k o →
      (ent_same
          Q e e k k ↔
        ∃ G,
          pmv_pair
              Q G G ∧
            G e k)
```

### [ws_motion_iff](ReturnBareMotion.lean#L53)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (ws_motion
        Q e o M ↔
      rg_recur
        Q M)
```

### [ws_motion_all](ReturnBareMotion.lean#L65)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (ws_motion
        Q e o M ↔
      ∀ (k : X),
        M k o →
          ∃ G,
            pmv_pair
                Q G G ∧
              G e k)
```

## ReturnBareOrder

### [ls_faithful](ReturnBareOrder.lean#L37)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i j x u v : X} {M H J P T : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q H J →
      sc_pair
          Q P T →
        H e i →
          P e j →
            Concise.NativeIncidenceDiagram.LocalBook.SameRow Q i j →
              H x u → P x v → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q u v
```

### [ls_image](ReturnBareOrder.lean#L49)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o b : X} {M P T : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q P T →
      P e b → Concise.NativeIncidencePlane.Radial Q e b ∧ b ≠ o
```

### [ls_repeat](ReturnBareOrder.lean#L57)

Def · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → Prop
```

### [ls_commute](ReturnBareOrder.lean#L61)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i : X} {M H J P T : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q H J →
      H e i →
        ls_repeat
            Q e o i H →
          sc_pair
              Q P T →
            rs_natural
              Q H P
```

### [ls_twice](ReturnBareOrder.lean#L74)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q H J P T : X → X → Prop},
  sc_pair
      Q H J →
    sc_pair
        Q P T →
      rs_natural
          Q H P →
        rs_natural
          Q
          (State.Chain
            H H)
          P
```

### [ls_promote](ReturnBareOrder.lean#L86)

Theorem · Separating and combining the local conditions, From local repetitions to all paired readings, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a i : X} {M A B H J P T : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q H J →
      H e i →
        H i a →
          ls_repeat
              Q e o i H →
            sc_pair
                Q A B →
              A e a →
                sc_pair
                    Q P T →
                  rs_natural
                    Q A P
```

## ReturnBarePartial

### [ls_partial](ReturnBarePartial.lean#L37)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [ls_forget](ReturnBarePartial.lean#L45)

Theorem · Separating and combining the local conditions

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ls_partial
      Q e o f M D
```

### [ls_partial_of](ReturnBarePartial.lean#L53)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ∃ f D,
      ls_partial
        Q e o f M D
```

### [ls_partial_frame](ReturnBarePartial.lean#L65)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_partial
      Q e o f M D →
    sgl_frame
      Q e o M
```

### [ls_partial_iff](ReturnBarePartial.lean#L79)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  (∃ f D,
      ls_partial
        Q e o f M D) ↔
    sgl_frame
      Q e o M
```

### [ls_joint](ReturnBarePartial.lean#L84)

Theorem · Separating and combining the local conditions

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D ↔
    ls_partial
        Q e o f M D ∧
      ls_cycle
        Q e o
```

## ReturnBarePeriod

### [ls_incoming](ReturnBarePeriod.lean#L39)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    M k o → Concise.NativeIncidencePlane.Radial Q e k ∧ k ≠ o
```

### [ls_reverse](ReturnBarePeriod.lean#L49)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    rg_recur
        Q M →
      M k o →
        pmv_pair
            Q H J →
          H e k → H k e
```

### [ls_period_iff](ReturnBarePeriod.lean#L62)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i k : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    M k o →
      pmv_pair
          Q H J →
        H e i →
          H i k →
            (rg_recur
                Q M ↔
              State.Chain
                H H k e)
```

### [ls_period_all](ReturnBarePeriod.lean#L69)

Theorem · Calibration by four applications of one motion, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i k x y z u v : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q H J →
      H e i →
        H i k →
          State.Chain
              H H k e →
            H x y → H y u → H u v → H v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z x
```

### [ls_period_rows](ReturnBarePeriod.lean#L76)

Theorem · Calibration by four applications of one motion

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i k : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    M k o →
      pmv_pair
          Q H J →
        H e i →
          H i k →
            (rg_recur
                Q M ↔
              ∀ (x y u v z : X),
                H x y → H y u → H u v → H v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z x)
```

## ReturnBareProduct

### [ls_mul](ReturnBareProduct.lean#L37)

Def · Motion definitions for scalar operations, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → X → Prop
```

### [ls_inverse](ReturnBareProduct.lean#L41)

Def · Motion definitions for scalar operations, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
{X : Type} → (X → X → Prop) → X → X → X → Prop
```

### [ls_star](ReturnBareProduct.lean#L45)

Def · Motion definitions for scalar operations, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
{X : Type} → (X → X → Prop) → X → X → X → X → Prop
```

### [ls_ok](ReturnBareProduct.lean#L48)

Theorem · Arithmetic and its interpretation on a chart, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ent_datum
      Q
```

### [ls_mul_iff](ReturnBareProduct.lean#L51)

Theorem · Arithmetic and its interpretation on a chart, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e x →
        (ls_mul
            Q e o a x y ↔
          ent_mul
            (ent_kernel
              Q e)
            e a x y)
```

### [ls_star_iff](ReturnBareProduct.lean#L68)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      (ls_star
          Q e o a b ↔
        ent_kernel
          Q e a e b)
```

### [ls_product](ReturnBareProduct.lean#L84)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e x →
        ∃ y,
          Concise.NativeIncidencePlane.Radial Q e y ∧
            ls_mul
                Q e o a x y ∧
              ∀ (z : X),
                ls_mul
                    Q e o a x z →
                  z = y
```

### [ls_mul_unique](ReturnBareProduct.lean#L89)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y z : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e x →
        ls_mul
            Q e o a x y →
          ls_mul
              Q e o a x z →
            y = z
```

### [ls_star_unique](ReturnBareProduct.lean#L93)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      ls_star
          Q e o a x →
        ls_star
            Q e o a y →
          x = y
```

### [ls_star_reverse](ReturnBareProduct.lean#L97)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ls_star
        Q e o a b →
      ls_star
        Q e o b a
```

## ReturnBareRecovery

### [ls_quarter](ReturnBareRecovery.lean#L39)

Theorem · Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ∃ H i n j,
      pmv_pair
          Q H H ∧
        H e i ∧
          H i n ∧
            H n j ∧
              H j e ∧
                e ≠ n ∧
                  i ≠ j ∧
                    D f e ∧
                      (∃ u v, D e u ∧ D i v ∧ H u v) ∧
                        ls_star
                            Q e o e e ∧
                          ls_star
                              Q e o i j ∧
                            mg_opposite
                                Q i j ∧
                              ls_inverse
                                  Q e i j ∧
                                ls_mul
                                    Q e o i i n ∧
                                  mg_opposite
                                      Q e n ∧
                                    (∀ {x y z : X},
                                        H x y →
                                          H y z →
                                            mg_opposite
                                              Q x z) ∧
                                      (∀ (x y u v : X),
                                          H x u →
                                            H y v →
                                              ent_same
                                                Q x y u v) ∧
                                        ∀ (x y u v z : X),
                                          H x y →
                                            H y u →
                                              H u v →
                                                H v z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z x
```

### [ls_recovery](ReturnBareRecovery.lean#L69)

Theorem · Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q →
    ∃ e o f M D K L,
      ls_marked
          Q e o f M D ∧
        rf_solution
            Q e K L ∧
          rf_solution
              (mg_other
                Q)
              e K L ∧
            (∀ (R : X → X → Prop),
                rf_solution
                    R e K L ↔
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R Q ∨
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent R
                      (mg_other
                        Q)) ∧
              (∀ (a b : X),
                  Concise.NativeIncidencePlane.Radial Q e a →
                    Concise.NativeIncidencePlane.Radial Q e b →
                      (∃ z,
                          Concise.NativeIncidencePlane.Radial Q e z ∧
                            ls_add
                                Q e o M a b z ∧
                              ∀ (t : X),
                                ls_add
                                    Q e o M a b t →
                                  t = z) ∧
                        (∃ z,
                            Concise.NativeIncidencePlane.Radial Q e z ∧
                              ls_mul
                                  Q e o a b z ∧
                                ∀ (t : X),
                                  ls_mul
                                      Q e o a b t →
                                    t = z) ∧
                          ∃ z,
                            Concise.NativeIncidencePlane.Radial Q e z ∧
                              ls_sub
                                  Q e o M a b z ∧
                                ls_add
                                    Q e o M z b a ∧
                                  ∀ (t : X),
                                    ls_sub
                                        Q e o M a b t →
                                      t = z) ∧
                (∀ (a : X),
                    Concise.NativeIncidencePlane.Radial Q e a →
                      a ≠ o →
                        ∃ b,
                          ls_inverse
                              Q e a b ∧
                            ls_mul
                                Q e o a b e ∧
                              ls_mul
                                  Q e o b a e ∧
                                (∀ (z : X),
                                    ls_mul
                                        Q e o a z e →
                                      z = b) ∧
                                  ∀ (z : X),
                                    ls_mul
                                        Q e o z a e →
                                      z = b) ∧
                  ∃ H i n j,
                    pmv_pair
                        Q H H ∧
                      H e i ∧
                        H i n ∧
                          H n j ∧
                            H j e ∧
                              e ≠ n ∧
                                i ≠ j ∧
                                  ls_star
                                      Q e o e e ∧
                                    ls_star
                                        Q e o i j ∧
                                      mg_opposite
                                          Q i j ∧
                                        ls_inverse
                                            Q e i j ∧
                                          (∀ {x y z : X},
                                              H x y →
                                                H y z →
                                                  mg_opposite
                                                    Q x z) ∧
                                            ∀ (x y u v : X),
                                              H x u →
                                                H y v →
                                                  ent_same
                                                    Q x y u v
```

## ReturnBareRotation

### [ls_half_turn](ReturnBareRotation.lean#L38)

Theorem · Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i : X} {D M H J : X → X → Prop},
  ls_marked
      Q e o f M D →
    mg_opposite
        Q e a →
      pmv_pair
          Q H J →
        H e i →
          H i a →
            pmv_pair
                Q H H ∧
              (∀ {x y z : X}, H x y → J x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
                (∀ {x y z : X},
                    H x y →
                      H y z →
                        mg_opposite
                          Q x z) ∧
                  ∃ j,
                    i ≠ j ∧
                      H a j ∧
                        H j e ∧
                          J j e ∧
                            ls_star
                                Q e o i j ∧
                              ls_inverse
                                  Q e i j ∧
                                mg_opposite
                                  Q i j
```

## ReturnBareSkew

### [ls_skew](ReturnBareSkew.lean#L39)

Theorem · Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a i j : X} {D M H J : X → X → Prop},
  ls_marked
      Q e o f M D →
    mg_opposite
        Q e a →
      pmv_pair
          Q H J →
        H e i →
          H i a →
            J j e →
              i ≠ j ∧
                ls_star
                    Q e o i j ∧
                  mg_opposite
                      Q i j ∧
                    ls_mul
                      Q e o i j e
```

### [ls_diagonal](ReturnBareSkew.lean#L79)

Theorem · Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e o j : X} {M H J : X → X → Prop},
  cpx_base
      Q e o M →
    pmv_pair
        Q H J →
      H j e →
        J j e →
          (∀ {x y z : X}, H x y → J x z → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q y z) ∧
            pmv_pair
              Q H H
```

## ReturnBareStep

### [ws_step](ReturnBareStep.lean#L40)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [ws_positive](ReturnBareStep.lean#L48)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [ws_forget](ReturnBareStep.lean#L51)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {M : X → X → Prop},
  sgl_step
      Q e f M →
    ws_step
      Q e f M
```

### [ws_local](ReturnBareStep.lean#L54)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sx_quiet
            Q e f →
          sgl_axis
              Q e o →
            ws_step
                Q e f M →
              pmx_step
                  Q e o M ∧
                (∀ (x : X),
                    Q x e →
                      ∃ a V,
                        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V ∧
                          V x a ∧ Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e a) ∧
                  ∀ (x y u v : X),
                    M x u →
                      M y v →
                        Q x e →
                          Q y e →
                            sx_quiet
                                Q f u →
                              sx_quiet
                                  Q f v →
                                Concise.NativeIncidenceDiagram.LocalBook.SameRow Q x y
```

### [ws_weak](ReturnBareStep.lean#L78)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sgl_axis
            Q e o →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ws_step
                    Q e f M →
                  still_weak
                    Q e o M
```

### [ws_positive_iff](ReturnBareStep.lean#L98)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Calibration by four applications of one motion, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    (ws_positive
        Q e o M ↔
      rg_recur
        Q M)
```

## ReturnBareSum

### [ls_add](ReturnBareSum.lean#L39)

Def · Motion definitions for scalar operations, Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → X → X → X → Prop
```

### [ls_action](ReturnBareSum.lean#L44)

Theorem · Arithmetic and its interpretation on a chart, Skew rotation on the original names, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a x y : X} {D M H J : X → X → Prop},
  ls_marked
      Q e o f M D →
    pmv_pair
        Q H J →
      H e a →
        Concise.NativeIncidencePlane.Radial Q e x →
          (H x y ↔
            ent_mul
              (ent_kernel
                Q e)
              e a x y)
```

### [ls_add_iff](ReturnBareSum.lean#L56)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z : X} {D M N : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent
          (ls_increment
            Q e M)
          N →
        (ls_add
            Q e o M a b z ↔
          ent_add
            (ent_kernel
              Q e)
            e o N a b z)
```

### [ls_chart](ReturnBareSum.lean#L77)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ∃ A Y R F E I O,
      sc_pair
          Q A A ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
            (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q A) R F ∧
          F e E ∧
            F o O ∧
              Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine R E I O ∧
                Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Anchor R E ∧
                  ∀ (a b z : X) (a' b' z' : Y),
                    Concise.NativeIncidencePlane.Radial Q e a →
                      Concise.NativeIncidencePlane.Radial Q e b →
                        Concise.NativeIncidencePlane.Radial Q e z →
                          F a a' →
                            F b b' →
                              F z z' →
                                (ls_mul
                                      Q e o a b z ↔
                                    Concise.NativeIncidencePlane.Times R E I a' b' z') ∧
                                  (ls_add
                                      Q e o M a b z ↔
                                    Concise.NativeIncidencePlane.Plus R E I a' b' z')
```

### [ls_add_intrinsic](ReturnBareSum.lean#L95)

Theorem · Arithmetic and its interpretation on a chart, Local input through simultaneous arithmetic and symmetry

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o a b z : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    Concise.NativeIncidencePlane.Radial Q e a →
      Concise.NativeIncidencePlane.Radial Q e b →
        Concise.NativeIncidencePlane.Radial Q e z →
          (ls_add
              Q e o M a b z ↔
            Concise.NativeIncidenceDiagram.LocalBook.Profile.IntrinsicSum Q a b z)
```

## ReturnBareTurn

### [wt_axis](ReturnBareTurn.lean#L37)

Def · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [wt_forget](ReturnBareTurn.lean#L41)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  wt_axis
      Q e o D →
    sgl_axis
      Q e o
```

### [wt_required](ReturnBareTurn.lean#L47)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  sgl_axis
      Q e o →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      sgl_row
          Q e D →
        wt_axis
          Q e o D
```

### [wt_overlap](ReturnBareTurn.lean#L58)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sgl_axis
            Q e o →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ws_step
                    Q e f M →
                  (∀ (a : X),
                      Concise.NativeIncidencePlane.Radial Q e a →
                        a = o ∨
                          ∃ H J,
                            pmv_pair
                                Q H J ∧
                              ent_survives
                                  Q D H ∧
                                State.Chain
                                  H H e a) →
                    cpx_base
                      Q e o M
```

### [wt_stage](ReturnBareTurn.lean#L91)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        wt_axis
            Q e o D →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ws_step
                    Q e f M →
                  cpx_base
                    Q e o M
```

## ReturnBareTurnForward

### [wt_relay](ReturnBareTurnForward.lean#L38)

Def · Forward tests on the transverse motions

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [wt_relay_of](ReturnBareTurnForward.lean#L45)

Theorem · Forward tests on the transverse motions

```lean
∀ {X : Type} {Q : X → X → Prop} {x y : X} {D : X → X → Prop},
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    D x y →
      wt_relay
        Q D
```

### [wt_bridge](ReturnBareTurnForward.lean#L49)

Theorem · Forward tests on the transverse motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {V : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    sgl_axis
        Q e o →
      (¬∀ (y : X), Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e y) →
        wt_relay
            Q V →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q V
```

### [wt_step](ReturnBareTurnForward.lean#L67)

Def · Forward tests on the transverse motions

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [wt_forward_iff](ReturnBareTurnForward.lean#L73)

Theorem · Forward tests on the transverse motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sgl_axis
            Q e o →
          sx_quiet
              Q e f →
            (pmv_turn
                  Q D f e ∧
                wt_step
                  Q e f M ↔
              Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                D f e ∧
                  ws_step
                    Q e f M)
```

### [wt_forward_return](ReturnBareTurnForward.lean#L97)

Theorem · Forward tests on the transverse motions

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        wt_axis
            Q e o D →
          sx_quiet
              Q e f →
            pmv_turn
                Q D f e →
              wt_step
                  Q e f M →
                cpx_base
                    Q e o M ∧
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
                    ∀ (x y u v : X),
                      D x u →
                        D y v →
                          ent_same
                            Q x y u v
```

## ReturnBareTurnFull

### [wt_every](ReturnBareTurnFull.lean#L39)

Theorem · Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sgl_axis
            Q e o →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ws_step
                    Q e f M →
                  (∀ (a : X),
                      Concise.NativeIncidencePlane.Radial Q e a →
                        a = o ∨
                          ∃ H J,
                            pmv_pair
                                Q H J ∧
                              ent_survives
                                  Q D H ∧
                                State.Chain
                                  H H e a) →
                    ∀ (x y u v : X),
                      D x u →
                        D y v →
                          ent_same
                            Q x y u v
```

### [wt_restore](ReturnBareTurnFull.lean#L75)

Theorem · Forward tests on the transverse motions, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        wt_axis
            Q e o D →
          sx_quiet
              Q e f →
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
              D f e →
                ws_step
                    Q e f M →
                  ∀ (x y u v : X),
                    D x u →
                      D y v →
                        ent_same
                          Q x y u v
```

## ReturnBareWitness

### [wa_row](ReturnBareWitness.lean#L35)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e a i x : X} {H J : X → X → Prop},
  pmv_pair
      Q H J →
    H e i →
      H i a →
        Q i x →
          ∃ y,
            J x y ∧
              Q a y ∧
                ∀ (z : X),
                  Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z →
                    Q z y → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z a
```

### [wa_positive](ReturnBareWitness.lean#L44)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Global return under the given turn and all pairs, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e a i x : X} {H J : X → X → Prop},
  State.DistinctAxis
      Q e →
    Concise.NativeIncidencePlane.Radial Q e a →
      pmv_pair
          Q H J →
        H e i →
          H i a →
            Q i x →
              ∃ y,
                J x y ∧
                  ∀ (z : X),
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z → Q z y → z = a
```

### [wa_reach](ReturnBareWitness.lean#L52)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e a x y : X} {H J : X → X → Prop},
  pmv_pair
      Q H J →
    State.Chain
        H Q e x →
      J x y →
        (∀ (z : X),
            Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned Q e z → Q z y → z = a) →
          ∃ i, H e i ∧ H i a ∧ Q i x
```

### [wa_simple](ReturnBareWitness.lean#L63)

Theorem · Supporting result

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X},
  State.DistinctAxis
      Q e →
    Q e k →
      (sgl_axis
          Q e o ↔
        ∀ (a : X),
          Concise.NativeIncidencePlane.Radial Q e a →
            a = o ∨
              ∃ H J,
                pmv_pair
                    Q H J ∧
                  State.Chain
                    H H e a)
```

### [wa_distinct](ReturnBareWitness.lean#L79)

Theorem · Separating and combining the local conditions, Frame after deleting radial repetition, Equivalence at fixed marks and fixed motions, Arithmetic and its interpretation on a chart, Skew rotation on the original names, Both polarities, solutions and recording, Local input through simultaneous arithmetic and symmetry, Concrete existence and recording of the local input, Growing model without the last repetition test

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    State.DistinctAxis
      Q e
```

