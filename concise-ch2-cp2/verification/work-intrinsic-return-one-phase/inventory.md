# Local declarations

The 65 named theorems and 19 definitions and abbreviations in the new modules are listed here. The [additional names](extra.tsv) list earlier proofs newly needed by the graph. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.

## HistoricalEqualityBoundary

### [CrossAux](HistoricalEqualityBoundary.lean#L11)

Def · Logical strength when the entire solution can vary

```lean
Prop
```

### [requires_extensionality](HistoricalEqualityBoundary.lean#L15)

Theorem · Logical strength when the entire solution can vary

```lean
HistoricalEqualityBoundary.CrossAux →
  ∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, (∀ (x : α), f x = g x) → f = g
```

### [iff_strength](HistoricalEqualityBoundary.lean#L22)

Theorem · Supporting result

```lean
(∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, f = g ↔ ∀ (x : α), f x = g x) ↔
  ∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x}, (∀ (x : α), f x = g x) → f = g
```

## ReturnOneGrid

### [op_grid](ReturnOneGrid.lean#L40)

Def · Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [op_project](ReturnOneGrid.lean#L46)

Theorem · Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D P : X → X → Prop},
  op_grid
      Q e o D P →
    op_cycle
      Q e o P
```

### [op_axis](ReturnOneGrid.lean#L54)

Theorem · Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o k : X} {D P : X → X → Prop},
  op_grid
      Q e o D P →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
      Q e k →
        wt_axis
          Q e o D
```

### [op_partial](ReturnOneGrid.lean#L67)

Theorem · Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  (∀ (x y : X), Q x y → Q y x) →
    pmx_map
        Q M →
      M o e →
        sx_quiet
            Q e f →
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
            D f e →
              ws_step
                  Q e f M →
                op_grid
                    Q e o D P →
                  ls_partial
                    Q e o f M D
```

### [op_build](ReturnOneGrid.lean#L83)

Theorem · Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M P : X → X → Prop},
  ls_marked
      Q e o f M D →
    op_phase
        Q e P →
      op_grid
        Q e o D P
```

### [op_fixed](ReturnOneGrid.lean#L94)

Theorem · Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D ↔
    (∀ (x y : X), Q x y → Q y x) ∧
      pmx_map
          Q M ∧
        M o e ∧
          sx_quiet
              Q e f ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D f e ∧
                ws_step
                    Q e f M ∧
                  ∃ P,
                    op_grid
                      Q e o D P
```

## ReturnOneInput

### [phase](ReturnOneInput.lean#L8)

Def · New one-phase statement, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → Prop
```

## ReturnOneLiteral

### [op_observed](ReturnOneLiteral.lean#L37)

Def · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [op_observe](ReturnOneLiteral.lean#L44)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D B : X → X → Prop},
  op_observed
      Q e o f B D ↔
    pt_conditions
      Q e o f B D
```

### [op_literal](ReturnOneLiteral.lean#L62)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q ↔
    ∃ e o M f D,
      op_observed
        Q e o f M D
```

### [op_equivalent](ReturnOneLiteral.lean#L80)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.phase Q ↔ Concise.ContactInput.squares Q
```

### [op_prior](ReturnOneLiteral.lean#L86)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input

```lean
∀ {X : Type} {Q : X → X → Prop}, Concise.ContactInput.phase Q ↔ Concise.ContactInput.datum Q
```

### [op_solution](ReturnOneLiteral.lean#L89)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q ↔
    ∃ e K L,
      rf_solution
        Q e K L
```

### [op_strength](ReturnOneLiteral.lean#L92)

Theorem · Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {Z : Prop},
  (∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L Z)) ↔
    Concise.ContactInput.phase Q ∧ Z
```

### [op_register](ReturnOneLiteral.lean#L97)

Theorem · Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q ↔
    ∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L (Concise.ContactInput.phase Q))
```

## ReturnOneModels

### [op_exists](ReturnOneModels.lean#L38)

Theorem · Concrete existence and registration, Logical strength when the entire solution can vary

```lean
∃ X Q,
  Concise.ContactInput.phase Q ∧
    ∃ e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L (Concise.ContactInput.phase Q))
```

### [op_recorded](ReturnOneModels.lean#L48)

Theorem · Logical strength when the entire solution can vary

```lean
∀ {Z : Prop},
  (∃ X Q e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L Z)) ↔
    Z
```

### [op_historical](ReturnOneModels.lean#L62)

Theorem · Logical strength when the entire solution can vary

```lean
∀ {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x},
  (∃ X Q e K L,
      rf_solution
          Q e K L ∧
        pure_record
          K
          (pure_record
            L HistoricalEqualityBoundary.CrossAux)) →
    (∀ (x : α), f x = g x) → f = g
```

### [op_failure](ReturnOneModels.lean#L69)

Theorem · Growth and failure for every distinguishing motion

```lean
∃ X Q e o f M D,
  ls_partial
      Q e o f M D ∧
    (∃ P,
        op_phase
          Q e P) ∧
      (∀ (P : X → X → Prop),
          op_phase
              Q e P →
            ¬op_cycle
                Q e o P) ∧
        ¬Concise.ContactInput.phase Q ∧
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

## ReturnOnePaths

### [op_mate](ReturnOnePaths.lean#L38)

Theorem · Transport of the reversed partner and paths, Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a b c x : X} {M A B H J : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q A B →
      sc_pair
          Q H J →
        A e a → H e a → B b x → J c x → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q b c
```

### [op_path](ReturnOnePaths.lean#L53)

Def · Transport of the reversed partner and paths, Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → X → X → Prop
```

### [op_replace](ReturnOnePaths.lean#L56)

Theorem · Transport of the reversed partner and paths, Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M A B H J P T : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q P T →
      sc_pair
          Q A B →
        sc_pair
            Q H J →
          A e a →
            H e a →
              op_path
                  P A B e a →
                op_path
                  P H J e a
```

### [op_from_read](ReturnOnePaths.lean#L73)

Theorem · Transport of the reversed partner and paths, Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M A B P T : X → X → Prop},
  cpx_base
      Q e o M →
    sc_pair
        Q P T →
      phl_read
          Q e P →
        sc_pair
            Q A B →
          A e a →
            op_path
              P A B e a
```

## ReturnOnePhase

### [op_phase](ReturnOnePhase.lean#L37)

Def · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → (X → X → Prop) → Prop
```

### [op_prepare](ReturnOnePhase.lean#L40)

Theorem · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  sgl_frame
      Q e o M →
    ∃ P,
      op_phase
        Q e P
```

### [op_link](ReturnOnePhase.lean#L45)

Theorem · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  sgl_frame
      Q e o M →
    op_phase
        Q e P →
      (Concise.ContactInput.squares Q ↔
        phl_read
          Q e P)
```

### [op_cycle](ReturnOnePhase.lean#L56)

Def · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [op_read](ReturnOnePhase.lean#L60)

Theorem · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  cpx_base
      Q e o M →
    op_phase
        Q e P →
      op_cycle
          Q e o P →
        phl_read
          Q e P
```

### [op_every](ReturnOnePhase.lean#L71)

Theorem · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o a : X} {M A B P : X → X → Prop},
  sgl_frame
      Q e o M →
    op_phase
        Q e P →
      Concise.ContactInput.squares Q →
        pmv_pair
            Q A B →
          A e a →
            op_path
              P A B e a
```

### [op_exact](ReturnOnePhase.lean#L79)

Theorem · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M P : X → X → Prop},
  sgl_frame
      Q e o M →
    op_phase
        Q e P →
      (op_cycle
          Q e o P ↔
        Concise.ContactInput.squares Q)
```

### [op_independent](ReturnOnePhase.lean#L89)

Theorem · Distinguishing motion and single-target criterion, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_partial
      Q e o f M D →
    (∃ P,
        op_phase
          Q e P) ∧
      ∀ (P : X → X → Prop),
        op_phase
            Q e P →
          (ls_marked
              Q e o f M D ↔
            op_cycle
              Q e o P)
```

## ReturnOneRecovery

### [op_recovery](ReturnOneRecovery.lean#L38)

Theorem · Arithmetic, symmetry and recording under the new input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q →
    ∃ e o f B D K L,
      have M :=
        pt_shift
          Q B;
      op_observed
          Q e o f B D ∧
        Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent B
            (State.Chain
              M Q) ∧
          ls_marked
              Q e o f M D ∧
            (∀ (P : X → X → Prop),
                op_phase
                    Q e P →
                  op_grid
                    Q e o D P) ∧
              (∀ (A C : X → X → Prop),
                  pmv_pair
                      Q A C →
                    ∀ (x y u v : X),
                      A x u →
                        C y v →
                          ent_same
                            Q x y u v) ∧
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

### [op_fold](ReturnOneRecovery.lean#L75)

Theorem · Arithmetic, symmetry and recording under the new input

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.phase Q →
    ∃ e K L,
      rf_solution
          Q e K L ∧
        ∀ (Z : Prop),
          pure_chain
              K L
              (Concise.ContactInput.phase Q ∧
                (Concise.ContactInput.phase Q ↔ Concise.ContactInput.datum Q) ∧
                  (Concise.ContactInput.phase Q ↔
                      ∃ m U V,
                        rf_solution
                          Q m U V) ∧
                    (∀ (m z f : X) (M D : X → X → Prop),
                        ls_partial
                            Q m z f M D →
                          (∃ P,
                              op_phase
                                Q m P) ∧
                            ∀ (P : X → X → Prop),
                              op_phase
                                  Q m P →
                                (ls_marked
                                    Q m z f M D ↔
                                  op_cycle
                                    Q m z P)) ∧
                      ∀ (P R : Prop),
                        pure_chain
                            K L P R →
                          (R ↔ P))
              Z →
            Z
```

## ReturnPointColumn

### [pt_column](ReturnPointColumn.lean#L35)

Def · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [pt_column_iff](ReturnPointColumn.lean#L38)

Theorem · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D ↔
    pt_local
        Q e o f M D ∧
      pt_column
        Q e
```

## ReturnPointConditions

### [pt_conditions](ReturnPointConditions.lean#L43)

Def · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [pt_conditions_iff](ReturnPointConditions.lean#L50)

Theorem · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D B : X → X → Prop},
  pt_conditions
      Q e o f B D ↔
    pt_observe
      Q e o f B D
```

### [pt_squares](ReturnPointConditions.lean#L66)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q ↔
    ∃ e o B f D,
      pt_conditions
        Q e o f B D
```

### [pt_readback](ReturnPointConditions.lean#L73)

Theorem · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D B : X → X → Prop},
  pt_conditions
      Q e o f B D →
    ls_marked
        Q e o f
        (pt_shift
          Q B)
        D ∧
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Equivalent B
        (State.Chain
          (pt_shift
            Q B)
          Q)
```

## ReturnPointCopies

### [pt_names](ReturnPointCopies.lean#L35)

Abbrev · Counterexample with duplicate names

```lean
{X : Type} → X → X → Type
```

### [pt_get](ReturnPointCopies.lean#L37)

Def · Counterexample with duplicate names

```lean
{X : Type} →
  {e o : X} →
    pt_names
        e o →
      X
```

### [pt_pull](ReturnPointCopies.lean#L41)

Def · Counterexample with duplicate names

```lean
{X : Type} →
  (e o : X) →
    (X → X → Prop) →
      pt_names
          e o →
        pt_names
            e o →
          Prop
```

### [pt_marks](ReturnPointCopies.lean#L46)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {e o : X}
  (A :
    pt_names
      e o),
  (pt_get
          A =
        e →
      A = Sum.inl e) ∧
    (pt_get
          A =
        o →
      A = Sum.inl o)
```

### [pt_bridge](ReturnPointCopies.lean#L52)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} (e o : X) (Q : X → X → Prop),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q
    (pt_pull
      e o Q)
    fun x y =>
    x =
      pt_get
        y
```

### [pt_radial](ReturnPointCopies.lean#L58)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}
  {A B :
    pt_names
      e o},
  Concise.NativeIncidencePlane.Radial
      (pt_pull
        e o Q)
      A B →
    Concise.NativeIncidencePlane.Radial Q
      (pt_get
        A)
      (pt_get
        B)
```

### [pt_original](ReturnPointCopies.lean#L64)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {a b : X} (e o : X),
  Concise.NativeIncidencePlane.Radial Q a b →
    Concise.NativeIncidencePlane.Radial
      (pt_pull
        e o Q)
      (Sum.inl a) (Sum.inl b)
```

### [pt_at_unit](ReturnPointCopies.lean#L70)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}
  {A :
    pt_names
      e o},
  Concise.NativeIncidencePlane.Radial Q e
      (pt_get
        A) →
    Concise.NativeIncidencePlane.Radial
      (pt_pull
        e o Q)
      (Sum.inl e) A
```

### [pt_turn](ReturnPointCopies.lean#L76)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q D : X → X → Prop} (e o : X),
  Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D →
    Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge
      (pt_pull
        e o Q)
      (pt_pull
        e o Q)
      (pt_pull
        e o D)
```

### [pt_line](ReturnPointCopies.lean#L86)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q H : X → X → Prop} (e o : X),
  State.LineMotion
      Q H →
    State.LineMotion
      (pt_pull
        e o Q)
      (pt_pull
        e o H)
```

### [pt_pair](ReturnPointCopies.lean#L100)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q H J : X → X → Prop} (e o : X),
  pmv_pair
      Q H J →
    pmv_pair
      (pt_pull
        e o Q)
      (pt_pull
        e o H)
      (pt_pull
        e o J)
```

## ReturnPointEvaluation

### [pt_local](ReturnPointEvaluation.lean#L34)

Def · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [pt_evaluate](ReturnPointEvaluation.lean#L44)

Def · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → Prop
```

### [pt_required](ReturnPointEvaluation.lean#L47)

Theorem · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    pt_evaluate
      Q e
```

### [pt_pin](ReturnPointEvaluation.lean#L56)

Theorem · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e a i z : X} {H J : X → X → Prop},
  pt_evaluate
      Q e →
    pmv_pair
        Q H J →
      H e i → H i a → Concise.NativeIncidenceDiagram.LocalBook.SameRow Q z a → z = a
```

### [pt_stage](ReturnPointEvaluation.lean#L62)

Theorem · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  pt_local
      Q e o f M D →
    pt_evaluate
        Q e →
      cpx_base
        Q e o M
```

### [pt_evaluation_iff](ReturnPointEvaluation.lean#L79)

Theorem · Separation by a common column or unique evaluation, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D ↔
    pt_local
        Q e o f M D ∧
      pt_evaluate
        Q e
```

## ReturnPointFailure

### [pt_obstruction](ReturnPointFailure.lean#L37)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q →
    ∃ Y R G E O F M D,
      Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q R G ∧
        pt_endpoints
            R E O F M D ∧
          ¬Concise.ContactInput.squares R ∧
            ∀ (a : Y) (K L : Y → Y → Y → Prop),
              ¬rf_solution
                  R a K L
```

## ReturnPointIncoming

### [pt_incoming](ReturnPointIncoming.lean#L40)

Theorem · Characterization of the incoming point by one contact, Recovery from observed destination contacts, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {M : X → X → Prop},
  cpx_base
      Q e o M →
    ∀ (x : X), M x o ↔ Concise.NativeIncidencePlane.Radial Q e x ∧ Q x e
```

### [pt_grid](ReturnPointIncoming.lean#L53)

Def · Characterization of the incoming point by one contact, Recovery from observed destination contacts, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → (X → X → Prop) → Prop
```

### [pt_grid_equiv](ReturnPointIncoming.lean#L60)

Theorem · Characterization of the incoming point by one contact, Recovery from observed destination contacts, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  cpx_base
      Q e o M →
    (pt_grid
        Q e o D ↔
      ls_grid
        Q e o M D)
```

### [pt_grid_axis](ReturnPointIncoming.lean#L76)

Theorem · Characterization of the incoming point by one contact, Recovery from observed destination contacts, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D : X → X → Prop},
  pt_grid
      Q e o D →
    wa_axis
      Q e o D
```

### [pt_marked_grid](ReturnPointIncoming.lean#L79)

Theorem · Characterization of the incoming point by one contact, Fixed markers and the single comparison per target, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D ↔
    (∀ (x y : X), Q x y → Q y x) ∧
      pmx_map
          Q M ∧
        M o e ∧
          sx_quiet
              Q e f ∧
            Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q D ∧
              D f e ∧
                ws_step
                    Q e f M ∧
                  pt_grid
                    Q e o D
```

## ReturnPointObserve

### [pt_shift](ReturnPointObserve.lean#L40)

Def · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → X → X → Prop
```

### [pt_table](ReturnPointObserve.lean#L45)

Def · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → (X → X → Prop) → Prop
```

### [pt_observe](ReturnPointObserve.lean#L49)

Def · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [pt_table_map](ReturnPointObserve.lean#L56)

Theorem · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q B : X → X → Prop},
  pt_table
      Q B →
    pmx_map
      Q
      (pt_shift
        Q B)
```

### [pt_table_restore](ReturnPointObserve.lean#L64)

Theorem · Recovery from observed destination contacts, Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D B : X → X → Prop},
  pt_observe
      Q e o f B D →
    ls_marked
      Q e o f
      (pt_shift
        Q B)
      D
```

### [pt_unguarded](ReturnPointObserve.lean#L76)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o k x y u v : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    M x u → M y v → Concise.NativeIncidencePlane.Same Q k x y → Concise.NativeIncidencePlane.Same Q k u v
```

### [pt_read](ReturnPointObserve.lean#L87)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o x u : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    M x u →
      pt_shift
        Q
        (State.Chain
          M Q)
        x u
```

### [pt_table_of](ReturnPointObserve.lean#L93)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    pt_observe
      Q e o f
      (State.Chain
        M Q)
      D
```

### [pt_observe_iff](ReturnPointObserve.lean#L118)

Theorem · Equivalence with previous inputs and solutions, Arithmetic, symmetry and recording under the new input, Concrete existence and registration, Growth and failure for every distinguishing motion, Logical strength when the entire solution can vary

```lean
∀ {X : Type} {Q : X → X → Prop},
  Concise.ContactInput.squares Q ↔
    ∃ e o B f D,
      pt_observe
        Q e o f B D
```

## ReturnPointObstruction

### [pt_single](ReturnPointObstruction.lean#L36)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X}
  {A :
    pt_names
      e o},
  (∀
      (B :
        pt_names
          e o),
      Concise.NativeIncidenceDiagram.LocalBook.SameRow
          (pt_pull
            e o Q)
          B A →
        B = A) →
    pt_get
          A ≠
        e →
      pt_get
            A ≠
          o →
        False
```

### [pt_opposite](ReturnPointObstruction.lean#L45)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ∃ n, n ≠ e ∧ n ≠ o ∧ ¬∃ t, Q e t ∧ Q n t
```

### [pt_no_axis](ReturnPointObstruction.lean#L58)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ∀
      (A :
        pt_names
          e o),
      ¬Concise.NativeIncidencePlane.Origin
            (pt_pull
              e o Q)
            A →
        State.DistinctAxis
            (pt_pull
              e o Q)
            A →
          False
```

### [pt_no_squares](ReturnPointObstruction.lean#L77)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ¬Concise.ContactInput.squares
        (pt_pull
          e o Q)
```

### [pt_no_solution](ReturnPointObstruction.lean#L84)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    ∀
      (a :
        pt_names
          e o)
      (K L :
        pt_names
            e o →
          pt_names
              e o →
            pt_names
                e o →
              Prop),
      ¬rf_solution
          (pt_pull
            e o Q)
          a K L
```

## ReturnPointTests

### [pt_endpoints](ReturnPointTests.lean#L35)

Def · Counterexample with duplicate names

```lean
{X : Type} → (X → X → Prop) → X → X → X → (X → X → Prop) → (X → X → Prop) → Prop
```

### [pt_pull_shift](ReturnPointTests.lean#L44)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q M : X → X → Prop} (e o : X),
  pmx_map
      Q M →
    pmx_map
      (pt_pull
        e o Q)
      (pt_pull
        e o M)
```

### [pt_step](ReturnPointTests.lean#L61)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e f : X} {M : X → X → Prop},
  ws_step
      Q e f M →
    ∀ (o : X),
      ws_step
        (pt_pull
          e o Q)
        (Sum.inl e) (Sum.inl f)
        (pt_pull
          e o M)
```

### [pt_repeat](ReturnPointTests.lean#L70)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e o i : X} {H : X → X → Prop},
  ls_repeat
      Q e o i H →
    ls_repeat
      (pt_pull
        e o Q)
      (Sum.inl e) (Sum.inl o) (Sum.inl i)
      (pt_pull
        e o H)
```

### [pt_tests](ReturnPointTests.lean#L77)

Theorem · Counterexample with duplicate names

```lean
∀ {X : Type} {Q : X → X → Prop} {e f o : X} {D M : X → X → Prop},
  ls_marked
      Q e o f M D →
    pt_endpoints
      (pt_pull
        e o Q)
      (Sum.inl e) (Sum.inl o) (Sum.inl f)
      (pt_pull
        e o M)
      (pt_pull
        e o D)
```

