# Definitions used in the paper

The displays abbreviate the long project namespaces. Use `python3 -B check.py --show NAME` for the source text. [Selection](proof/Selection.lean#L29) gives the exact input and conclusion together. The primary definitions are [Origin](proof/NativeSeedCubeEquivalent.lean#L242), [directions and agreement](proof/DirectionalTests.lean#L12), [views and links](proof/PairedActions.lean#L3850) and [the observation](proof/NativeSeedCubeEquivalent.lean#L76).

A table is a predicate on two inputs and an output. An occurrence of `K x y z` means that `z` is a name of the row read at `(x,y)`. The formal statements keep all names of a row.

## The input in §2

The blank, axes and agreement come directly from the relation. The two laws in `polar_select` use `ActiveLink`, `SameViews` and `ReadThrough`.

### Origin

```lean
Origin : {X : Type} → (X → X → Prop) → X → Prop :=
fun {X} P x => ∀ (y : X), ¬P x y
```

### Contact.Row

```lean
Contact.Row : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q x y => ∀ (t : X), Q x t ↔ Q y t
```

### Contact.A

```lean
Contact.A : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q k x => Contact.Row Q x k ∨ ¬∃ t, Q k t ∧ Q x t
```

### Contact.Agree

```lean
Contact.Agree : {X : Type} → (X → X → Prop) → X → X → X → Prop :=
fun {X} Q k x y => ∀ (t : X), Contact.A Q k t → (Q x t ↔ Q y t)
```

### ActiveLink

```lean
ActiveLink : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q x y u v =>
  ∀ (B : X → X → Prop),
    (∀ (e : X),
        Q e e →
          ∀ (f i : X),
            Q f i →
              (∀ (t : X), Contact.A Q e t → ¬Q f t) →
                ∀ (k r s a b : X),
                  (¬∀ (t : X), Contact.A Q e t → ¬Q k t) →
                    Contact.Agree Q f r s →
                      Contact.A Q e a →
                        Contact.A Q e b →
                          Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
      (B x y ↔ B u v)
```

### VisibleRows

```lean
VisibleRows : {X : Type} → (X → X → Prop) → X → (X → Prop) → Prop :=
fun {X} Q k p => ∃ x, Contact.A Q k x ∧ ∀ (t : X), Q x t ↔ p t
```

### SameViews

```lean
SameViews : {X : Type} → (X → X → Prop) → (X → X → Prop) → Prop :=
fun {X} Q R =>
  (∀ (k : X) (p : X → Prop),
      VisibleRows
          Q k p ↔
        VisibleRows
          R k p) ∧
    ∀ (k : X) (p : X → Prop),
      VisibleRows
          (fun a b => Q b a) k p ↔
        VisibleRows
          (fun a b => R b a) k p
```

### ReadThrough

```lean
ReadThrough : {X : Type} → (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → X → X → Prop :=
fun {X} Q R S x y => ∃ i, (∀ (a : X), R x a ↔ Q i a) ∧ S i y
```

## The tables in §6

The observation tests one proposed family across every input pair. The equivalences in `polar_select` identify the two graphs entry by entry at the same unit.

### ContactInput.observe

```lean
ContactInput.observe : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  have row := fun x y => ∀ (t : X), Q x t ↔ Q y t;
  have blank := fun x => ∀ (t : X), ¬Q x t;
  have along := fun x y => row x y ∨ ¬∃ z, Q x z ∧ Q y z;
  have same := fun k x y => ∀ (t : X), along k t → (Q x t ↔ Q y t);
  have quiet := fun k y => ∀ (t : X), along k t → ¬Q y t;
  have step := fun x y u => ∀ (k : X), quiet k y → same k x u;
  have test := fun B =>
    (∀ (x y u : X), step x y u → B x y → B u y) ∧
      (∀ (x y v : X), step y x v → B x y → B x v) ∧ ∀ (x y : X), B x x → B y y;
  have link := fun x y u v => ∀ (B : X → X → Prop), test B → B x y → B u v;
  have read := fun T x z => ∀ (k u v : X), T x u → T k v → link z k u v;
  have cycle := fun Z x t => ∃ k i u v, Q i k ∧ Q u k ∧ Z x k i u ∧ Z t k u v ∧ row v i;
  have action := fun Z x y v z => ∃ u, Z x y v u ∧ read (Z x y) u z;
  have inverse := fun T z => blank z ∧ read T e z ∨ read T z e;
  have allowed := fun Z =>
    ∀ (o : X),
      blank o →
        ((∀ (x y v : X), ∃ u, Z x y v u) ∧
            (∀ (k x a y v u b : X), ¬blank k → Z x y v u → Z a y v b → same k x a → same k u b) ∧
              (∀ (y v u : X), Z o y v u → row u v) ∧
                ∀ (x y v k u t : X), Z x y v u → Z y x k t → (Q u k ↔ Q v t)) ∧
          ∀ (n z : X), cycle Z e n → Z n e e z → blank z;
  ∃ Z,
    allowed Z ∧
      (∀ (x y z : X), K x y z ↔ read (action Z x y) e z) ∧
        ∀ (x y z : X), L x y z ↔ ∃ t, cycle Z x t ∧ inverse (action Z t y) z
```

### rax_solution

```lean
rax_solution : {X : Type} → (X → X → Prop) → X → (X → X → X → Prop) → (X → X → X → Prop) → Prop :=
fun {X} Q e K L =>
  Equivalent Q
        (Links
          K) ∧
      rax_fixed
        (Links
          K)
        e K L ∨
    Equivalent Q
        (Links
          L) ∧
      rax_fixed
        (Links
          L)
        e K L
```

### hs_dual

```lean
hs_dual : {X : Type} → (X → X → X → Prop) → X → X → X → Prop :=
fun {X} K x y z =>
  have constantRow := fun a b => ∀ (t : X), K a t b;
  have edge := fun a b => ∃ v w, K a b v ∧ constantRow v w;
  have row := fun a b => ∀ (t : X), edge a t ↔ edge b t;
  have full := fun S => (∀ (a : X), ∃ b, S a b) ∧ ∀ (b : X), ∃ a, S a b;
  have action := fun S =>
    full S ∧
      (∀ {a b c d : X}, row a c → row b d → S a b → S c d) ∧
        ∀ {a b c d : X}, S a c → S b d → ∀ (t : X), K a b t ↔ K c d t;
  have quarter := fun R =>
    action R ∧
      (∀ (S : X → X → Prop), action S → ∀ {a b c d : X}, S a c → S b d → (R a b ↔ R c d)) ∧
        (∀ (a b c d u : X), R a b → R b c → R c d → R d u → row u a) ∧ ∃ a b c, R a b ∧ R b c ∧ ¬row c a;
  have half := fun a b => ∃ R, quarter R ∧ ∃ u, R a u ∧ R u b;
  have along := fun a b => half a a ∨ ∀ (S : X → X → Prop), action S → S a a → S b b;
  have motion := fun H => full H ∧ ∀ {a b : X}, H a b → ∀ (i : X), along i a ↔ along i b;
  have hit := fun a b => ∃ v, half v v ∧ K a b v;
  have coupled := fun H J => motion H ∧ motion J ∧ ∀ {a b c d : X}, H a c → J b d → hit a b → hit c d;
  ∃ i v t,
    (∃ j, constantRow j i) ∧
      half x v ∧ K v y t ∧ (half t t ∧ half z z ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)
```

### hs_member

```lean
hs_member : {X : Type} → (X → X → X → Prop) → (X → X → X → Prop) → Prop → Prop :=
fun {X} K L Z =>
  pure_record
      K
      (pure_record
        L Z) ∧
    ∀ (T : Prop),
      pure_chain
          K L Z T →
        VerifiedBit
            K T ∧
          VerifiedBit
            L T
```

## The replacement in §8

The two faces share a diagonal value. All matching rows are included. The successor predicate collects results on both faces.

### MatchedRows

```lean
MatchedRows : {X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → (X → X → X → Prop) → (X → Prop) → X → Prop :=
fun {X} Q e o K L S u =>
  rball
      Q e o u ∧
    ∃ x i, S x ∧ K x x i ∧ L u u i
```

### PairedOutputs

```lean
PairedOutputs : {X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → (X → X → X → Prop) → (X → Prop) → X → Prop :=
fun {X} Q e o K L U' z =>
  (∃ x y, U' x ∧ U' y ∧ K x y z) ∨
    ∃ u v,
      MatchedRows
          Q e o K L U' u ∧
        MatchedRows
            Q e o K L U' v ∧
          L u v z
```

### PairedAfter

```lean
PairedAfter : {X : Type} → (X → X → Prop) → X → X → (X → X → X → Prop) → (X → X → X → Prop) → X → (X → Prop) → Prop :=
fun {X} Q e o K L n V' =>
  ∀ (F : X → (X → Prop) → Prop),
    (∀ (i : X),
        SameRow Q i o →
          F i (SameRow Q e)) →
      (∀ (i j : X) (W' : X → Prop),
          F i W' →
            IntrinsicSum Q i e j →
              F j
                (PairedOutputs
                  Q e o K L W')) →
        F n V'
```

## The record in §10 and Appendix A

The output is filtered by a set of rows. The unrestricted input variables still range over the original positions.

### thermal_rebuild_trace

```lean
thermal_rebuild_trace : {X : Type} → ((X → Prop) → X → Prop) → (X → Prop) → X → X → X → Prop :=
fun {X} F H x y z => H z ∧ ∀ (U : X → Prop), U x → U y → F U z
```

### thermal_rebuild_contact

```lean
thermal_rebuild_contact : {X : Type} → (X → X → X → Prop) → X → X → Prop :=
fun {X} T x y => ∃ b, T x y b ∧ ∀ (z : X), T b b z → ∀ (a : X), T a a z
```

### ContactLevel

```lean
ContactLevel : {X : Type} → (X → X → Prop) → X → X → Prop :=
fun {X} Q x y =>
  (∃ i, Q i i) ∧ Q x y ∨
    (¬∃ i, Q i i) ∧
      ∃ o n,
        Origin Q o ∧
          IntrinsicSum Q y n o ∧ Q x n
```

### PathCompact

```lean
PathCompact : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e x y z =>
  ∃ a,
    PathValue
        Q e x y a ∧
      PathCubic
        Q e a z
```

### PathPartner

```lean
PathPartner : {X : Type} → (X → X → Prop) → X → X → X → X → Prop :=
fun {X} Q e x y z =>
  ∃ o a b c,
    (∀ (t : X), ¬Q o t) ∧
      PathValue
          Q e x y a ∧
        PathSum
            Q e a b o ∧
          PathCubic
              Q e b c ∧
            (((∀ (t : X), ¬Q c t) ∧ ∀ (t : X), ¬Q z t) ∨
              PathMul
                Q e c z e)
```

### TraceOnlyPair

```lean
TraceOnlyPair : {X : Type} → (X → X → X → Prop) → X → Prop :=
fun {X} T k => (∃ x y, T x y k) ∧ ∀ (a : X), ¬T a a k
```

### TraceSkewPair

```lean
TraceSkewPair : {X : Type} → (X → X → Prop) → X → X → (X → Prop) → Prop :=
fun {X} Q e o U =>
  ∃ x y a b,
    U x ∧
      U y ∧
        am_mul
            Q e o x y e ∧
          am_star
              Q e o x a ∧
            IntrinsicSum Q x a o ∧
              am_star
                  Q e o y b ∧
                IntrinsicSum Q y b o
```

## The orbit in Appendix B

The following is the statement of an inherited theorem. The two compared diagonals in this theorem lie within a single table. See Proposition B.3 for the application to matching across the two tables.

### shell_orbit

```lean
shell_orbit : ∀ {X : Type} {Q M D P : X → X → Prop} {e o f n x y : X} {K L : X → X → X → Prop},
  rw_marked
      Q e o f M D P →
    (∀ (x y z : X),
        K x y z ↔
          ac_compact
            Q e o x y z) →
      (∀ (x y z : X),
          L x y z ↔
            ac_partner
              Q e o x y z) →
        ap_value
            Q e o x x n →
          (((∃ z, K x x z ∧ K y y z) ∨ ∃ z, L x x z ∧ L y y z) ↔
              ap_value
                Q e o y y n) ∧
            (ap_value
                  Q e o y y n ↔
                ∃ R,
                  TableAction K R ∧
                    TableAction L R ∧ R x y) ∧
              ((∃ R,
                  TableAction K R ∧
                    TableAction L R ∧ R x y) →
                (∀ (a : X), K x x a ↔ K y y a) ∧ ∀ (b : X), L x x b ↔ L y y b)
```
