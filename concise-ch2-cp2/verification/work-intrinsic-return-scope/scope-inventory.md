# What the datum and recording rules entail

The [entry point](prior/meet-input.txt#L4563) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.

## ReturnScopeMotion

### [scp_change](ReturnScopeMotion.lean#L38)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  sc_pair
      Q D D →
    mt_process
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
      Concise.NativeIncidencePlane.Origin Q o ∧
        M o e ∧
          ∀ (N : X → X → Prop),
            (∀ (x : X), ∃ y, N x y) →
              (∀ (y : X), ∃ x, N x y) →
                (∃ a b c, M a o ∧ N b c ∧ Q a b ∧ ¬Q o c) ∧ ∃ b c, N b c ∧ ¬Q o b ∧ Q e c
~~~

### [scp_roles](ReturnScopeMotion.lean#L61)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  sc_pair
      Q D D →
    mt_process
        (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
      (∀ (H : X → X → Prop),
          Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q H →
            H o o ∧ ∀ (x y : X), H x y → (x = o ↔ y = o)) ∧
        D o o ∧
          M o e ∧
            e ≠ o ∧
              ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q M ∧
                (∃ a b c, M a o ∧ M b c ∧ Q a b ∧ ¬Q o c) ∧ ∃ b c, M b c ∧ ¬Q o b ∧ Q e c
~~~

### [scp_history](ReturnScopeMotion.lean#L89)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {D M : X → X → Prop},
  mt_process
      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D) e o M →
    have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
    ∀ (x : X) (n : Nat),
      have S :=
        gr_past
          P M x n;
      have T :=
        gr_past
          P M x (n + 1);
      (∀ (u : X), S u → T u) ∧
        (∀ (s : Bool) (u v w : X),
            S u →
              S v →
                S w →
                  (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Seen
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e s) T u v w ↔
                    Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Seen
                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e s) S u v w)) ∧
          ∃ y,
            gr_path
                M x (n + 1) y ∧
              T y ∧ ¬S y ∧ ∀ (z : X), T z ∧ ¬S z ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow P y z
~~~

### [scp_tower](ReturnScopeMotion.lean#L104)

Theorem

~~~lean
∀ {X : Type} {Q : X → X → Prop},
  mt_datum
      Q →
    ∃ e o D M,
      have P := Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.ProbeHit Q D;
      sc_pair
          Q D D ∧
        mt_process
            P e o M ∧
          rf_solution
              Q e (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e true)
              (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e false) ∧
            D o o ∧
              M o e ∧
                e ≠ o ∧
                  ¬Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Q Q M ∧
                    (∃ a b c, M a o ∧ M b c ∧ Q a b ∧ ¬Q o c) ∧
                      (∃ b c, M b c ∧ ¬Q o b ∧ Q e c) ∧
                        ∀ (x : X) (n : Nat),
                          have S :=
                            gr_past
                              P M x n;
                          have T :=
                            gr_past
                              P M x (n + 1);
                          (∀ (u : X), S u → T u) ∧
                            (∀ (s : Bool) (u v w : X),
                                S u →
                                  S v →
                                    S w →
                                      (Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Seen
                                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e s) T
                                          u v w ↔
                                        Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth.Seen
                                          (Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Dual Q e s) S
                                          u v w)) ∧
                              ∃ y,
                                gr_path
                                    M x (n + 1) y ∧
                                  T y ∧
                                    ¬S y ∧
                                      ∀ (z : X),
                                        T z ∧ ¬S z ↔ Concise.NativeIncidenceDiagram.LocalBook.SameRow P y z
~~~

## ReturnScopeRecord

### [scp_some](ReturnScopeRecord.lean#L38)

Theorem

~~~lean
∀ {X : Type} (Q : X → X → Prop) (P : Prop) (n m : Nat),
  (∃ e K L,
      rf_solution
          Q e K L ∧
        fold_record
          K n
          (fold_record
            L m P)) ↔
    mt_datum
        Q ∧
      P
~~~

### [scp_every](ReturnScopeRecord.lean#L52)

Theorem

~~~lean
∀ {X : Type} (Q : X → X → Prop) (P : Prop) (n m : Nat),
  (∀ (e : X) (K L : X → X → X → Prop),
      rf_solution
          Q e K L →
        fold_record
          K n
          (fold_record
            L m P)) ↔
    mt_datum
        Q →
      P
~~~

### [scp_discharge](ReturnScopeRecord.lean#L66)

Theorem

~~~lean
∀ {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop} {e : X} {L : X → X → X → Prop},
  rf_solution
      Q e K L →
    ∀ (H : Prop) (n m : Nat),
      (∀ (P : Prop),
          fold_record
              K n
              (fold_record
                L m (H → P)) →
            P) ↔
        H
~~~

### [scp_inhabited](ReturnScopeRecord.lean#L76)

Theorem

~~~lean
∃ X Q e K L,
  mt_datum
      Q ∧
    rf_solution
        Q e K L ∧
      (∀ (n m : Nat),
          fold_record
            K n
            (fold_record
              L m
              (mt_datum
                Q))) ∧
        ∀ (n m : Nat) (H : Prop),
          (∀ (P : Prop),
              fold_record
                  K n
                  (fold_record
                    L m (H → P)) →
                P) ↔
            H
~~~
