# Complexity proof inventory

The replay covers 38 local theorems and 17 other local declarations. Local names omit `Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.`. Ancestor namespaces use their last component.

Each path follows direct references in types and proof terms from the nearest root. A path establishes reachability. To see which premises remain, read the complete root statements, including implications inside the conclusions. Lean checks the arguments supplied at each application during replay.

Binder numbers follow the outer quantifiers and arrows in order. Bold names mark proposition premises. The audit lists references present only in the proof separately from statement references, which may also occur in the proof.

## Datum entry `complexity_return`

- **Outer binders**  1. `X`, 2. `Q`, 3. **`given`** (`And`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `Concise.ContactInput.observe`, `complexity_return.match_1`, `complexity_return.match_2`, `polar_local`, `polar_select`, `sector_choice`, `sector_classes`, `sector_emit`, `sector_exact`, `sector_example`, `sector_no_free_test`, `sector_scale`, `sector_switch_cover`, `sector_switch_escape`, `sector_switch_test`, `sector_words`, `Joint.ac_compact`, `Joint.ac_partner`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.an_group`, `Joint.au_criterion`, `Joint.au_fixed`, `Joint.au_solution`, `Joint.hs_dual`, `Joint.hs_member_rule`, `Joint.ra_origin`, `Joint.rax_solution_iff`, `Joint.rgc_eval`, `Joint.rgc_partner`, `Joint.rw_marked`, `State.Links`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Contact.Agree`, `Contact.Row`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.imp`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `ActiveLink`, `ReadThrough`, `SameViews`, `SectorBit`, `SectorColumns`, `SectorFind`, `SectorGraph`, `SectorGraphLow`, `SectorHit`, `SectorNP₁`, `SectorP`, `SectorPoly`, `SectorSelect`, `SectorSwitch`, `SectorTest`, `SectorWordNP`, `SectorWordTest`, `Joint.hs_member`, `Joint.rax_solution`, `Joint.rc_count`, `LocalBook.SameRow`, `Concise.NativeIncidencePlane.Origin`, `Contact.A`, `Eq`, `Exists`, `Iff`, `Not`, `Or`

```lean
∀ {X : Type} {Q : X → X → Prop},
  ((∃ x y, Q x y) ∧
      (∀ (x k t : X),
          Q k t ↔
            ∃ o d z,
              Concise.NativeIncidencePlane.Origin Q o ∧
                ActiveLink
                    Q x k d o ∧
                  ActiveLink
                      Q d o x z ∧
                    Q t z) ∧
        ∀ (e x : X),
          Q e e →
            Contact.A Q e x →
              ∃ T,
                (SameViews
                      Q T ∨
                    ∀ (i j : X), ¬T i j) ∧
                  ∀ (S : X → X → Prop),
                    SameViews
                        Q S →
                      ∀ (a : X),
                        Contact.A Q e a →
                          (S x a ↔
                            ReadThrough
                              Q T
                              (ReadThrough
                                Q S T)
                              e a)) →
    (∃ e, Q e e) ∧
      ∀ (e : X),
        Q e e →
          ∃ o K L,
            Concise.NativeIncidencePlane.Origin Q o ∧
              Joint.rax_solution
                  Q e K L ∧
                have result :=
                  SectorHit
                      L e ∧
                    ¬SectorHit
                          L o ∧
                      (∀ (x : X),
                          SectorHit
                              L x ↔
                            SectorBit
                              Q x) ∧
                        (∀ (x : X),
                            SectorHit
                                L x ∨
                              ¬SectorHit
                                  L x) ∧
                          (∀ (F : X → X → Prop),
                              SectorPoly
                                  Q e o F →
                                ∀ (n : X),
                                  Joint.rc_count
                                      Q e o n →
                                    ∃ c,
                                      F n c ∧
                                        Joint.rc_count
                                            Q e o c ∧
                                          ∀ (d : X),
                                            F n d → LocalBook.SameRow Q c d) ∧
                            (∀ (I J : Type) (R : X → (I → X) → Prop),
                                SectorP
                                    Q e o L R ↔
                                  SectorWordNP
                                    Q e o L J R) ∧
                              (∃ a b c S,
                                  Profile.IntrinsicSum Q e e a ∧
                                    Profile.IntrinsicSum Q a e b ∧
                                      Profile.IntrinsicSum Q b e c ∧
                                        SectorWordTest
                                            Q e o L a
                                            (SectorSwitch
                                              Q e) ∧
                                          SectorColumns
                                              Q e o
                                              (SectorSwitch
                                                Q e)
                                              c S ∧
                                            (∀ (y : (X → X → X) → X), S y) ∧
                                              ∀ (u v : (X → X → X) → X),
                                                ∃ y,
                                                  ¬(SectorSwitch
                                                          Q e (fun x => e) u ↔
                                                        SectorSwitch
                                                          Q e (fun x => e) y) ∧
                                                    ¬(SectorSwitch
                                                          Q e (fun x => o) v ↔
                                                        SectorSwitch
                                                          Q e (fun x => o) y)) ∧
                                (∀ (I : Type) (R : X → (I → X) → Prop),
                                    (SectorP
                                          Q e o L R ↔
                                        SectorNP₁
                                          Q e o L R) ∧
                                      (SectorP
                                          Q e o L R ↔
                                        SectorGraphLow
                                          Q e o L R)) ∧
                                  (∀ (I : Type) (V : (I → X) → X → Prop) (n : X),
                                      SectorTest
                                          Q e o L n V →
                                        SectorSelect
                                          Q e o L n V) ∧
                                    (∀ (I : Type) (A : (I → X) → Prop),
                                        ¬SectorTest
                                              Q e o L o
                                              (SectorGraph
                                                Q A) ∧
                                          (∀ (n : X),
                                              SectorFind
                                                  Q e o L n A →
                                                ∀ (x : I → X),
                                                  ∃ y,
                                                    (y = e ∨ y = o) ∧
                                                      SectorGraph
                                                        Q A x y) ∧
                                            ∀ (n m : X),
                                              Joint.rc_count
                                                  Q e o n →
                                                Profile.IntrinsicSum
                                                    Q n e m →
                                                  (SectorFind
                                                      Q e o L n A ↔
                                                    SectorTest
                                                      Q e o L m
                                                      (SectorGraph
                                                        Q A))) ∧
                                      have R := fun n x =>
                                        SectorBit
                                          Q (x n);
                                      SectorP
                                          Q e o L R ∧
                                        SectorNP₁
                                            Q e o L R ∧
                                          SectorGraphLow
                                              Q e o L R ∧
                                            ∃ t,
                                              Profile.IntrinsicSum Q
                                                  e e t ∧
                                                ∀ (n : X),
                                                  SectorFind
                                                      Q e o L e (R n) ∧
                                                    ¬SectorFind
                                                          Q e o L o (R n) ∧
                                                      SectorTest
                                                          Q e o L t
                                                          (SectorGraph
                                                            Q (R n)) ∧
                                                        ¬SectorTest
                                                            Q e o L e
                                                            (SectorGraph
                                                              Q (R n));
                result ∧
                  Joint.hs_member
                    K L result
```

## Closed model `complexity_model`

- **Outer binders**  none
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.right`, `ActiveLink`, `ReadThrough`, `SameViews`, `SectorPoly`, `SectorSelect`, `complexity_return`, `polar_closed`, `polar_recover`, `Joint.hs_member`, `Joint.rc_count`, `LocalBook.SameRow`, `Contact.A`, `Contact.Agree`, `Contact.Row`, `Eq`, `Exists.casesOn`, `Exists.intro`, `Or`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SectorBit`, `SectorColumns`, `SectorFind`, `SectorGraph`, `SectorGraphLow`, `SectorHit`, `SectorNP₁`, `SectorP`, `SectorSwitch`, `SectorTest`, `SectorWordNP`, `SectorWordTest`, `Joint.rax_solution`, `Concise.NativeIncidencePlane.Origin`, `Exists`, `Iff`, `Not`

```lean
∃ X Q e o K L,
  Q e e ∧
    Concise.NativeIncidencePlane.Origin Q o ∧
      Joint.rax_solution
          Q e K L ∧
        SectorHit
            L e ∧
          ¬SectorHit
                L o ∧
            (∀ (I J : Type) (R : X → (I → X) → Prop),
                SectorP
                    Q e o L R ↔
                  SectorWordNP
                    Q e o L J R) ∧
              (∃ a b c S,
                  Profile.IntrinsicSum Q e e a ∧
                    Profile.IntrinsicSum Q a e b ∧
                      Profile.IntrinsicSum Q b e c ∧
                        SectorWordTest
                            Q e o L a
                            (SectorSwitch
                              Q e) ∧
                          SectorColumns
                              Q e o
                              (SectorSwitch
                                Q e)
                              c S ∧
                            (∀ (y : (X → X → X) → X), S y) ∧
                              ∀ (u v : (X → X → X) → X),
                                ∃ y,
                                  ¬(SectorSwitch
                                          Q e (fun x => e) u ↔
                                        SectorSwitch
                                          Q e (fun x => e) y) ∧
                                    ¬(SectorSwitch
                                          Q e (fun x => o) v ↔
                                        SectorSwitch
                                          Q e (fun x => o) y)) ∧
                (∀ (I : Type) (R : X → (I → X) → Prop),
                    (SectorP
                          Q e o L R ↔
                        SectorNP₁
                          Q e o L R) ∧
                      (SectorP
                          Q e o L R ↔
                        SectorGraphLow
                          Q e o L R)) ∧
                  have R := fun n x =>
                    SectorBit
                      Q (x n);
                  SectorP
                      Q e o L R ∧
                    SectorNP₁
                        Q e o L R ∧
                      SectorGraphLow
                          Q e o L R ∧
                        ∃ t,
                          Profile.IntrinsicSum Q e e t ∧
                            ∀ (n : X),
                              SectorFind
                                  Q e o L e (R n) ∧
                                ¬SectorFind
                                      Q e o L o (R n) ∧
                                  SectorTest
                                      Q e o L t
                                      (SectorGraph
                                        Q (R n)) ∧
                                    ¬SectorTest
                                        Q e o L e
                                        (SectorGraph
                                          Q (R n))
```

## Local helpers

### `sector_leaf`

- **Outer binders**  1. `X`, 2. `I`, 3. `Y`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `n`, 9. `ports`, 10. `R`, 11. **`hn`** (`Joint.rc_count`), 12. **`leaf`** (`Or`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `SectorHit`, `Iff`
- **Statement dependencies**  `SectorTree`, `Joint.rc_count`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_example` → `sector_leaf`

```lean
∀ {X I Y : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {ports : (I → Y → X) → Prop}
  {R : I → Y → Prop},
  Joint.rc_count
      Q e o n →
    ((∀ (x : I) (y : Y), R x y) ∨ ∀ (x : I) (y : Y), ¬R x y) →
      SectorTree
        Q e o L ports n R
```

### `sector_node`

- **Outer binders**  1. `X`, 2. `I`, 3. `Y`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `m`, 9. `n`, 10. `ports`, 11. `R`, 12. `A`, 13. `B`, 14. `p`, 15. **`step`** (`Profile.IntrinsicSum`), 16. **`port`** (`other`), 17. **`left`** (`SectorTree`), 18. **`right`** (`SectorTree`), 19. **`yes`** (`forall`), 20. **`no`** (`forall`)
- **Proof dependencies beyond the statement**  `Joint.rc_count`, `Or`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorHit`, `SectorTree`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `sector_example` → `sector_node`

```lean
∀ {X I Y : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o m n : X} {ports : (I → Y → X) → Prop}
  {R A B : I → Y → Prop} {p : I → Y → X},
  Profile.IntrinsicSum Q n e m →
    ports p →
      SectorTree
          Q e o L ports n A →
        SectorTree
            Q e o L ports n B →
          (∀ (x : I) (y : Y),
              SectorHit
                  L (p x y) →
                (R x y ↔ A x y)) →
            (∀ (x : I) (y : Y),
                ¬SectorHit
                      L (p x y) →
                  (R x y ↔ B x y)) →
              SectorTree
                Q e o L ports m R
```

### `sector_count`

- **Outer binders**  1. `X`, 2. `I`, 3. `Y`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `n`, 9. `ports`, 10. `R`, 11. **`tree`** (`SectorTree`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `SectorHit`, `Joint.rc_succ`, `Iff`, `Not`, `Or`
- **Statement dependencies**  `SectorTree`, `Joint.rc_count`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_certify` → `sector_count`

```lean
∀ {X I Y : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {ports : (I → Y → X) → Prop}
  {R : I → Y → Prop},
  SectorTree
      Q e o L ports n R →
    Joint.rc_count
      Q e o n
```

### `sector_constant`

- **Outer binders**  1. `X`, 2. `I`, 3. `Y`, 4. `Q`, 5. `M`, 6. `D`, 7. `P`, 8. `L`, 9. `e`, 10. `o`, 11. `f`, 12. `n`, 13. `ports`, 14. `R`, 15. **`w`** (`Joint.rw_marked`), 16. **`tree`** (`SectorTree`), 17. **`zero`** (`LocalBook.SameRow`)
- **Proof dependencies beyond the statement**  `And`, `And.intro`, `And.left`, `And.right`, `Profile.IntrinsicSum`, `SectorHit`, `Joint.rc_count`, `Joint.rc_succ`, `Joint.ro_real_square`, `Joint.ro_rise`, `Joint.ro_unit`, `Joint.roc_nonnegative`, `False.elim`, `Iff`
- **Statement dependencies**  `SectorTree`, `Joint.rw_marked`, `LocalBook.SameRow`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_example` → `sector_constant`

```lean
∀ {X I Y : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f n : X} {ports : (I → Y → X) → Prop}
  {R : I → Y → Prop},
  Joint.rw_marked
      Q e o f M D P →
    SectorTree
        Q e o L ports n R →
      LocalBook.SameRow Q n o →
        (∀ (x : I) (y : Y), R x y) ∨ ∀ (x : I) (y : Y), ¬R x y
```

### `sector_decide`

- **Outer binders**  1. `X`, 2. `I`, 3. `Y`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `n`, 9. `ports`, 10. `R`, 11. **`read`** (`forall`), 12. **`tree`** (`SectorTree`), 13. `x`, 14. `y`
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `Joint.rc_count`, `Iff`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.imp`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `SectorHit`, `SectorTree`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_choice` → `sector_decide`

```lean
∀ {X I Y : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {ports : (I → Y → X) → Prop}
  {R : I → Y → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorTree
        Q e o L ports n R →
      ∀ (x : I) (y : Y), R x y ∨ ¬R x y
```

### `sector_congr`

- **Outer binders**  1. `X`, 2. `I`, 3. `Y`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `n`, 9. `ports`, 10. `R`, 11. `A`, 12. **`tree`** (`SectorTree`), 13. **`same`** (`forall`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `SectorHit`, `sector_leaf`, `sector_node`, `Joint.rc_count`, `Iff.mp`, `Iff.mpr`, `Iff.rfl`, `Iff.trans`, `Not`, `Or`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `SectorTree`, `Iff`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_congr`

```lean
∀ {X I Y : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {ports : (I → Y → X) → Prop}
  {R A : I → Y → Prop},
  SectorTree
      Q e o L ports n A →
    (∀ (x : I) (y : Y), R x y ↔ A x y) →
      SectorTree
        Q e o L ports n R
```

### `sector_spare`

- **Outer binders**  1. `X`, 2. `J`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `m`, 8. `n`, 9. `ports`, 10. `U`, 11. **`tree`** (`SectorTree`), 12. **`step`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `SectorHit`, `sector_leaf`, `sector_node`, `Joint.rc_count`, `Joint.rc_succ`, `Iff`, `Not`, `Or`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorTree`
- **Shortest path**  `complexity_return` → `sector_choice` → `sector_slice` → `sector_spare`

```lean
∀ {X J : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o m n : X} {ports : (J → X → X) → Prop}
  {U : J → X → Prop},
  SectorTree
      Q e o L ports n U →
    Profile.IntrinsicSum Q n e m →
      SectorTree
        Q e o L ports m U
```

### `sector_slice`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `n`, 8. `V`, 9. **`read`** (`forall`), 10. **`test`** (`SectorTest`), 11. `y`
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `sector_congr`, `sector_leaf`, `sector_node`, `sector_spare`, `Joint.rc_count`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff`, `Or.casesOn`, `Or.inl`, `Or.inr`, `rfl`
- **Statement dependencies**  `SectorFind`, `SectorHit`, `SectorTest`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_choice` → `sector_slice`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {V : (I → X) → X → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorTest
        Q e o L n V →
      ∀ (y : X),
        SectorFind
          Q e o L n fun x => V x y
```

### `sector_compile`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `m`, 8. `n`, 9. `R`, 10. **`link`** (`forall`), 11. **`find`** (`SectorFind`), 12. **`step`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `sector_leaf`, `sector_node`, `Joint.rc_count`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists`, `Exists.casesOn`, `Exists.intro`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Not`, `Or`, `Or.casesOn`, `Or.inl`, `Or.inr`, `True`, `True.intro`, `rfl`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorBit`, `SectorFind`, `SectorGraph`, `SectorHit`, `SectorTest`, `Iff`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_compile`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o m n : X} {R : (I → X) → Prop},
  (∀ (x : X),
      SectorHit
          L x ↔
        SectorBit
          Q x) →
    SectorFind
        Q e o L n R →
      Profile.IntrinsicSum Q n e m →
        SectorTest
          Q e o L m
          (SectorGraph
            Q R)
```

### `sector_emit`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `n`, 8. `R`, 9. **`read`** (`forall`), 10. **`onBit`** (`SectorBit`), 11. **`offBit`** (`Not`), 12. **`find`** (`SectorFind`), 13. `x`
- **Proof dependencies beyond the statement**  `And.intro`, `sector_decide`, `Exists.intro`, `False.elim`, `Iff.intro`, `Or.casesOn`, `Or.inl`, `Or.inr`, `rfl`
- **Statement dependencies**  `And`, `SectorBit`, `SectorFind`, `SectorGraph`, `SectorHit`, `Eq`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_emit`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {R : (I → X) → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorBit
        Q e →
      ¬SectorBit
            Q o →
        SectorFind
            Q e o L n R →
          ∀ (x : I → X),
            ∃ y,
              (y = e ∨ y = o) ∧
                SectorGraph
                  Q R x y
```

### `sector_flat`

- **Outer binders**  1. `X`, 2. `J`, 3. `U`, 4. **`leaf`** (`Or`), 5. `x`, 6. `a`, 7. `b`
- **Proof dependencies beyond the statement**  `False.elim`, `Iff.intro`, `Or.casesOn`
- **Statement dependencies**  `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_no_free_test` → `sector_flat`

```lean
∀ {X J : Type} {U : J → X → Prop},
  ((∀ (x : J) (y : X), U x y) ∨ ∀ (x : J) (y : X), ¬U x y) → ∀ (x : J) (a b : X), U x a ↔ U x b
```

### `sector_budget`

- **Outer binders**  1. `X`, 2. `J`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `m`, 12. `n`, 13. `ports`, 14. `U`, 15. **`w`** (`Joint.rw_marked`), 16. **`tree`** (`SectorTree`), 17. **`same`** (`LocalBook.SameRow`)
- **Proof dependencies beyond the statement**  `And`, `And.intro`, `And.left`, `And.right`, `Profile.IntrinsicSum`, `SectorHit`, `count_move`, `sector_leaf`, `sector_node`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.rc_count`, `Iff`, `Iff.mp`, `Not`, `Or`
- **Statement dependencies**  `SectorTree`, `Joint.rw_marked`, `LocalBook.SameRow`
- **Shortest path**  `complexity_return` → `sector_exact` → `sector_prune` → `sector_budget`

```lean
∀ {X J : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f m n : X} {ports : (J → X → X) → Prop}
  {U : J → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    SectorTree
        Q e o L ports n U →
      LocalBook.SameRow Q n m →
        SectorTree
          Q e o L ports m U
```

### `sector_prune`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `m`, 12. `n`, 13. `V`, 14. **`w`** (`Joint.rw_marked`), 15. **`read`** (`forall`), 16. **`live`** (`SectorHit`), 17. **`hn`** (`Joint.rc_count`), 18. **`test`** (`SectorTest`), 19. **`step`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `And.right`, `sector_budget`, `sector_constant`, `sector_flat`, `sector_leaf`, `sector_node`, `sector_slice`, `Joint.ag_rows`, `Joint.am_refl`, `Joint.am_rev`, `Joint.am_trans`, `Joint.rc_cases`, `Joint.rc_injective`, `LocalBook.SameRow`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`, `True`, `True.intro`, `rfl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SectorDiff`, `SectorFind`, `SectorHit`, `SectorTest`, `Joint.rc_count`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_exact` → `sector_prune`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f m n : X} {V : (I → X) → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      SectorHit
          L e →
        Joint.rc_count
            Q e o n →
          SectorTest
              Q e o L m V →
            Profile.IntrinsicSum Q n e m →
              ∃ A,
                SectorFind
                    Q e o L n A ∧
                  ∀ (x : I → X),
                    SectorDiff
                        e o V x →
                      (A x ↔ V x e)
```

### `sector_unit_graph`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `e`, 5. **`onBit`** (`SectorBit`), 6. `R`, 7. `x`
- **Proof dependencies beyond the statement**  `Iff.intro`, `Iff.mp`
- **Statement dependencies**  `SectorBit`, `SectorGraph`, `Iff`
- **Shortest path**  `complexity_return` → `sector_exact` → `sector_unit_graph`

```lean
∀ {X I : Type} {Q : X → X → Prop} {e : X},
  SectorBit
      Q e →
    ∀ (R : (I → X) → Prop) (x : I → X),
      SectorGraph
          Q R x e ↔
        R x
```

### `sector_opposite`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `e`, 5. `o`, 6. **`onBit`** (`SectorBit`), 7. **`offBit`** (`Not`), 8. `R`, 9. `x`
- **Proof dependencies beyond the statement**  `sector_unit_graph`, `False.elim`, `Iff`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `SectorBit`, `SectorDiff`, `SectorGraph`, `Not`
- **Shortest path**  `complexity_return` → `sector_exact` → `sector_opposite`

```lean
∀ {X I : Type} {Q : X → X → Prop} {e o : X},
  SectorBit
      Q e →
    ¬SectorBit
          Q o →
      ∀ (R : (I → X) → Prop) (x : I → X),
        SectorDiff
          e o
          (SectorGraph
            Q R)
          x
```

### `sector_no_free_test`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `n`, 12. `R`, 13. **`w`** (`Joint.rw_marked`), 14. **`onBit`** (`SectorBit`), 15. **`offBit`** (`Not`), 16. **`zero`** (`LocalBook.SameRow`)
- **Proof dependencies beyond the statement**  `sector_constant`, `sector_flat`, `sector_opposite`, `Eq`, `Exists`, `Or`
- **Statement dependencies**  `SectorBit`, `SectorGraph`, `SectorTest`, `Joint.rw_marked`, `LocalBook.SameRow`, `Not`
- **Shortest path**  `complexity_return` → `sector_no_free_test`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f n : X} {R : (I → X) → Prop},
  Joint.rw_marked
      Q e o f M D P →
    SectorBit
        Q e →
      ¬SectorBit
            Q o →
        LocalBook.SameRow Q n o →
          ¬SectorTest
              Q e o L n
              (SectorGraph
                Q R)
```

### `sector_exact`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `m`, 12. `n`, 13. `R`, 14. **`w`** (`Joint.rw_marked`), 15. **`read`** (`forall`), 16. **`link`** (`forall`), 17. **`onBit`** (`SectorBit`), 18. **`offBit`** (`Not`), 19. **`hn`** (`Joint.rc_count`), 20. **`step`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `SectorDiff`, `sector_compile`, `sector_congr`, `sector_opposite`, `sector_prune`, `sector_unit_graph`, `Eq`, `Exists`, `Exists.casesOn`, `Iff.intro`, `Iff.mpr`, `Iff.symm`, `Iff.trans`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorBit`, `SectorFind`, `SectorGraph`, `SectorHit`, `SectorTest`, `Joint.rc_count`, `Joint.rw_marked`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_exact`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f m n : X} {R : (I → X) → Prop},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      (∀ (x : X),
          SectorHit
              L x ↔
            SectorBit
              Q x) →
        SectorBit
            Q e →
          ¬SectorBit
                Q o →
            Joint.rc_count
                Q e o n →
              Profile.IntrinsicSum Q n e m →
                (SectorFind
                    Q e o L n R ↔
                  SectorTest
                    Q e o L m
                    (SectorGraph
                      Q R))
```

### `sector_project`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `n`, 8. `R`, 9. **`read`** (`forall`), 10. **`onBit`** (`SectorBit`), 11. **`test`** (`SectorTest`)
- **Proof dependencies beyond the statement**  `sector_congr`, `sector_slice`, `sector_unit_graph`, `Eq`, `Exists`, `Iff.symm`
- **Statement dependencies**  `SectorBit`, `SectorFind`, `SectorGraph`, `SectorHit`, `SectorTest`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_project`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {R : (I → X) → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorBit
        Q e →
      SectorTest
          Q e o L n
          (SectorGraph
            Q R) →
        SectorFind
          Q e o L n R
```

### `sector_fibre`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `n`, 8. `V`, 9. **`read`** (`forall`), 10. **`test`** (`SectorTest`), 11. `x`, 12. `a`, 13. `b`, 14. **`same`** (`Iff`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `sector_flat`, `Joint.rc_count`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists`, `Exists.casesOn`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`
- **Statement dependencies**  `SectorHit`, `SectorTest`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_choice` → `sector_fibre`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {V : (I → X) → X → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorTest
        Q e o L n V →
      ∀ (x : I → X) (a b : X),
        (SectorHit
              L a ↔
            SectorHit
              L b) →
          (V x a ↔ V x b)
```

### `sector_choice`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `n`, 8. `V`, 9. **`read`** (`forall`), 10. **`live`** (`SectorHit`), 11. **`blank`** (`Not`), 12. **`test`** (`SectorTest`)
- **Proof dependencies beyond the statement**  `And`, `And.intro`, `SectorFind`, `sector_decide`, `sector_fibre`, `sector_slice`, `Eq`, `Exists`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Or.casesOn`, `Or.inl`, `Or.inr`, `rfl`
- **Statement dependencies**  `SectorHit`, `SectorSelect`, `SectorTest`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_choice`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {V : (I → X) → X → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorHit
        L e →
      ¬SectorHit
            L o →
        SectorTest
            Q e o L n V →
          SectorSelect
            Q e o L n V
```

### `sector_two_slices`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `m`, 8. `n`, 9. `V`, 10. **`live`** (`SectorHit`), 11. **`blank`** (`Not`), 12. **`step`** (`Profile.IntrinsicSum`), 13. **`fibre`** (`forall`), 14. **`left`** (`SectorFind`), 15. **`right`** (`SectorFind`)
- **Proof dependencies beyond the statement**  `sector_leaf`, `sector_node`, `Joint.rc_count`, `Eq`, `Exists`, `False.elim`, `Iff.intro`, `Or`, `Or.inl`, `Or.inr`, `rfl`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorFind`, `SectorHit`, `SectorTest`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_certify` → `sector_two_slices`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o m n : X} {V : (I → X) → X → Prop},
  SectorHit
      L e →
    ¬SectorHit
          L o →
      Profile.IntrinsicSum Q n e m →
        (∀ (x : I → X) (a b : X),
            (SectorHit
                  L a ↔
                SectorHit
                  L b) →
              (V x a ↔ V x b)) →
          (SectorFind
              Q e o L n fun x => V x e) →
            (SectorFind
                Q e o L n fun x => V x o) →
              SectorTest
                Q e o L m V
```

### `sector_union`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `a`, 12. `b`, 13. `c`, 14. `A`, 15. `B`, 16. **`w`** (`Joint.rw_marked`), 17. **`left`** (`SectorFind`), 18. **`right`** (`SectorFind`), 19. **`sum`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.intro`, `And.left`, `And.right`, `SectorHit`, `count_add`, `sector_budget`, `sector_congr`, `sector_count`, `sector_leaf`, `sector_node`, `sector_spare`, `Joint.ag_laws.reversible`, `Joint.an_group`, `Joint.rc_add_step`, `Joint.rc_add_zero`, `Joint.rc_count`, `Joint.rc_induct`, `Joint.rc_succ`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or.casesOn`, `Or.imp_left`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `rfl`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorFind`, `Joint.rw_marked`, `Or`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_exists` → `sector_union`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f a b c : X} {A B : (I → X) → Prop},
  Joint.rw_marked
      Q e o f M D P →
    SectorFind
        Q e o L a A →
      SectorFind
          Q e o L b B →
        Profile.IntrinsicSum Q b a c →
          SectorFind
            Q e o L c fun x => A x ∨ B x
```

### `sector_exists`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. `m`, 12. `n`, 13. `V`, 14. **`w`** (`Joint.rw_marked`), 15. **`read`** (`forall`), 16. **`live`** (`SectorHit`), 17. **`blank`** (`Not`), 18. **`test`** (`SectorTest`), 19. **`sum`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `sector_congr`, `sector_fibre`, `sector_slice`, `sector_union`, `Eq`, `Exists.casesOn`, `Exists.intro`, `False.elim`, `Iff.intro`, `Iff.mp`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorFind`, `SectorHit`, `SectorTest`, `Joint.rw_marked`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_exists`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f m n : X} {V : (I → X) → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      SectorHit
          L e →
        ¬SectorHit
              L o →
          SectorTest
              Q e o L n V →
            Profile.IntrinsicSum Q n n m →
              SectorFind
                Q e o L m fun x => ∃ y, V x y
```

### `sector_certify`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `L`, 5. `e`, 6. `o`, 7. `m`, 8. `n`, 9. `A`, 10. **`link`** (`forall`), 11. **`onBit`** (`SectorBit`), 12. **`offBit`** (`Not`), 13. **`find`** (`SectorFind`), 14. **`step`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `sector_congr`, `sector_count`, `sector_leaf`, `sector_two_slices`, `Eq`, `Exists`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SectorBit`, `SectorFind`, `SectorHit`, `SectorTest`, `Iff`, `Not`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_certify`

```lean
∀ {X I : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o m n : X} {A : (I → X) → Prop},
  (∀ (x : X),
      SectorHit
          L x ↔
        SectorBit
          Q x) →
    SectorBit
        Q e →
      ¬SectorBit
            Q o →
        SectorFind
            Q e o L n A →
          Profile.IntrinsicSum Q n e m →
            SectorTest
              Q e o L m fun x y =>
              A x ∧
                SectorBit
                  Q y
```

### `sector_scale`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `n`, 10. `F`, 11. **`w`** (`Joint.rw_marked`), 12. **`poly`** (`SectorPoly`), 13. **`hn`** (`Joint.rc_count`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Profile.IntrinsicSum`, `count_add`, `count_mul`, `Joint.ag_laws.reversible`, `Joint.ag_laws.single`, `Joint.ag_rows`, `Joint.am_congr`, `Joint.am_mul`, `Joint.am_refl`, `Joint.am_star_axis`, `Joint.am_total`, `Joint.an_group`, `Joint.rc_self`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Exists.casesOn`, `Exists.intro`, `Iff.mp`
- **Statement dependencies**  `And`, `SectorPoly`, `Joint.rc_count`, `Joint.rw_marked`, `LocalBook.SameRow`, `Exists`
- **Shortest path**  `complexity_return` → `sector_scale`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f n : X} {F : X → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    SectorPoly
        Q e o F →
      Joint.rc_count
          Q e o n →
        ∃ c,
          F n c ∧
            Joint.rc_count
                Q e o c ∧
              ∀ (d : X), F n d → LocalBook.SameRow Q c d
```

### `sector_add_poly`

- **Outer binders**  1. `X`, 2. `Q`, 3. `e`, 4. `o`, 5. `F`, 6. `G`, 7. **`u`** (`SectorPoly`), 8. **`v`** (`SectorPoly`)
- **Proof dependencies beyond the statement**  `Joint.am_mul`, `Joint.rc_count`, `LocalBook.SameRow`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SectorPoly`, `Exists`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_add_poly`

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X} {F G : X → X → Prop},
  SectorPoly
      Q e o F →
    SectorPoly
        Q e o G →
      SectorPoly
        Q e o fun n c =>
        ∃ a b, F n a ∧ G n b ∧ Profile.IntrinsicSum Q a b c
```

### `sector_increment`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `S`, 10. `T`, 11. **`w`** (`Joint.rw_marked`), 12. **`map`** (`forall`), 13. **`low`** (`SectorLow`)
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `SectorPoly`, `count_one`, `sector_add_poly`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_refl`, `Joint.an_group`, `Joint.rc_count`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Exists`, `Exists.casesOn`, `Exists.intro`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorLow`, `Joint.rw_marked`
- **Shortest path**  `complexity_return` → `sector_classes` → `sector_increment`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f : X} {S T : X → X → Prop},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (n a b : X), S n a → Profile.IntrinsicSum Q a e b → T n b) →
      SectorLow
          Q e o S →
        SectorLow
          Q e o T
```

### `sector_classes`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`read`** (`forall`), 13. **`link`** (`forall`), 14. **`onBit`** (`SectorBit`), 15. **`offBit`** (`Not`), 16. `R`
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Profile.IntrinsicSum`, `SectorFind`, `SectorGraph`, `SectorPoly`, `SectorTest`, `sector_add_poly`, `sector_certify`, `sector_classes.match_1`, `sector_compile`, `sector_congr`, `sector_exists`, `sector_increment`, `sector_project`, `Joint.ag_laws.reversible`, `Joint.an_group`, `Joint.rc_count`, `Profile.ProbeSum.total`, `Profile.Seed.Reversible.toProbeSum`, `Eq`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`
- **Statement dependencies**  `And`, `SectorBit`, `SectorGraphLow`, `SectorHit`, `SectorNP₁`, `SectorP`, `Joint.rw_marked`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_classes`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      (∀ (x : X),
          SectorHit
              L x ↔
            SectorBit
              Q x) →
        SectorBit
            Q e →
          ¬SectorBit
                Q o →
            ∀ (R : X → (I → X) → Prop),
              (SectorP
                    Q e o L R ↔
                  SectorNP₁
                    Q e o L R) ∧
                (SectorP
                    Q e o L R ↔
                  SectorGraphLow
                    Q e o L R)
```

### `sector_example`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `L`, 7. `e`, 8. `o`, 9. `f`, 10. **`w`** (`Joint.rw_marked`), 11. **`read`** (`forall`), 12. **`link`** (`forall`), 13. **`onBit`** (`SectorBit`), 14. **`offBit`** (`Not`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `SectorPoly`, `count_one`, `sector_classes`, `sector_compile`, `sector_constant`, `sector_exact`, `sector_leaf`, `sector_node`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_refl`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_count`, `Joint.rc_null`, `Profile.ProbeSum.total`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Eq`, `Exists.casesOn`, `Exists.intro`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`, `True`, `True.intro`, `rfl`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SectorBit`, `SectorFind`, `SectorGraph`, `SectorGraphLow`, `SectorHit`, `SectorNP₁`, `SectorP`, `SectorTest`, `Joint.rw_marked`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_example`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      (∀ (x : X),
          SectorHit
              L x ↔
            SectorBit
              Q x) →
        SectorBit
            Q e →
          ¬SectorBit
                Q o →
            have R := fun n x =>
              SectorBit
                Q (x n);
            SectorP
                Q e o L R ∧
              SectorNP₁
                  Q e o L R ∧
                SectorGraphLow
                    Q e o L R ∧
                  ∃ t,
                    Profile.IntrinsicSum Q e e t ∧
                      ∀ (n : X),
                        SectorFind
                            Q e o L e (R n) ∧
                          ¬SectorFind
                                Q e o L o (R n) ∧
                            SectorTest
                                Q e o L t
                                (SectorGraph
                                  Q (R n)) ∧
                              ¬SectorTest
                                  Q e o L e
                                  (SectorGraph
                                    Q (R n))
```

### `sector_word_slice`

- **Outer binders**  1. `X`, 2. `I`, 3. `J`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `n`, 9. `V`, 10. **`read`** (`forall`), 11. **`test`** (`SectorWordTest`), 12. `y`
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `sector_congr`, `sector_leaf`, `sector_node`, `sector_spare`, `Joint.rc_count`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff`, `Or.casesOn`, `Or.inl`, `Or.inr`, `rfl`
- **Statement dependencies**  `SectorFind`, `SectorHit`, `SectorWordTest`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_words` → `sector_column_cost` → `sector_word_slice`

```lean
∀ {X I J : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {V : (I → X) → (J → X) → Prop},
  (∀ (x : X),
      SectorHit
          L x ∨
        ¬SectorHit
            L x) →
    SectorWordTest
        Q e o L n V →
      ∀ (y : J → X),
        SectorFind
          Q e o L n fun x => V x y
```

### `sector_column_cost`

- **Outer binders**  1. `X`, 2. `I`, 3. `J`, 4. `Q`, 5. `M`, 6. `D`, 7. `P`, 8. `L`, 9. `e`, 10. `o`, 11. `f`, 12. `c`, 13. `n`, 14. `V`, 15. **`w`** (`Joint.rw_marked`), 16. **`read`** (`forall`), 17. `S`, 18. **`test`** (`SectorWordTest`), 19. **`cols`** (`SectorColumns`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `Profile.IntrinsicSum`, `OrbitPlane.Aligned`, `sector_column_cost.match_1`, `sector_congr`, `sector_count`, `sector_leaf`, `sector_union`, `sector_word_slice`, `Joint.ag_distrib`, `Joint.am_one_right`, `Joint.am_refl`, `Joint.am_star_axis`, `Joint.am_total`, `Joint.am_zero_right`, `Joint.an_swap`, `Joint.rc_null`, `Joint.rc_self`, `LocalBook.SameRow`, `Eq`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff`, `Iff.intro`, `Iff.mpr`, `Iff.rfl`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `SectorColumns`, `SectorFind`, `SectorHit`, `SectorWordTest`, `Joint.am_mul`, `Joint.rw_marked`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_words` → `sector_column_cost`

```lean
∀ {X I J : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f c n : X}
  {V : (I → X) → (J → X) → Prop},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      ∀ {S : (J → X) → Prop},
        SectorWordTest
            Q e o L c V →
          SectorColumns
              Q e o V n S →
            ∃ d,
              Joint.am_mul
                  Q e o c n d ∧
                SectorFind
                  Q e o L d fun x => ∃ y, S y ∧ V x y
```

### `sector_word_lift`

- **Outer binders**  1. `X`, 2. `I`, 3. `J`, 4. `Q`, 5. `L`, 6. `e`, 7. `o`, 8. `n`, 9. `R`, 10. **`find`** (`SectorFind`)
- **Proof dependencies beyond the statement**  `Profile.IntrinsicSum`, `SectorHit`, `sector_leaf`, `sector_node`, `Joint.rc_count`, `Eq`, `Eq.ndrec`, `Eq.symm`, `Exists`, `Exists.casesOn`, `Exists.intro`, `Iff`, `Not`, `Or`, `Or.casesOn`, `Or.inl`, `Or.inr`, `rfl`
- **Statement dependencies**  `SectorFind`, `SectorWordTest`
- **Shortest path**  `complexity_return` → `sector_words` → `sector_word_lift`

```lean
∀ {X I J : Type} {Q : X → X → Prop} {L : X → X → X → Prop} {e o n : X} {R : (I → X) → Prop},
  SectorFind
      Q e o L n R →
    SectorWordTest
      Q e o L n fun x x_1 => R x
```

### `sector_words`

- **Outer binders**  1. `X`, 2. `I`, 3. `Q`, 4. `M`, 5. `D`, 6. `P`, 7. `L`, 8. `e`, 9. `o`, 10. `f`, 11. **`w`** (`Joint.rw_marked`), 12. **`read`** (`forall`), 13. `J`, 14. `R`
- **Proof dependencies beyond the statement**  `And`, `And.casesOn`, `And.intro`, `And.left`, `Profile.IntrinsicSum`, `SectorColumns`, `SectorFind`, `SectorPoly`, `SectorWordTest`, `count_one`, `sector_column_cost`, `sector_congr`, `sector_word_lift`, `sector_words.match_1`, `sector_words.match_2`, `Joint.ag_laws.reversible`, `Joint.am_mul`, `Joint.am_refl`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_count`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `LocalBook.SameRow`, `Eq`, `Exists`, `Exists.casesOn`, `Exists.intro`, `False`, `Iff.intro`, `Iff.rfl`, `Iff.trans`, `Or.inr`
- **Statement dependencies**  `SectorHit`, `SectorP`, `SectorWordNP`, `Joint.rw_marked`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_words`

```lean
∀ {X I : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ∨
          ¬SectorHit
              L x) →
      ∀ (J : Type) (R : X → (I → X) → Prop),
        SectorP
            Q e o L R ↔
          SectorWordNP
            Q e o L J R
```

### `sector_switch_test`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `L`, 7. `e`, 8. `o`, 9. `f`, 10. `a`, 11. **`w`** (`Joint.rw_marked`), 12. **`link`** (`forall`), 13. **`two`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And`, `And.intro`, `And.left`, `And.right`, `sector_leaf`, `sector_node`, `Joint.ag_laws.reversible`, `Joint.am_refl`, `Joint.an_group`, `Joint.ra_origin`, `Joint.rc_count`, `Joint.rc_null`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Eq`, `Exists`, `Exists.intro`, `False`, `False.elim`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Not`, `Or`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`, `True`, `True.intro`, `rfl`
- **Statement dependencies**  `Profile.IntrinsicSum`, `SectorBit`, `SectorHit`, `SectorSwitch`, `SectorWordTest`, `Joint.rw_marked`, `Iff`
- **Shortest path**  `complexity_return` → `sector_switch_test`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {L : X → X → X → Prop} {e o f a : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorHit
            L x ↔
          SectorBit
            Q x) →
      Profile.IntrinsicSum Q e e a →
        SectorWordTest
          Q e o L a
          (SectorSwitch
            Q e)
```

### `sector_switch_cover`

- **Outer binders**  1. `X`, 2. `Q`, 3. `M`, 4. `D`, 5. `P`, 6. `e`, 7. `o`, 8. `f`, 9. `a`, 10. `b`, 11. `c`, 12. **`w`** (`Joint.rw_marked`), 13. **`bits`** (`forall`), 14. **`yes`** (`SectorBit`), 15. **`no`** (`Not`), 16. **`two`** (`Profile.IntrinsicSum`), 17. **`three`** (`Profile.IntrinsicSum`), 18. **`four`** (`Profile.IntrinsicSum`)
- **Proof dependencies beyond the statement**  `And.casesOn`, `And.intro`, `And.left`, `Joint.ag_laws.reversible`, `Joint.an_group`, `Joint.ra_origin`, `Profile.ProbeSum.zero`, `Profile.Seed.Reversible.toProbeSum`, `Exists.intro`, `False`, `False.elim`, `Iff`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Or.casesOn`, `Or.inl`, `Or.inr`
- **Statement dependencies**  `And`, `Profile.IntrinsicSum`, `SectorBit`, `SectorColumns`, `SectorSwitch`, `Joint.rw_marked`, `Exists`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_switch_cover`

```lean
∀ {X : Type} {Q M D P : X → X → Prop} {e o f a b c : X},
  Joint.rw_marked
      Q e o f M D P →
    (∀ (x : X),
        SectorBit
            Q x ∨
          ¬SectorBit
              Q x) →
      SectorBit
          Q e →
        ¬SectorBit
              Q o →
          Profile.IntrinsicSum Q e e a →
            Profile.IntrinsicSum Q a e b →
              Profile.IntrinsicSum Q b e c →
                ∃ S,
                  SectorColumns
                      Q e o
                      (SectorSwitch
                        Q e)
                      c S ∧
                    ∀ (y : (X → X → X) → X), S y
```

### `sector_switch_escape`

- **Outer binders**  1. `X`, 2. `Q`, 3. `e`, 4. `o`, 5. **`bits`** (`forall`), 6. **`yes`** (`SectorBit`), 7. **`no`** (`Not`), 8. `u`, 9. `v`
- **Proof dependencies beyond the statement**  `And.intro`, `And.left`, `And.right`, `Exists.casesOn`, `Exists.intro`, `Iff.intro`, `Iff.mp`, `Iff.mpr`, `Iff.symm`, `Iff.trans`, `Or.casesOn`, `Or.inl`, `Or.inr`, `Or.resolve_left`, `Or.resolve_right`
- **Statement dependencies**  `And`, `SectorBit`, `SectorSwitch`, `Exists`, `Iff`, `Not`, `Or`
- **Shortest path**  `complexity_return` → `sector_switch_escape`

```lean
∀ {X : Type} {Q : X → X → Prop} {e o : X},
  (∀ (x : X),
      SectorBit
          Q x ∨
        ¬SectorBit
            Q x) →
    SectorBit
        Q e →
      ¬SectorBit
            Q o →
        ∀ (u v : (X → X → X) → X),
          ∃ y,
            ¬(SectorSwitch
                    Q e (fun x => e) u ↔
                  SectorSwitch
                    Q e (fun x => e) y) ∧
              ¬(SectorSwitch
                    Q e (fun x => o) v ↔
                  SectorSwitch
                    Q e (fun x => o) y)
```

## Other local declarations

| Declaration | Kind | Shortest path |
| --- | --- | --- |
| `SectorHit` | definition | `complexity_return` → `SectorHit` |
| `SectorBit` | definition | `complexity_return` → `SectorBit` |
| `SectorTree` | definition | `complexity_return` → `SectorFind` → `SectorTree` |
| `SectorFind` | definition | `complexity_return` → `SectorFind` |
| `SectorTest` | definition | `complexity_return` → `SectorTest` |
| `SectorGraph` | definition | `complexity_return` → `SectorGraph` |
| `SectorDiff` | definition | `complexity_return` → `sector_exact` → `SectorDiff` |
| `SectorSelect` | definition | `complexity_return` → `SectorSelect` |
| `SectorPoly` | definition | `complexity_return` → `SectorPoly` |
| `SectorLow` | definition | `complexity_return` → `SectorGraphLow` → `SectorLow` |
| `SectorP` | definition | `complexity_return` → `SectorP` |
| `SectorNP₁` | definition | `complexity_return` → `SectorNP₁` |
| `SectorGraphLow` | definition | `complexity_return` → `SectorGraphLow` |
| `SectorWordTest` | definition | `complexity_return` → `SectorWordTest` |
| `SectorColumns` | definition | `complexity_return` → `SectorColumns` |
| `SectorWordNP` | definition | `complexity_return` → `SectorWordNP` |
| `SectorSwitch` | definition | `complexity_return` → `SectorSwitch` |
