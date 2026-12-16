# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [signed-audit.json](signed-audit.json).

## ReturnSignedBase

### [sd_eq](ReturnSignedBase.lean#L48)

Definition

```lean
def sd_eq (U V : X → Prop) := ∀ x, U x ↔ V x
```

### [sd_refl](ReturnSignedBase.lean#L50)

Theorem

```lean
theorem sd_refl : sd_eq U U
```

### [sd_symm](ReturnSignedBase.lean#L52)

Theorem

```lean
theorem sd_symm (uv : sd_eq U V) : sd_eq V U
```

### [sd_trans](ReturnSignedBase.lean#L54)

Theorem

```lean
theorem sd_trans (uv : sd_eq U V) (vw : sd_eq V W) : sd_eq U W
```

### [sd_state](ReturnSignedBase.lean#L57)

Theorem

```lean
theorem sd_state (u : mc_state Q e f U) (uv : sd_eq U V) : mc_state Q e f V
```

### [sd_add](ReturnSignedBase.lean#L67)

Theorem

```lean
theorem sd_add (i : sd_eq U W) (j : sd_eq V Z) :
    sd_eq (mc_sum Q e f U V) (mc_sum Q e f W Z)
```

### [sd_commute](ReturnSignedBase.lean#L70)

Theorem

```lean
theorem sd_commute (s : Start Q e f o) :
    sd_eq (mc_sum Q e f U V) (mc_sum Q e f V U)
```

### [sd_exchange](ReturnSignedBase.lean#L73)

Theorem

```lean
theorem sd_exchange (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (w : mc_state Q e f W) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U V) W) (mc_sum Q e f (mc_sum Q e f U W) V)
```

### [sd_shuffle](ReturnSignedBase.lean#L79)

Theorem

```lean
theorem sd_shuffle (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (w : mc_state Q e f W) (z : mc_state Q e f Z) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U V) (mc_sum Q e f W Z))
      (mc_sum Q e f (mc_sum Q e f U W) (mc_sum Q e f V Z))
```

## ReturnSignedFreeze

### [sd_no_shift](ReturnSignedFreeze.lean#L49)

Theorem

```lean
theorem sd_no_shift (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (od : NormLess Q e o d)
    (shift : ∀ x y, U x → Plus Q e f x d y → U y) : False
```

### [sd_inv](ReturnSignedFreeze.lean#L83)

Theorem

```lean
theorem sd_inv (h : rf_law Q e o) (s : Start Q e f o)
    (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x
```

## ReturnSignedThaw

### [sd_mark_freeze](ReturnSignedThaw.lean#L48)

Theorem

```lean
theorem sd_mark_freeze (s : Start Q e f o)
    (bound : lub_upper Q e f (Projective.Mark Q e) b) :
    mc_pos Q e f o (mc_hull Q e f (Projective.Mark Q e)) ∧
    ∀ x, mc_sum Q e f (mc_hull Q e f (Projective.Mark Q e)) (mc_point Q e f e) x ↔
      mc_hull Q e f (Projective.Mark Q e) x
```

### [sd_no_freeze_iff](ReturnSignedThaw.lean#L77)

Theorem

```lean
theorem sd_no_freeze_iff (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U, mc_state Q e f U → (∀ x, mc_sum Q e f U (mc_point Q e f e) x ↔ U x) → False
```

### [sd_cancel_of_inv](ReturnSignedThaw.lean#L91)

Theorem

```lean
theorem sd_cancel_of_inv (s : Start Q e f o) (u : mc_state Q e f U)
    (v : mc_state Q e f V) (w : mc_state Q e f W)
    (inv : ∀ z, mc_sum Q e f U (mc_neg Q e f o U) z ↔ mc_point Q e f o z)
    (eq : ∀ z, mc_sum Q e f U V z ↔ mc_sum Q e f U W z) : ∀ z, V z ↔ W z
```

### [sd_cancel](ReturnSignedThaw.lean#L101)

Theorem

```lean
theorem sd_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (eq : ∀ z, mc_sum Q e f U V z ↔ mc_sum Q e f U W z) : ∀ z, V z ↔ W z
```

### [sd_cancel_iff](ReturnSignedThaw.lean#L107)

Theorem

```lean
theorem sd_cancel_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U V W, mc_state Q e f U → mc_state Q e f V → mc_state Q e f W →
        (∀ z, mc_sum Q e f U V z ↔ mc_sum Q e f U W z) → ∀ z, V z ↔ W z
```

### [sd_inv_iff](ReturnSignedThaw.lean#L121)

Theorem

```lean
theorem sd_inv_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔ ∀ U, mc_state Q e f U →
      ∀ x, mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x
```

### [sd_single_iff](ReturnSignedThaw.lean#L131)

Theorem

```lean
theorem sd_single_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_single Q e o ↔ ∀ U, mc_state Q e f U →
      ∀ x, mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x
```

## ReturnSignedLive

### [sd_recip_least](ReturnSignedLive.lean#L49)

Theorem

```lean
theorem sd_recip_least (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U)
    (top : lub_upper Q e f (pm_raw Q e f o U (pm_reciprocal Q e f o U)) b) :
    NormBelow Q e f e b
```

### [sd_recip_exact](ReturnSignedLive.lean#L75)

Theorem

```lean
theorem sd_recip_exact (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    pm_mul Q e f o U (pm_reciprocal Q e f o U) z ↔ mc_point Q e f e z
```

### [sd_live_inverse](ReturnSignedLive.lean#L84)

Theorem

```lean
theorem sd_live_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) (live : pm_live Q e o U) :
    ∃ V, mc_pos Q e f o V ∧ pm_live Q e o V ∧
      ∀ z, pm_mul Q e f o U V z ↔ mc_point Q e f e z
```

### [sd_mark_double](ReturnSignedLive.lean#L94)

Theorem

```lean
theorem sd_mark_double (s : Start Q e f o)
    (bound : lub_upper Q e f (Projective.Mark Q e) b) :
    ∀ x, mc_sum Q e f (mc_hull Q e f (Projective.Mark Q e))
      (mc_hull Q e f (Projective.Mark Q e)) x ↔ mc_hull Q e f (Projective.Mark Q e) x
```

### [sd_double_obstruction](ReturnSignedLive.lean#L113)

Theorem

```lean
theorem sd_double_obstruction (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (twice : ∀ x, mc_sum Q e f U U x ↔ U x)
    (inv : ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x) : False
```

### [sd_live_iff](ReturnSignedLive.lean#L127)

Theorem

```lean
theorem sd_live_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U, mc_pos Q e f o U → pm_live Q e o U →
        ∃ V, mc_pos Q e f o V ∧ ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x
```

### [sd_live_inverse_iff](ReturnSignedLive.lean#L143)

Theorem

```lean
theorem sd_live_inverse_iff (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_pos Q e f o U) :
    pm_live Q e o U ↔ ∃ V, mc_pos Q e f o V ∧
      (∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x) ∧
      (∀ x, pm_mul Q e f o V U x ↔ mc_point Q e f e x) ∧
      ∀ W, mc_pos Q e f o W → (∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x) →
        ∀ x, W x ↔ V x
```

### [sd_live_single](ReturnSignedLive.lean#L160)

Theorem

```lean
theorem sd_live_single (h : rf_law Q e o) (s : Start Q e f o) :
    hr_single Q e o ↔
      ∀ U, mc_pos Q e f o U → pm_live Q e o U →
        ∃ V, mc_pos Q e f o V ∧ ∀ x, pm_mul Q e f o U V x ↔ mc_point Q e f e x
```

## ReturnSignedMark

### [sd_mark_idem](ReturnSignedMark.lean#L49)

Theorem

```lean
theorem sd_mark_idem (h : rf_law Q e o) (s : Start Q e f o)
    (bound : lub_upper Q e f (Projective.Mark Q e) b) :
    ∀ x, pm_mul Q e f o (mc_hull Q e f (Projective.Mark Q e))
      (mc_hull Q e f (Projective.Mark Q e)) x ↔ mc_hull Q e f (Projective.Mark Q e) x
```

### [sd_mark_bigger](ReturnSignedMark.lean#L76)

Theorem

```lean
theorem sd_mark_bigger (s : Start Q e f o) :
    mc_hull Q e f (Projective.Mark Q e) e ∧
      (∃ d, Plus Q e f e e d ∧ mc_hull Q e f (Projective.Mark Q e) d ∧
        ¬ mc_point Q e f e d) ∧
      ¬ (∀ x, mc_hull Q e f (Projective.Mark Q e) x ↔ mc_point Q e f e x)
```

### [sd_idem_bound](ReturnSignedMark.lean#L91)

Theorem

```lean
theorem sd_idem_bound (h : rf_law Q e o) (s : Start Q e f o)
    (test : ∀ U, mc_pos Q e f o U → (∀ x, pm_mul Q e f o U U x ↔ U x) →
      U e → ∀ x, U x ↔ mc_point Q e f e x) : hr_unbounded Q e f
```

## ReturnSignedDirect

### [sd_direct](ReturnSignedDirect.lean#L49)

Theorem

```lean
theorem sd_direct (h : rf_law Q e o) (s : Start Q e f o) :
    lub_complete Q e f ↔ dy_law Q e o ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_local_iff](ReturnSignedDirect.lean#L75)

Theorem

```lean
theorem sd_local_iff (p : rf_solution Q e K L) :
    pm_local K e ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_all_iff](ReturnSignedDirect.lean#L92)

Theorem

```lean
theorem sd_all_iff (p : rf_solution Q e K L) :
    rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnSignedLogic

### [sd_markov](ReturnSignedLogic.lean#L48)

Theorem

```lean
theorem sd_markov (search : pm_monotone_search) (P : Nat → Prop)
    (dec : ∀ n, P n ∨ ¬ P n) (nn : ¬ ¬ (∃ n, P n)) : ∃ n, P n
```

### [sd_wem_lpo](ReturnSignedLogic.lean#L57)

Theorem

```lean
theorem sd_wem_lpo :
    ((∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧ pm_monotone_search) ↔
    ((∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧ hr_lpo)
```

### [sd_local_unique](ReturnSignedLogic.lean#L76)

Theorem

```lean
theorem sd_local_unique (h : rf_solution Q e K L) (t : rv_return K) :
    (pm_local K e ∧ Range.Unique K) ↔
    ((∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧ pm_monotone_search)
```

### [sd_unique_markov](ReturnSignedLogic.lean#L86)

Theorem

```lean
theorem sd_unique_markov (h : rf_solution Q e K L) (t : rv_return K) :
    Range.Unique K ↔
    ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) → ¬ ¬ (∃ n, P n) → ∃ n, P n
```

### [sd_search_unique](ReturnSignedLogic.lean#L102)

Theorem

```lean
theorem sd_search_unique (h : rf_solution Q e K L) (t : rv_return K)
    (search : pm_monotone_search) : Range.Unique K
```

## ReturnSignedSplit

### [sd_rep](ReturnSignedSplit.lean#L49)

Definition

```lean
def sd_rep (Q : X → X → Prop) (e f o : X) (U A B : X → Prop) :=
  mc_pos Q e f o A ∧ mc_pos Q e f o B ∧ sd_eq (mc_sum Q e f U B) A
```

### [sd_split](ReturnSignedSplit.lean#L53)

Theorem

```lean
theorem sd_split (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) :
    ∃ A B, sd_rep Q e f o U A B
```

### [sd_pair_sum](ReturnSignedSplit.lean#L68)

Theorem

```lean
theorem sd_pair_sum (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (r₁ : sd_rep Q e f o U A₁ B₁) (r₂ : sd_rep Q e f o V A₂ B₂) :
    sd_rep Q e f o (mc_sum Q e f U V) (mc_sum Q e f A₁ A₂) (mc_sum Q e f B₁ B₂)
```

## ReturnSignedLift

### [sd_map](ReturnSignedLift.lean#L48)

Definition

```lean
def sd_map (Q : X → X → Prop) (e f : X) (D : (X → Prop) → Prop)
    (G : (X → Prop) → X → Prop) :=
  (∀ {U}, D U → mc_state Q e f (G U)) ∧
    ∀ {U V W}, D U → D V → D W → sd_eq (mc_sum Q e f U V) W → sd_eq (mc_sum Q e f (G U) (G V)) (G W)
```

### [sd_extend](ReturnSignedLift.lean#L55)

Definition

```lean
def sd_extend (Q : X → X → Prop) (e f o : X) (G : (X → Prop) → X → Prop)
    (U : X → Prop) (x : X) :=
  ∃ A B, sd_rep Q e f o U A B ∧ mc_sum Q e f (G A) (mc_neg Q e f o (G B)) x
```

### [sd_remove](ReturnSignedLift.lean#L59)

Theorem

```lean
theorem sd_remove (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U (mc_neg Q e f o V)) V) U
```

### [sd_add_cancel](ReturnSignedLift.lean#L65)

Theorem

```lean
theorem sd_add_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (eq : sd_eq (mc_sum Q e f U W) (mc_sum Q e f V W)) : sd_eq U V
```

### [sd_balance](ReturnSignedLift.lean#L69)

Theorem

```lean
theorem sd_balance (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) (z : mc_state Q e f Z)
    (uw : sd_eq (mc_sum Q e f U W) P) (vz : sd_eq (mc_sum Q e f V Z) J)
    (cross : sd_eq (mc_sum Q e f P Z) (mc_sum Q e f J W)) : sd_eq U V
```

### [sd_independent](ReturnSignedLift.lean#L78)

Theorem

```lean
theorem sd_independent (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U)
    (a : sd_rep Q e f o U A₁ B₁) (b : sd_rep Q e f o U A₂ B₂) :
    sd_eq (mc_sum Q e f (G A₁) (mc_neg Q e f o (G B₁))) (mc_sum Q e f (G A₂) (mc_neg Q e f o (G B₂)))
```

## ReturnSignedExtend

### [sd_eval](ReturnSignedExtend.lean#L47)

Theorem

```lean
theorem sd_eval (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U) (r₁ : sd_rep Q e f o U A₁ B₁) :
    sd_eq (sd_extend Q e f o G U) (mc_sum Q e f (G A₁) (mc_neg Q e f o (G B₁)))
```

### [sd_image](ReturnSignedExtend.lean#L55)

Theorem

```lean
theorem sd_image (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U) :
    mc_state Q e f (sd_extend Q e f o G U)
```

### [sd_equation](ReturnSignedExtend.lean#L61)

Theorem

```lean
theorem sd_equation (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_state Q e f U) (r₁ : sd_rep Q e f o U A₁ B₁) :
    sd_eq (mc_sum Q e f (sd_extend Q e f o G U) (G B₁)) (G A₁)
```

### [sd_agree](ReturnSignedExtend.lean#L65)

Theorem

```lean
theorem sd_agree (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) (u : mc_pos Q e f o U) : sd_eq (sd_extend Q e f o G U) (G U)
```

### [sd_extend_map](ReturnSignedExtend.lean#L71)

Theorem

```lean
theorem sd_extend_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_pos Q e f o) G) :
    sd_map Q e f (mc_state Q e f) (sd_extend Q e f o G)
```

### [sd_unique](ReturnSignedExtend.lean#L92)

Theorem

```lean
theorem sd_unique (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_state Q e f) G) (j : sd_map Q e f (mc_state Q e f) G')
    (same : ∀ {A}, mc_pos Q e f o A → sd_eq (G A) (G' A)) (u : mc_state Q e f U) : sd_eq (G U) (G' U)
```

## ReturnSignedMaps

### [sd_maps_add](ReturnSignedMaps.lean#L47)

Theorem

```lean
theorem sd_maps_add (s : Start Q e f o) (g : sd_map Q e f (mc_state Q e f) G) (j : sd_map Q e f (mc_state Q e f) G') :
    sd_map Q e f (mc_state Q e f) (fun U => mc_sum Q e f (G U) (G' U))
```

### [sd_maps_comp](ReturnSignedMaps.lean#L54)

Theorem

```lean
theorem sd_maps_comp (g : sd_map Q e f (mc_state Q e f) G) (j : sd_map Q e f (mc_state Q e f) G') :
    sd_map Q e f (mc_state Q e f) (fun U => G' (G U))
```

### [sd_maps_id](ReturnSignedMaps.lean#L58)

Theorem

```lean
theorem sd_maps_id : sd_map Q e f (mc_state Q e f) (fun U => U)
```

### [sd_maps_congr](ReturnSignedMaps.lean#L60)

Theorem

```lean
theorem sd_maps_congr (s : Start Q e f o) (g : sd_map Q e f (mc_state Q e f) G) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (eq : sd_eq U V) : sd_eq (G U) (G V)
```

### [sd_transport](ReturnSignedMaps.lean#L66)

Theorem

```lean
theorem sd_transport (g : sd_map Q e f (mc_state Q e f) G)
    (same : ∀ {A}, mc_state Q e f A → sd_eq (G A) (G' A)) : sd_map Q e f (mc_state Q e f) G'
```

### [sd_maps_cone](ReturnSignedMaps.lean#L73)

Theorem

```lean
theorem sd_maps_cone (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    sd_map Q e f (mc_pos Q e f o) (pm_mul Q e f o U)
```

### [sd_maps_axis](ReturnSignedMaps.lean#L82)

Theorem

```lean
theorem sd_maps_axis (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    sd_map Q e f (mc_pos Q e f o) (fun A => sd_extend Q e f o (pm_mul Q e f o A) U)
```

### [sd_mul](ReturnSignedMaps.lean#L98)

Definition

```lean
def sd_mul (Q : X → X → Prop) (e f o : X) (U V : X → Prop) :=
  sd_extend Q e f o (fun A => sd_extend Q e f o (pm_mul Q e f o A) V) U
```

## ReturnSignedProduct

### [sd_right](ReturnSignedProduct.lean#L47)

Theorem

```lean
theorem sd_right (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (v : mc_state Q e f V) :
    sd_map Q e f (mc_state Q e f) (fun U => sd_mul Q e f o U V)
```

### [sd_product](ReturnSignedProduct.lean#L51)

Theorem

```lean
theorem sd_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) : mc_state Q e f (sd_mul Q e f o U V)
```

### [sd_restrict](ReturnSignedProduct.lean#L54)

Theorem

```lean
theorem sd_restrict (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (v : mc_state Q e f V) :
    sd_eq (sd_mul Q e f o U V) (sd_extend Q e f o (pm_mul Q e f o U) V)
```

### [sd_positive](ReturnSignedProduct.lean#L58)

Theorem

```lean
theorem sd_positive (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) : sd_eq (sd_mul Q e f o U V) (pm_mul Q e f o U V)
```

### [sd_left](ReturnSignedProduct.lean#L61)

Theorem

```lean
theorem sd_left (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_map Q e f (mc_state Q e f) (sd_mul Q e f o U)
```

### [sd_comm](ReturnSignedProduct.lean#L71)

Theorem

```lean
theorem sd_comm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) : sd_eq (sd_mul Q e f o U V) (sd_mul Q e f o V U)
```

### [sd_congr](ReturnSignedProduct.lean#L79)

Theorem

```lean
theorem sd_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (i : sd_eq U W) (j : sd_eq V Z) :
    sd_eq (sd_mul Q e f o U V) (sd_mul Q e f o W Z)
```

### [sd_distrib](ReturnSignedProduct.lean#L84)

Theorem

```lean
theorem sd_distrib (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (mc_sum Q e f U V) W) (mc_sum Q e f (sd_mul Q e f o U W) (sd_mul Q e f o V W))
```

### [sd_unit](ReturnSignedProduct.lean#L88)

Theorem

```lean
theorem sd_unit (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o U (mc_point Q e f e)) U
```

## ReturnSignedRing

### [sd_assoc](ReturnSignedRing.lean#L47)

Theorem

```lean
theorem sd_assoc (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (sd_mul Q e f o U V) W) (sd_mul Q e f o U (sd_mul Q e f o V W))
```

### [sd_zero_map](ReturnSignedRing.lean#L64)

Theorem

```lean
theorem sd_zero_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_state Q e f) G) : sd_eq (G (mc_point Q e f o)) (mc_point Q e f o)
```

### [sd_neg_map](ReturnSignedRing.lean#L70)

Theorem

```lean
theorem sd_neg_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (g : sd_map Q e f (mc_state Q e f) G) (u : mc_state Q e f U) :
    sd_eq (G (mc_neg Q e f o U)) (mc_neg Q e f o (G U))
```

### [sd_neg_congr](ReturnSignedRing.lean#L78)

Theorem

```lean
theorem sd_neg_congr (eq : sd_eq U V) : sd_eq (mc_neg Q e f o U) (mc_neg Q e f o V)
```

### [sd_neg_pair](ReturnSignedRing.lean#L86)

Theorem

```lean
theorem sd_neg_pair (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    sd_eq (sd_mul Q e f o (mc_neg Q e f o U) (mc_neg Q e f o V)) (sd_mul Q e f o U V)
```

## ReturnSignedPoint

### [sd_point_map](ReturnSignedPoint.lean#L49)

Theorem

```lean
theorem sd_point_map (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (g : sd_map Q e f (mc_state Q e f) G) (fx : Adjoint Q e f x x)
    (pos : ∀ a b, NormBelow Q e f o a → Times Q e f x a b →
      sd_eq (G (mc_point Q e f a)) (mc_point Q e f b))
    (fy : Adjoint Q e f y y) (xy : Times Q e f x y z) :
    sd_eq (G (mc_point Q e f y)) (mc_point Q e f z)
```

### [sd_point](ReturnSignedPoint.lean#L74)

Theorem

```lean
theorem sd_point (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y) (xy : Times Q e f x y z) :
    sd_eq (sd_mul Q e f o (mc_point Q e f x) (mc_point Q e f y)) (mc_point Q e f z)
```

### [sd_point_iff](ReturnSignedPoint.lean#L86)

Theorem

```lean
theorem sd_point_iff (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y) (fz : Adjoint Q e f z z) :
    Times Q e f x y z ↔
      sd_eq (sd_mul Q e f o (mc_point Q e f x) (mc_point Q e f y)) (mc_point Q e f z)
```

## ReturnSignedSquare

### [sd_stable](ReturnSignedSquare.lean#L49)

Theorem

```lean
theorem sd_stable (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (nn : ¬ ¬ sd_eq U V) : sd_eq U V
```

### [sd_nonpos](ReturnSignedSquare.lean#L58)

Theorem

```lean
theorem sd_nonpos (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) (miss : ¬ U o) :
    mc_pos Q e f o (mc_neg Q e f o U)
```

### [sd_square](ReturnSignedSquare.lean#L66)

Theorem

```lean
theorem sd_square (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : mc_pos Q e f o (sd_mul Q e f o U U)
```

### [sd_reduce_pos](ReturnSignedSquare.lean#L76)

Theorem

```lean
theorem sd_reduce_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (zero : sd_eq (sd_mul Q e f o U U) (mc_point Q e f o)) : sd_eq U (mc_point Q e f o)
```

### [sd_reduced](ReturnSignedSquare.lean#L85)

Theorem

```lean
theorem sd_reduced (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o U U) (mc_point Q e f o) ↔ sd_eq U (mc_point Q e f o)
```

## ReturnSignedInverse

### [sd_unit_left](ReturnSignedInverse.lean#L47)

Theorem

```lean
theorem sd_unit_left (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o (mc_point Q e f e) U) U
```

### [sd_undo](ReturnSignedInverse.lean#L50)

Theorem

```lean
theorem sd_undo (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) : sd_eq (sd_mul Q e f o U (sd_mul Q e f o V W)) W
```

### [sd_inverse_unique](ReturnSignedInverse.lean#L55)

Theorem

```lean
theorem sd_inverse_unique (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W)
    (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) (other : sd_eq (sd_mul Q e f o U W) (mc_point Q e f e)) : sd_eq W V
```

### [sd_inverse_pos](ReturnSignedInverse.lean#L61)

Theorem

```lean
theorem sd_inverse_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (v : mc_state Q e f V) (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) : mc_pos Q e f o V
```

### [sd_inverse_square](ReturnSignedInverse.lean#L66)

Theorem

```lean
theorem sd_inverse_square (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) : sd_eq (pm_mul Q e f o (sd_mul Q e f o U U) (sd_mul Q e f o V V)) (mc_point Q e f e)
```

### [sd_inverse](ReturnSignedInverse.lean#L76)

Theorem

```lean
theorem sd_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    pm_live Q e o (sd_mul Q e f o U U) ↔ ∃ V, mc_state Q e f V ∧
      sd_eq (sd_mul Q e f o U V) (mc_point Q e f e) ∧ sd_eq (sd_mul Q e f o V U) (mc_point Q e f e) ∧
      ∀ W, mc_state Q e f W → sd_eq (sd_mul Q e f o U W) (mc_point Q e f e) → sd_eq W V
```

### [sd_no_inverse_zero](ReturnSignedInverse.lean#L92)

Theorem

```lean
theorem sd_no_inverse_zero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (inv : sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) :
    ¬ sd_eq U (mc_point Q e f o)
```

## ReturnSignedCost

### [sd_inverse_cost](ReturnSignedCost.lean#L51)

Theorem

```lean
theorem sd_inverse_cost (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∀ U, mc_state Q e f U → ¬ sd_eq U (mc_point Q e f o) →
       ∃ V, mc_state Q e f V ∧ sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) ↔ pm_monotone_search
```

### [sd_total_cost](ReturnSignedCost.lean#L70)

Theorem

```lean
theorem sd_total_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V, mc_state Q e f U → mc_state Q e f V → (∀ x, U x → V x) ∨ ∀ x, V x → U x) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_decide_cost](ReturnSignedCost.lean#L82)

Theorem

```lean
theorem sd_decide_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V, mc_state Q e f U → mc_state Q e f V → sd_eq U V ∨ ¬ sd_eq U V) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_no_torsion](ReturnSignedCost.lean#L91)

Theorem

```lean
theorem sd_no_torsion (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (prod : sd_eq (sd_mul Q e f o U V) (mc_point Q e f o))
    (nz : ¬ sd_eq U (mc_point Q e f o)) : sd_eq V (mc_point Q e f o)
```

## ReturnSignedDomain

### [sd_domain_cost](ReturnSignedDomain.lean#L51)

Theorem

```lean
theorem sd_domain_cost (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) :
    (∀ U V, mc_state Q e f U → mc_state Q e f V → sd_eq (sd_mul Q e f o U V) (mc_point Q e f o) →
      sd_eq U (mc_point Q e f o) ∨ sd_eq V (mc_point Q e f o)) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_representation](ReturnSignedDomain.lean#L76)

Theorem

```lean
theorem sd_representation (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_state Q e f U → mc_real Q e f U) ↔ lub_complete Q e f
```

### [sd_frame_representation](ReturnSignedDomain.lean#L86)

Theorem

```lean
theorem sd_frame_representation (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    (∀ U, mc_state R E F U → mc_real R E F U) ↔
      rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_frame_unbounded](ReturnSignedDomain.lean#L94)

Theorem

```lean
theorem sd_frame_unbounded (p : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (t : rv_return K) : hr_unbounded R E F
```

### [sd_frame_domain](ReturnSignedDomain.lean#L100)

Theorem

```lean
theorem sd_frame_domain (p : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (t : rv_return K) :
    (∀ U V, mc_state R E F U → mc_state R E F V →
      sd_eq (sd_mul R E F O U V) (mc_point R E F O) →
      sd_eq U (mc_point R E F O) ∨ sd_eq V (mc_point R E F O)) ↔
    (∀ U, mc_state R E F U → mc_real R E F U)
```

## ReturnSignedBit

### [sd_bit](ReturnSignedBit.lean#L48)

Definition

```lean
def sd_bit (Q : X → X → Prop) (e f o : X) (P : Prop) :=
  mc_hull Q e f (lub_binary o e P)
```

### [sd_bit_one](ReturnSignedBit.lean#L51)

Theorem

```lean
theorem sd_bit_one (s : Start Q e f o) {P : Prop} (yes : P) :
    sd_eq (sd_bit Q e f o P) (mc_point Q e f e)
```

### [sd_bit_read](ReturnSignedBit.lean#L58)

Theorem

```lean
theorem sd_bit_read (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_bit Q e f o P e ↔ ¬ ¬ P
```

### [sd_bit_top](ReturnSignedBit.lean#L68)

Theorem

```lean
theorem sd_bit_top (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (sd_bit Q e f o P) (mc_point Q e f e) ↔ ¬ ¬ P
```

### [sd_bit_eq](ReturnSignedBit.lean#L76)

Theorem

```lean
theorem sd_bit_eq (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) :
    sd_eq (sd_bit Q e f o P) (sd_bit Q e f o B) ↔ (¬ ¬ P ↔ ¬ ¬ B)
```

### [sd_and](ReturnSignedBit.lean#L89)

Theorem

```lean
theorem sd_and (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) :
    sd_eq (pm_mul Q e f o (sd_bit Q e f o P) (sd_bit Q e f o B)) (sd_bit Q e f o (P ∧ B))
```

### [sd_bit_square](ReturnSignedBit.lean#L105)

Theorem

```lean
theorem sd_bit_square (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (pm_mul Q e f o (sd_bit Q e f o P) (sd_bit Q e f o P)) (sd_bit Q e f o P)
```

## ReturnSignedGates

### [sd_cases](ReturnSignedGates.lean#L49)

Theorem

```lean
theorem sd_cases (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (P : Prop) (yes : P → sd_eq U V) (no : ¬ P → sd_eq U V) : sd_eq U V
```

### [sd_neg_point](ReturnSignedGates.lean#L53)

Theorem

```lean
theorem sd_neg_point (s : Start Q e f o) (fx : Adjoint Q e f x x) (xy : Plus Q e f x y o) :
    sd_eq (mc_neg Q e f o (mc_point Q e f x)) (mc_point Q e f y)
```

### [sd_principal_inv](ReturnSignedGates.lean#L65)

Theorem

```lean
theorem sd_principal_inv (s : Start Q e f o) (fx : Adjoint Q e f x x)
    (eq : sd_eq U (mc_point Q e f x)) : sd_eq (mc_sum Q e f U (mc_neg Q e f o U)) (mc_point Q e f o)
```

### [sd_bit_inv](ReturnSignedGates.lean#L71)

Theorem

```lean
theorem sd_bit_inv (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) (mc_neg Q e f o (sd_bit Q e f o P))) (mc_point Q e f o)
```

### [sd_not](ReturnSignedGates.lean#L78)

Theorem

```lean
theorem sd_not (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) (sd_bit Q e f o (¬ P))) (mc_point Q e f e)
```

### [sd_not_unique](ReturnSignedGates.lean#L91)

Theorem

```lean
theorem sd_not_unique (h : rf_law Q e o) (s : Start Q e f o) (P : Prop) (u : mc_state Q e f U) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) U) (mc_point Q e f e) ↔ sd_eq U (sd_bit Q e f o (¬ P))
```

## ReturnSignedOr

### [sd_or](ReturnSignedOr.lean#L49)

Theorem

```lean
theorem sd_or (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) (sd_bit Q e f o B))
      (mc_sum Q e f (sd_bit Q e f o (P ∧ B)) (sd_bit Q e f o (P ∨ B)))
```

### [sd_or_unique](ReturnSignedOr.lean#L66)

Theorem

```lean
theorem sd_or_unique (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) (u : mc_state Q e f U) :
    sd_eq (mc_sum Q e f (pm_mul Q e f o (sd_bit Q e f o P) (sd_bit Q e f o B)) U)
      (mc_sum Q e f (sd_bit Q e f o P) (sd_bit Q e f o B)) ↔ sd_eq U (sd_bit Q e f o (P ∨ B))
```

### [sd_bit_stable](ReturnSignedOr.lean#L77)

Theorem

```lean
theorem sd_bit_stable (h : rf_law Q e o) (s : Start Q e f o) (P : Prop)
    (stable : ¬ ¬ P → P) : sd_bit Q e f o P e ↔ P
```

### [sd_reflection](ReturnSignedOr.lean#L83)

Theorem

```lean
theorem sd_reflection (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ P : Prop, sd_bit Q e f o P e → P) ↔ (∀ P : Prop, P ∨ ¬ P)
```

### [sd_bit_present](ReturnSignedOr.lean#L92)

Theorem

```lean
theorem sd_bit_present (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ P : Prop, mc_real Q e f (sd_bit Q e f o P)) ↔
      (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnSignedIdem

### [sd_idem_live](ReturnSignedIdem.lean#L48)

Theorem

```lean
theorem sd_idem_live (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (idem : sd_eq (pm_mul Q e f o U U) U)
    (live : pm_live Q e o U) : sd_eq U (mc_point Q e f e)
```

### [sd_idem](ReturnSignedIdem.lean#L56)

Theorem

```lean
theorem sd_idem (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (idem : sd_eq (pm_mul Q e f o U U) U) :
    sd_eq U (sd_bit Q e f o (U e))
```

### [sd_idem_iff](ReturnSignedIdem.lean#L71)

Theorem

```lean
theorem sd_idem_iff (h : rf_law Q e o) (s : Start Q e f o) :
    hr_unbounded Q e f ↔
      ∀ U, mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → sd_eq U (sd_bit Q e f o (U e))
```

### [sd_no_freeze_idem](ReturnSignedIdem.lean#L79)

Theorem

```lean
theorem sd_no_freeze_idem (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_state Q e f U → sd_eq (mc_sum Q e f U (mc_point Q e f e)) U → False) ↔
    (∀ U, mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → sd_eq U (sd_bit Q e f o (U e)))
```

### [sd_signed_idem](ReturnSignedIdem.lean#L85)

Theorem

```lean
theorem sd_signed_idem (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) :
    sd_eq (sd_mul Q e f o U U) U ↔ sd_eq U (sd_bit Q e f o (U e))
```

## ReturnSignedJoint

### [sd_fixed](ReturnSignedJoint.lean#L48)

Definition

```lean
def sd_fixed (Q : X → X → Prop) (e f o : X) :=
  ∀ U, mc_pos Q e f o U → sd_eq (pm_mul Q e f o U U) U → mc_real Q e f U
```

### [sd_fixed_unbounded](ReturnSignedJoint.lean#L51)

Theorem

```lean
theorem sd_fixed_unbounded (h : rf_law Q e o) (s : Start Q e f o)
    (test : sd_fixed Q e f o) : hr_unbounded Q e f
```

### [sd_fixed_iff](ReturnSignedJoint.lean#L62)

Theorem

```lean
theorem sd_fixed_iff (h : rf_law Q e o) (s : Start Q e f o) :
    sd_fixed Q e f o ↔ hr_unbounded Q e f ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

### [sd_joint](ReturnSignedJoint.lean#L75)

Theorem

```lean
theorem sd_joint (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_state Q e f U → mc_real Q e f U) ↔ hr_hit Q e o ∧ sd_fixed Q e f o
```

### [sd_selection](ReturnSignedJoint.lean#L86)

Theorem

```lean
theorem sd_selection (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    pm_local K e ↔ hr_hit R E O ∧ sd_fixed R E F O
```

### [sd_closed](ReturnSignedJoint.lean#L90)

Theorem

```lean
theorem sd_closed (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    rv_closed K ↔ hr_hit R E O ∧ sd_fixed R E F O
```

## ReturnSignedGap

### [sd_gap](ReturnSignedGap.lean#L50)

Theorem

```lean
theorem sd_gap {S : Nat → X → Prop} (j : hr_gap K L e f o S) :
    ¬ hr_hit (Links K) e o ∧
    (sd_fixed (Links K) e f o ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧
    ∃ U V, mc_state (Links K) e f U ∧ mc_state (Links K) e f V ∧
      ¬ U o ∧ ¬ V o ∧
      sd_eq (sd_mul (Links K) e f o U V) (mc_point (Links K) e f e) ∧
      ¬ mc_real (Links K) e f U ∧ ¬ mc_real (Links K) e f V
```

## ReturnSignedPair

### [sd_pair](ReturnSignedPair.lean#L50)

Theorem

```lean
theorem sd_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O b : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop)
      (G : X → Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      gp_copy (Links K) e C D E G ∧ G d b ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) L d ∧ bs_axis (Links C) E D b ∧
      (¬ hr_hit (Links K) e o ∧
        (sd_fixed (Links K) e f o ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧
        ∃ U V, mc_state (Links K) e f U ∧ mc_state (Links K) e f V ∧
          ¬ U o ∧ ¬ V o ∧
          sd_eq (sd_mul (Links K) e f o U V) (mc_point (Links K) e f e) ∧
          ¬ mc_real (Links K) e f U ∧ ¬ mc_real (Links K) e f V) ∧
      (¬ hr_hit (Links C) E O ∧
        (sd_fixed (Links C) E F O ↔ ∀ P : Prop, ¬ P ∨ ¬ ¬ P) ∧
        ∃ U V, mc_state (Links C) E F U ∧ mc_state (Links C) E F V ∧
          ¬ U O ∧ ¬ V O ∧
          sd_eq (sd_mul (Links C) E F O U V) (mc_point (Links C) E F E) ∧
          ¬ mc_real (Links C) E F U ∧ ¬ mc_real (Links C) E F V)
```

## ReturnSignedRecord

### [sd_record](ReturnSignedRecord.lean#L50)

Theorem

```lean
theorem sd_record (p : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ (X : Type) (Q : X → X → Prop) (e' f o : X), cx_frame K e Q e' f o →
        (rv_closed K ↔ hr_hit Q e' o ∧ sd_fixed Q e' f o) ∧
        ((∀ U, mc_state Q e' f U →
          sd_eq (mc_sum Q e' f U (mc_point Q e' f e')) U → False) ↔
          ∀ U, mc_pos Q e' f o U → sd_eq (pm_mul Q e' f o U U) U →
            sd_eq U (sd_bit Q e' f o (U e'))) ∧
        (∀ P : Prop, sd_bit Q e' f o P e' ↔ ¬ ¬ P) ∧
        (∀ P B : Prop,
          sd_eq (pm_mul Q e' f o (sd_bit Q e' f o P) (sd_bit Q e' f o B))
            (sd_bit Q e' f o (P ∧ B)) ∧
          sd_eq (mc_sum Q e' f (sd_bit Q e' f o P) (sd_bit Q e' f o (¬ P))) (mc_point Q e' f e') ∧
          sd_eq (mc_sum Q e' f (sd_bit Q e' f o P) (sd_bit Q e' f o B))
            (mc_sum Q e' f (sd_bit Q e' f o (P ∧ B)) (sd_bit Q e' f o (P ∨ B)))) ∧
        (rv_return K → ∀ U, mc_state Q e' f U →
          (pm_live Q e' o (sd_mul Q e' f o U U) ↔
            ∃ V, mc_state Q e' f V ∧
            sd_eq (sd_mul Q e' f o U V) (mc_point Q e' f e') ∧
            sd_eq (sd_mul Q e' f o V U) (mc_point Q e' f e') ∧
            ∀ W, mc_state Q e' f W → sd_eq (sd_mul Q e' f o U W) (mc_point Q e' f e') →
              sd_eq W V))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
