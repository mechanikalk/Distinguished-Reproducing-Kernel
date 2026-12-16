# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [complex-audit.json](complex-audit.json).

## ReturnComplexBase

### [cs_state](ReturnComplexBase.lean#L49)

Definition

```lean
def cs_state (Q : X → X → Prop) (e f : X) (α : (X → Prop) × (X → Prop)) :=
  mc_state Q e f α.1 ∧ mc_state Q e f α.2
```

### [cs_eq](ReturnComplexBase.lean#L52)

Definition

```lean
def cs_eq (α β : (X → Prop) × (X → Prop)) := sd_eq α.1 β.1 ∧ sd_eq α.2 β.2
```

### [cs_real](ReturnComplexBase.lean#L54)

Definition

```lean
def cs_real (Q : X → X → Prop) (e f o : X) (U : X → Prop) := (U, mc_point Q e f o)
```

### [cs_zero](ReturnComplexBase.lean#L56)

Definition

```lean
def cs_zero (Q : X → X → Prop) (e f o : X) := cs_real Q e f o (mc_point Q e f o)
```

### [cs_one](ReturnComplexBase.lean#L58)

Definition

```lean
def cs_one (Q : X → X → Prop) (e f o : X) := cs_real Q e f o (mc_point Q e f e)
```

### [cs_add](ReturnComplexBase.lean#L60)

Definition

```lean
def cs_add (Q : X → X → Prop) (e f : X) (α β : (X → Prop) × (X → Prop)) := (mc_sum Q e f α.1 β.1, mc_sum Q e f α.2 β.2)
```

### [cs_neg](ReturnComplexBase.lean#L62)

Definition

```lean
def cs_neg (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := (mc_neg Q e f o α.1, mc_neg Q e f o α.2)
```

### [cs_conj](ReturnComplexBase.lean#L64)

Definition

```lean
def cs_conj (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := (α.1, mc_neg Q e f o α.2)
```

### [cs_mul](ReturnComplexBase.lean#L66)

Definition

```lean
def cs_mul (Q : X → X → Prop) (e f o : X) (α β : (X → Prop) × (X → Prop)) :=
  (mc_sum Q e f (sd_mul Q e f o α.1 β.1) (mc_neg Q e f o (sd_mul Q e f o α.2 β.2)), mc_sum Q e f (sd_mul Q e f o α.1 β.2) (sd_mul Q e f o α.2 β.1))
```

### [cs_norm](ReturnComplexBase.lean#L69)

Definition

```lean
def cs_norm (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) :=
  mc_sum Q e f (sd_mul Q e f o α.1 α.1) (sd_mul Q e f o α.2 α.2)
```

### [cs_refl](ReturnComplexBase.lean#L72)

Theorem

```lean
theorem cs_refl : cs_eq α α
```

### [cs_symm](ReturnComplexBase.lean#L74)

Theorem

```lean
theorem cs_symm (ab : cs_eq α β) : cs_eq β α
```

### [cs_trans](ReturnComplexBase.lean#L76)

Theorem

```lean
theorem cs_trans (ab : cs_eq α β) (bc : cs_eq β γ) : cs_eq α γ
```

### [cs_valid](ReturnComplexBase.lean#L79)

Theorem

```lean
theorem cs_valid (a : cs_state Q e f α) (ab : cs_eq α β) : cs_state Q e f β
```

### [cs_zero_state](ReturnComplexBase.lean#L82)

Theorem

```lean
theorem cs_zero_state (s : Start Q e f o) : cs_state Q e f (cs_zero Q e f o)
```

### [cs_one_state](ReturnComplexBase.lean#L84)

Theorem

```lean
theorem cs_one_state (s : Start Q e f o) : cs_state Q e f (cs_one Q e f o)
```

### [cs_real_state](ReturnComplexBase.lean#L86)

Theorem

```lean
theorem cs_real_state (s : Start Q e f o) (u : mc_state Q e f U) : cs_state Q e f (cs_real Q e f o U)
```

### [cs_add_state](ReturnComplexBase.lean#L88)

Theorem

```lean
theorem cs_add_state (s : Start Q e f o) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_state Q e f (cs_add Q e f α β)
```

### [cs_conj_state](ReturnComplexBase.lean#L91)

Theorem

```lean
theorem cs_conj_state (s : Start Q e f o) (u : cs_state Q e f α) : cs_state Q e f (cs_conj Q e f o α)
```

### [cs_neg_state](ReturnComplexBase.lean#L93)

Theorem

```lean
theorem cs_neg_state (s : Start Q e f o) (u : cs_state Q e f α) : cs_state Q e f (cs_neg Q e f o α)
```

### [cs_mul_state](ReturnComplexBase.lean#L96)

Theorem

```lean
theorem cs_mul_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_state Q e f (cs_mul Q e f o α β)
```

## ReturnComplexDist

### [cs_neg_sum](ReturnComplexDist.lean#L49)

Theorem

```lean
theorem cs_neg_sum (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) :
    sd_eq (mc_neg Q e f o (mc_sum Q e f U V))
      (mc_sum Q e f (mc_neg Q e f o U) (mc_neg Q e f o V))
```

### [cs_distrib](ReturnComplexDist.lean#L64)

Theorem

```lean
theorem cs_distrib (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_mul Q e f o (cs_add Q e f α β) γ)
      (cs_add Q e f (cs_mul Q e f o α γ) (cs_mul Q e f o β γ))
```

## ReturnComplexAssoc

### [cs_ax_add_r](ReturnComplexAssoc.lean#L49)

Theorem

```lean
theorem cs_ax_add_r (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (a : mc_state Q e f A₁) (b : mc_state Q e f B₁)
    (c : mc_state Q e f A₂) (d : mc_state Q e f B₂) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (mc_sum Q e f (sd_mul Q e f o A₁ A₂)
        (sd_mul Q e f o B₁ B₂)) W)
      (mc_sum Q e f (sd_mul Q e f o A₁ (sd_mul Q e f o A₂ W))
        (sd_mul Q e f o B₁ (sd_mul Q e f o B₂ W)))
```

### [cs_ax_sub_r](ReturnComplexAssoc.lean#L59)

Theorem

```lean
theorem cs_ax_sub_r (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (a : mc_state Q e f A₁) (b : mc_state Q e f B₁)
    (c : mc_state Q e f A₂) (d : mc_state Q e f B₂) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o (mc_sum Q e f (sd_mul Q e f o A₁ A₂)
        (mc_neg Q e f o (sd_mul Q e f o B₁ B₂))) W)
      (mc_sum Q e f (sd_mul Q e f o A₁ (sd_mul Q e f o A₂ W))
        (mc_neg Q e f o (sd_mul Q e f o B₁ (sd_mul Q e f o B₂ W))))
```

### [cs_ax_add_l](ReturnComplexAssoc.lean#L72)

Theorem

```lean
theorem cs_ax_add_l (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o U (mc_sum Q e f V W))
      (mc_sum Q e f (sd_mul Q e f o U V) (sd_mul Q e f o U W))
```

### [cs_ax_sub_l](ReturnComplexAssoc.lean#L78)

Theorem

```lean
theorem cs_ax_sub_l (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (sd_mul Q e f o U (mc_sum Q e f V (mc_neg Q e f o W)))
      (mc_sum Q e f (sd_mul Q e f o U V) (mc_neg Q e f o (sd_mul Q e f o U W)))
```

### [cs_assoc](ReturnComplexAssoc.lean#L87)

Theorem

```lean
theorem cs_assoc (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_mul Q e f o (cs_mul Q e f o α β) γ)
      (cs_mul Q e f o α (cs_mul Q e f o β γ))
```

## ReturnComplexArithmetic

### [cs_add_congr](ReturnComplexArithmetic.lean#L47)

Theorem

```lean
theorem cs_add_congr (a : cs_eq α γ) (b : cs_eq β δ) :
    cs_eq (cs_add Q e f α β) (cs_add Q e f γ δ)
```

### [cs_neg_congr](ReturnComplexArithmetic.lean#L51)

Theorem

```lean
theorem cs_neg_congr (a : cs_eq α β) : cs_eq (cs_neg Q e f o α) (cs_neg Q e f o β)
```

### [cs_star_congr](ReturnComplexArithmetic.lean#L54)

Theorem

```lean
theorem cs_star_congr (a : cs_eq α β) : cs_eq (cs_conj Q e f o α) (cs_conj Q e f o β)
```

### [cs_mul_congr](ReturnComplexArithmetic.lean#L57)

Theorem

```lean
theorem cs_mul_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (a : cs_eq α γ) (b : cs_eq β δ) :
    cs_eq (cs_mul Q e f o α β) (cs_mul Q e f o γ δ)
```

### [cs_add_assoc](ReturnComplexArithmetic.lean#L63)

Theorem

```lean
theorem cs_add_assoc (s : Start Q e f o) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_add Q e f (cs_add Q e f α β) γ) (cs_add Q e f α (cs_add Q e f β γ))
```

### [cs_add_comm](ReturnComplexArithmetic.lean#L67)

Theorem

```lean
theorem cs_add_comm (s : Start Q e f o) : cs_eq (cs_add Q e f α β) (cs_add Q e f β α)
```

### [cs_add_zero](ReturnComplexArithmetic.lean#L70)

Theorem

```lean
theorem cs_add_zero (s : Start Q e f o) (u : cs_state Q e f α) : cs_eq (cs_add Q e f α (cs_zero Q e f o)) α
```

### [cs_add_neg](ReturnComplexArithmetic.lean#L73)

Theorem

```lean
theorem cs_add_neg (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_add Q e f α (cs_neg Q e f o α)) (cs_zero Q e f o)
```

### [cs_add_cancel](ReturnComplexArithmetic.lean#L76)

Theorem

```lean
theorem cs_add_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ)
    (eq : cs_eq (cs_add Q e f α β) (cs_add Q e f α γ)) : cs_eq β γ
```

### [cs_mul_comm](ReturnComplexArithmetic.lean#L80)

Theorem

```lean
theorem cs_mul_comm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_eq (cs_mul Q e f o α β) (cs_mul Q e f o β α)
```

### [cs_signed_zero](ReturnComplexArithmetic.lean#L84)

Theorem

```lean
theorem cs_signed_zero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o U (mc_point Q e f o)) (mc_point Q e f o)
```

### [cs_neg_zero](ReturnComplexArithmetic.lean#L87)

Theorem

```lean
theorem cs_neg_zero (s : Start Q e f o) : sd_eq (mc_neg Q e f o (mc_point Q e f o)) (mc_point Q e f o)
```

### [cs_scale](ReturnComplexArithmetic.lean#L91)

Theorem

```lean
theorem cs_scale (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : mc_state Q e f U) :
    cs_eq (cs_mul Q e f o α (cs_real Q e f o U)) (sd_mul Q e f o α.1 U,sd_mul Q e f o α.2 U)
```

### [cs_unit](ReturnComplexArithmetic.lean#L98)

Theorem

```lean
theorem cs_unit (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o α (cs_one Q e f o)) α
```

### [cs_absorb](ReturnComplexArithmetic.lean#L101)

Theorem

```lean
theorem cs_absorb (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o α (cs_zero Q e f o)) (cs_zero Q e f o)
```

### [cs_not_zero](ReturnComplexArithmetic.lean#L105)

Theorem

```lean
theorem cs_not_zero (s : Start Q e f o) : ¬ cs_eq (cs_one Q e f o) (cs_zero Q e f o)
```

## ReturnComplexConj

### [cs_star_star](ReturnComplexConj.lean#L47)

Theorem

```lean
theorem cs_star_star (s : Start Q e f o) (u : cs_state Q e f α) : cs_eq (cs_conj Q e f o (cs_conj Q e f o α)) α
```

### [cs_star_add](ReturnComplexConj.lean#L50)

Theorem

```lean
theorem cs_star_add (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_eq (cs_conj Q e f o (cs_add Q e f α β)) (cs_add Q e f (cs_conj Q e f o α) (cs_conj Q e f o β))
```

### [cs_star_mul](ReturnComplexConj.lean#L53)

Theorem

```lean
theorem cs_star_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : cs_eq (cs_conj Q e f o (cs_mul Q e f o α β)) (cs_mul Q e f o (cs_conj Q e f o α) (cs_conj Q e f o β))
```

### [cs_star_one](ReturnComplexConj.lean#L60)

Theorem

```lean
theorem cs_star_one (s : Start Q e f o) : cs_eq (cs_conj Q e f o (cs_one Q e f o)) (cs_one Q e f o)
```

### [cs_norm_pos](ReturnComplexConj.lean#L63)

Theorem

```lean
theorem cs_norm_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : mc_pos Q e f o (cs_norm Q e f o α)
```

### [cs_norm_congr](ReturnComplexConj.lean#L66)

Theorem

```lean
theorem cs_norm_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : cs_eq α β) : sd_eq (cs_norm Q e f o α) (cs_norm Q e f o β)
```

### [cs_factor](ReturnComplexConj.lean#L70)

Theorem

```lean
theorem cs_factor (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o α (cs_conj Q e f o α)) (cs_real Q e f o (cs_norm Q e f o α))
```

### [cs_real_mul](ReturnComplexConj.lean#L79)

Theorem

```lean
theorem cs_real_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    cs_eq (cs_mul Q e f o (cs_real Q e f o U) (cs_real Q e f o V)) (cs_real Q e f o (sd_mul Q e f o U V))
```

### [cs_norm_one](ReturnComplexConj.lean#L84)

Theorem

```lean
theorem cs_norm_one (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) : sd_eq (cs_norm Q e f o (cs_one Q e f o)) (mc_point Q e f e)
```

## ReturnComplexNorm

### [cs_shuffle](ReturnComplexNorm.lean#L47)

Theorem

```lean
theorem cs_shuffle (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_eq (cs_mul Q e f o (cs_mul Q e f o α β) (cs_mul Q e f o γ δ)) (cs_mul Q e f o (cs_mul Q e f o α γ) (cs_mul Q e f o β δ))
```

### [cs_norm_mul](ReturnComplexNorm.lean#L59)

Theorem

```lean
theorem cs_norm_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_norm Q e f o (cs_mul Q e f o α β)) (pm_mul Q e f o (cs_norm Q e f o α) (cs_norm Q e f o β))
```

### [cs_sum_zero](ReturnComplexNorm.lean#L74)

Theorem

```lean
theorem cs_sum_zero (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    sd_eq (mc_sum Q e f U V) (mc_point Q e f o) ↔ sd_eq U (mc_point Q e f o) ∧ sd_eq V (mc_point Q e f o)
```

### [cs_anisotropic](ReturnComplexNorm.lean#L86)

Theorem

```lean
theorem cs_anisotropic (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) :
    sd_eq (cs_norm Q e f o α) (mc_point Q e f o) ↔ cs_eq α (cs_zero Q e f o)
```

### [cs_unit_left](ReturnComplexNorm.lean#L91)

Theorem

```lean
theorem cs_unit_left (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_eq (cs_mul Q e f o (cs_one Q e f o) α) α
```

### [cs_undo](ReturnComplexNorm.lean#L94)

Theorem

```lean
theorem cs_undo (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (inv : cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)) :
    cs_eq (cs_mul Q e f o α (cs_mul Q e f o β γ)) γ
```

## ReturnComplexInverse

### [cs_inverse_unique](ReturnComplexInverse.lean#L47)

Theorem

```lean
theorem cs_inverse_unique (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ)
    (inv : cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)) (other : cs_eq (cs_mul Q e f o α γ) (cs_one Q e f o)) : cs_eq γ β
```

### [cs_inverse_live](ReturnComplexInverse.lean#L54)

Theorem

```lean
theorem cs_inverse_live (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β)
    (inv : cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)) : pm_live Q e o (cs_norm Q e f o α)
```

### [cs_inverse](ReturnComplexInverse.lean#L63)

Theorem

```lean
theorem cs_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) :
    pm_live Q e o (cs_norm Q e f o α) ↔ ∃ β, cs_state Q e f β ∧ cs_eq (cs_mul Q e f o α β) (cs_one Q e f o) ∧ cs_eq (cs_mul Q e f o β α) (cs_one Q e f o) ∧
      ∀ γ, cs_state Q e f γ → cs_eq (cs_mul Q e f o α γ) (cs_one Q e f o) → cs_eq γ β
```

### [cs_cancel](ReturnComplexInverse.lean#L83)

Theorem

```lean
theorem cs_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ)
    (live : pm_live Q e o (cs_norm Q e f o α)) (eq : cs_eq (cs_mul Q e f o α β) (cs_mul Q e f o α γ)) : cs_eq β γ
```

### [cs_live_nonzero](ReturnComplexInverse.lean#L90)

Theorem

```lean
theorem cs_live_nonzero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (live : pm_live Q e o (cs_norm Q e f o α)) :
    ¬ cs_eq α (cs_zero Q e f o)
```

## ReturnComplexPlane

### [cs_pair](ReturnComplexPlane.lean#L48)

Definition

```lean
def cs_pair (Q : X → X → Prop) (e f o : X) (α β γ δ : (X → Prop) × (X → Prop)) :=
  cs_add Q e f (cs_mul Q e f o α (cs_conj Q e f o γ)) (cs_mul Q e f o β (cs_conj Q e f o δ))
```

### [cs_length](ReturnComplexPlane.lean#L51)

Definition

```lean
def cs_length (Q : X → X → Prop) (e f o : X) (α β : (X → Prop) × (X → Prop)) := mc_sum Q e f (cs_norm Q e f o α) (cs_norm Q e f o β)
```

### [cs_inside](ReturnComplexPlane.lean#L54)

Definition

```lean
def cs_inside (Q : X → X → Prop) (e f : X) (U : X → Prop) :=
  ∃ t, lub_upper Q e f U t ∧ NormLess Q e t e
```

### [cs_pair_state](ReturnComplexPlane.lean#L57)

Theorem

```lean
theorem cs_pair_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_state Q e f (cs_pair Q e f o α β γ δ)
```

### [cs_length_pos](ReturnComplexPlane.lean#L62)

Theorem

```lean
theorem cs_length_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) : mc_pos Q e f o (cs_length Q e f o α β)
```

### [cs_diagonal](ReturnComplexPlane.lean#L65)

Theorem

```lean
theorem cs_diagonal (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_eq (cs_pair Q e f o α β α β) (cs_real Q e f o (cs_length Q e f o α β))
```

### [cs_plane_anisotropic](ReturnComplexPlane.lean#L70)

Theorem

```lean
theorem cs_plane_anisotropic (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_length Q e f o α β) (mc_point Q e f o) ↔ cs_eq α (cs_zero Q e f o) ∧ cs_eq β (cs_zero Q e f o)
```

### [cs_hermitian](ReturnComplexPlane.lean#L75)

Theorem

```lean
theorem cs_hermitian (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_eq (cs_conj Q e f o (cs_pair Q e f o α β γ δ)) (cs_pair Q e f o γ δ α β)
```

## ReturnComplexMargin

### [cs_real_bound](ReturnComplexMargin.lean#L49)

Theorem

```lean
theorem cs_real_bound (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (inside : cs_inside Q e f (cs_norm Q e f o α)) :
    cs_inside Q e f α.1
```

### [cs_positive_square](ReturnComplexMargin.lean#L76)

Theorem

```lean
theorem cs_positive_square (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (ux : U x) (ox : NormLess Q e o x) :
    pm_live Q e o (sd_mul Q e f o U U)
```

### [cs_margin](ReturnComplexMargin.lean#L89)

Theorem

```lean
theorem cs_margin (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (inside : cs_inside Q e f (cs_norm Q e f o α)) :
    pm_live Q e o (cs_norm Q e f o (cs_add Q e f (cs_one Q e f o) (cs_neg Q e f o α)))
```

## ReturnComplexEval

### [cs_eval](ReturnComplexEval.lean#L49)

Definition

```lean
def cs_eval (Q : X → X → Prop) (e f i x : X) (α : (X → Prop) × (X → Prop)) :=
  ∃ a b, Cartesian Q e f i x a b ∧ sd_eq α.1 (mc_point Q e f a) ∧ sd_eq α.2 (mc_point Q e f b)
```

### [cs_eval_state](ReturnComplexEval.lean#L52)

Theorem

```lean
theorem cs_eval_state (s : Start Q e f o) (xa : cs_eval Q e f i x α) :
    cs_state Q e f α
```

### [cs_eval_radial](ReturnComplexEval.lean#L58)

Theorem

```lean
theorem cs_eval_radial (_s : Start Q e f o) (xa : cs_eval Q e f i x α) :
    Radial Q e x
```

### [cs_eval_congr](ReturnComplexEval.lean#L63)

Theorem

```lean
theorem cs_eval_congr (xa : cs_eval Q e f i x α) (eq : cs_eq α β) :
    cs_eval Q e f i x β
```

### [cs_eval_unique](ReturnComplexEval.lean#L68)

Theorem

```lean
theorem cs_eval_unique (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (xb : cs_eval Q e f i x β) : cs_eq α β
```

### [cs_eval_pin](ReturnComplexEval.lean#L75)

Theorem

```lean
theorem cs_eval_pin (s : Start Q e f o) (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y)
    (ux : sd_eq U (mc_point Q e f x)) (uy : sd_eq U (mc_point Q e f y)) : x=y
```

### [cs_eval_inj](ReturnComplexEval.lean#L81)

Theorem

```lean
theorem cs_eval_inj (s : Start Q e f o) (xa : cs_eval Q e f i x α)
    (ya : cs_eval Q e f i y α) : x=y
```

### [cs_eval_eq](ReturnComplexEval.lean#L89)

Theorem

```lean
theorem cs_eval_eq (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) : x=y ↔ cs_eq α β
```

### [cs_eval_total](ReturnComplexEval.lean#L93)

Theorem

```lean
theorem cs_eval_total (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (rx : Radial Q e x) : ∃ α, cs_eval Q e f i x α
```

### [cs_eval_real](ReturnComplexEval.lean#L98)

Theorem

```lean
theorem cs_eval_real (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (fx : Adjoint Q e f x x) :
    cs_eval Q e f i x (cs_real Q e f o (mc_point Q e f x))
```

### [cs_eval_zero](ReturnComplexEval.lean#L103)

Theorem

```lean
theorem cs_eval_zero (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    cs_eval Q e f i o (cs_zero Q e f o)
```

### [cs_eval_one](ReturnComplexEval.lean#L107)

Theorem

```lean
theorem cs_eval_one (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    cs_eval Q e f i e (cs_one Q e f o)
```

### [cs_eval_phase](ReturnComplexEval.lean#L111)

Theorem

```lean
theorem cs_eval_phase (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    cs_eval Q e f i i (mc_point Q e f o,mc_point Q e f e)
```

### [cs_eval_image](ReturnComplexEval.lean#L115)

Theorem

```lean
theorem cs_eval_image (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    (∃ x, cs_eval Q e f i x α) ↔ mc_real Q e f α.1 ∧ mc_real Q e f α.2
```

### [cs_eval_onto](ReturnComplexEval.lean#L124)

Theorem

```lean
theorem cs_eval_onto (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    (∀ α, cs_state Q e f α → ∃ x, cs_eval Q e f i x α) ↔
    (∀ U, mc_state Q e f U → mc_real Q e f U)
```

### [cs_eval_joint](ReturnComplexEval.lean#L133)

Theorem

```lean
theorem cs_eval_joint (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    (∀ α, cs_state Q e f α → ∃ x, cs_eval Q e f i x α) ↔
    hr_hit Q e o ∧ sd_fixed Q e f o
```

### [cs_eval_closed](ReturnComplexEval.lean#L138)

Theorem

```lean
theorem cs_eval_closed (h : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (ph : AxialPhase R E F O I) :
    (∀ α, cs_state R E F α → ∃ x, cs_eval R E F I x α) ↔ rv_closed K
```

## ReturnComplexEvalOps

### [cs_eval_sum](ReturnComplexEvalOps.lean#L47)

Theorem

```lean
theorem cs_eval_sum (s : Start Q e f o)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y)
    (ax : sd_eq U (mc_point Q e f x)) (by' : sd_eq V (mc_point Q e f y))
    (xy : Plus Q e f x y z) : sd_eq (mc_sum Q e f U V) (mc_point Q e f z)
```

### [cs_eval_minus](ReturnComplexEvalOps.lean#L53)

Theorem

```lean
theorem cs_eval_minus (s : Start Q e f o) (fx : Adjoint Q e f x x)
    (ax : sd_eq U (mc_point Q e f x)) (xy : Plus Q e f x y o) :
    sd_eq (mc_neg Q e f o U) (mc_point Q e f y)
```

### [cs_eval_add_value](ReturnComplexEvalOps.lean#L58)

Theorem

```lean
theorem cs_eval_add_value (s : Start Q e f o)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) (xy : Plus Q e f x y z) :
    cs_eval Q e f i z (cs_add Q e f α β)
```

### [cs_eval_add](ReturnComplexEvalOps.lean#L67)

Theorem

```lean
theorem cs_eval_add (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) (zc : cs_eval Q e f i z γ) :
    Plus Q e f x y z ↔ cs_eq (cs_add Q e f α β) γ
```

### [cs_eval_neg_value](ReturnComplexEvalOps.lean#L77)

Theorem

```lean
theorem cs_eval_neg_value (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (xy : Plus Q e f x y o) :
    cs_eval Q e f i y (cs_neg Q e f o α)
```

### [cs_eval_neg](ReturnComplexEvalOps.lean#L88)

Theorem

```lean
theorem cs_eval_neg (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) :
    Plus Q e f x y o ↔ cs_eq (cs_neg Q e f o α) β
```

### [cs_eval_conj_value](ReturnComplexEvalOps.lean#L100)

Theorem

```lean
theorem cs_eval_conj_value (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (xy : Adjoint Q e f x y) :
    cs_eval Q e f i y (cs_conj Q e f o α)
```

### [cs_eval_conj](ReturnComplexEvalOps.lean#L112)

Theorem

```lean
theorem cs_eval_conj (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) :
    Adjoint Q e f x y ↔ cs_eq (cs_conj Q e f o α) β
```

### [cs_eval_product](ReturnComplexEvalOps.lean#L120)

Theorem

```lean
theorem cs_eval_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y)
    (ax : sd_eq U (mc_point Q e f x)) (by' : sd_eq V (mc_point Q e f y))
    (xy : Times Q e f x y z) : sd_eq (sd_mul Q e f o U V) (mc_point Q e f z)
```

### [cs_eval_mul_value](ReturnComplexEvalOps.lean#L127)

Theorem

```lean
theorem cs_eval_mul_value (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β)
    (xy : Times Q e f x y z) : cs_eval Q e f i z (cs_mul Q e f o α β)
```

### [cs_eval_mul](ReturnComplexEvalOps.lean#L148)

Theorem

```lean
theorem cs_eval_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β)
    (zc : cs_eval Q e f i z γ) :
    Times Q e f x y z ↔ cs_eq (cs_mul Q e f o α β) γ
```

## ReturnComplexEvalGraph

### [cs_eval_inverse](ReturnComplexEvalGraph.lean#L49)

Theorem

```lean
theorem cs_eval_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) :
    Projective.inverse Q e x y ↔ cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)
```

### [cs_eval_cube](ReturnComplexEvalGraph.lean#L55)

Theorem

```lean
theorem cs_eval_cube (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (zc : cs_eval Q e f i z γ) :
    Cube Q e x z ↔ cs_eq (cs_mul Q e f o (cs_mul Q e f o α α) α) γ
```

### [cs_eval_pair](ReturnComplexEvalGraph.lean#L69)

Theorem

```lean
theorem cs_eval_pair (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β)
    (zc : cs_eval Q e f i z γ) :
    Projective.pairing Q e x y z ↔ cs_eq (cs_mul Q e f o α (cs_conj Q e f o β)) γ
```

### [cs_eval_norm_value](ReturnComplexEvalGraph.lean#L82)

Theorem

```lean
theorem cs_eval_norm_value (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α)
    (xx : Projective.pairing Q e x x z) : sd_eq (cs_norm Q e f o α) (mc_point Q e f z)
```

### [cs_eval_norm](ReturnComplexEvalGraph.lean#L96)

Theorem

```lean
theorem cs_eval_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (fz : Adjoint Q e f z z) :
    Projective.pairing Q e x x z ↔ sd_eq (cs_norm Q e f o α) (mc_point Q e f z)
```

### [cs_eval_interior](ReturnComplexEvalGraph.lean#L108)

Theorem

```lean
theorem cs_eval_interior (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) :
    UnitInterior Q x ↔
      (∀ t, cs_norm Q e f o α t → mc_point Q e f e t) ∧ ¬ cs_norm Q e f o α e
```

### [cs_eval_graph](ReturnComplexEvalGraph.lean#L127)

Theorem

```lean
theorem cs_eval_graph (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) :
    ∃ i, AxialPhase Q e f o i ∧
      (∀ x, Radial Q e x → ∃ α, cs_eval Q e f i x α) ∧
      cs_eval Q e f i o (cs_zero Q e f o) ∧ cs_eval Q e f i e (cs_one Q e f o) ∧
      (∀ x α, cs_eval Q e f i x α → cs_state Q e f α) ∧
      (∀ x y α β, cs_eval Q e f i x α → cs_eval Q e f i y β →
        (x=y ↔ cs_eq α β) ∧ (Adjoint Q e f x y ↔ cs_eq (cs_conj Q e f o α) β) ∧
        ∀ z γ, cs_eval Q e f i z γ →
          (Projective.plus Q e x y z ↔ cs_eq (cs_add Q e f α β) γ) ∧
          (Projective.times Q e x y z ↔ cs_eq (cs_mul Q e f o α β) γ) ∧
          (Projective.pairing Q e x y z ↔ cs_eq (cs_mul Q e f o α (cs_conj Q e f o β)) γ)) ∧
      ((∀ α, cs_state Q e f α → ∃ x, cs_eval Q e f i x α) ↔
        hr_hit Q e o ∧ sd_fixed Q e f o)
```

## ReturnComplexGrid

### [cs_grid](ReturnComplexGrid.lean#L49)

Definition

```lean
def cs_grid (Q : X → X → Prop) (e f i x : X) (α β : (X → Prop) × (X → Prop)) :=
  ∃ a b, Grid Q e f a b x ∧ cs_eval Q e f i a α ∧ cs_eval Q e f i b β
```

### [cs_grid_total](ReturnComplexGrid.lean#L52)

Theorem

```lean
theorem cs_grid_total (s : Start Q e f o) (ph : AxialPhase Q e f o i) (x : X) :
    ∃ α β, cs_grid Q e f i x α β
```

### [cs_grid_states](ReturnComplexGrid.lean#L59)

Theorem

```lean
theorem cs_grid_states (s : Start Q e f o) (tx : cs_grid Q e f i x α β) :
    cs_state Q e f α ∧ cs_state Q e f β
```

### [cs_grid_pair](ReturnComplexGrid.lean#L64)

Theorem

```lean
theorem cs_grid_pair (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (tx : cs_grid Q e f i x α β) (ty : cs_grid Q e f i y γ δ)
    (xy : Projective.pairing Q e x y z) :
    cs_eval Q e f i z (cs_pair Q e f o α β γ δ)
```

### [cs_grid_inside](ReturnComplexGrid.lean#L80)

Theorem

```lean
theorem cs_grid_inside (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (tx : cs_grid Q e f i x α β) :
    UnitInterior Q x ↔ cs_inside Q e f (cs_length Q e f o α β)
```

## ReturnComplexGramPolar

### [cs_gram_dot](ReturnComplexGramPolar.lean#L49)

Theorem

```lean
theorem cs_gram_dot (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1
      (mc_sum Q e f (sd_mul Q e f o α.1 β.1) (sd_mul Q e f o α.2 β.2))
```

### [cs_gram_swap](ReturnComplexGramPolar.lean#L57)

Theorem

```lean
theorem cs_gram_swap (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1
      (cs_mul Q e f o β (cs_conj Q e f o α)).1
```

### [cs_gram_minus](ReturnComplexGramPolar.lean#L65)

Theorem

```lean
theorem cs_gram_minus (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_mul Q e f o α (cs_conj Q e f o (cs_neg Q e f o β))).1
      (mc_neg Q e f o (cs_mul Q e f o α (cs_conj Q e f o β)).1)
```

### [cs_gram_neg_norm](ReturnComplexGramPolar.lean#L76)

Theorem

```lean
theorem cs_gram_neg_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) :
    sd_eq (cs_norm Q e f o (cs_neg Q e f o α)) (cs_norm Q e f o α)
```

### [cs_gram_star_norm](ReturnComplexGramPolar.lean#L81)

Theorem

```lean
theorem cs_gram_star_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) :
    sd_eq (cs_norm Q e f o (cs_conj Q e f o α)) (cs_norm Q e f o α)
```

### [cs_gram_row](ReturnComplexGramPolar.lean#L87)

Theorem

```lean
theorem cs_gram_row (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) :
    cs_eq (cs_mul Q e f o γ (cs_conj Q e f o (cs_add Q e f α β)))
      (cs_add Q e f (cs_mul Q e f o γ (cs_conj Q e f o α))
        (cs_mul Q e f o γ (cs_conj Q e f o β)))
```

### [cs_gram_polar](ReturnComplexGramPolar.lean#L101)

Theorem

```lean
theorem cs_gram_polar (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (dot : sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1 U) :
    sd_eq (cs_norm Q e f o (cs_add Q e f α β))
      (mc_sum Q e f (cs_length Q e f o α β) (mc_sum Q e f U U))
```

## ReturnComplexGramBalance

### [cs_gram_cross](ReturnComplexGramBalance.lean#L50)

Theorem

```lean
theorem cs_gram_cross (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    cs_eq (cs_mul Q e f o (cs_mul Q e f o α (cs_conj Q e f o γ))
        (cs_conj Q e f o (cs_mul Q e f o β (cs_conj Q e f o δ))))
      (cs_mul Q e f o (cs_mul Q e f o α δ) (cs_conj Q e f o (cs_mul Q e f o β γ)))
```

### [cs_gram_cancel](ReturnComplexGramBalance.lean#L70)

Theorem

```lean
theorem cs_gram_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : mc_state Q e f U) (v : mc_state Q e f V) (w : mc_state Q e f W) :
    sd_eq (mc_sum Q e f (mc_sum Q e f U (mc_sum Q e f W W))
        (mc_sum Q e f V (mc_sum Q e f (mc_neg Q e f o W) (mc_neg Q e f o W))))
      (mc_sum Q e f U V)
```

### [cs_gram_balance](ReturnComplexGramBalance.lean#L84)

Theorem

```lean
theorem cs_gram_balance (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (cross : sd_eq (cs_mul Q e f o α (cs_conj Q e f o β)).1
      (cs_mul Q e f o γ (cs_conj Q e f o δ)).1) :
    sd_eq (mc_sum Q e f (cs_norm Q e f o (cs_add Q e f α β))
        (cs_norm Q e f o (cs_add Q e f γ (cs_neg Q e f o δ))))
      (mc_sum Q e f (cs_length Q e f o α β) (cs_length Q e f o γ δ))
```

## ReturnComplexGramProduct

### [cs_gram_collect](ReturnComplexGramProduct.lean#L48)

Theorem

```lean
theorem cs_gram_collect (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) (z : mc_pos Q e f o Z) :
    sd_eq (mc_sum Q e f
        (mc_sum Q e f (pm_mul Q e f o U W) (pm_mul Q e f o V Z))
        (mc_sum Q e f (pm_mul Q e f o U Z) (pm_mul Q e f o V W)))
      (pm_mul Q e f o (mc_sum Q e f U V) (mc_sum Q e f W Z))
```

### [cs_gram_pair_norm](ReturnComplexGramProduct.lean#L65)

Theorem

```lean
theorem cs_gram_pair_norm (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    sd_eq (cs_norm Q e f o (cs_mul Q e f o α (cs_conj Q e f o β)))
      (pm_mul Q e f o (cs_norm Q e f o α) (cs_norm Q e f o β))
```

### [cs_gram_product](ReturnComplexGramProduct.lean#L74)

Theorem

```lean
theorem cs_gram_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    sd_eq (mc_sum Q e f
        (cs_length Q e f o (cs_mul Q e f o α (cs_conj Q e f o γ))
          (cs_mul Q e f o β (cs_conj Q e f o δ)))
        (cs_length Q e f o (cs_mul Q e f o α δ) (cs_mul Q e f o β γ)))
      (pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ))
```

## ReturnComplexGram

### [cs_gram_identity](ReturnComplexGram.lean#L49)

Theorem

```lean
theorem cs_gram_identity (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    sd_eq (mc_sum Q e f (cs_norm Q e f o (cs_pair Q e f o α β γ δ))
        (cs_norm Q e f o (cs_add Q e f (cs_mul Q e f o α δ)
          (cs_neg Q e f o (cs_mul Q e f o β γ)))))
      (pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ))
```

### [cs_gram_le](ReturnComplexGram.lean#L62)

Theorem

```lean
theorem cs_gram_le (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    ∀ x, cs_norm Q e f o (cs_pair Q e f o α β γ δ) x →
      pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ) x
```

### [cs_gram_diff_zero](ReturnComplexGram.lean#L73)

Theorem

```lean
theorem cs_gram_diff_zero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_eq (cs_add Q e f α (cs_neg Q e f o β)) (cs_zero Q e f o) ↔ cs_eq α β
```

### [cs_gram_equal](ReturnComplexGram.lean#L86)

Theorem

```lean
theorem cs_gram_equal (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ) :
    sd_eq (cs_norm Q e f o (cs_pair Q e f o α β γ δ))
      (pm_mul Q e f o (cs_length Q e f o α β) (cs_length Q e f o γ δ)) ↔
      cs_eq (cs_mul Q e f o α δ) (cs_mul Q e f o β γ)
```

### [cs_gram_contract](ReturnComplexGram.lean#L109)

Theorem

```lean
theorem cs_gram_contract (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (k : lub_upper Q e f (cs_length Q e f o γ δ) e) :
    ∀ x, cs_norm Q e f o (cs_pair Q e f o α β γ δ) x → cs_length Q e f o α β x
```

### [cs_gram_inside](ReturnComplexGram.lean#L121)

Theorem

```lean
theorem cs_gram_inside (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (u : cs_state Q e f α) (v : cs_state Q e f β)
    (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (i : cs_inside Q e f (cs_length Q e f o α β))
    (k : cs_inside Q e f (cs_length Q e f o γ δ)) :
    cs_inside Q e f (cs_norm Q e f o (cs_pair Q e f o α β γ δ))
```

## ReturnComplexStep

### [cs_cube](ReturnComplexStep.lean#L47)

Definition

```lean
def cs_cube (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := cs_mul Q e f o (cs_mul Q e f o α α) α
```

### [cs_weight](ReturnComplexStep.lean#L49)

Definition

```lean
def cs_weight (Q : X → X → Prop) (e f o : X) (α : (X → Prop) × (X → Prop)) := cs_cube Q e f o (cs_add Q e f (cs_one Q e f o) α)
```

### [cs_step](ReturnComplexStep.lean#L53)

Definition

```lean
def cs_step (Q : X → X → Prop) (e f o : X) (α β γ : (X → Prop) × (X → Prop)) :=
  cs_eq (cs_mul Q e f o (cs_weight Q e f o α) β) γ
```

### [cs_cube_state](ReturnComplexStep.lean#L56)

Theorem

```lean
theorem cs_cube_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_state Q e f (cs_cube Q e f o α)
```

### [cs_cube_congr](ReturnComplexStep.lean#L59)

Theorem

```lean
theorem cs_cube_congr (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : cs_eq α β) :
    cs_eq (cs_cube Q e f o α) (cs_cube Q e f o β)
```

### [cs_cube_product](ReturnComplexStep.lean#L63)

Theorem

```lean
theorem cs_cube_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_eq (cs_mul Q e f o (cs_cube Q e f o α) (cs_cube Q e f o β)) (cs_cube Q e f o (cs_mul Q e f o α β))
```

### [cs_cube_one](ReturnComplexStep.lean#L71)

Theorem

```lean
theorem cs_cube_one (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) : cs_eq (cs_cube Q e f o (cs_one Q e f o)) (cs_one Q e f o)
```

### [cs_cube_live](ReturnComplexStep.lean#L75)

Theorem

```lean
theorem cs_cube_live (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : pm_live Q e o (cs_norm Q e f o α)) :
    pm_live Q e o (cs_norm Q e f o (cs_cube Q e f o α))
```

### [cs_weight_state](ReturnComplexStep.lean#L82)

Theorem

```lean
theorem cs_weight_state (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) : cs_state Q e f (cs_weight Q e f o α)
```

### [cs_forward_iff](ReturnComplexStep.lean#L85)

Theorem

```lean
theorem cs_forward_iff (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) :
    cs_step Q e f o α (cs_one Q e f o) δ ↔ cs_eq (cs_weight Q e f o α) δ
```

### [cs_step_section](ReturnComplexStep.lean#L91)

Theorem

```lean
theorem cs_step_section (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) :
    cs_step Q e f o α β γ ↔ ∃ δ, cs_step Q e f o α (cs_one Q e f o) δ ∧ cs_eq (cs_mul Q e f o δ β) γ
```

## ReturnComplexOrient

### [cs_step_pole](ReturnComplexOrient.lean#L48)

Theorem

```lean
theorem cs_step_pole (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) :
    cs_step Q e f o (cs_neg Q e f o (cs_one Q e f o)) (cs_one Q e f o) (cs_zero Q e f o) ∧
      ∀ β, cs_state Q e f β → ¬ cs_step Q e f o (cs_neg Q e f o (cs_one Q e f o)) β (cs_one Q e f o)
```

### [cs_reverse](ReturnComplexOrient.lean#L63)

Theorem

```lean
theorem cs_reverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (a : cs_inside Q e f (cs_norm Q e f o α)) :
    ∃ δ, cs_state Q e f δ ∧ cs_step Q e f o (cs_neg Q e f o α) δ (cs_one Q e f o) ∧
      ∀ ε, cs_state Q e f ε → cs_step Q e f o (cs_neg Q e f o α) ε (cs_one Q e f o) → cs_eq ε δ
```

### [cs_two_sections](ReturnComplexOrient.lean#L73)

Theorem

```lean
theorem cs_two_sections (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ) (j : cs_state Q e f δ)
    (a : cs_inside Q e f (cs_length Q e f o α β)) (b : cs_inside Q e f (cs_length Q e f o γ δ)) :
    (∃ ε, cs_state Q e f ε ∧ cs_step Q e f o (cs_pair Q e f o α β γ δ) (cs_one Q e f o) ε ∧
      ∀ ζ, cs_step Q e f o (cs_pair Q e f o α β γ δ) (cs_one Q e f o) ζ → cs_eq ζ ε) ∧
    (∃ ε, cs_state Q e f ε ∧ cs_step Q e f o (cs_neg Q e f o (cs_pair Q e f o α β γ δ)) ε (cs_one Q e f o) ∧
      ∀ ζ, cs_state Q e f ζ → cs_step Q e f o (cs_neg Q e f o (cs_pair Q e f o α β γ δ)) ζ (cs_one Q e f o) → cs_eq ζ ε)
```

## ReturnComplexRead

### [cs_scale_forward](ReturnComplexRead.lean#L48)

Theorem

```lean
theorem cs_scale_forward (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (pair : Projective.pairing Q e x y z)
    (val : cs_eval Q e f i z α) (read : cs_eval Q e f i d δ) :
    Dual Q e true x y d ↔ cs_step Q e f o α (cs_one Q e f o) δ
```

### [cs_eval_cube_value](ReturnComplexRead.lean#L64)

Theorem

```lean
theorem cs_eval_cube_value (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (val : cs_eval Q e f i a α) (cu : Cube Q e a b) :
    cs_eval Q e f i b (cs_cube Q e f o α)
```

### [cs_eval_gap](ReturnComplexRead.lean#L71)

Theorem

```lean
theorem cs_eval_gap (s : Start Q e f o) (ph : AxialPhase Q e f o i) (val : cs_eval Q e f i z α) (za : Plus Q e f z a e) :
    cs_eval Q e f i a (cs_add Q e f (cs_one Q e f o) (cs_neg Q e f o α))
```

### [cs_scale_reverse](ReturnComplexRead.lean#L84)

Theorem

```lean
theorem cs_scale_reverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (pair : Projective.pairing Q e x y z)
    (val : cs_eval Q e f i z α) (read : cs_eval Q e f i d δ) (inside : UnitInterior Q z) :
    Dual Q e false x y d ↔ cs_step Q e f o (cs_neg Q e f o α) δ (cs_one Q e f o)
```

### [cs_chart_read](ReturnComplexRead.lean#L109)

Theorem

```lean
theorem cs_chart_read (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (ph : AxialPhase Q e f o i) (obs : rf_observe Q e K L)
    (tx : cs_grid Q e f i x α β) (ty : cs_grid Q e f i y γ δ) (dv : cs_eval Q e f i d ζ) :
    (K x y d ↔ cs_step Q e f o (cs_pair Q e f o α β γ δ) (cs_one Q e f o) ζ) ∧
    (UnitInterior Q x → UnitInterior Q y →
      (L x y d ↔ cs_step Q e f o (cs_neg Q e f o (cs_pair Q e f o α β γ δ)) ζ (cs_one Q e f o)))
```

## ReturnComplexFaceBase

### [cs_face_neg](ReturnComplexFaceBase.lean#L48)

Definition

```lean
def cs_face_neg (Q : X → X → Prop) (y b : X) :=
  ∃ o, Origin Q o ∧ IntrinsicSum Q y b o
```

### [cs_face_turn](ReturnComplexFaceBase.lean#L53)

Definition

```lean
def cs_face_turn (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (x y z : X) :=
  ∃ b, cs_face_neg Q y b ∧ ∃ a, K x b a ∧ FlipLabel Q e a z
```

### [cs_face_other](ReturnComplexFaceBase.lean#L57)

Definition

```lean
def cs_face_other (K : X → X → X → Prop) (x y z : X) :=
  ∃ o e, ConstantRow K o e ∧ cs_face_turn (Links K) e K x y z
```

### [cs_face_at](ReturnComplexFaceBase.lean#L60)

Theorem

```lean
theorem cs_face_at (g : gr_base Q e o M) :
    cs_face_neg Q y b ↔ po_neg Q o y b
```

### [cs_face_action](ReturnComplexFaceBase.lean#L67)

Theorem

```lean
theorem cs_face_action (q : po_datum Q) :
    Bridge Q Q (cs_face_neg Q) ∧ (∀ x y, cs_face_neg Q x y → cs_face_neg Q y x) ∧
      ∀ x y, cs_face_neg Q x y → (UnitInterior Q x ↔ UnitInterior Q y)
```

### [cs_face_core](ReturnComplexFaceBase.lean#L82)

Theorem

```lean
theorem cs_face_core (q : po_datum Q) :
    Equivalent (cs_face_neg (po_core Q)) (cs_face_neg Q) ∧
    Equivalent (FlipLabel (po_core Q) e) (FlipLabel Q e)
```

## ReturnComplexFaceColumn

### [cs_face_scalar](ReturnComplexFaceColumn.lean#L49)

Theorem

```lean
theorem cs_face_scalar (g : gr_return Q e o M) (j : FlipLabel Q e a b) :
    FlipLabel Q e b a ∧ ∀ c, FlipLabel Q e c b → c=a
```

### [cs_face_inverse](ReturnComplexFaceColumn.lean#L73)

Theorem

```lean
theorem cs_face_inverse (h : rf_solution Q e K L) (j : FlipLabel Q e a b) :
    FlipLabel Q e b a ∧ ∀ c, FlipLabel Q e c b → c=a
```

### [cs_face_column](ReturnComplexFaceColumn.lean#L82)

Theorem

```lean
theorem cs_face_column (h : rf_solution Q e K L) (yb : cs_face_neg Q y b) (x z : X) :
    (L x y z ↔ ∃ a, K x b a ∧ FlipLabel Q e a z) ∧
    (K x y z ↔ ∃ a, L x b a ∧ FlipLabel Q e a z)
```

### [cs_face_both](ReturnComplexFaceColumn.lean#L94)

Theorem

```lean
theorem cs_face_both (h : rf_solution Q e K L) :
    Agree (cs_face_turn Q e K) L ∧ Agree (cs_face_turn Q e L) K
```

## ReturnComplexFaceRow

### [cs_face_preserves](ReturnComplexFaceRow.lean#L48)

Theorem

```lean
theorem cs_face_preserves (g : gr_return Q e o M)
    (xa : po_neg Q o x a) (yb : po_neg Q o y b) (sign : Bool) (z : X) :
    Dual Q e sign x y z ↔ Dual Q e sign a b z
```

### [cs_face_simultaneous](ReturnComplexFaceRow.lean#L65)

Theorem

```lean
theorem cs_face_simultaneous (h : rf_solution Q e K L)
    (xa : cs_face_neg Q x a) (yb : cs_face_neg Q y b) (z : X) :
    (K x y z ↔ K a b z) ∧ (L x y z ↔ L a b z)
```

### [cs_face_row](ReturnComplexFaceRow.lean#L77)

Theorem

```lean
theorem cs_face_row (h : rf_solution Q e K L) (xa : cs_face_neg Q x a) (y z : X) :
    (L x y z ↔ ∃ d, K a y d ∧ FlipLabel Q e d z) ∧
    (K x y z ↔ ∃ d, L a y d ∧ FlipLabel Q e d z)
```

### [cs_face_cell](ReturnComplexFaceRow.lean#L88)

Theorem

```lean
theorem cs_face_cell (h : rf_solution Q e K L) (yb : cs_face_neg Q y b)
    (az : FlipLabel Q e a z) (x : X) :
    (K x b a ↔ L x y z) ∧ (L x b a ↔ K x y z)
```

## ReturnComplexFaceTable

### [cs_face_unit](ReturnComplexFaceTable.lean#L49)

Theorem

```lean
theorem cs_face_unit (h : rf_solution Q e K L) :
    (∀ i, (∃ o, ConstantRow K o i) ↔ i=e) ∧
    (∀ i, (∃ o, ConstantRow L o i) ↔ i=e) ∧ ¬ Pole K ∧ Pole L
```

### [cs_face_unmark](ReturnComplexFaceTable.lean#L63)

Theorem

```lean
theorem cs_face_unmark (unit : ∀ i, (∃ o, ConstantRow K o i) ↔ i=e) :
    Agree (cs_face_other K) (cs_face_turn (Links K) e K)
```

### [cs_face_independent](ReturnComplexFaceTable.lean#L74)

Theorem

```lean
theorem cs_face_independent (h : rf_solution Q e K L) :
    Agree (cs_face_other K) L ∧ Agree (cs_face_other L) K
```

### [cs_face_replace](ReturnComplexFaceTable.lean#L81)

Theorem

```lean
theorem cs_face_replace {I J : X → X → X → Prop} (h : rf_solution Q e K L)
    (a : Agree I K) (b : Agree J L) : rf_solution Q e I J
```

### [cs_face_involution](ReturnComplexFaceTable.lean#L90)

Theorem

```lean
theorem cs_face_involution (h : rf_solution Q e K L) :
    Agree (cs_face_other (cs_face_other K)) K ∧
    Agree (cs_face_other (cs_face_other L)) L ∧
    ¬ Agree (cs_face_other K) K ∧ ¬ Agree (cs_face_other L) L
```

## ReturnComplexFaceBall

### [cs_face_ball](ReturnComplexFaceBall.lean#L50)

Theorem

```lean
theorem cs_face_ball (h : rf_solution Q e K L) (ix : UnitInterior (Links K) x)
    (iy : UnitInterior (Links K) y) :
    ∃ b, cs_face_neg (Links K) y b ∧ UnitInterior (Links K) b ∧
      (∀ z, L x y z ↔ ∃ a, K x b a ∧ Projective.inverse (Links K) e a z) ∧
      (∀ z, K x b z ↔ ∃ a, L x y a ∧ Projective.inverse (Links K) e a z)
```

### [cs_face_live](ReturnComplexFaceBall.lean#L77)

Theorem

```lean
theorem cs_face_live (h : rf_solution Q e K L) (v : bs_open (Links K) K z) :
    ¬ Origin (Links K) z
```

### [cs_face_range](ReturnComplexFaceBall.lean#L92)

Theorem

```lean
theorem cs_face_range (h : rf_solution Q e K L) (z : X) :
    (bs_open (Links K) L z ↔ ∃ a, bs_open (Links K) K a ∧ Projective.inverse (Links K) e a z) ∧
    (bs_open (Links K) K z ↔ ∃ a, bs_open (Links K) L a ∧ Projective.inverse (Links K) e a z)
```

## ReturnComplexFaceSingle

### [cs_face_select](ReturnComplexFaceSingle.lean#L49)

Theorem

```lean
theorem cs_face_select :
    (rf_solution Q e K L ↔ pj_datum Q ∧ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree (cs_face_other K) L) ∧
    (rf_solution Q e K L ↔ pj_datum Q ∧ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree L (Dual Q e false) ∧ Agree (cs_face_other L) K)
```

### [cs_face_single](ReturnComplexFaceSingle.lean#L78)

Theorem

```lean
theorem cs_face_single :
    (pj_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)) ∧
    (pj_datum Q ↔ ∃ e L, rf_solution Q e (cs_face_other L) L)
```

### [cs_face_valid](ReturnComplexFaceSingle.lean#L95)

Definition

```lean
def cs_face_valid (K : X → X → X → Prop) :=
  pj_datum (Links K) ∧ ∃ e, DistinctAxis (Links K) e ∧ po_unit_row (Links K) e ∧
    (Agree K (Dual (Links K) e true) ∨ Agree K (Dual (Links K) e false))
```

### [cs_face_valid_iff](ReturnComplexFaceSingle.lean#L99)

Theorem

```lean
theorem cs_face_valid_iff :
    cs_face_valid K ↔ ∃ Q e L, rf_solution Q e K L ∨ rf_solution Q e L K
```

### [cs_face_cycle](ReturnComplexFaceSingle.lean#L115)

Theorem

```lean
theorem cs_face_cycle (v : cs_face_valid K) :
    cs_face_valid (cs_face_other K) ∧ Agree (cs_face_other (cs_face_other K)) K ∧
    ¬ Agree (cs_face_other K) K ∧ (Pole K ↔ ¬ Pole (cs_face_other K)) ∧
    ∃ e, (rf_solution (Links K) e K (cs_face_other K) ∧ ¬ Pole K) ∨
      (rf_solution (Links K) e (cs_face_other K) K ∧ Pole K)
```

## ReturnComplexFaceTransport

### [cs_face_pick](ReturnComplexFaceTransport.lean#L47)

Theorem

```lean
theorem cs_face_pick (v : cs_face_valid K) :
    ∃ e, DistinctAxis (Links K) e ∧ ∀ i, (∃ o, ConstantRow K o i) ↔ i=e
```

### [cs_face_transport](ReturnComplexFaceTransport.lean#L55)

Theorem

```lean
theorem cs_face_transport (v : cs_face_valid K) (w : cs_face_valid C)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) (p : ir_carry T K C) :
    ir_carry T (cs_face_other K) (cs_face_other C)
```

### [cs_face_symmetries](ReturnComplexFaceTransport.lean#L79)

Theorem

```lean
theorem cs_face_symmetries (v : cs_face_valid K) (w : cs_face_valid C)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    ir_carry T K C ↔ ir_carry T (cs_face_other K) (cs_face_other C)
```

## ReturnComplexFaceRecord

### [cs_face_record](ReturnComplexFaceRecord.lean#L49)

Theorem

```lean
theorem cs_face_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree (cs_face_other K) L ∧ Agree (cs_face_other L) K ∧
       (∀ x y z, (L x y z ↔ cs_face_turn (Links K) e K x y z) ∧
         (K x y z ↔ cs_face_turn (Links L) e L x y z)) ∧
       (∀ x y a b z, cs_face_neg Q x a → cs_face_neg Q y b →
         (K x y z ↔ K a b z) ∧ (L x y z ↔ L a b z)) ∧
       (∀ z, bs_open (Links K) L z ↔
         ∃ a, bs_open (Links K) K a ∧ Projective.inverse (Links K) e a z) ∧
       cs_face_valid K ∧ cs_face_valid L ∧
       (∀ U : X → X → X → Prop, cs_face_valid U →
         cs_face_valid (cs_face_other U) ∧ Agree (cs_face_other (cs_face_other U)) U ∧
         ¬ Agree (cs_face_other U) U ∧ (Pole U ↔ ¬ Pole (cs_face_other U))) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnComplexObject

### [cs_object](ReturnComplexObject.lean#L49)

Definition

```lean
def cs_object (K U : X → X → X → Prop) := Agree U K ∨ Agree U (cs_face_other K)
```

### [cs_present](ReturnComplexObject.lean#L51)

Theorem

```lean
theorem cs_present {U : X → X → X → Prop} (p : rf_solution Q e K L) :
    (cs_object K U ↔ Agree U K ∨ Agree U L) ∧
    (cs_object L U ↔ Agree U K ∨ Agree U L)
```

### [cs_object_read](ReturnComplexObject.lean#L67)

Theorem

```lean
theorem cs_object_read (p : rf_solution Q e K L) (U : X → X → X → Prop) :
    (cs_object K U ↔ cs_object L U) ∧
    (cs_object K U ∧ ¬ Pole U ↔ Agree U K) ∧
    (cs_object K U ∧ Pole U ↔ Agree U L) ∧
    (cs_object K U → ∀ i, (∃ o, ConstantRow U o i) ↔ i=e)
```

### [cs_object_turn](ReturnComplexObject.lean#L84)

Theorem

```lean
theorem cs_object_turn (v : cs_face_valid K) (U : X → X → X → Prop) :
    cs_object K U ↔ cs_object (cs_face_other K) U
```

## ReturnComplexFrame

### [cs_grid_onto](ReturnComplexFrame.lean#L49)

Theorem

```lean
theorem cs_grid_onto (s : Start Q e f o) :
    (∀ α β, cs_state Q e f α → cs_state Q e f β → ∃ x, cs_grid Q e f i x α β) ↔
    ∀ α, cs_state Q e f α → ∃ a, cs_eval Q e f i a α
```

### [cs_frame_onto](ReturnComplexFrame.lean#L65)

Theorem

```lean
theorem cs_frame_onto (p : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (ph : AxialPhase R E F O I) :
    (∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔
    rv_closed K
```

### [cs_frame_read](ReturnComplexFrame.lean#L74)

Theorem

```lean
theorem cs_frame_read (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    ∃ G I, Bridge (Links K) R G ∧ G e E ∧ AxialPhase R E F O I ∧
      (∀ x, ∃ α β, cs_grid R E F I x α β) ∧
      ((∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔ rv_closed K) ∧
      (hr_unbounded R E F →
        ∀ x y d u v w α β γ δ ζ, G x u → G y v → G d w →
          cs_grid R E F I u α β → cs_grid R E F I v γ δ → cs_eval R E F I w ζ →
          (K x y d ↔ cs_step R E F O (cs_pair R E F O α β γ δ) (cs_one R E F O) ζ) ∧
          (UnitInterior R u → UnitInterior R v →
            (cs_face_other K x y d ↔
              cs_step R E F O (cs_neg R E F O (cs_pair R E F O α β γ δ)) ζ (cs_one R E F O))))
```

## ReturnComplexRecord

### [cs_record](ReturnComplexRecord.lean#L50)

Theorem

```lean
theorem cs_record (p : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ U, (cs_object K U ↔ cs_object L U) ∧
        (cs_object K U ∧ ¬ Pole U ↔ Agree U K) ∧
        (cs_object K U ∧ Pole U ↔ Agree U L)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
        ∃ G I, Bridge (Links K) R G ∧ G e E ∧ AxialPhase R E F O I ∧
          (∀ x, ∃ α β, cs_grid R E F I x α β) ∧
          ((∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔ rv_closed K) ∧
          ((∀ U, mc_state R E F U → sd_eq (mc_sum R E F U (mc_point R E F E)) U → False) →
            ∀ x y d u v w α β γ δ ζ, G x u → G y v → G d w →
              cs_grid R E F I u α β → cs_grid R E F I v γ δ → cs_eval R E F I w ζ →
              (K x y d ↔ cs_step R E F O (cs_pair R E F O α β γ δ) (cs_one R E F O) ζ) ∧
              (UnitInterior R u → UnitInterior R v →
                (L x y d ↔ cs_step R E F O (cs_neg R E F O (cs_pair R E F O α β γ δ)) ζ
                  (cs_one R E F O))))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnComplexExample

### [cs_examples](ReturnComplexExample.lean#L51)

Theorem

```lean
theorem cs_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f o d i : X) (E F O b : Y),
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Start (Links K) e f o ∧ rf_law (Links K) e o ∧ AxialPhase (Links K) e f o i ∧
      hr_unbounded (Links K) e f ∧
      ¬ (∀ α β, cs_state (Links K) e f α → cs_state (Links K) e f β →
        ∃ x, cs_grid (Links K) e f i x α β) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b ∧
      Start (Links C) E F O
```

## ReturnComplexDatum

### [cs_neg_test](ReturnComplexDatum.lean#L50)

Theorem

```lean
theorem cs_neg_test (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ α, cs_state Q e f α → cs_eq (cs_add Q e f α (cs_neg Q e f o α)) (cs_zero Q e f o)) ↔ hr_unbounded Q e f
```

### [cs_datum](ReturnComplexDatum.lean#L59)

Theorem

```lean
theorem cs_datum (q : pj_datum Q) :
    ∃ e K, rf_solution Q e K (cs_face_other K) ∧
      (∀ U, cs_object K U ↔ cs_object (cs_face_other K) U) ∧
      (∀ x y, UnitInterior (Links K) x → UnitInterior (Links K) y →
        ∃ b, cs_face_neg (Links K) y b ∧ UnitInterior (Links K) b ∧
          ∀ z, cs_face_other K x y z ↔
            ∃ a, K x b a ∧ Projective.inverse (Links K) e a z) ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (E F O I : Y),
        cx_frame K e R E F O ∧ AxialPhase R E F O I ∧
        (∀ x, ∃ α β, cs_grid R E F I x α β) ∧
        ((∀ α, cs_state R E F α →
          cs_eq (cs_add R E F α (cs_neg R E F O α)) (cs_zero R E F O)) ↔
          ∀ U, mc_state R E F U → ¬ sd_eq (mc_sum R E F U (mc_point R E F E)) U) ∧
        ((∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔
          hr_hit R E O ∧ sd_fixed R E F O)
```

### [cs_missing](ReturnComplexDatum.lean#L86)

Theorem

```lean
theorem cs_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      pj_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o)
```
