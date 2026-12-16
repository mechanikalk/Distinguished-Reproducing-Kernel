# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [macneille-audit.json](macneille-audit.json).

## ReturnMacBase

### [mc_hull](ReturnMacBase.lean#L47)

Definition

```lean
def mc_hull (Q : X → X → Prop) (e f : X) (U : X → Prop) (x : X) :=
  Adjoint Q e f x x ∧ ∀ b, lub_upper Q e f U b → NormBelow Q e f x b
```

### [mc_state](ReturnMacBase.lean#L51)

Definition

```lean
def mc_state (Q : X → X → Prop) (e f : X) (U : X → Prop) :=
  (∃ x, U x) ∧ (∃ b, lub_upper Q e f U b) ∧ ∀ x, U x ↔ mc_hull Q e f U x
```

### [mc_pos](ReturnMacBase.lean#L54)

Definition

```lean
def mc_pos (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  mc_state Q e f U ∧ U o
```

### [mc_point](ReturnMacBase.lean#L57)

Definition

```lean
def mc_point (Q : X → X → Prop) (e f x z : X) := NormBelow Q e f z x
```

### [mc_sum](ReturnMacBase.lean#L59)

Definition

```lean
def mc_sum (Q : X → X → Prop) (e f : X) (U V : X → Prop) :=
  mc_hull Q e f (fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z)
```

### [mc_left](ReturnMacBase.lean#L62)

Theorem

```lean
theorem mc_left (s : Start Q e f o) (ay : Adjoint Q e f y y)
    (xy : NormBelow Q e f x y) : Adjoint Q e f x x
```

### [mc_right](ReturnMacBase.lean#L69)

Theorem

```lean
theorem mc_right (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (xy : NormBelow Q e f x y) : Adjoint Q e f y y
```

### [mc_fixed](ReturnMacBase.lean#L74)

Theorem

```lean
theorem mc_fixed (u : mc_state Q e f U) (ux : U x) : Adjoint Q e f x x
```

### [mc_down](ReturnMacBase.lean#L77)

Theorem

```lean
theorem mc_down (s : Start Q e f o) (u : mc_state Q e f U)
    (uy : U y) (xy : NormBelow Q e f x y) : U x
```

### [mc_in](ReturnMacBase.lean#L82)

Theorem

```lean
theorem mc_in (ax : Adjoint Q e f x x) (ux : U x) : mc_hull Q e f U x
```

### [mc_upper](ReturnMacBase.lean#L85)

Theorem

```lean
theorem mc_upper (fixed : ∀ x, U x → Adjoint Q e f x x) :
    lub_upper Q e f (mc_hull Q e f U) b ↔ lub_upper Q e f U b
```

### [mc_close](ReturnMacBase.lean#L90)

Theorem

```lean
theorem mc_close (_s : Start Q e f o) (fixed : ∀ x, U x → Adjoint Q e f x x)
    (pop : ∃ x, U x) (bound : ∃ b, lub_upper Q e f U b) :
    mc_state Q e f (mc_hull Q e f U)
```

### [mc_principal](ReturnMacBase.lean#L99)

Theorem

```lean
theorem mc_principal (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    mc_state Q e f (mc_point Q e f x)
```

## ReturnMacDense

### [mc_mark](ReturnMacDense.lean#L46)

Theorem

```lean
theorem mc_mark (s : Start Q e f o) (mi : Projective.Mark Q e i) :
    cb_constructible Q e f o i
```

### [mc_mark_above](ReturnMacDense.lean#L56)

Theorem

```lean
theorem mc_mark_above (s : Start Q e f o) (bound : hr_bounded Q e f)
    (ax : Adjoint Q e f x x) : ∃ i, Projective.Mark Q e i ∧ NormLess Q e x i
```

### [mc_mark_small](ReturnMacDense.lean#L65)

Theorem

```lean
theorem mc_mark_small (s : Start Q e f o) (bound : hr_bounded Q e f)
    (od : NormLess Q e o d) :
    ∃ r, cb_constructible Q e f o r ∧ NormLess Q e o r ∧ NormLess Q e r d
```

### [mc_mark_walk](ReturnMacDense.lean#L81)

Theorem

```lean
theorem mc_mark_walk (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (gap : Plus Q e f x d y)
    (cu : cb_constructible Q e f o u) (ux : NormBelow Q e f u x)
    (cr : cb_constructible Q e f o r) (rd : NormLess Q e r d) (mi : Projective.Mark Q e i) :
    (∃ z, cb_constructible Q e f o z ∧ NormLess Q e x z ∧ NormLess Q e z y) ∨
      ∃ k w, Times Q e f r i k ∧ Plus Q e f u k w ∧ NormBelow Q e f w x
```

### [mc_dense](ReturnMacDense.lean#L115)

Theorem

```lean
theorem mc_dense (h : rf_law Q e o) (s : Start Q e f o) (bound : hr_bounded Q e f)
    (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y) (lt : NormLess Q e x y) :
    ∃ z, cb_constructible Q e f o z ∧ NormLess Q e x z ∧ NormLess Q e z y
```

## ReturnMacProbe

### [mc_lower_probes](ReturnMacProbe.lean#L48)

Theorem

```lean
theorem mc_lower_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) :
    lub_upper Q e f (fun a => cb_constructible Q e f o a ∧ U a) b ↔
      lub_upper Q e f U b
```

### [mc_upper_probes](ReturnMacProbe.lean#L65)

Theorem

```lean
theorem mc_upper_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) (fx : Adjoint Q e f x x) :
    U x ↔ ∀ b, cb_constructible Q e f o b → lub_upper Q e f U b → NormBelow Q e f x b
```

### [mc_compare](ReturnMacProbe.lean#L80)

Theorem

```lean
theorem mc_compare (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) {W : X → Prop} (w : mc_state Q e f W)
    (sub : ∀ a, cb_constructible Q e f o a → U a → W a) : ∀ x, U x → W x
```

### [mc_lower](ReturnMacProbe.lean#L90)

Theorem

```lean
theorem mc_lower (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) : ∃ a, cb_constructible Q e f o a ∧ U a
```

### [mc_above](ReturnMacProbe.lean#L102)

Theorem

```lean
theorem mc_above (s : Start Q e f o) (bd : hr_bounded Q e f) (u : mc_state Q e f U) :
    ∃ b, cb_constructible Q e f o b ∧ lub_upper Q e f U b
```

## ReturnMacProfile

### [mc_profile](ReturnMacProfile.lean#L48)

Definition

```lean
def mc_profile (K : X → X → X → Prop) (e f : X) (A U : X → Prop) :=
  ∀ x a, Projective.pairing (Links K) e x x a →
    (rv_top K A x ↔ lub_upper (Links K) e f U a)
```

### [mc_profile_unique](ReturnMacProfile.lean#L54)

Theorem

```lean
theorem mc_profile_unique (s : Start (Links K) e f o) {A W : X → Prop}
    (u : mc_pos (Links K) e f o U) (up : mc_profile K e f A U)
    (w : mc_pos (Links K) e f o W) (wp : mc_profile K e f A W) (a : X) :
    W a ↔ U a
```

### [mc_profile_reply](ReturnMacProfile.lean#L72)

Theorem

```lean
theorem mc_profile_reply (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A : X → Prop} (u : mc_pos (Links K) e f o U) (up : mc_profile K e f A U) :
    rv_reply K A ↔ ∃ z, Adjoint (Links K) e f z z ∧
      ∀ a, U a ↔ mc_point (Links K) e f z a
```

### [mc_history](ReturnMacProfile.lean#L90)

Theorem

```lean
theorem mc_history (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A : X → Prop} (bound : ∃ b, rv_top K A b) :
    ∃ U, mc_pos (Links K) e f o U ∧ mc_profile K e f A U ∧
      (∀ W, mc_pos (Links K) e f o W → mc_profile K e f A W → ∀ a, W a ↔ U a) ∧
      (rv_reply K A ↔ ∃ z, Adjoint (Links K) e f z z ∧
        ∀ a, U a ↔ mc_point (Links K) e f z a)
```

## ReturnMacTwin

### [mc_twin](ReturnMacTwin.lean#L47)

Definition

```lean
def mc_twin (T : X → Y → Prop) (U : X → Prop) (V : Y → Prop) :=
  ∀ a b, T a b → (U a ↔ V b)
```

### [mc_flip](ReturnMacTwin.lean#L50)

Theorem

```lean
theorem mc_flip (w : mc_twin T U V) : mc_twin (fun y x => T x y) V U
```

### [mc_reflect](ReturnMacTwin.lean#L53)

Theorem

```lean
theorem mc_reflect (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (a : mc_state Q e f A)
    (w : mc_twin T U V) (z : mc_twin T A B) (sub : ∀ b, V b → B b) :
    ∀ x, U x → A x
```

### [mc_preserves](ReturnMacTwin.lean#L63)

Theorem

```lean
theorem mc_preserves (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (v : mc_state R E F V)
    (a : mc_state Q e f A) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T A B) :
    (∀ x, U x → A x) ↔ (∀ y, V y → B y)
```

### [mc_twin_point](ReturnMacTwin.lean#L73)

Theorem

```lean
theorem mc_twin_point (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (i : T x I) :
    mc_twin T (mc_point Q e f x) (mc_point R E F I)
```

### [mc_send](ReturnMacTwin.lean#L79)

Theorem

```lean
theorem mc_send (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) (u : mc_state Q e f U) :
    ∃ V, mc_state R E F V ∧ mc_twin T U V ∧
      ∀ W, mc_state R E F W → mc_twin T U W → ∀ y, W y ↔ V y
```

## ReturnMacAdd

### [mc_sum_intro](ReturnMacAdd.lean#L48)

Theorem

```lean
theorem mc_sum_intro (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (ux : U x) (vy : V y) (xy : Plus Q e f x y z) : mc_sum Q e f U V z
```

### [mc_sum_state](ReturnMacAdd.lean#L54)

Theorem

```lean
theorem mc_sum_state (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V) :
    mc_state Q e f (mc_sum Q e f U V)
```

### [mc_sum_comm](ReturnMacAdd.lean#L72)

Theorem

```lean
theorem mc_sum_comm (s : Start Q e f o) :
    mc_sum Q e f U V x ↔ mc_sum Q e f V U x
```

### [mc_add_residual](ReturnMacAdd.lean#L86)

Theorem

```lean
theorem mc_add_residual (s : Start Q e f o) (fixed : ∀ x, U x → Adjoint Q e f x x)
    (fy : Adjoint Q e f y y) (fb : Adjoint Q e f b b) :
    (∀ x z, mc_hull Q e f U x → Plus Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, U x → Plus Q e f x y z → NormBelow Q e f z b)
```

### [mc_sum_translate](ReturnMacAdd.lean#L103)

Theorem

```lean
theorem mc_sum_translate (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (fy : Adjoint Q e f y y) (fb : Adjoint Q e f b b) :
    (∀ c d, mc_sum Q e f U V c → Plus Q e f c y d → NormBelow Q e f d b) ↔
    (∀ x z c d, U x → V z → Plus Q e f x z c → Plus Q e f c y d → NormBelow Q e f d b)
```

### [mc_sum_assoc](ReturnMacAdd.lean#L118)

Theorem

```lean
theorem mc_sum_assoc (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (w : mc_state Q e f W) :
    mc_sum Q e f (mc_sum Q e f U V) W x ↔ mc_sum Q e f U (mc_sum Q e f V W) x
```

### [mc_sum_point](ReturnMacAdd.lean#L142)

Theorem

```lean
theorem mc_sum_point (s : Start Q e f o) (ax : Adjoint Q e f x x) (ay : Adjoint Q e f y y)
    (xy : Plus Q e f x y z) :
    mc_sum Q e f (mc_point Q e f x) (mc_point Q e f y) t ↔ mc_point Q e f z t
```

### [mc_sum_zero](ReturnMacAdd.lean#L157)

Theorem

```lean
theorem mc_sum_zero (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_sum Q e f U (mc_point Q e f o) x ↔ U x
```

### [mc_sum_zero_left](ReturnMacAdd.lean#L171)

Theorem

```lean
theorem mc_sum_zero_left (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_sum Q e f (mc_point Q e f o) U x ↔ U x
```

### [mc_sum_raw_upper](ReturnMacAdd.lean#L176)

Theorem

```lean
theorem mc_sum_raw_upper (s : Start Q e f o) (fu : ∀ x, U x → Adjoint Q e f x x)
    (fv : ∀ y, V y → Adjoint Q e f y y) :
    lub_upper Q e f (fun z => ∃ x y,
      mc_hull Q e f U x ∧ mc_hull Q e f V y ∧ Plus Q e f x y z) b ↔
    lub_upper Q e f (fun z => ∃ x y, U x ∧ V y ∧ Plus Q e f x y z) b
```

### [mc_sum_point_iff](ReturnMacAdd.lean#L195)

Theorem

```lean
theorem mc_sum_point_iff (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (ay : Adjoint Q e f y y) (az : Adjoint Q e f z z) :
    Plus Q e f x y z ↔
      ∀ t, mc_sum Q e f (mc_point Q e f x) (mc_point Q e f y) t ↔ mc_point Q e f z t
```

## ReturnMacNeg

### [mc_neg](ReturnMacNeg.lean#L49)

Definition

```lean
def mc_neg (Q : X → X → Prop) (e f o : X) (U : X → Prop) (x : X) :=
  ∃ b, lub_upper Q e f U b ∧ Plus Q e f x b o
```

### [mc_neg_compare](ReturnMacNeg.lean#L52)

Theorem

```lean
theorem mc_neg_compare (s : Start Q e f o) (xb : Plus Q e f x b o)
    (ya : Plus Q e f y a o) : NormBelow Q e f x a ↔ NormBelow Q e f y b
```

### [mc_neg_upper](ReturnMacNeg.lean#L62)

Theorem

```lean
theorem mc_neg_upper (s : Start Q e f o) (u : mc_state Q e f U)
    (ux : U x) (xb : Plus Q e f x b o) : lub_upper Q e f (mc_neg Q e f o U) b
```

### [mc_neg_state](ReturnMacNeg.lean#L68)

Theorem

```lean
theorem mc_neg_state (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_state Q e f (mc_neg Q e f o U)
```

### [mc_neg_neg](ReturnMacNeg.lean#L91)

Theorem

```lean
theorem mc_neg_neg (s : Start Q e f o) (u : mc_state Q e f U) :
    mc_neg Q e f o (mc_neg Q e f o U) x ↔ U x
```

### [mc_no_shift](ReturnMacNeg.lean#L109)

Theorem

```lean
theorem mc_no_shift (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) (od : NormLess Q e o d)
    (shift : ∀ x y, U x → Plus Q e f x d y → U y) : False
```

### [mc_sum_inv](ReturnMacNeg.lean#L142)

Theorem

```lean
theorem mc_sum_inv (h : rf_law Q e o) (s : Start Q e f o)
    (bd : hr_bounded Q e f) (u : mc_state Q e f U) :
    mc_sum Q e f U (mc_neg Q e f o U) x ↔ mc_point Q e f o x
```

### [mc_sum_inv_left](ReturnMacNeg.lean#L172)

Theorem

```lean
theorem mc_sum_inv_left (h : rf_law Q e o) (s : Start Q e f o)
    (bd : hr_bounded Q e f) (u : mc_state Q e f U) :
    mc_sum Q e f (mc_neg Q e f o U) U x ↔ mc_point Q e f o x
```

## ReturnMacSumTwin

### [mc_probe_hull](ReturnMacSumTwin.lean#L48)

Theorem

```lean
theorem mc_probe_hull (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (u : mc_state Q e f U) :
    U x ↔ mc_hull Q e f (fun a => cb_constructible Q e f o a ∧ U a) x
```

### [mc_sum_probes](ReturnMacSumTwin.lean#L57)

Theorem

```lean
theorem mc_sum_probes (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    {A : X → Prop} (u : mc_state Q e f U) (a : mc_state Q e f A) :
    lub_upper Q e f (mc_sum Q e f U A) d ↔
      lub_upper Q e f (fun z => ∃ x y, (cb_constructible Q e f o x ∧ U x) ∧
        (cb_constructible Q e f o y ∧ A y) ∧ Plus Q e f x y z) d
```

### [mc_sum_forward](ReturnMacSumTwin.lean#L79)

Theorem

```lean
theorem mc_sum_forward (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (v : mc_state R E F V)
    (a : mc_state Q e f A) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T A B) (xi : T x I) (sx : mc_sum Q e f U A x) :
    mc_sum R E F V B I
```

### [mc_sum_twin](ReturnMacSumTwin.lean#L102)

Theorem

```lean
theorem mc_sum_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_state Q e f U) (v : mc_state R E F V)
    (a : mc_state Q e f A) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T A B) :
    mc_twin T (mc_sum Q e f U A) (mc_sum R E F V B)
```

## ReturnMacRootOrder

### [mc_cubes](ReturnMacRootOrder.lean#L50)

Definition

```lean
def mc_cubes (Q : X → X → Prop) (e f o : X) (U V : X → Prop) :=
  ∀ x a b, NormBelow Q e f o x → Times Q e f x x a → Times Q e f a x b → (U x ↔ V b)
```

### [mc_root_data](ReturnMacRootOrder.lean#L53)

Theorem

```lean
theorem mc_root_data (s : Start Q e f o) (ox : NormBelow Q e f o x) :
    ∃ a b, Times Q e f x x a ∧ Times Q e f a x b
```

### [mc_root_nonneg](ReturnMacRootOrder.lean#L61)

Theorem

```lean
theorem mc_root_nonneg (s : Start Q e f o) (ox : NormBelow Q e f o x)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) : NormBelow Q e f o b
```

### [mc_root_order](ReturnMacRootOrder.lean#L70)

Theorem

```lean
theorem mc_root_order (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (oy : NormBelow Q e f o y)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b)
    (yy : Times Q e f y y u) (uy : Times Q e f u y v) :
    NormBelow Q e f b v ↔ NormBelow Q e f x y
```

### [mc_root_reduce](ReturnMacRootOrder.lean#L94)

Theorem

```lean
theorem mc_root_reduce (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (ot : NormBelow Q e f o t)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b) (tb : NormLess Q e t b) :
    ∃ w v z, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w z ∧
      NormLess Q e w x ∧ NormLess Q e t z
```

## ReturnMacRoot

### [mc_root_le](ReturnMacRoot.lean#L49)

Theorem

```lean
theorem mc_root_le {Z : X → Prop} (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (w : mc_pos Q e f o W)
    (p : mc_cubes Q e f o U V) (q : mc_cubes Q e f o W Z)
    (sub : ∀ b, V b → Z b) : ∀ x, U x → W x
```

### [mc_root](ReturnMacRoot.lean#L62)

Theorem

```lean
theorem mc_root (h : rf_law Q e o) (s : Start Q e f o) (v : mc_pos Q e f o V) :
    ∃ U, mc_pos Q e f o U ∧ mc_cubes Q e f o U V ∧
      ∀ W, mc_pos Q e f o W → mc_cubes Q e f o W V → ∀ x, W x ↔ U x
```

### [mc_actual_root](ReturnMacRoot.lean#L113)

Theorem

```lean
theorem mc_actual_root (h : rf_law Q e o) (s : Start Q e f o)
    (ot : NormBelow Q e f o t) (ox : NormBelow Q e f o x)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b)
    (cut : mc_cubes Q e f o (mc_point Q e f x) (mc_point Q e f t)) : b=t
```

## ReturnMacRootDense

### [mc_root_magnitude](ReturnMacRootDense.lean#L51)

Theorem

```lean
theorem mc_root_magnitude (h : rf_law Q e o) (s : Start Q e f o)
    (oc : NormBelow Q e f o c) (xc : Cube Q e x c) :
    ∃ w v, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w c
```

### [mc_root_unit_dense](ReturnMacRootDense.lean#L75)

Theorem

```lean
theorem mc_root_unit_dense (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) (oa : NormBelow Q e f o a)
    (ab : NormLess Q e a b) (be : NormBelow Q e f b e) :
    ∃ w v c, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w c ∧
      NormLess Q e a c ∧ NormLess Q e c b
```

### [mc_root_scale](ReturnMacRootDense.lean#L85)

Theorem

```lean
theorem mc_root_scale (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (dx : Times Q e f d x a) (dy : Times Q e f d y b) :
    NormLess Q e a b ↔ NormLess Q e x y
```

### [mc_root_dense](ReturnMacRootDense.lean#L102)

Theorem

```lean
theorem mc_root_dense (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) (oa : NormBelow Q e f o a) (ab : NormLess Q e a b) :
    ∃ w v c, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w c ∧
      NormLess Q e a c ∧ NormLess Q e c b
```

## ReturnMacRootImage

### [mc_root_image](ReturnMacRootImage.lean#L50)

Theorem

```lean
theorem mc_root_image (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    ∃ V, mc_pos Q e f o V ∧ mc_cubes Q e f o U V ∧
      ∀ W, mc_pos Q e f o W → mc_cubes Q e f o U W → ∀ b, V b → W b
```

### [mc_root_iso](ReturnMacRootImage.lean#L92)

Theorem

```lean
theorem mc_root_iso {Z : X → Prop} (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) (z : mc_pos Q e f o Z)
    (left : mc_cubes Q e f o U V) (right : mc_cubes Q e f o W Z) :
    (∀ x, U x → W x) ↔ (∀ y, V y → Z y)
```

### [mc_root_forward](ReturnMacRootImage.lean#L112)

Theorem

```lean
theorem mc_root_forward (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) (u : mc_pos Q e f o U) :
    ∃ V, mc_pos Q e f o V ∧ mc_cubes Q e f o U V ∧
      ∀ W, mc_pos Q e f o W → mc_cubes Q e f o U W → ∀ b, W b ↔ V b
```

## ReturnMacRootCriterion

### [mc_root_criterion](ReturnMacRootCriterion.lean#L52)

Theorem

```lean
theorem mc_root_criterion (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V W, mc_pos Q e f o U → mc_pos Q e f o V → mc_pos Q e f o W →
      mc_cubes Q e f o U V → mc_cubes Q e f o U W → ∀ y, V y ↔ W y) ↔
    (∀ a b, NormBelow Q e f o a → NormLess Q e a b →
      (∀ x j c, NormBelow Q e f o x → Times Q e f x x j → Times Q e f j x c →
        NormLess Q e a c → NormLess Q e c b → False) → False)
```

## ReturnMacRootTwin

### [mc_root_twin](ReturnMacRootTwin.lean#L49)

Theorem

```lean
theorem mc_root_twin (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (left : mc_cubes Q e f o U A) (right : mc_cubes R E F O V B)
    (same : mc_twin T A B) : mc_twin T U V
```

### [mc_same_right](ReturnMacRootTwin.lean#L69)

Theorem

```lean
theorem mc_same_right (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {B : Y → Prop}
    (v : mc_state R E F V) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T U B) : ∀ y, V y → B y
```

### [mc_cubic_twin](ReturnMacRootTwin.lean#L78)

Theorem

```lean
theorem mc_cubic_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (a : mc_pos Q e f o A) (b : mc_pos R E F O B)
    (left : mc_cubes Q e f o U A) (right : mc_cubes R E F O V B) :
    mc_twin T U V ↔ mc_twin T A B
```

## ReturnMacMatch

### [mc_neg_move](ReturnMacMatch.lean#L48)

Theorem

```lean
theorem mc_neg_move (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (bd' : hr_bounded R E F) (m : ge_match Q e f o R E F O T)
    (v : mc_state R E F V) (w : mc_twin T U V) (i : T x I) :
    mc_neg Q e f o U x → mc_neg R E F O V I
```

### [mc_neg_twin](ReturnMacMatch.lean#L61)

Theorem

```lean
theorem mc_neg_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T)
    (u : mc_state Q e f U) (v : mc_state R E F V) (w : mc_twin T U V) :
    mc_twin T (mc_neg Q e f o U) (mc_neg R E F O V)
```

### [mc_common](ReturnMacMatch.lean#L72)

Theorem

```lean
theorem mc_common (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F) :
    ∃ T, ge_match Q e f o R E F O T ∧ T o O ∧ T e E ∧
      (∀ G, ge_match Q e f o R E F O G → ∀ x y, T x y ↔ G x y) ∧
      (∀ U, mc_state Q e f U → ∃ V, mc_state R E F V ∧ mc_twin T U V ∧
        ∀ W, mc_state R E F W → mc_twin T U W → ∀ y, W y ↔ V y) ∧
      (∀ V, mc_state R E F V → ∃ U, mc_state Q e f U ∧ mc_twin T U V ∧
        ∀ W, mc_state Q e f W → mc_twin T W V → ∀ x, W x ↔ U x) ∧
      (∀ U V A B, mc_state Q e f U → mc_state R E F V → mc_state Q e f A → mc_state R E F B →
        mc_twin T U V → mc_twin T A B →
        ((∀ x, U x → A x) ↔ (∀ y, V y → B y)) ∧
        mc_twin T (mc_sum Q e f U A) (mc_sum R E F V B) ∧
        mc_twin T (mc_neg Q e f o U) (mc_neg R E F O V)) ∧
      ∀ U V A B, mc_pos Q e f o U → mc_pos R E F O V → mc_pos Q e f o A → mc_pos R E F O B →
        mc_cubes Q e f o U A → mc_cubes R E F O V B → (mc_twin T U V ↔ mc_twin T A B)
```

## ReturnMacRange

### [mc_range_reciprocal](ReturnMacRange.lean#L50)

Theorem

```lean
theorem mc_range_reciprocal (s : Start Q e f o) (cell : Dual Q e false x y d) :
    ∃ b a, Times Q e f b b a ∧ Times Q e f a b d
```

### [mc_range_columns](ReturnMacRange.lean#L67)

Theorem

```lean
theorem mc_range_columns (s : Start Q e f o) (d : X) :
    ((∃ x, Radial Q e x ∧ Dual Q e true x e d) ↔
      ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) ∧
    ((∃ x, Radial Q e x ∧ Dual Q e false x e d) ↔
      ∃ x a, Times Q e f x x a ∧ Times Q e f a x d)
```

### [mc_ranges](ReturnMacRange.lean#L85)

Theorem

```lean
theorem mc_ranges (s : Start Q e f o) (d : X) :
    ((∃ x y, Dual Q e true x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) ∧
    ((∃ x y, Dual Q e false x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d)
```

## ReturnMacSpan

### [mc_span](ReturnMacSpan.lean#L49)

Theorem

```lean
theorem mc_span (s : Start Q e f o)
    (covers : ∀ x a b, Times Q e f x x a → Times Q e f a x b → U b)
    (add : ∀ x y z, U x → U y → Plus Q e f x y z → U z)
    (rx : Radial Q e x) : U x
```

## ReturnMacFirst

### [mc_first](ReturnMacFirst.lean#L52)

Theorem

```lean
theorem mc_first :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e ∧ hr_bounded (Links K) e f ∧
      hr_listed X ∧ ge_exhaustive (Links K) e f o
```

### [mc_proper](ReturnMacFirst.lean#L80)

Theorem

```lean
theorem mc_proper (h : rf_law Q e o) (s : Start Q e f o) (a : ge_exhaustive Q e f o)
    (k : rf_law (Links C) E O) (t : Start (Links C) E F O)
    (j : rf_solution (Links C) E C D')
    (v : ∃ x a d, NormBelow (Links C) E F O x ∧ Times (Links C) E F x x a ∧
      Times (Links C) E F a x d ∧ Plus (Links C) E F E E d) :
    ∃ T, gp_copy Q e C D' E T ∧ ¬ (∀ y, ∃ x, T x y)
```

## ReturnMacSecond

### [mc_abs_cube](ReturnMacSecond.lean#L49)

Theorem

```lean
theorem mc_abs_cube (h : rf_law Q e o) (s : Start Q e f o) (sd : SquareValue Q e f d)
    (uu : Times Q e f u u y) (yu : Times Q e f y u d) :
    ∃ x a, NormBelow Q e f o x ∧ Times Q e f x x a ∧ Times Q e f a x d
```

### [mc_second](ReturnMacSecond.lean#L75)

Theorem

```lean
theorem mc_second :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X ∧
      ∃ x a d, NormBelow (Links K) e f o x ∧ Times (Links K) e f x x a ∧
        Times (Links K) e f a x d ∧ Plus (Links K) e f e e d
```

## ReturnMacReal

### [mc_real](ReturnMacReal.lean#L49)

Definition

```lean
def mc_real (Q : X → X → Prop) (e f : X) (U : X → Prop) :=
  ∃ z, Adjoint Q e f z z ∧ ∀ a, U a ↔ mc_point Q e f z a
```

### [mc_pos_point](ReturnMacReal.lean#L52)

Theorem

```lean
theorem mc_pos_point (s : Start Q e f o) (od : NormBelow Q e f o d) :
    mc_pos Q e f o (mc_point Q e f d)
```

### [mc_point_cube](ReturnMacReal.lean#L56)

Theorem

```lean
theorem mc_point_cube (h : rf_law Q e o) (s : Start Q e f o)
    (ox : NormBelow Q e f o x) (xx : Times Q e f x x a) (ax : Times Q e f a x d) :
    mc_cubes Q e f o (mc_point Q e f x) (mc_point Q e f d)
```

### [mc_principal_root](ReturnMacReal.lean#L63)

Theorem

```lean
theorem mc_principal_root (h : rf_law Q e o) (s : Start Q e f o)
    (od : NormBelow Q e f o d) (u : mc_pos Q e f o U)
    (test : mc_cubes Q e f o U (mc_point Q e f d)) :
    mc_real Q e f U ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d
```

### [mc_output](ReturnMacReal.lean#L81)

Theorem

```lean
theorem mc_output (h : rf_law Q e o) (s : Start Q e f o)
    (obs : rf_observe Q e K L) (d : X) :
    ((∃ x y, K x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d) ∧
    ((∃ x y, L x y d) ↔ ∃ x a, Times Q e f x x a ∧ Times Q e f a x d)
```

## ReturnMacJoin

### [mc_join](ReturnMacJoin.lean#L49)

Theorem

```lean
theorem mc_join (s : Start Q e f o) (A : (X → Prop) → Prop)
    (states : ∀ U, A U → mc_state Q e f U) (pop : ∃ U, A U)
    (bound : ∃ b, Adjoint Q e f b b ∧ ∀ U, A U → ∀ x, U x → NormBelow Q e f x b) :
    ∃ V, mc_state Q e f V ∧ (∀ U, A U → ∀ x, U x → V x) ∧
      ∀ W, mc_state Q e f W → (∀ U, A U → ∀ x, U x → W x) → ∀ x, V x → W x
```

### [mc_all_points](ReturnMacJoin.lean#L78)

Theorem

```lean
theorem mc_all_points (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    (∀ U, mc_pos (Links K) e f o U → mc_real (Links K) e f U) ↔
      rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)
```

## ReturnMacBall

### [mc_diagonal](ReturnMacBall.lean#L48)

Theorem

```lean
theorem mc_diagonal (h : rf_law Q e o) (s : Start Q e f o)
    (obs : rf_observe Q e K L) (ed : NormBelow Q e f e d) :
    (∃ x, K x x d) ↔ ∃ x y, K x y d
```

### [mc_ball](ReturnMacBall.lean#L68)

Theorem

```lean
theorem mc_ball (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (ed : NormBelow (Links K) e f e d) :
    (∃ x y, K x y d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d
```

### [mc_two](ReturnMacBall.lean#L76)

Theorem

```lean
theorem mc_two (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e d) :
    (cb_target K e ↔ ∃ x, K x x d) ∧
    (cb_target K e ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d) ∧
    (cb_target K e ↔ ∃ x y, L x y d)
```

## ReturnMacField

### [mc_field](ReturnMacField.lean#L49)

Theorem

```lean
theorem mc_field (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (sub : ∀ d, U d → Radial Q e d)
    (add : ∀ x y z, U x → U y → Plus Q e f x y z → U z) :
    ((∀ x y d, K x y d → U d) ∨ (∀ x y d, L x y d → U d)) ↔
      ∀ d, U d ↔ Radial Q e d
```

### [mc_full_iff](ReturnMacField.lean#L71)

Theorem

```lean
theorem mc_full_iff (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (P : X → X → X → Prop) (side : Agree P K ∨ Agree P L) :
    (∀ x y z, (∃ i j, P i j x) → (∃ i j, P i j y) → Plus Q e f x y z → ∃ i j, P i j z)
      ↔ (∀ d, Radial Q e d → ∃ x a, Times Q e f x x a ∧ Times Q e f a x d)
```

## ReturnMacOutside

### [mc_outside](ReturnMacOutside.lean#L50)

Theorem

```lean
theorem mc_outside (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L) (miss : ¬ cb_target K e)
    (k : rf_law (Links C) E O) (t : Start (Links C) E F O)
    (r' : ReturnsAt C E F O) (obs' : rf_observe (Links C) E C D')
    (hit : cb_target C E) (copy : gp_copy (Links K) e C D' E T)
    (two : Plus (Links K) e f e e d) (two' : Plus (Links C) E F E E d') :
    T d d' ∧ (∃ y, C y y d') ∧ (∃ y, UnitInterior (Links C) y ∧ D' y y d') ∧
      ∀ y, (C y y d' ∨ D' y y d') → ¬ ∃ x, T x y
```

### [mc_two_root](ReturnMacOutside.lean#L75)

Theorem

```lean
theorem mc_two_root (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (two : Plus (Links K) e f e e d) :
    ∃ U, mc_pos (Links K) e f o U ∧
      mc_cubes (Links K) e f o U (mc_point (Links K) e f d) ∧
      (mc_real (Links K) e f U ↔ cb_target K e)
```

## ReturnMacPair

### [mc_pair](ReturnMacPair.lean#L51)

Theorem

```lean
theorem mc_pair :
    ∃ (X Y : Type) (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop)
      (e f o d : X) (E F O b : Y) (S : Nat → X → Prop) (A : Nat → Y → Prop)
      (G T : X → Y → Prop) (U : X → Prop) (V : Y → Prop),
      hr_gap K L e f o S ∧ hr_gap C D E F O A ∧
      ge_exhaustive (Links K) e f o ∧ ¬ cb_target K e ∧ cb_target C E ∧
      gp_copy (Links K) e C D E G ∧ ¬ (∀ y, ∃ x, G x y) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧ G d b ∧
      (∃ y, C y y b) ∧ (∃ y, UnitInterior (Links C) y ∧ D y y b) ∧
      (∀ y, (C y y b ∨ D y y b) → ¬ ∃ x, G x y) ∧
      ge_match (Links K) e f o (Links C) E F O T ∧ T d b ∧
      mc_pos (Links K) e f o U ∧ mc_pos (Links C) E F O V ∧
      mc_cubes (Links K) e f o U (mc_point (Links K) e f d) ∧
      mc_cubes (Links C) E F O V (mc_point (Links C) E F b) ∧
      mc_twin T U V ∧ ¬ mc_real (Links K) e f U ∧ mc_real (Links C) E F V
```

## ReturnMacRecord

### [mc_record](ReturnMacRecord.lean#L52)

Theorem

```lean
theorem mc_record (h : rf_solution Q e K L) (r : ReturnsAt K e f o)
    (law : rf_law (Links K) e o) (s : Start (Links K) e f o) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ d, (∃ x y, K x y d) ↔ ∃ x y, L x y d) ∧
      (∀ d, NormBelow (Links K) e f e d →
        ((∃ x y, K x y d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d)) ∧
      (∀ U, mc_pos (Links K) e f o U →
        ∃ W, mc_pos (Links K) e f o W ∧ mc_cubes (Links K) e f o W U) ∧
      ((∀ U, mc_pos (Links K) e f o U → mc_real (Links K) e f U) ↔
        rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
      (rg_decays K e f 3 2 → ∀ U, mc_state (Links K) e f U → ∀ x,
        mc_sum (Links K) e f U (mc_neg (Links K) e f o U) x ↔ mc_point (Links K) e f o x) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
