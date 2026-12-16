# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [scalars-audit.json](scalars-audit.json).

## ReturnScalarBase

### [cx_ring](ReturnScalarBase.lean#L46)

Definition

```lean
def cx_ring (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (U : X → Prop) (V : Y → Prop) (T : X → Y → Prop) :=
  (∀ {x y}, T x y → U x ∧ V y) ∧
  (∀ x, U x → ∃ y, T x y) ∧ (∀ y, V y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧ ir_carry T (Times Q e f) (Times R E F)
```

### [cx_fixed](ReturnScalarBase.lean#L52)

Definition

```lean
def cx_fixed (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  cx_ring Q e f R E F (fun x => Adjoint Q e f x x) (fun y => Adjoint R E F y y) T
```

### [cx_field](ReturnScalarBase.lean#L56)

Definition

```lean
def cx_field (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  cx_ring Q e f R E F (Radial Q e) (Radial R E) T ∧
  ∀ {x y a b}, T x a → T y b → (Adjoint Q e f x y ↔ Adjoint R E F a b)
```

### [cx_reverse](ReturnScalarBase.lean#L61)

Theorem

```lean
theorem cx_reverse (m : cx_ring Q e f R E F U V T) :
    cx_ring R E F Q e f V U (Reverse T)
```

### [cx_flip](ReturnScalarBase.lean#L66)

Theorem

```lean
theorem cx_flip (m : cx_field Q e f R E F T) :
    cx_field R E F Q e f (Reverse T)
```

### [cx_restrict](ReturnScalarBase.lean#L70)

Theorem

```lean
theorem cx_restrict (m : cx_field Q e f R E F T) :
    ∃ S, cx_fixed Q e f R E F S
```

## ReturnScalarFrame

### [cx_frame](ReturnScalarFrame.lean#L46)

Definition

```lean
def cx_frame (K : X → X → X → Prop) (e : X) (R : Y → Y → Prop) (E F O : Y) :=
  rf_law R E O ∧ Start R E F O ∧ ∃ G, Bridge (Links K) R G ∧ G e E
```

### [cx_source](ReturnScalarFrame.lean#L51)

Theorem

```lean
theorem cx_source (h : rf_solution Q e K L) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O
```

### [cx_native](ReturnScalarFrame.lean#L63)

Theorem

```lean
theorem cx_native (h : rf_solution Q e K L) :
    (∃ o, rf_law Q e o) ↔ Thin Q ∧ ∀ x, ¬ Q x x
```

### [cx_raw](ReturnScalarFrame.lean#L83)

Theorem

```lean
theorem cx_raw (h : rf_solution Q e K L) :
    (∃ f o, Start Q e f o) ↔ Thin Q ∧ ∀ x, ¬ Q x x
```

### [cx_frame_self](ReturnScalarFrame.lean#L96)

Theorem

```lean
theorem cx_frame_self (h : rf_solution Q e K L) :
    (∃ f o, cx_frame K e (Links K) e f o) ↔ Thin (Links K)
```

## ReturnScalarMaps

### [cx_ring_unit](ReturnScalarMaps.lean#L46)

Theorem

```lean
theorem cx_ring_unit (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_ring Q e f R E F U V T)
    (ru : ∀ x, U x → Radial Q e x) (rv : ∀ y, V y → Radial R E y)
    (ue : U e) (ve : V E) (uo : U o) (vo : V O) : T e E ∧ T o O
```

### [cx_field_unit](ReturnScalarMaps.lean#L60)

Theorem

```lean
theorem cx_field_unit (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F T) : T e E ∧ T o O
```

### [cx_fixed_unit](ReturnScalarMaps.lean#L65)

Theorem

```lean
theorem cx_fixed_unit (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_fixed Q e f R E F T) : T e E ∧ T o O
```

### [cx_ring_single](ReturnScalarMaps.lean#L70)

Theorem

```lean
theorem cx_ring_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_ring Q e f R E F U V T)
    (ru : ∀ x, U x → Radial Q e x) (rv : ∀ y, V y → Radial R E y)
    (ee : T e E) (xu : T x I) (xv : T x J) : I=J
```

### [cx_field_single](ReturnScalarMaps.lean#L77)

Theorem

```lean
theorem cx_field_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F T) (xu : T x I) (xv : T x J) : I=J
```

### [cx_fixed_single](ReturnScalarMaps.lean#L81)

Theorem

```lean
theorem cx_fixed_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_fixed Q e f R E F T) (xu : T x I) (xv : T x J) : I=J
```

### [cx_field_injective](ReturnScalarMaps.lean#L85)

Theorem

```lean
theorem cx_field_injective (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F T) (xu : T x I) (yu : T y I) : x=y
```

### [cx_fixed_injective](ReturnScalarMaps.lean#L89)

Theorem

```lean
theorem cx_fixed_injective (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_fixed Q e f R E F T) (xu : T x I) (yu : T y I) : x=y
```

### [cx_field_of](ReturnScalarMaps.lean#L95)

Theorem

```lean
theorem cx_field_of (s : Start Q e f o) (t : Start R E F O)
    (d : Bridge Q R T) (ea : T e E) : ∃ G, cx_field Q e f R E F G
```

## ReturnScalarPlane

### [cx_coordinate](ReturnScalarPlane.lean#L46)

Theorem

```lean
theorem cx_coordinate (s : Start Q e f o)
    (g : Grid Q e f a b x) (h : Grid Q e f c d y)
    (ci : Adjoint Q e f c i) (dj : Adjoint Q e f d j)
    (ak : Times Q e f a i k) (bl : Times Q e f b j l)
    (sum : Plus Q e f k l z) : Q x y ↔ Plus Q e f e z o
```

### [cx_grid_edge](ReturnScalarPlane.lean#L61)

Theorem

```lean
theorem cx_grid_edge (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) (one : T e E) (zero : T o O)
    {a' b' c' d' : Y}
    (g : Grid Q e f a b x) (h : Grid Q e f c d y)
    (g' : Grid R E F a' b' I) (h' : Grid R E F c' d' J)
    (ta : T a a') (tb : T b b') (tc : T c c') (td : T d d') :
    Q x y ↔ R I J
```

### [cx_plane_extend](ReturnScalarPlane.lean#L89)

Theorem

```lean
theorem cx_plane_extend (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) (one : T e E) (zero : T o O) :
    ∃ G, Bridge Q R G ∧ ∀ {x y}, T x y → G x y
```

### [cx_plane_realize](ReturnScalarPlane.lean#L117)

Theorem

```lean
theorem cx_plane_realize (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) :
    ∃ G, Bridge Q R G ∧ G e E ∧ ∀ x y, T x y ↔ Radial Q e x ∧ G x y
```

### [cx_plane](ReturnScalarPlane.lean#L130)

Theorem

```lean
theorem cx_plane (s : Start Q e f o) (t : Start R E F O)
    (m : cx_field Q e f R E F T) : ∃ G, Bridge Q R G ∧ G e E
```

## ReturnScalarPhase

### [cx_phase](ReturnScalarPhase.lean#L45)

Theorem

```lean
theorem cx_phase (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ i, AxialPhase Q e f o i
```

### [cx_ab](ReturnScalarPhase.lean#L55)

Theorem

```lean
theorem cx_ab (s : Start Q e f o) : Abelian Q e f
```

### [cx_live](ReturnScalarPhase.lean#L58)

Theorem

```lean
theorem cx_live (p : Spine Q e f o) (phase : AxialPhase Q e f o i) :
    Radial Q e i ∧ ¬ Origin Q i
```

### [cx_unique](ReturnScalarPhase.lean#L63)

Theorem

```lean
theorem cx_unique (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b)
    (h : Cartesian Q e f i x c d) : a=c ∧ b=d
```

### [cx_add](ReturnScalarPhase.lean#L70)

Theorem

```lean
theorem cx_add (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b)
    (h : Cartesian Q e f i y c d) (l : Cartesian Q e f i z u v) :
    Plus Q e f x y z ↔ CartesianSum Q e f a b c d u v
```

### [cx_mul](ReturnScalarPhase.lean#L81)

Theorem

```lean
theorem cx_mul (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b)
    (h : Cartesian Q e f i y c d) (l : Cartesian Q e f i z u v) :
    Times Q e f x y z ↔ CartesianProduct Q e f a b c d u v
```

### [cx_trace](ReturnScalarPhase.lean#L93)

Theorem

```lean
theorem cx_trace (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : AxialPhase Q e f o i) (g : Cartesian Q e f i x a b) :
    Adjoint Q e f x y ↔ ∃ z, Plus Q e f a a z ∧ Plus Q e f x y z
```

## ReturnScalarLift

### [cx_lift](ReturnScalarLift.lean#L45)

Definition

```lean
def cx_lift (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (E F I : Y)
    (T : X → Y → Prop) (x : X) (y : Y) :=
  ∃ a b c d, Cartesian Q e f i x a b ∧ Cartesian R E F I y c d ∧ T a c ∧ T b d
```

### [cx_reflect](ReturnScalarLift.lean#L51)

Theorem

```lean
theorem cx_reflect (m : cx_lift Q e f i R E F I T x x') :
    cx_lift R E F I Q e f i (Reverse T) x' x
```

### [cx_build](ReturnScalarLift.lean#L56)

Theorem

```lean
theorem cx_build (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) (rx : Radial Q e x) :
    ∃ y, cx_lift Q e f i R E F I T x y
```

### [cx_coeff](ReturnScalarLift.lean#L68)

Theorem

```lean
theorem cx_coeff (s : Start Q e f o) (m : cx_fixed Q e f R E F T)
    (ta : T a a') (tb : T b b') (tc : T c c') (td : T d d') (tu : T u u') (tv : T v v')
    (h : CartesianProduct Q e f a b c d u v) :
    CartesianProduct R E F a' b' c' d' u' v'
```

### [cx_sum_lift](ReturnScalarLift.lean#L85)

Theorem

```lean
theorem cx_sum_lift (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ir_carry (cx_lift Q e f i R E F I T) (Plus Q e f) (Plus R E F)
```

### [cx_prod_lift](ReturnScalarLift.lean#L94)

Theorem

```lean
theorem cx_prod_lift (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ir_carry (cx_lift Q e f i R E F I T) (Times Q e f) (Times R E F)
```

## ReturnScalarExtend

### [cx_embed](ReturnScalarExtend.lean#L47)

Theorem

```lean
theorem cx_embed (p : Spine Q e f o) (ri : Radial Q e i) (a : Adjoint Q e f x x) :
    Cartesian Q e f i x x o
```

### [cx_includes](ReturnScalarExtend.lean#L52)

Theorem

```lean
theorem cx_includes (p : Spine Q e f o) (q : Spine R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) (h : T x x') :
    cx_lift Q e f i R E F I T x x'
```

### [cx_star_lift](ReturnScalarExtend.lean#L59)

Theorem

```lean
theorem cx_star_lift (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T)
    (hx : cx_lift Q e f i R E F I T x x') (hy : cx_lift Q e f i R E F I T y y')
    (k : Adjoint Q e f x y) : Adjoint R E F x' y'
```

### [cx_extend](ReturnScalarExtend.lean#L72)

Theorem

```lean
theorem cx_extend (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    cx_field Q e f R E F (cx_lift Q e f i R E F I T)
```

### [cx_axis_i](ReturnScalarExtend.lean#L86)

Theorem

```lean
theorem cx_axis_i (p : Spine Q e f o) (ri : Radial Q e i) :
    Cartesian Q e f i i o e
```

### [cx_image_i](ReturnScalarExtend.lean#L92)

Theorem

```lean
theorem cx_image_i (p : Spine Q e f o) (q : Spine R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    cx_lift Q e f i R E F I T i I
```

## ReturnScalarOrientation

### [cx_phase_map](ReturnScalarOrientation.lean#L46)

Theorem

```lean
theorem cx_phase_map (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F W) (ph : AxialPhase Q e f o i) (image : W i I) :
    AxialPhase R E F O I
```

### [cx_rigid](ReturnScalarOrientation.lean#L55)

Theorem

```lean
theorem cx_rigid (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) (r : cx_field Q e f R E F W)
    (ext : ∀ {x y}, T x y → W x y) (image : W i I) (x : X) (y : Y) :
    W x y ↔ cx_lift Q e f i R E F I T x y
```

### [cx_phases](ReturnScalarOrientation.lean#L77)

Theorem

```lean
theorem cx_phases (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    ∃ j, i≠j ∧ Plus Q e f i j o ∧ AxialPhase Q e f o j ∧
      ∀ k, AxialPhase Q e f o k → k=i ∨ k=j
```

### [cx_two](ReturnScalarOrientation.lean#L87)

Theorem

```lean
theorem cx_two (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ∃ (J : Y) (A B : X → Y → Prop), I≠J ∧ Plus R E F I J O ∧
      cx_field Q e f R E F A ∧ cx_field Q e f R E F B ∧
      (∀ x y, T x y → A x y ∧ B x y) ∧ A i I ∧ B i J ∧ ¬ B i I ∧
      ∀ W, cx_field Q e f R E F W → (∀ x y, T x y → W x y) →
        (∀ x y, W x y ↔ A x y) ∨ (∀ x y, W x y ↔ B x y)
```

## ReturnScalarRealize

### [cx_realize](ReturnScalarRealize.lean#L48)

Theorem

```lean
theorem cx_realize (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : cx_fixed Q e f R E F T) :
    ∃ G, Bridge Q R G ∧ G e E ∧ G i I ∧
      ∀ x y, T x y ↔ Adjoint Q e f x x ∧ G x y
```

### [cx_scalar_iff](ReturnScalarRealize.lean#L67)

Theorem

```lean
theorem cx_scalar_iff (s : Start Q e f o) (t : Start R E F O)
    (a : rf_law Q e o) (b : rf_law R E O) :
    (∃ T, Bridge Q R T) ↔ ∃ W, cx_fixed Q e f R E F W
```

### [cx_chain](ReturnScalarRealize.lean#L81)

Theorem

```lean
theorem cx_chain {Z : Type} {P : Z → Z → Prop} {W : Y → Z → Prop}
    (a : Bridge Q R T) (b : Bridge R P W) :
    Bridge Q P (fun x z => ∃ y, T x y ∧ W y z)
```

### [cx_frames](ReturnScalarRealize.lean#L99)

Theorem

```lean
theorem cx_frames (u : cx_frame K e P a₁ b₁ c₁) (v : cx_frame C E P' a₂ b₂ c₂) :
    (∃ G, Bridge (Links K) (Links C) G) ↔ ∃ T, cx_fixed P a₁ b₁ P' a₂ b₂ T
```

## ReturnScalarHuaLine

### [cx_inverse](ReturnScalarHuaLine.lean#L46)

Definition

```lean
def cx_inverse (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  (∀ {x y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧
  (∀ x, Adjoint Q e f x x → ∃ y, T x y) ∧
  (∀ y, Adjoint R E F y y → ∃ x, T x y) ∧
  T e E ∧ ir_carry T (Plus Q e f) (Plus R E F) ∧
  ∀ {x y a b}, T x a → T y b → (Times Q e f x y e ↔ Times R E F a b E)
```

### [cx_inverse_of](ReturnScalarHuaLine.lean#L54)

Theorem

```lean
theorem cx_inverse_of (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) : cx_inverse Q e f R E F T
```

### [cx_inverse_flip](ReturnScalarHuaLine.lean#L59)

Theorem

```lean
theorem cx_inverse_flip (m : cx_inverse Q e f R E F T) :
    cx_inverse R E F Q e f (Reverse T)
```

### [cx_inverse_zero](ReturnScalarHuaLine.lean#L64)

Theorem

```lean
theorem cx_inverse_zero (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_inverse Q e f R E F T) : T o O
```

### [cx_inverse_single](ReturnScalarHuaLine.lean#L73)

Theorem

```lean
theorem cx_inverse_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_inverse Q e f R E F T) (xu : T x I) (xv : T x J) : I=J
```

### [cx_hua_complement](ReturnScalarHuaLine.lean#L81)

Theorem

```lean
theorem cx_hua_complement (p : Spine Q e f o) (ax : Adjoint Q e f x x) :
    ∃ r, Adjoint Q e f r r ∧ Plus Q e f x r e
```

### [cx_hua_reciprocal](ReturnScalarHuaLine.lean#L91)

Theorem

```lean
theorem cx_hua_reciprocal (p : Spine Q e f o) (ax : Adjoint Q e f x x)
    (nx : ¬ Origin Q x) : ∃ u, Adjoint Q e f u u ∧ Times Q e f x u e
```

### [cx_hua_identity](ReturnScalarHuaLine.lean#L99)

Theorem

```lean
theorem cx_hua_identity (p : Spine Q e f o) (ab : Abelian Q e f)
    (xr : Plus Q e f x r e) (ru : Times Q e f r u e) (xv : Times Q e f x v e)
    (uv : Plus Q e f u v t) (mul : Times Q e f x r w) : Times Q e f w t e
```

### [cx_hua_resolve](ReturnScalarHuaLine.lean#L108)

Theorem

```lean
theorem cx_hua_resolve (p : Spine Q e f o) (ab : Abelian Q e f)
    (xr : Plus Q e f x r e) (ru : Times Q e f r u e) (xv : Times Q e f x v e)
    (uv : Plus Q e f u v t) (wt : Times Q e f w t e)
    (zw : Plus Q e f z w x) : Times Q e f x x z
```

## ReturnScalarHua

### [cx_hua_square](ReturnScalarHua.lean#L46)

Theorem

```lean
theorem cx_hua_square (s : Start Q e f o) (t : Start R E F O)
    (m : cx_inverse Q e f R E F T) (xi : T x I) (zj : T z J)
    (sq : Times Q e f x x z) : Times R E F I I J
```

### [cx_hua_double](ReturnScalarHua.lean#L89)

Theorem

```lean
theorem cx_hua_double (p : Spine Q e f o) (xx : Plus Q e f x x z)
    (yy : Plus Q e f y y z) : x=y
```

### [cx_hua_polar](ReturnScalarHua.lean#L105)

Theorem

```lean
theorem cx_hua_polar (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Times Q e f x x a) (yy : Times Q e f y y b)
    (xy : Plus Q e f x y k) (kk : Times Q e f k k c)
    (prod : Times Q e f x y z) (add : Plus Q e f a b d) (zz : Plus Q e f z z l) :
    Plus Q e f d l c
```

### [cx_hua_polar_back](ReturnScalarHua.lean#L118)

Theorem

```lean
theorem cx_hua_polar_back (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Times Q e f x x a) (yy : Times Q e f y y b)
    (xy : Plus Q e f x y k) (kk : Times Q e f k k c)
    (add : Plus Q e f a b d) (zz : Plus Q e f z z l) (dl : Plus Q e f d l c) :
    Times Q e f x y z
```

### [cx_hua_times](ReturnScalarHua.lean#L131)

Theorem

```lean
theorem cx_hua_times (s : Start Q e f o) (t : Start R E F O)
    (m : cx_inverse Q e f R E F T) {H : Y} (xi : T x I) (yj : T y J)
    (zh : T z H) (prod : Times Q e f x y z) : Times R E F I J H
```

### [cx_hua](ReturnScalarHua.lean#L163)

Theorem

```lean
theorem cx_hua (s : Start Q e f o) (t : Start R E F O)
    (m : cx_inverse Q e f R E F T) : cx_fixed Q e f R E F T
```

### [cx_hua_iff](ReturnScalarHua.lean#L168)

Theorem

```lean
theorem cx_hua_iff (s : Start Q e f o) (t : Start R E F O) :
    cx_inverse Q e f R E F T ↔ cx_fixed Q e f R E F T
```

## ReturnScalarNormalize

### [cx_unmarked](ReturnScalarNormalize.lean#L46)

Definition

```lean
def cx_unmarked (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  (∀ {x y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧
  (∀ x, Adjoint Q e f x x → ∃ y, T x y) ∧
  (∀ y, Adjoint R E F y y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧
  ∀ {x y a b}, T x a → T y b → (Times Q e f x y e ↔ Times R E F a b E)
```

### [cx_negative](ReturnScalarNormalize.lean#L54)

Definition

```lean
def cx_negative (R : Y → Y → Prop) (E F O : Y) (T : X → Y → Prop) (x : X) (y : Y) :=
  ∃ v, T x v ∧ Plus R E F v y O
```

### [cx_unmark](ReturnScalarNormalize.lean#L57)

Theorem

```lean
theorem cx_unmark (m : cx_inverse Q e f R E F T) : cx_unmarked Q e f R E F T
```

### [cx_negative_fixed](ReturnScalarNormalize.lean#L60)

Theorem

```lean
theorem cx_negative_fixed (p : Spine Q e f o) (ax : Adjoint Q e f x x)
    (xy : Plus Q e f x y o) : Adjoint Q e f y y
```

### [cx_negative_add](ReturnScalarNormalize.lean#L69)

Theorem

```lean
theorem cx_negative_add (p : Spine Q e f o)
    (xi : Plus Q e f x i o) (yj : Plus Q e f y j o) (zk : Plus Q e f z k o)
    (xy : Plus Q e f x y z) : Plus Q e f i j k
```

### [cx_negative_mul](ReturnScalarNormalize.lean#L79)

Theorem

```lean
theorem cx_negative_mul (p : Spine Q e f o) (xi : Plus Q e f x i o)
    (yj : Plus Q e f y j o) (xy : Times Q e f x y z) : Times Q e f i j z
```

### [cx_negative_map](ReturnScalarNormalize.lean#L86)

Theorem

```lean
theorem cx_negative_map (q : Spine R E F O) (m : cx_unmarked Q e f R E F T) :
    cx_unmarked Q e f R E F (cx_negative R E F O T)
```

### [cx_normalize_sign](ReturnScalarNormalize.lean#L109)

Theorem

```lean
theorem cx_normalize_sign (s : Start Q e f o) (t : Start R E F O)
    (m : cx_unmarked Q e f R E F T) :
    cx_fixed Q e f R E F T ∨ cx_fixed Q e f R E F (cx_negative R E F O T)
```

### [cx_normalize](ReturnScalarNormalize.lean#L121)

Theorem

```lean
theorem cx_normalize (s : Start Q e f o) (t : Start R E F O)
    (m : cx_unmarked Q e f R E F T) : ∃ W, cx_fixed Q e f R E F W
```

## ReturnScalarContact

### [cx_line](ReturnScalarContact.lean#L47)

Definition

```lean
def cx_line (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  (∀ {x y}, T x y → Adjoint Q e f x x ∧ Adjoint R E F y y) ∧
  (∀ x, Adjoint Q e f x x → ∃ y, T x y) ∧
  (∀ y, Adjoint R E F y y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧
  ∀ {x y a b}, T x a → T y b → (Q x y ↔ R a b)
```

### [cx_mirror](ReturnScalarContact.lean#L55)

Theorem

```lean
theorem cx_mirror (p : Spine Q e f o) (ax : Adjoint Q e f x x) :
    ∃ r, Adjoint Q e f r r ∧ Plus Q e f x r o
```

### [cx_line_zero](ReturnScalarContact.lean#L65)

Theorem

```lean
theorem cx_line_zero (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_line Q e f R E F T) : T o O
```

### [cx_reciprocal](ReturnScalarContact.lean#L74)

Theorem

```lean
theorem cx_reciprocal (s : Start Q e f o) (rx : Radial Q e x) (ay : Adjoint Q e f y y)
    (neg : Plus Q e f y z o) : Q x y ↔ Times Q e f x z e
```

### [cx_line_of](ReturnScalarContact.lean#L90)

Theorem

```lean
theorem cx_line_of (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) : cx_line Q e f R E F T
```

## ReturnScalarLine

### [cx_contacts](ReturnScalarLine.lean#L45)

Theorem

```lean
theorem cx_contacts (s : Start Q e f o) (t : Start R E F O)
    (m : cx_line Q e f R E F T) : cx_unmarked Q e f R E F T
```

### [cx_sign](ReturnScalarLine.lean#L61)

Theorem

```lean
theorem cx_sign (s : Start Q e f o) (t : Start R E F O)
    (m : cx_line Q e f R E F T) :
    cx_fixed Q e f R E F T ∨ cx_fixed Q e f R E F (cx_negative R E F O T)
```

### [cx_line_iff](ReturnScalarLine.lean#L66)

Theorem

```lean
theorem cx_line_iff (s : Start Q e f o) (t : Start R E F O) :
    (∃ T, cx_fixed Q e f R E F T) ↔ ∃ T, cx_line Q e f R E F T
```

## ReturnScalarSelection

### [cx_direct](ReturnScalarSelection.lean#L49)

Theorem

```lean
theorem cx_direct (h : rf_law Q e o) (s : Start Q e f o) :
    cx_frame (Dual Q e true) e Q e f o
```

### [cx_selection](ReturnScalarSelection.lean#L58)

Theorem

```lean
theorem cx_selection (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (u : cx_frame K e P a₁ b₁ c₁) (v : cx_frame C E P' a₂ b₂ c₂) :
    (∃ T, cx_line P a₁ b₁ P' a₂ b₂ T) ↔
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D'
```

### [cx_incidence](ReturnScalarSelection.lean#L71)

Theorem

```lean
theorem cx_incidence (h : rf_solution Q e K L) (j : rf_solution R E C D')
    (u : cx_frame K e P a₁ b₁ c₁) (v : cx_frame C E P' a₂ b₂ c₂) :
    (∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G) ↔
    ∃ T, cx_line P a₁ b₁ P' a₂ b₂ T
```

### [cx_universal](ReturnScalarSelection.lean#L79)

Theorem

```lean
theorem cx_universal :
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e f o : X) (E F O : Y), rf_law Q e o → Start Q e f o →
      rf_law R E O → Start R E F O → ∃ T, cx_line Q e f R E F T) ↔
    (∀ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop)
      (e : X) (a : Y) K L C D, rf_solution Q e K L → rf_solution R a C D →
      ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K C ∧ ir_carry G L D)
```

## ReturnScalarConjugation

### [cx_conjugate](ReturnScalarConjugation.lean#L44)

Theorem

```lean
theorem cx_conjugate (s : Start Q e f o) :
    cx_field Q e f Q e f (Adjoint Q e f)
```

### [cx_symmetry](ReturnScalarConjugation.lean#L77)

Theorem

```lean
theorem cx_symmetry (h : rf_solution Q e K L) (s : Start Q e f o)
    (ph : AxialPhase Q e f o i) :
    ∃ j G, i≠j ∧ Plus Q e f i j o ∧ Bridge Q Q G ∧ G e e ∧ G i j ∧
      (∀ x y, G x y → G y x) ∧ (∀ x y z, G x y → G y z → SameRow Q x z) ∧
      (∀ x y, Radial Q e x → (G x y ↔ Adjoint Q e f x y)) ∧
      ir_carry G K K ∧ ir_carry G L L
```

## ReturnScalarRecord

### [cx_record](ReturnScalarRecord.lean#L46)

Theorem

```lean
theorem cx_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (rf_solution Q e K L ∧
       (∃ (Z : Type) (P : Z → Z → Prop) (a b c : Z), cx_frame K e P a b c) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∀ (Z Z' : Type) (P : Z → Z → Prop) (P' : Z' → Z' → Prop)
          (a b c : Z) (u v w : Z'), cx_frame K e P a b c → cx_frame C E P' u v w →
         ((∃ T, cx_line P a b P' u v T) ↔
           ∃ G : X → Y → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
             ir_carry G K C ∧ ir_carry G L D)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

### [cx_closed](ReturnScalarRecord.lean#L63)

Theorem

```lean
theorem cx_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o i j : X) (G : X → X → Prop)
      (S : Nat → X → Prop),
      rf_law (Links K) e o ∧ Start (Links K) e f o ∧ rf_solution (Links K) e K L ∧
      AxialPhase (Links K) e f o i ∧ i≠j ∧ Plus (Links K) e f i j o ∧
      Bridge (Links K) (Links K) G ∧ G e e ∧ G i j ∧ ¬ G i i ∧
      (∀ x y z, G x y → G y z → SameRow (Links K) x z) ∧
      (∀ x y, Radial (Links K) e x → (G x y ↔ Adjoint (Links K) e f x y)) ∧
      ir_carry G K K ∧ ir_carry G L L ∧
      (∀ U : X → Prop, Batch U → ∃ m, ∀ n, m ≤ n → ∀ x, U x → S n x) ∧
      (∀ n, Batch (S n) ∧ cl_larger K (S n) (S (n+1)))
```
