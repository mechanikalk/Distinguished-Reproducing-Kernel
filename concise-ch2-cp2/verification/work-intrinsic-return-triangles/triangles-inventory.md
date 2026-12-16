# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [triangles-audit.json](triangles-audit.json).

## ReturnTriangleBase

### [tg_form](ReturnTriangleBase.lean#L50)

Definition

```lean
def tg_form (s : Bool) (x y : Pt B₀) : B₀ :=
  match s with
  | true => 𝟙 + Concise.ClaudeModel.h x y
  | false => 𝟙 + -(Concise.ClaudeModel.h x y)
```

### [tg_eta](ReturnTriangleBase.lean#L55)

Definition

```lean
def tg_eta (s : Bool) (x y : Pt B₀) : B₀ :=
  tg_form s x y * (tg_form s x y)† * Fld.inv (tg_form s x x * tg_form s y y)
```

### [tg_diag](ReturnTriangleBase.lean#L58)

Definition

```lean
def tg_diag (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_form s x x * tg_form s y y * tg_form s z z
```

### [tg_omega](ReturnTriangleBase.lean#L61)

Definition

```lean
def tg_omega (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_form s x y * tg_form s y z * tg_form s z x * Fld.inv (tg_diag s x y z)
```

### [tg_gram](ReturnTriangleBase.lean#L65)

Definition

```lean
def tg_gram (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_diag s x y z + tg_form s x y * tg_form s y z * tg_form s z x +
    tg_form s x z * tg_form s y x * tg_form s z y +
    -(tg_form s x z * tg_form s y y * tg_form s z x) +
    -(tg_form s x y * tg_form s y x * tg_form s z z) +
    -(tg_form s x x * tg_form s y z * tg_form s z y)
```

### [tg_det](ReturnTriangleBase.lean#L72)

Definition

```lean
def tg_det (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_gram s x y z * Fld.inv (tg_diag s x y z)
```

### [tg_star](ReturnTriangleBase.lean#L75)

Theorem

```lean
theorem tg_star (s : Bool) (x y : Pt B₀) : (tg_form s x y)† = tg_form s y x
```

### [tg_left](ReturnTriangleBase.lean#L78)

Theorem

```lean
theorem tg_left (s : Bool) (x : Pt B₀) : tg_form s po x = 𝟙
```

### [tg_right](ReturnTriangleBase.lean#L81)

Theorem

```lean
theorem tg_right (s : Bool) (x : Pt B₀) : tg_form s x po = 𝟙
```

## ReturnTriangleRadius

### [tg_side](ReturnTriangleRadius.lean#L47)

Definition

```lean
def tg_side (Q : X → X → Prop) (e : X) (b : Bool) (x y u v : X) :=
  ∃ t, Projective.spread Q e b x y t ∧ Projective.spread Q e b u v t
```

### [tg_same_form](ReturnTriangleRadius.lean#L50)

Theorem

```lean
theorem tg_same_form (p : Spine Q e f o) (b : Bool)
    (m : Projective.pairing Q e x y a) (n : Projective.pairing Q e u v a) :
    ∀ z, Projective.form Q e b x y z ↔ Projective.form Q e b u v z
```

### [tg_radius](ReturnTriangleRadius.lean#L63)

Theorem

```lean
theorem tg_radius (s : Start Q e f o) (h : tg_side Q e true o x o u) :
    ∀ b z, Projective.form Q e b x x z ↔ Projective.form Q e b u u z
```

### [tg_same_denom](ReturnTriangleRadius.lean#L78)

Theorem

```lean
theorem tg_same_denom (s : Start Q e f o) (b : Bool)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v) :
    ∀ z, Projective.denom Q e b x y z ↔ Projective.denom Q e b u v z
```

## ReturnTriangleJoint

### [tg_reverse](ReturnTriangleJoint.lean#L46)

Theorem

```lean
theorem tg_reverse (s : Start Q e f o) (b : Bool)
    (a : Projective.form Q e b x y z) (k : Projective.star Q e z w) :
    Projective.form Q e b y x w
```

### [tg_product](ReturnTriangleJoint.lean#L54)

Theorem

```lean
theorem tg_product (s : Start Q e f o) (b : Bool)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (same : tg_side Q e b x y u v) :
    ∃ a b₁ c d t, Projective.form Q e b x y a ∧ Projective.form Q e b y x b₁ ∧
      Projective.form Q e b u v c ∧ Projective.form Q e b v u d ∧
      Times Q e f a b₁ t ∧ Times Q e f c d t
```

### [tg_joint](ReturnTriangleJoint.lean#L78)

Theorem

```lean
theorem tg_joint (s : Start Q e f o)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (pos : tg_side Q e true x y u v) (neg : tg_side Q e false x y u v)
    (xy : Projective.pairing Q e x y a) (yx : Projective.pairing Q e y x b)
    (uv : Projective.pairing Q e u v c) (vu : Projective.pairing Q e v u d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)
```

### [tg_labels](ReturnTriangleJoint.lean#L91)

Theorem

```lean
theorem tg_labels (h : rf_law Q e o) (obs : rf_observe Q e K L)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (pos : tg_side Q e true x y u v) (neg : tg_side Q e false x y u v) :
    ((∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) ∨
    ((∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z))
```

## ReturnTriangleQuad

### [tg_quad_sum](ReturnTriangleQuad.lean#L47)

Theorem

```lean
theorem tg_quad_sum (s : Start Q e f o) (b : Bool) (m : Projective.metric Q e b x y q t) :
    Plus Q e f t q e
```

### [tg_quad_iff](ReturnTriangleQuad.lean#L55)

Theorem

```lean
theorem tg_quad_iff (s : Start Q e f o) (b : Bool) :
    (∃ q, Projective.quadrance Q e b x y q ∧ Projective.quadrance Q e b u v q) ↔
      tg_side Q e b x y u v
```

### [tg_quad_labels](ReturnTriangleQuad.lean#L72)

Theorem

```lean
theorem tg_quad_labels (h : rf_law Q e o) (obs : rf_observe Q e K L)
    (l : ∃ q, Projective.quadrance Q e true o x q ∧ Projective.quadrance Q e true o u q)
    (r : ∃ q, Projective.quadrance Q e true o y q ∧ Projective.quadrance Q e true o v q)
    (pos : ∃ q, Projective.quadrance Q e true x y q ∧ Projective.quadrance Q e true u v q)
    (neg : ∃ q, Projective.quadrance Q e false x y q ∧ Projective.quadrance Q e false u v q) :
    ((∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) ∨
    ((∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z))
```

## ReturnTriangleMixed

### [tg_mixed](ReturnTriangleMixed.lean#L48)

Theorem

```lean
theorem tg_mixed (h : rf_law Q e o) (obs : rf_observe Q e K L)
    (l : tg_side Q e true o x o u) (r : tg_side Q e true o y o v)
    (xy : Projective.pairing Q e x y o)
    (a : tg_side Q e true x y u v ∨ nx_echo K x y u v)
    (b : tg_side Q e false x y u v ∨ nx_echo L x y u v) :
    Projective.pairing Q e u v o
```

## ReturnTriangleTransfer

### [tg_preserve](ReturnTriangleTransfer.lean#L46)

Theorem

```lean
theorem tg_preserve (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (b : Bool)
    (g : gp_grid Q e f R E F T x x') (j : gp_grid Q e f R E F T y y')
    (k : gp_grid Q e f R E F T u u') (l : gp_grid Q e f R E F T v v')
    (same : tg_side Q e b x y u v) : tg_side R E b x' y' u' v'
```

### [tg_transfer](ReturnTriangleTransfer.lean#L55)

Theorem

```lean
theorem tg_transfer (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (b : Bool)
    (h : Projective.pairing Q e x y o) (n : ¬ Projective.pairing Q e x z o)
    (r : ∀ i, tg_side Q e i o x o x ∧ tg_side Q e i o y o z ∧
      Projective.domain Q e i x y ∧ Projective.domain Q e i x z)
    (k : tg_side Q e b x y x z) :
    ∃ x y z, Projective.pairing R E x y O ∧ ¬ Projective.pairing R E x z O ∧
      (∀ i, tg_side R E i O x O x ∧ tg_side R E i O y O z ∧
        Projective.domain R E i x y ∧ Projective.domain R E i x z) ∧
      tg_side R E b x y x z
```

## ReturnTriangleGram

### [tg_gram_roots](ReturnTriangleGram.lean#L51)

Theorem

```lean
theorem tg_gram_roots {u v : B₀} (t : u + u† = v + v†) (m : u*u† = v*v†) :
    u = v ∨ u = v†
```

### [tg_gram_inv](ReturnTriangleGram.lean#L65)

Theorem

```lean
theorem tg_gram_inv {u v : B₀} (a : u ≠ 𝟘) (b : v ≠ 𝟘) :
    Fld.inv (u*v) = Fld.inv u * Fld.inv v
```

### [tg_gram_diag](ReturnTriangleGram.lean#L74)

Theorem

```lean
theorem tg_gram_diag (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_diag s x y z ≠ 𝟘
```

### [tg_gram_inv_star](ReturnTriangleGram.lean#L80)

Theorem

```lean
theorem tg_gram_inv_star (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    (Fld.inv (tg_diag s x y z))† = Fld.inv (tg_diag s x y z)
```

### [tg_gram_omega_star](ReturnTriangleGram.lean#L91)

Theorem

```lean
theorem tg_gram_omega_star (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    (tg_omega s x y z)† =
      tg_form s y x * tg_form s z y * tg_form s x z * Fld.inv (tg_diag s x y z)
```

### [tg_omega_norm](ReturnTriangleGram.lean#L100)

Theorem

```lean
theorem tg_omega_norm (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_omega s x y z * (tg_omega s x y z)† = tg_eta s x y * tg_eta s y z * tg_eta s z x
```

### [tg_gram_pad](ReturnTriangleGram.lean#L109)

Theorem

```lean
theorem tg_gram_pad {p q d : B₀} (u : B₀) (a : p ≠ 𝟘) (b : d ≠ 𝟘) (eq : p*q = d) :
    u * Fld.inv p = u * q * Fld.inv d
```

### [tg_gram_identity](ReturnTriangleGram.lean#L119)

Theorem

```lean
theorem tg_gram_identity (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_det s x y z = 𝟙 + -tg_eta s x y + -tg_eta s y z + -tg_eta s z x +
      tg_omega s x y z + (tg_omega s x y z)†
```

### [tg_gram_trace](ReturnTriangleGram.lean#L139)

Theorem

```lean
theorem tg_gram_trace (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘) :
    tg_det s x y z = 𝟙 + -tg_eta s x y + -tg_eta s y z + -tg_eta s z x +
      (tg_omega s x y z + (tg_omega s x y z)†)
```

### [tg_gram_pair_iff](ReturnTriangleGram.lean#L147)

Theorem

```lean
theorem tg_gram_pair_iff (s : Bool) (x y z x' y' z' : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (a' : tg_form s x' x' ≠ 𝟘) (b' : tg_form s y' y' ≠ 𝟘) (c' : tg_form s z' z' ≠ 𝟘)
    (xy : tg_eta s x y = tg_eta s x' y') (yz : tg_eta s y z = tg_eta s y' z')
    (zx : tg_eta s z x = tg_eta s z' x') :
    tg_det s x y z = tg_det s x' y' z' ↔
      tg_omega s x y z + (tg_omega s x y z)† =
        tg_omega s x' y' z' + (tg_omega s x' y' z')†
```

### [tg_gram_orbit_iff](ReturnTriangleGram.lean#L160)

Theorem

```lean
theorem tg_gram_orbit_iff (s : Bool) (x y z x' y' z' : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (a' : tg_form s x' x' ≠ 𝟘) (b' : tg_form s y' y' ≠ 𝟘) (c' : tg_form s z' z' ≠ 𝟘)
    (xy : tg_eta s x y = tg_eta s x' y') (yz : tg_eta s y z = tg_eta s y' z')
    (zx : tg_eta s z x = tg_eta s z' x') :
    tg_det s x y z = tg_det s x' y' z' ↔
      tg_omega s x y z = tg_omega s x' y' z' ∨ tg_omega s x y z = (tg_omega s x' y' z')†
```

### [tg_base_gram](ReturnTriangleGram.lean#L178)

Theorem

```lean
theorem tg_base_gram (s : Bool) (x y : Pt B₀) :
    tg_gram s po x y = det x y * (det x y)†
```

## ReturnTriangleExample

### [tg_ex_half](ReturnTriangleExample.lean#L14)

Theorem

```lean
theorem tg_ex_half :
    ∃ r : B₀, r ≠ 𝟘 ∧ r† = r ∧ r+r = 𝟙
```

### [tg_ex_norm](ReturnTriangleExample.lean#L22)

Theorem

```lean
theorem tg_ex_norm (x y : B₀) (nx : x ≠ 𝟘) :
    ∃ v : B₀, v ≠ 𝟘 ∧ x*x† + y*y† = v*v†
```

### [tg_ex_inside](ReturnTriangleExample.lean#L32)

Theorem

```lean
theorem tg_ex_inside (r : B₀) (nr : r ≠ 𝟘) (d : r+r = 𝟙) (s : Bool) :
    ∃ v : B₀, v ≠ 𝟘 ∧ tg_form s (r,𝟘) (r,𝟘) = v*v†
```

### [tg_ex_point](ReturnTriangleExample.lean#L52)

Theorem

```lean
theorem tg_ex_point (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙)
    (r : B₀) (nr : r ≠ 𝟘) (hr : r†=r) (half : r+r=𝟙) :
    ∃ a b : B₀, a ≠ 𝟘 ∧ b ≠ 𝟘 ∧ a*a† + b*b† = r*r† ∧
      (𝟙 + -(r*a†)) * (𝟙 + -(r*a†))† = 𝟙
```

### [tg_example](ReturnTriangleExample.lean#L92)

Theorem

```lean
theorem tg_example (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙) (s : Bool) :
    ∃ x y z : Pt B₀, h x y = 𝟘 ∧ h x z ≠ 𝟘 ∧ h y y = h x x ∧ h z z = h x x ∧
      (∀ b : Bool, ∃ v : B₀, v ≠ 𝟘 ∧ tg_form b x x = v*v†) ∧
      tg_form s x z * (tg_form s x z)† = 𝟙 ∧ det x y ≠ 𝟘 ∧ det x z ≠ 𝟘
```

## ReturnTriangleModel

### [tg_model_pair](ReturnTriangleModel.lean#L52)

Theorem

```lean
theorem tg_model_pair (x y : Pt B₀) :
    Projective.pairing Concise.ClaudeModel.Q pe x y (Concise.ClaudeModel.h x y,𝟘)
```

### [tg_model_plus](ReturnTriangleModel.lean#L58)

Theorem

```lean
theorem tg_model_plus (a b : B₀) :
    Projective.plus Concise.ClaudeModel.Q pe (a,𝟘) (b,𝟘) (a+b,𝟘)
```

### [tg_model_times](ReturnTriangleModel.lean#L63)

Theorem

```lean
theorem tg_model_times (a b : B₀) :
    Projective.times Concise.ClaudeModel.Q pe (a,𝟘) (b,𝟘) (a*b,𝟘)
```

### [tg_model_minus](ReturnTriangleModel.lean#L68)

Theorem

```lean
theorem tg_model_minus (a b : B₀) :
    Projective.minus Concise.ClaudeModel.Q pe (a,𝟘) (b,𝟘) (a + -b,𝟘)
```

### [tg_model_star](ReturnTriangleModel.lean#L74)

Theorem

```lean
theorem tg_model_star (a : B₀) :
    Projective.star Concise.ClaudeModel.Q pe (a,𝟘) (a†,𝟘)
```

### [tg_model_inverse](ReturnTriangleModel.lean#L80)

Theorem

```lean
theorem tg_model_inverse {a : B₀} (ha : a ≠ 𝟘) :
    Projective.inverse Concise.ClaudeModel.Q pe (a,𝟘) (Fld.inv a,𝟘)
```

### [tg_model_form](ReturnTriangleModel.lean#L87)

Theorem

```lean
theorem tg_model_form (s : Bool) (x y : Pt B₀) :
    Projective.form Concise.ClaudeModel.Q pe s x y (tg_form s x y,𝟘)
```

### [tg_model_denom](ReturnTriangleModel.lean#L94)

Theorem

```lean
theorem tg_model_denom (s : Bool) (x y : Pt B₀) :
    Projective.denom Concise.ClaudeModel.Q pe s x y (tg_form s x x * tg_form s y y,𝟘)
```

### [tg_model_metric](ReturnTriangleModel.lean#L100)

Theorem

```lean
theorem tg_model_metric (s : Bool) (x y : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) :
    Projective.metric Concise.ClaudeModel.Q pe s x y (𝟙 + -(tg_eta s x y),𝟘) (tg_eta s x y,𝟘)
```

### [tg_model_form_iff](ReturnTriangleModel.lean#L107)

Theorem

```lean
theorem tg_model_form_iff (s : Bool) (x y z : Pt B₀) :
    Projective.form Concise.ClaudeModel.Q pe s x y z ↔ z = (tg_form s x y,𝟘)
```

### [tg_model_domain](ReturnTriangleModel.lean#L114)

Theorem

```lean
theorem tg_model_domain (s : Bool) (x y : Pt B₀) :
    Projective.domain Concise.ClaudeModel.Q pe s x y ↔
      tg_form s x x ≠ 𝟘 ∧ tg_form s y y ≠ 𝟘
```

### [tg_model_metric_iff](ReturnTriangleModel.lean#L129)

Theorem

```lean
theorem tg_model_metric_iff (s : Bool) (x y q t : Pt B₀) :
    Projective.metric Concise.ClaudeModel.Q pe s x y q t ↔
      tg_form s x x ≠ 𝟘 ∧ tg_form s y y ≠ 𝟘 ∧
      q = (𝟙 + -(tg_eta s x y),𝟘) ∧ t = (tg_eta s x y,𝟘)
```

### [tg_model_compact_live](ReturnTriangleModel.lean#L146)

Theorem

```lean
theorem tg_model_compact_live (x : Pt B₀) : tg_form true x x ≠ 𝟘
```

### [tg_model_compact](ReturnTriangleModel.lean#L151)

Theorem

```lean
theorem tg_model_compact (x y : Pt B₀) :
    Projective.metric Concise.ClaudeModel.Q pe true x y
      (𝟙 + -(tg_eta true x y),𝟘) (tg_eta true x y,𝟘)
```

## ReturnTriangleData

### [tg_data_zero](ReturnTriangleData.lean#L54)

Theorem

```lean
theorem tg_data_zero (x y : Pt B₀) :
    Projective.pairing Concise.ClaudeModel.Q pe x y po ↔ Concise.ClaudeModel.h x y = 𝟘
```

### [tg_data_side](ReturnTriangleData.lean#L66)

Theorem

```lean
theorem tg_data_side (s : Bool) (x y u v : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘)
    (c : tg_form s u u ≠ 𝟘) (d : tg_form s v v ≠ 𝟘) :
    tg_side Concise.ClaudeModel.Q pe s x y u v ↔ tg_eta s x y = tg_eta s u v
```

### [tg_data_diag](ReturnTriangleData.lean#L80)

Theorem

```lean
theorem tg_data_diag (s : Bool) (x y : Pt B₀)
    (h : Concise.ClaudeModel.h x x = Concise.ClaudeModel.h y y) :
    tg_form s x x = tg_form s y y
```

### [tg_data_live](ReturnTriangleData.lean#L85)

Theorem

```lean
theorem tg_data_live (x : Pt B₀) (s : Bool)
    (h : ∃ v : B₀, v ≠ 𝟘 ∧ tg_form s x x = v*v†) : tg_form s x x ≠ 𝟘
```

### [tg_data_readings](ReturnTriangleData.lean#L93)

Theorem

```lean
theorem tg_data_readings (b : Bool) (x y z : Pt B₀)
    (xy : Concise.ClaudeModel.h x y = 𝟘) (xz : Concise.ClaudeModel.h x z ≠ 𝟘)
    (yy : Concise.ClaudeModel.h y y = Concise.ClaudeModel.h x x)
    (zz : Concise.ClaudeModel.h z z = Concise.ClaudeModel.h x x)
    (hx : ∀ s : Bool, ∃ v : B₀, v ≠ 𝟘 ∧ tg_form s x x = v*v†)
    (unit : tg_form b x z * (tg_form b x z)† = 𝟙) :
    Projective.pairing Concise.ClaudeModel.Q pe x y po ∧
      ¬ Projective.pairing Concise.ClaudeModel.Q pe x z po ∧
      (∀ s : Bool, tg_side Concise.ClaudeModel.Q pe s po x po x ∧
        tg_side Concise.ClaudeModel.Q pe s po y po z ∧
        Projective.domain Concise.ClaudeModel.Q pe s x y ∧
        Projective.domain Concise.ClaudeModel.Q pe s x z) ∧
      tg_side Concise.ClaudeModel.Q pe b x y x z
```

### [tg_data](ReturnTriangleData.lean#L125)

Theorem

```lean
theorem tg_data (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙) (b : Bool) :
    ∃ x y z : Pt B₀, Projective.pairing Concise.ClaudeModel.Q pe x y po ∧
      ¬ Projective.pairing Concise.ClaudeModel.Q pe x z po ∧
      (∀ s : Bool, tg_side Concise.ClaudeModel.Q pe s po x po x ∧
        tg_side Concise.ClaudeModel.Q pe s po y po z ∧
        Projective.domain Concise.ClaudeModel.Q pe s x y ∧
        Projective.domain Concise.ClaudeModel.Q pe s x z) ∧
      tg_side Concise.ClaudeModel.Q pe b x y x z
```

## ReturnTriangleDataGram

### [tg_data_lagrange](ReturnTriangleDataGram.lean#L53)

Theorem

```lean
theorem tg_data_lagrange (s : Bool) (x y : Pt B₀) :
    tg_gram s po x y + Concise.ClaudeModel.h x y * (Concise.ClaudeModel.h x y)† =
      Concise.ClaudeModel.h x x * Concise.ClaudeModel.h y y
```

### [tg_data_no](ReturnTriangleDataGram.lean#L59)

Theorem

```lean
theorem tg_data_no (s : Bool) : tg_form s (po : Pt B₀) po ≠ 𝟘
```

### [tg_data_inv_live](ReturnTriangleDataGram.lean#L63)

Theorem

```lean
theorem tg_data_inv_live (s : Bool) (x y : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) :
    Fld.inv (tg_diag s po x y) ≠ 𝟘
```

### [tg_data_nondegenerate](ReturnTriangleDataGram.lean#L70)

Theorem

```lean
theorem tg_data_nondegenerate (s : Bool) (x y : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (d : det x y ≠ 𝟘) :
    tg_det s po x y ≠ 𝟘
```

### [tg_data_overlap_iff](ReturnTriangleDataGram.lean#L80)

Theorem

```lean
theorem tg_data_overlap_iff (s : Bool) (x y u v : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘)
    (xu : Concise.ClaudeModel.h x x = Concise.ClaudeModel.h u u)
    (yv : Concise.ClaudeModel.h y y = Concise.ClaudeModel.h v v) :
    tg_det s po x y = tg_det s po u v ↔
    Concise.ClaudeModel.h x y * (Concise.ClaudeModel.h x y)† =
      Concise.ClaudeModel.h u v * (Concise.ClaudeModel.h u v)†
```

### [tg_data_distinct](ReturnTriangleDataGram.lean#L106)

Theorem

```lean
theorem tg_data_distinct (i : B₀) (sk : i† = -i) (sq : i*i = -𝟙) (b : Bool) :
    ∃ x y z : Pt B₀, Projective.pairing Concise.ClaudeModel.Q pe x y po ∧
      ¬ Projective.pairing Concise.ClaudeModel.Q pe x z po ∧
      (∀ s : Bool, tg_side Concise.ClaudeModel.Q pe s po x po x ∧
        tg_side Concise.ClaudeModel.Q pe s po y po z ∧
        Projective.domain Concise.ClaudeModel.Q pe s x y ∧
        Projective.domain Concise.ClaudeModel.Q pe s x z) ∧
      tg_side Concise.ClaudeModel.Q pe b x y x z ∧
      (∀ s, tg_det s po x y ≠ 𝟘 ∧ tg_det s po x z ≠ 𝟘 ∧
        tg_det s po x y ≠ tg_det s po x z) ∧
      ¬ (tg_omega b po x y = tg_omega b po x z ∨
        tg_omega b po x y = (tg_omega b po x z)†)
```

## ReturnTriangleRecover

### [tg_recover_radius](ReturnTriangleRecover.lean#L53)

Theorem

```lean
theorem tg_recover_radius {x u : Pt B₀}
    (l : tg_side Concise.ClaudeModel.Q pe true po x po u) :
    Concise.ClaudeModel.h x x = Concise.ClaudeModel.h u u
```

### [tg_recover_live](ReturnTriangleRecover.lean#L63)

Theorem

```lean
theorem tg_recover_live {s : Bool} {x y u v : Pt B₀}
    (k : tg_side Concise.ClaudeModel.Q pe s x y u v) :
    (tg_form s x x ≠ 𝟘 ∧ tg_form s y y ≠ 𝟘) ∧
    (tg_form s u u ≠ 𝟘 ∧ tg_form s v v ≠ 𝟘)
```

### [tg_recover_form](ReturnTriangleRecover.lean#L72)

Theorem

```lean
theorem tg_recover_form (s : Bool) {x y u v : Pt B₀}
    (e : Concise.ClaudeModel.h x y = Concise.ClaudeModel.h u v) :
    tg_form s x y = tg_form s u v
```

### [tg_recover](ReturnTriangleRecover.lean#L80)

Theorem

```lean
theorem tg_recover (x y u v : Pt B₀)
    (l : tg_side Concise.ClaudeModel.Q pe true po x po u)
    (r : tg_side Concise.ClaudeModel.Q pe true po y po v)
    (pos : tg_side Concise.ClaudeModel.Q pe true x y u v)
    (neg : tg_side Concise.ClaudeModel.Q pe false x y u v) :
    (∀ s, tg_det s po x y = tg_det s po u v) ∧
    ((∀ s, tg_omega s po x y = tg_omega s po u v) ∨
      (∀ s, tg_omega s po x y = (tg_omega s po u v)†))
```

## ReturnTriangleZero

### [tg_omega_zero](ReturnTriangleZero.lean#L50)

Theorem

```lean
theorem tg_omega_zero (s : Bool) (x y z : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (zero : tg_eta s x y * tg_eta s y z * tg_eta s z x = 𝟘) :
    tg_omega s x y z = 𝟘
```

### [tg_zero_fibre](ReturnTriangleZero.lean#L58)

Theorem

```lean
theorem tg_zero_fibre (s : Bool) (x y z u v w : Pt B₀)
    (a : tg_form s x x ≠ 𝟘) (b : tg_form s y y ≠ 𝟘) (c : tg_form s z z ≠ 𝟘)
    (a' : tg_form s u u ≠ 𝟘) (b' : tg_form s v v ≠ 𝟘) (c' : tg_form s w w ≠ 𝟘)
    (xy : tg_eta s x y = tg_eta s u v) (yz : tg_eta s y z = tg_eta s v w)
    (zx : tg_eta s z x = tg_eta s w u)
    (zero : tg_eta s x y * tg_eta s y z * tg_eta s z x = 𝟘) :
    tg_det s x y z = tg_det s u v w
```

### [tg_half](ReturnTriangleZero.lean#L70)

Theorem

```lean
theorem tg_half (x y z : Pt B₀)
    (xy : tg_eta true x y = 𝟘)
    (yz : tg_eta true y z = Fld.inv (two*two))
    (zx : tg_eta true z x = Fld.inv (two*two)) :
    tg_det true x y z = Fld.inv two
```

### [tg_zero_sample](ReturnTriangleZero.lean#L89)

Theorem

```lean
theorem tg_zero_sample :
    let x : Pt B₀ := (𝟙,𝟘)
    let y : Pt B₀ := (-𝟙,𝟘)
    let z : Pt B₀ := (𝟘,𝟙)
    det (y.1 + -x.1,y.2 + -x.2) (z.1 + -x.1,z.2 + -x.2) ≠ 𝟘 ∧
    tg_eta true x y = 𝟘 ∧ tg_eta true y z = Fld.inv (two*two) ∧
    tg_eta true z x = Fld.inv (two*two) ∧ tg_omega true x y z = 𝟘 ∧
    tg_det true x y z = Fld.inv two
```

## ReturnTriangleWitness

### [tg_witness](ReturnTriangleWitness.lean#L51)

Theorem

```lean
theorem tg_witness (h : rf_law Q e o) (b : Bool) :
    ∃ x y z, Projective.pairing Q e x y o ∧ ¬ Projective.pairing Q e x z o ∧
      (∀ i, tg_side Q e i o x o x ∧ tg_side Q e i o y o z ∧
        Projective.domain Q e i x y ∧ Projective.domain Q e i x z) ∧
      tg_side Q e b x y x z ∧ ¬ tg_side Q e (!b) x y x z
```

## ReturnTriangleReadout

### [tg_readout](ReturnTriangleReadout.lean#L50)

Definition

```lean
def tg_readout (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ x y u v, tg_side Q e true o x o u → tg_side Q e true o y o v →
    tg_side Q e true x y u v → tg_side Q e false x y u v →
    ((∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z)) ∨
    ((∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z))) ∧
  ∀ b : Bool, ∃ x y z,
    (∀ i, tg_side Q e i o x o x ∧ tg_side Q e i o y o z ∧
      tg_side Q e i x y x y ∧ tg_side Q e i x z x z) ∧
    tg_side Q e b x y x z ∧ ¬ tg_side Q e (!b) x y x z ∧
    ¬ nx_echo (if b then L else K) x y x z
```

### [tg_law_readout](ReturnTriangleReadout.lean#L61)

Theorem

```lean
theorem tg_law_readout (h : rf_law Q e o) (obs : rf_observe Q e K L) :
    tg_readout Q e o K L
```

## ReturnTriangleBridge

### [tg_side_iff](ReturnTriangleBridge.lean#L46)

Theorem

```lean
theorem tg_side_iff (d : Bridge Q R T) {b : Bool}
    (m : ir_carry T (Projective.spread Q e b) (Projective.spread R E b))
    (a : T x x') (c : T y y') (g : T u u') (k : T v v') :
    tg_side Q e b x y u v ↔ tg_side R E b x' y' u' v'
```

### [tg_pull](ReturnTriangleBridge.lean#L58)

Theorem

```lean
theorem tg_pull (d : Bridge Q R T) (m : ir_carry T K C)
    (a : T x x') (c : T y y') (g : T u u') (k : T v v')
    (eq : ∀ z, C x' y' z ↔ C u' v' z) : ∀ z, K x y z ↔ K u v z
```

### [tg_echo](ReturnTriangleBridge.lean#L65)

Theorem

```lean
theorem tg_echo (d : Bridge Q R T) (m : ir_carry T K C)
    (a : T x x') (c : T y y') (g : T u u') (k : T v v')
    (j : nx_echo K x y u v) : nx_echo C x' y' u' v'
```

### [tg_bridge](ReturnTriangleBridge.lean#L72)

Theorem

```lean
theorem tg_bridge (d : Bridge Q R T) (o₁ : T o O)
    (k : ir_carry T K C) (l : ir_carry T L D')
    (m : ∀ i, ir_carry T (Projective.spread Q e i) (Projective.spread R E i))
    (r : tg_readout R E O C D') : tg_readout Q e o K L
```

## ReturnTriangleRecord

### [tg_selection](ReturnTriangleRecord.lean#L51)

Theorem

```lean
theorem tg_selection (h : rf_solution Q e K L) :
    Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
    ∃ o, Origin (Links K) o ∧ tg_readout (Links K) e o K L
```

### [tg_distinct](ReturnTriangleRecord.lean#L68)

Theorem

```lean
theorem tg_distinct :
    ∃ (X Y : Type) (Q : X → X → Prop) (R : Y → Y → Prop) (e o : X) (E O : Y)
      (K L : X → X → X → Prop) (C D : Y → Y → Y → Prop),
      rf_solution Q e K L ∧ rf_solution R E C D ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      Agree C (Dual R E true) ∧ Agree D (Dual R E false) ∧
      Origin (Links K) o ∧ tg_readout (Links K) e o K L ∧
      Origin (Links C) O ∧ tg_readout (Links C) E O C D ∧
      ¬ cb_target K e ∧ cb_target C E ∧
      ∀ G : X → Y → Prop, (∀ x, ∃ y, G x y) → (∀ y, ∃ x, G x y) →
        (¬ ir_carry G K C) ∧ (¬ ir_carry G L D)
```

### [tg_record](ReturnTriangleRecord.lean#L84)

Theorem

```lean
theorem tg_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (∃ o, Origin (Links K) o ∧ tg_readout (Links K) e o K L) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```
