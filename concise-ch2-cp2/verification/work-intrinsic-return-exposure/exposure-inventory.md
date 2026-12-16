# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [exposure-audit.json](exposure-audit.json).

## ReturnExposureBase

### [ev_step](ReturnExposureBase.lean#L39)

Definition

```lean
def ev_step (Q : X → X → Prop) (x y u : X) :=
  ∀ k, sx_quiet Q k y → Same Q k x u
```

### [ev_test](ReturnExposureBase.lean#L44)

Definition

```lean
def ev_test (Q A : X → X → Prop) :=
  (∀ x y u, ev_step Q x y u → A x y → A u y) ∧
  (∀ x y v, ev_step Q y x v → A x y → A x v) ∧
  ∀ x y, A x x → A y y
```

### [ev_link](ReturnExposureBase.lean#L49)

Definition

```lean
def ev_link (Q : X → X → Prop) (x y u v : X) :=
  ∀ A, ev_test Q A → A x y → A u v
```

### [ev_refl](ReturnExposureBase.lean#L52)

Theorem

```lean
theorem ev_refl (Q : X → X → Prop) (x y : X) : ev_link Q x y x y
```

### [ev_trans](ReturnExposureBase.lean#L54)

Theorem

```lean
theorem ev_trans (a : ev_link Q x y u v) (b : ev_link Q u v s t) :
    ev_link Q x y s t
```

### [ev_back](ReturnExposureBase.lean#L57)

Theorem

```lean
theorem ev_back (s : ev_step Q x y u) : ev_step Q u y x
```

### [ev_reverse](ReturnExposureBase.lean#L60)

Theorem

```lean
theorem ev_reverse (r : ev_link Q x y u v) : ev_link Q u v x y
```

### [ev_swap](ReturnExposureBase.lean#L67)

Theorem

```lean
theorem ev_swap (r : ev_link Q x y u v) : ev_link Q y x v u
```

### [ev_flat](ReturnExposureBase.lean#L72)

Theorem

```lean
theorem ev_flat (Q : X → X → Prop) (x y : X) : ev_link Q x x y y
```

## ReturnExposureSeparationAxis

### [ev_project](ReturnExposureSeparationAxis.lean#L39)

Theorem

```lean
theorem ev_project (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    ∃ a, Radial Q e a ∧ Same Q e x a
```

### [ev_residual](ReturnExposureSeparationAxis.lean#L66)

Theorem

```lean
theorem ev_residual (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    ∃ a b P, Radial Q e a ∧ sx_quiet Q e b ∧ Generation.Parallel Q P ∧ P o a ∧ P b x
```

### [ev_off](ReturnExposureSeparationAxis.lean#L77)

Theorem

```lean
theorem ev_off (g : sc_base Q e o) (ax : pj_axis Q e o) (nx : ¬ Aligned Q e x) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f
```

## ReturnExposureSeparationQuiet

### [ev_axis_quiet](ReturnExposureSeparationQuiet.lean#L39)

Theorem

```lean
theorem ev_axis_quiet (ax : AxisOrbit K e o) (ho : Origin (Links K) o)
    (r : Aligned (Links K) e x) (nx : ¬ Origin (Links K) x) (k : X) :
    sx_quiet (Links K) x k ↔ sx_quiet (Links K) e k
```

### [ev_axial](ReturnExposureSeparationQuiet.lean#L48)

Theorem

```lean
theorem ev_axial (g : sc_base Q e o) (ax : pj_axis Q e o) (r : Aligned Q e x) :
    ev_step Q x e e
```

### [ev_bridge](ReturnExposureSeparationQuiet.lean#L67)

Theorem

```lean
theorem ev_bridge (sym : ∀ x y, Q x y → Q y x) (d : sc_turn Q D) : Bridge Q Q D
```

### [ev_anisotropy](ReturnExposureSeparationQuiet.lean#L72)

Theorem

```lean
theorem ev_anisotropy (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    sx_quiet Q x x ↔ Origin Q x
```

## ReturnExposureSeparation

### [ev_axial_closed](ReturnExposureSeparation.lean#L40)

Theorem

```lean
theorem ev_axial_closed (g : sc_base Q e o) (ax : pj_axis Q e o)
    (s : ev_step Q x y u) (ex : Aligned Q e x) (ey : Aligned Q e y) :
    Aligned Q e u
```

### [ev_change](ReturnExposureSeparation.lean#L64)

Theorem

```lean
theorem ev_change (d : Bridge Q Q D) (xa : D x a) (yb : D y b)
    (uc : D u c) (s : ev_step Q x y u) : ev_step Q a b c
```

### [ev_alignment](ReturnExposureSeparation.lean#L74)

Theorem

```lean
theorem ev_alignment (g : sc_base Q e o) (ax : pj_axis Q e o) (s : ev_step Q x y u)
    (a : Aligned Q x y) : Aligned Q u y
```

## ReturnExposureRank

### [ev_cover](ReturnExposureRank.lean#L40)

Definition

```lean
def ev_cover (Q : X → X → Prop) (e : X) :=
  ∀ x y, ∃ v, ev_link Q x y e v
```

### [ev_unit](ReturnExposureRank.lean#L44)

Definition

```lean
def ev_unit (Q : X → X → Prop) (e : X) :=
  ∃ b, ∀ z, Radial Q e z → ev_link Q e b z b → z=e
```

### [ev_outside](ReturnExposureRank.lean#L47)

Theorem

```lean
theorem ev_outside (g : sc_base Q e o) (ax : pj_axis Q e o) (pin : ev_unit Q e) :
    ∃ b, ¬ Aligned Q e b
```

### [ev_quiet_test](ReturnExposureRank.lean#L63)

Theorem

```lean
theorem ev_quiet_test (g : sc_base Q e o) (ax : pj_axis Q e o) :
    ev_test Q (fun x y => sx_quiet Q e x → sx_quiet Q e y → Aligned Q x y)
```

### [ev_transverse](ReturnExposureRank.lean#L72)

Theorem

```lean
theorem ev_transverse (g : sc_base Q e o) (ax : pj_axis Q e o) (all : ev_cover Q e)
    (a : sx_quiet Q e x) (b : sx_quiet Q e y) : Aligned Q x y
```

### [ev_plane](ReturnExposureRank.lean#L81)

Theorem

```lean
theorem ev_plane (g : sc_base Q e o) (ax : pj_axis Q e o)
    (all : ev_cover Q e) (pin : ev_unit Q e) :
    ∃ i, Spine Q e i o ∧ Anchor Q e
```

## ReturnExposureColumn

### [ev_origin](ReturnExposureColumn.lean#L39)

Theorem

```lean
theorem ev_origin (p : Spine Q e f o) (x : X) : Origin Q x ∨ ¬ Origin Q x
```

### [ev_offset](ReturnExposureColumn.lean#L45)

Theorem

```lean
theorem ev_offset (p : Spine Q e f o) (s : ev_step Q x y u) (d : IntrinsicSum Q x v u)
    (yw : Projective.pairing Q e y w o) : Projective.pairing Q e v w o
```

### [ev_along](ReturnExposureColumn.lean#L68)

Theorem

```lean
theorem ev_along (p : Spine Q e f o) (s : ev_step Q x y u) : AlongColumn Q e x y u
```

### [ev_observe](ReturnExposureColumn.lean#L83)

Theorem

```lean
theorem ev_observe (p : Spine Q e f o) (s : AlongColumn Q e x y u) : ev_step Q x y u
```

### [ev_column](ReturnExposureColumn.lean#L101)

Theorem

```lean
theorem ev_column (p : Spine Q e f o) : ev_step Q x y u ↔ AlongColumn Q e x y u
```

### [ev_path](ReturnExposureColumn.lean#L104)

Theorem

```lean
theorem ev_path (p : Spine Q e f o) : ev_link Q x y u v ↔ ShearPath Q e x y u v
```

## ReturnExposurePull

### [ev_pull](ReturnExposurePull.lean#L39)

Definition

```lean
def ev_pull (Q M : X → X → Prop) :=
  (∀ x, ∃ u, M x u) ∧ ∀ k, ∃ j, ∀ {x u}, M x u → SameProbes Q x j u k
```

### [ev_replace](ReturnExposurePull.lean#L42)

Definition

```lean
def ev_replace (Q : X → X → Prop) (e f i j x z : X) :=
  ∃ a b u v, Grid Q e f a b x ∧ ProjectiveScale Q e a i u ∧
    ProjectiveScale Q e b j v ∧ IntrinsicSum Q u v z
```

### [ev_pull_change](ReturnExposurePull.lean#L46)

Theorem

```lean
theorem ev_pull_change (p : Spine Q e f o) (i j : X) :
    ev_pull Q (ev_replace Q e f i j)
```

### [ev_axis_map](ReturnExposurePull.lean#L71)

Theorem

```lean
theorem ev_axis_map (p : Spine Q e f o) (s : ProjectiveScale Q e a i z) (j : X) :
    ev_replace Q e f i j a z
```

### [ev_mark_map](ReturnExposurePull.lean#L77)

Theorem

```lean
theorem ev_mark_map (p : Spine Q e f o) (i j : X) :
    ev_replace Q e f i j f j
```

## ReturnExposureNatural

### [ev_pull_add](ReturnExposureNatural.lean#L39)

Theorem

```lean
theorem ev_pull_add (p : Spine Q e f o) (m : ev_pull Q M)
    (mx : M x u) (my : M y v) (mz : M z w) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q u v w
```

### [ev_pull_scale](ReturnExposureNatural.lean#L56)

Theorem

```lean
theorem ev_pull_scale (p : Spine Q e f o) (m : ev_pull Q M)
    (mx : M x u) (my : M y v) (s : ProjectiveScale Q e a x y) :
    ProjectiveScale Q e a u v
```

### [ev_pull_step](ReturnExposureNatural.lean#L71)

Theorem

```lean
theorem ev_pull_step (p : Spine Q e f o) (m : ev_pull Q M) (mx : M x u)
    (my : M y v) (mz : M z w) (s : ev_step Q x y z) : ev_step Q u v w
```

### [ev_pull_row](ReturnExposureNatural.lean#L77)

Theorem

```lean
theorem ev_pull_row (m : ev_pull Q M) (mu : M x u) (mv : M x v) : SameRow Q u v
```

### [ev_natural](ReturnExposureNatural.lean#L85)

Theorem

```lean
theorem ev_natural (p : Spine Q e f o) (m : ev_pull Q M) (r : ev_link Q x y u v)
    (xa : M x a) (yb : M y b) (uc : M u c) (vd : M v d) : ev_link Q a b c d
```

## ReturnExposureUnit

### [ev_rows](ReturnExposureUnit.lean#L39)

Theorem

```lean
theorem ev_rows (a : SameRow Q x u) (b : SameRow Q y v) : ev_link Q x y u v
```

### [ev_radial](ReturnExposureUnit.lean#L43)

Theorem

```lean
theorem ev_radial (p : Spine Q e f o) (ra : Radial Q e a) :
    ProjectiveScale Q e a e a
```

### [ev_commute](ReturnExposureUnit.lean#L50)

Theorem

```lean
theorem ev_commute (p : Spine Q e f o) (pin : ev_unit Q e) : Abelian Q e f
```

### [ev_unit_iff](ReturnExposureUnit.lean#L62)

Theorem

```lean
theorem ev_unit_iff (p : Spine Q e f o) : ev_unit Q e ↔ Abelian Q e f
```

### [ev_cover_of](ReturnExposureUnit.lean#L69)

Theorem

```lean
theorem ev_cover_of (p : Spine Q e f o) : ev_cover Q e
```

### [ev_input](ReturnExposureUnit.lean#L79)

Definition

```lean
def ev_input (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ ev_cover Q e ∧ ev_unit Q e
```

### [ev_forward](ReturnExposureUnit.lean#L84)

Theorem

```lean
theorem ev_forward (h : ev_input Q e o) : ∃ f, Start Q e f o
```

### [ev_start](ReturnExposureUnit.lean#L91)

Theorem

```lean
theorem ev_start : ev_input Q e o ↔ ∃ f, Start Q e f o
```

### [ev_upper](ReturnExposureUnit.lean#L99)

Theorem

```lean
theorem ev_upper : ev_input Q e o ↔ pj_base Q e o ∧ pj_bound Q
```

## ReturnExposureDeflect

### [ev_ref](ReturnExposureDeflect.lean#L40)

Definition

```lean
def ev_ref (Q : X → X → Prop) (a b : X) :=
  ∃ j r, Q j b ∧ Origin Q r ∧ IntrinsicSum Q j a r
```

### [ev_apply](ReturnExposureDeflect.lean#L44)

Definition

```lean
def ev_apply (Q D : X → X → Prop) (x u : X) :=
  ∃ v, D x v ∧ SameRow Q v u
```

### [ev_deflect](ReturnExposureDeflect.lean#L49)

Definition

```lean
def ev_deflect (Q : X → X → Prop) (x y w u : X) :=
  ∃ D v, Dilation Q D ∧
    (∀ a b c, ev_ref Q a b → D a c → SameProbes Q w y c b) ∧
    ev_apply Q D x v ∧ IntrinsicSum Q w v u
```

### [ev_relay](ReturnExposureDeflect.lean#L56)

Definition

```lean
def ev_relay (Q : X → X → Prop) (x y w z : X) :=
  ∃ u D, ev_deflect Q x y w u ∧ Dilation Q D ∧
    (∀ a b, SameProbes Q x y a b →
      ∃ c, ev_deflect Q a b a c ∧ ev_apply Q D a c) ∧ ev_apply Q D u z
```

### [ev_reference](ReturnExposureDeflect.lean#L61)

Theorem

```lean
theorem ev_reference (anc : Anchor Q e) : ev_ref Q e e
```

### [ev_ref_unit](ReturnExposureDeflect.lean#L65)

Theorem

```lean
theorem ev_ref_unit (p : Spine Q e f o) (anc : Anchor Q e) (r : ev_ref Q x y) :
    Projective.pairing Q e x y e
```

### [ev_scale_iff](ReturnExposureDeflect.lean#L78)

Theorem

```lean
theorem ev_scale_iff (p : Spine Q e f o) (d : Dilation Q D) (de : D e a) :
    ev_apply Q D x u ↔ ProjectiveScale Q e a x u
```

### [ev_deflect_iff](ReturnExposureDeflect.lean#L87)

Theorem

```lean
theorem ev_deflect_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    ev_deflect Q x y w u ↔ Deflect Q e x y w u
```

### [ev_relay_iff](ReturnExposureDeflect.lean#L102)

Theorem

```lean
theorem ev_relay_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    ev_relay Q x y w z ↔ Relay Q e x y w z
```

## ReturnExposureAdjoint

### [ev_scale_right](ReturnExposureAdjoint.lean#L39)

Theorem

```lean
theorem ev_scale_right (p : Spine Q e f o) (sy : ProjectiveScale Q e a y u)
    (adj : Adjoint Q e f a b) (xy : Projective.pairing Q e x y c)
    (cb : Times Q e f c b d) : Projective.pairing Q e x u d
```

### [ev_adjoint](ReturnExposureAdjoint.lean#L49)

Theorem

```lean
theorem ev_adjoint (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (r : ev_relay Q x y w u) (s : ev_relay Q y x t v) :
    SameProbes Q w v u t
```

### [ev_exists](ReturnExposureAdjoint.lean#L64)

Theorem

```lean
theorem ev_exists (p : Spine Q e f o) (anc : Anchor Q e) (x y w : X) :
    ∃ u, ev_relay Q x y w u
```

### [ev_relay_pull](ReturnExposureAdjoint.lean#L69)

Theorem

```lean
theorem ev_relay_pull (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (x y : X) : ev_pull Q (ev_relay Q x y)
```

## ReturnExposureEffect

### [ev_effect](ReturnExposureEffect.lean#L41)

Definition

```lean
def ev_effect (Q M D T : X → X → Prop) :=
  ∀ {x y u v r s}, M x u → M y v → D x r → T y s → ev_link Q u v r s
```

### [ev_measure](ReturnExposureEffect.lean#L46)

Definition

```lean
def ev_measure (Q M : X → X → Prop) (e z : X) :=
  ∃ D, Dilation Q D ∧ D e z ∧ ev_effect Q M D Eq
```

### [ev_kernel](ReturnExposureEffect.lean#L49)

Definition

```lean
def ev_kernel (Q : X → X → Prop) (e x y z : X) :=
  ev_measure Q (ev_relay Q x y) e z
```

### [ev_area](ReturnExposureEffect.lean#L52)

Theorem

```lean
theorem ev_area (p : Spine Q e f o) (ab : Abelian Q e f)
    (a : Area Q e f x y z) (b : Area Q e f u v t) :
    ev_link Q x y u v ↔ z=t
```

### [ev_factor](ReturnExposureEffect.lean#L58)

Theorem

```lean
theorem ev_factor (p : Spine Q e f o) (a : Area Q e f x y z) :
    Radial Q e z
```

### [ev_area_map](ReturnExposureEffect.lean#L65)

Theorem

```lean
theorem ev_area_map (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) (ar : Area Q e f i j z)
    (mx : M x u) (my : M y v) (a : Area Q e f x y b) (prod : Times Q e f b z c) :
    Area Q e f u v c
```

### [ev_total_area](ReturnExposureEffect.lean#L78)

Theorem

```lean
theorem ev_total_area (p : Spine Q e f o) (ab : Abelian Q e f) (x y : X) :
    ∃ z, Area Q e f x y z
```

### [ev_scaled_axis](ReturnExposureEffect.lean#L83)

Theorem

```lean
theorem ev_scaled_axis (p : Spine Q e f o) (prod : Times Q e f a b c) :
    ProjectiveScale Q e a b c
```

## ReturnExposureScale

### [ev_effect_iff](ReturnExposureScale.lean#L40)

Theorem

```lean
theorem ev_effect_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) (dil : Dilation Q D) (de : D e a)
    (line : Dilation Q N) (ne : N e b) (prod : Times Q e f b a c) :
    ev_effect Q M D N ↔ Area Q e f i j c
```

### [ev_measure_iff](ReturnExposureScale.lean#L66)

Theorem

```lean
theorem ev_measure_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (mi : M e i) (mj : M f j) : ev_measure Q M e z ↔ Area Q e f i j z
```

### [ev_uniform](ReturnExposureScale.lean#L77)

Theorem

```lean
theorem ev_uniform (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M) :
    AxisValue Q e (ev_measure Q M e)
```

### [ev_both](ReturnExposureScale.lean#L87)

Theorem

```lean
theorem ev_both (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (dil : Dilation Q D) (de : D e a) (aa : Times Q e f a a z) :
    ev_effect Q M D D ↔ ev_measure Q M e z
```

## ReturnExposureSite

### [ev_site](ReturnExposureSite.lean#L40)

Definition

```lean
def ev_site (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x) ∧ pj_axis Q e o
```

### [ev_site_of](ReturnExposureSite.lean#L45)

Theorem

```lean
theorem ev_site_of (st : Start Q e f o) : ev_site Q e o
```

### [ev_base](ReturnExposureSite.lean#L49)

Theorem

```lean
theorem ev_base (g : ev_site Q e o) : sc_base Q e o ∧ pj_axis Q e o
```

### [ev_inverse_pull](ReturnExposureSite.lean#L56)

Theorem

```lean
theorem ev_inverse_pull (m : ProbeSymmetry Q M) : ev_pull Q (fun x y => M y x)
```

### [ev_single](ReturnExposureSite.lean#L64)

Definition

```lean
def ev_single (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∃ D, Dilation Q D ∧ ev_effect Q M D Eq
```

### [ev_shared](ReturnExposureSite.lean#L67)

Definition

```lean
def ev_shared (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∃ D, Dilation Q D ∧ ev_effect Q M D D
```

### [ev_focus](ReturnExposureSite.lean#L72)

Definition

```lean
def ev_focus (Q : X → X → Prop) :=
  ∀ M, ProbeSymmetry Q M → ∀ x y u v, M x u → M y v →
    ∃ r t, Radial Q u r ∧ ev_link Q x y r t
```

### [ev_single_focus](ReturnExposureSite.lean#L76)

Theorem

```lean
theorem ev_single_focus (h : ev_single Q) : ev_focus Q
```

### [ev_silent_pair](ReturnExposureSite.lean#L84)

Theorem

```lean
theorem ev_silent_pair (site : ev_site Q e o) (h : ev_focus Q)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y
```

### [ev_recover](ReturnExposureSite.lean#L106)

Theorem

```lean
theorem ev_recover (site : ev_site Q e o) (pin : ev_unit Q e)
    (h : ev_focus Q) : ev_input Q e o
```

## ReturnExposureKernel

### [ev_single_of](ReturnExposureKernel.lean#L38)

Theorem

```lean
theorem ev_single_of (p : Spine Q e f o) (ab : Abelian Q e f) : ev_single Q
```

### [ev_single_iff](ReturnExposureKernel.lean#L43)

Theorem

```lean
theorem ev_single_iff : (ev_site Q e o ∧ ev_unit Q e ∧ ev_single Q) ↔ ev_input Q e o
```

### [ev_recorded](ReturnExposureKernel.lean#L52)

Theorem

```lean
theorem ev_recorded (st : Start Q e f o) : Agree (ev_kernel Q e) (Recorded Q e f)
```

### [ev_formula](ReturnExposureKernel.lean#L68)

Theorem

```lean
theorem ev_formula (h : ev_input Q e o) : Agree (ev_kernel Q e) (Dual Q e true)
```

### [ev_labels](ReturnExposureKernel.lean#L72)

Theorem

```lean
theorem ev_labels (h : ev_input Q e o) (x y : X) : AxisValue Q e (ev_kernel Q e x y)
```

### [ev_answers](ReturnExposureKernel.lean#L80)

Theorem

```lean
theorem ev_answers (h : ev_input Q e o) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K →
      Equivalent Q (Links K) ∧ WholeComparison K ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree K (ev_kernel Q e) ∧ Agree (sh_table K) (Dual Q e false)
```

## ReturnExposureSample

### [ev_fit](ReturnExposureSample.lean#L40)

Definition

```lean
def ev_fit (Q M : X → X → Prop) (x y : X) :=
  ∃ u v D r t, M x u ∧ M y v ∧ Dilation Q D ∧ D x r ∧ D y t ∧ ev_link Q u v r t
```

### [ev_local](ReturnExposureSample.lean#L43)

Definition

```lean
def ev_local (Q : X → X → Prop) :=
  ∀ M, ev_pull Q M → ∀ x y, ev_fit Q M x y
```

### [ev_local_of](ReturnExposureSample.lean#L46)

Theorem

```lean
theorem ev_local_of (h : ev_shared Q) : ev_local Q
```

### [ev_local_focus](ReturnExposureSample.lean#L55)

Theorem

```lean
theorem ev_local_focus (h : ev_local Q) : ev_focus Q
```

### [ev_live_area](ReturnExposureSample.lean#L62)

Theorem

```lean
theorem ev_live_area (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (base : Area Q e f e b t) : ¬ Origin Q t
```

### [ev_sample](ReturnExposureSample.lean#L74)

Theorem

```lean
theorem ev_sample (p : Spine Q e f o) (ab : Abelian Q e f)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e)
    (m : ev_pull Q M) (h : ev_measure Q M e z) (fit : ev_fit Q M e b) :
    ∃ a, Times Q e f a a z
```

## ReturnExposureRoots

### [ev_both_iff](ReturnExposureRoots.lean#L38)

Theorem

```lean
theorem ev_both_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (h : ev_measure Q M e z) :
    (∃ D, Dilation Q D ∧ ev_effect Q M D D) ↔ ∃ a, Times Q e f a a z
```

### [ev_from_squares](ReturnExposureRoots.lean#L52)

Theorem

```lean
theorem ev_from_squares (p : Spine Q e f o) (ab : Abelian Q e f)
    (sq : ∀ a, Radial Q e a → ∃ b, Times Q e f b b a) : ev_shared Q
```

### [ev_range](ReturnExposureRoots.lean#L60)

Theorem

```lean
theorem ev_range (p : Spine Q e f o) (ab : Abelian Q e f) (ra : Radial Q e a) :
    ∃ M, ev_pull Q M ∧ ev_measure Q M e a
```

### [ev_square_iff](ReturnExposureRoots.lean#L67)

Theorem

```lean
theorem ev_square_iff (p : Spine Q e f o) (ab : Abelian Q e f) :
    ev_shared Q ↔ ∀ a, Radial Q e a → ∃ b, Times Q e f b b a
```

### [ev_square_transfer](ReturnExposureRoots.lean#L73)

Theorem

```lean
theorem ev_square_transfer (st : Start Q e f o) (g : Equivalent Q (Links K))
    (r : ReturnsAt K e i o) :
    ev_shared Q ↔ cl_full K
```

### [ev_lower](ReturnExposureRoots.lean#L93)

Theorem

```lean
theorem ev_lower (h : ev_input Q e o) : ev_shared Q ↔ pj_one Q
```

## ReturnExposureColumnTest

### [ev_column_test](ReturnExposureColumnTest.lean#L41)

Definition

```lean
def ev_column_test (Q : X → X → Prop) (e : X) :=
  ∃ b, (∀ z, Radial Q e z → ev_link Q e b z b → z=e) ∧
    ∀ x, Radial Q e x → ¬ Q x e → ev_fit Q (ev_relay Q x e) e b
```

### [ev_column_of](ReturnExposureColumnTest.lean#L45)

Theorem

```lean
theorem ev_column_of (h : ev_input Q e o) (localMatch : ev_local Q) : ev_column_test Q e
```

### [ev_column_shared](ReturnExposureColumnTest.lean#L54)

Theorem

```lean
theorem ev_column_shared (h : ev_input Q e o) (test : ev_column_test Q e) :
    ev_shared Q
```

### [ev_column_iff](ReturnExposureColumnTest.lean#L82)

Theorem

```lean
theorem ev_column_iff (h : ev_input Q e o) : ev_column_test Q e ↔ ev_shared Q
```

### [ev_uniform_iff](ReturnExposureColumnTest.lean#L87)

Theorem

```lean
theorem ev_uniform_iff (site : ev_site Q e o) (pin : ev_unit Q e) :
    ev_local Q ↔ ev_shared Q
```

## ReturnExposureLaw

### [ev_law](ReturnExposureLaw.lean#L40)

Definition

```lean
def ev_law (Q : X → X → Prop) (e o : X) :=
  ev_site Q e o ∧ ev_unit Q e ∧ ev_local Q
```

### [ev_full](ReturnExposureLaw.lean#L43)

Theorem

```lean
theorem ev_full (h : ev_law Q e o) : ev_input Q e o ∧ ev_shared Q
```

### [ev_law_iff](ReturnExposureLaw.lean#L46)

Theorem

```lean
theorem ev_law_iff : ev_law Q e o ↔ pj_law Q e o
```

### [ev_focused](ReturnExposureLaw.lean#L56)

Theorem

```lean
theorem ev_focused : ev_law Q e o ↔ ev_site Q e o ∧ ev_focus Q ∧ ev_column_test Q e
```

### [ev_return](ReturnExposureLaw.lean#L64)

Theorem

```lean
theorem ev_return : ev_law Q e o ↔ Thin Q ∧ ∃ M, gr_return Q e o M
```

### [ev_accepted](ReturnExposureLaw.lean#L67)

Theorem

```lean
theorem ev_accepted (r : po_keep Q e o K) :
    ev_law Q e o ∧ Agree (ev_kernel Q e) K
```

### [ev_dual](ReturnExposureLaw.lean#L74)

Theorem

```lean
theorem ev_dual (h : ev_input Q e o) :
    Agree (sh_table (ev_kernel Q e)) (Dual Q e false)
```

### [ev_response](ReturnExposureLaw.lean#L80)

Theorem

```lean
theorem ev_response (h : ev_law Q e o) :
    uf_reply Q e o (ev_kernel Q e) (sh_table (ev_kernel Q e))
```

### [ev_direct](ReturnExposureLaw.lean#L86)

Theorem

```lean
theorem ev_direct (h : ev_law Q e o) :
    ev_shared Q ∧ Agree (ev_kernel Q e) (Dual Q e true) ∧
    ∀ x y, AxisValue Q e (ev_kernel Q e x y)
```

## ReturnExposureOutput

### [ev_comparison](ReturnExposureOutput.lean#L38)

Theorem

```lean
theorem ev_comparison (h : ev_input Q e o) :
    Equivalent Q (Links (ev_kernel Q e)) ∧ WholeComparison (ev_kernel Q e)
```

### [ev_extension](ReturnExposureOutput.lean#L47)

Theorem

```lean
theorem ev_extension (h : ev_input Q e o) :
    ev_local Q ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) →
      ∃ T, cl_larger (ev_kernel Q e) S T
```

### [ev_twice](ReturnExposureOutput.lean#L56)

Theorem

```lean
theorem ev_twice (h : ev_input Q e o) :
    Agree (sh_table (sh_table (ev_kernel Q e))) (ev_kernel Q e)
```

### [ev_degree](ReturnExposureOutput.lean#L63)

Theorem

```lean
theorem ev_degree (h : ev_input Q e o) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      ev_kernel Q e x x d ∧ sh_table (ev_kernel Q e) a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3)
```

## ReturnExposureFixed

### [ev_solution](ReturnExposureFixed.lean#L40)

Definition

```lean
def ev_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ ev_law R E O ∧
    ir_carry G K (ev_kernel R E) ∧ ir_carry G L (sh_table (ev_kernel R E))
```

### [ev_solution_iff](ReturnExposureFixed.lean#L46)

Theorem

```lean
theorem ev_solution_iff : ev_solution Q e K L ↔ po_observe Q e K L
```

### [ev_exist](ReturnExposureFixed.lean#L58)

Theorem

```lean
theorem ev_exist : pj_datum Q ↔ ∃ e K L, ev_solution Q e K L
```

### [ev_selection](ReturnExposureFixed.lean#L62)

Theorem

```lean
theorem ev_selection (q : pj_datum Q) :
    ev_solution Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [ev_again](ReturnExposureFixed.lean#L67)

Theorem

```lean
theorem ev_again (h : ev_solution Q e K L) :
    ev_solution (Links K) e K L ∧ ev_solution (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K)
```

### [ev_record](ReturnExposureFixed.lean#L74)

Theorem

```lean
theorem ev_record (h : ev_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m
      (ev_solution Q e K L ∧ ev_solution (Links K) e K L ∧ ev_solution (Links L) e K L ∧
       Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), ev_law R i j ↔ pj_law R i j) ∧
       (∀ (Y : Type) (R : Y → Y → Prop) (i j : Y), ev_input R i j →
         Agree (ev_kernel R i) (Dual R i true) ∧ (ev_column_test R i ↔ ev_shared R)) ∧
       (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnExposureObstruction

### [ev_rebuilt](ReturnExposureObstruction.lean#L39)

Theorem

```lean
theorem ev_rebuilt (r : ReturnsAt K e f o) :
    ev_input (Links K) e o ∧ Agree K (ev_kernel (Links K) e) ∧
      (ev_law (Links K) e o ↔ cl_full K)
```

### [ev_obstruction](ReturnExposureObstruction.lean#L52)

Theorem

```lean
theorem ev_obstruction (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (miss : ¬ ∃ b, Times (Links K) e f b b a) :
    ∃ x, Radial (Links K) e x ∧ Plus (Links K) e f e x a ∧ ¬ Links K x e ∧
      ∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ev_fit (Links K) (ev_relay (Links K) x e) e b
```

## ReturnExposureUndo

### [ev_undo](ReturnExposureUndo.lean#L40)

Definition

```lean
def ev_undo (Q M : X → X → Prop) (e z : X) :=
  (Origin Q z ∧ ev_measure Q M e z) ∨
  ∃ D, Dilation Q D ∧ D e z ∧
    ∀ {x y u v t}, M x u → M y v → D u t → ev_link Q t v x y
```

### [ev_partner](ReturnExposureUndo.lean#L45)

Definition

```lean
def ev_partner (Q : X → X → Prop) (e x y z : X) :=
  ∃ r, Origin Q r ∧ ∃ w, IntrinsicSum Q x w r ∧ ev_undo Q (ev_relay Q w y) e z
```

### [ev_undo_iff](ReturnExposureUndo.lean#L48)

Theorem

```lean
theorem ev_undo_iff (p : Spine Q e f o) (ab : Abelian Q e f) (m : ev_pull Q M)
    (value : ev_measure Q M e d) :
    ev_undo Q M e z ↔ NativeIncidencePlane.Reciprocal Q e f d z
```

## ReturnExposureSigned

### [ev_other](ReturnExposureSigned.lean#L40)

Theorem

```lean
theorem ev_other (h : ev_input Q e o) :
    Agree (ev_partner Q e) (Dual Q e false)
```

### [ev_signed](ReturnExposureSigned.lean#L58)

Theorem

```lean
theorem ev_signed (h : ev_law Q e o) :
    ev_shared Q ∧ Agree (ev_kernel Q e) (Dual Q e true) ∧
      Agree (ev_partner Q e) (Dual Q e false) ∧
      ∀ x y, AxisValue Q e (ev_kernel Q e x y) ∧ AxisValue Q e (ev_partner Q e x y)
```

### [ev_partner_agrees](ReturnExposureSigned.lean#L72)

Theorem

```lean
theorem ev_partner_agrees (h : ev_input Q e o) :
    Agree (ev_partner Q e) (sh_table (ev_kernel Q e))
```

### [ev_response_both](ReturnExposureSigned.lean#L76)

Theorem

```lean
theorem ev_response_both (h : ev_law Q e o) :
    uf_reply Q e o (ev_kernel Q e) (ev_partner Q e)
```

## ReturnExposureExamples

### [ev_closed](ReturnExposureExamples.lean#L39)

Theorem

```lean
theorem ev_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e o : X) (A : Nat → X → Prop),
      ev_law (Links K) e o ∧ ev_column_test (Links K) e ∧ ev_shared (Links K) ∧
      ev_solution (Links K) e K L ∧ ev_solution (Links L) e K L ∧
      Agree K (ev_kernel (Links K) e) ∧ Agree L (sh_table (ev_kernel (Links K) e)) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      (∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)))
```

### [ev_real_closed](ReturnExposureExamples.lean#L55)

Theorem

```lean
theorem ev_real_closed :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o a x : X),
      ev_input (Links K) e o ∧ ev_single (Links K) ∧ Agree K (ev_kernel (Links K) e) ∧
      Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ y, ∃ w, Temperature.Response K e f y 3 2 w) ∧
      Plus (Links K) e f e a o ∧ Plus (Links K) e f e x a ∧
      Radial (Links K) e x ∧ ¬ Links K x e ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ev_fit (Links K) (ev_relay (Links K) x e) e b) ∧ ¬ ev_local (Links K)
```

### [ev_gap_closed](ReturnExposureExamples.lean#L76)

Theorem

```lean
theorem ev_gap_closed :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o a d x : X) (r : ReturnsAt K e f o),
      ev_input (Links K) e o ∧ Partners K L e f o ∧ Expands K K ∧
      (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      Plus (Links K) e f e e d ∧ Times (Links K) e f a a d ∧ Plus (Links K) e f e x a ∧
      Radial (Links K) e x ∧ ¬ Links K x e ∧
      (∀ b, (∀ z, Radial (Links K) e z → ev_link (Links K) e b z b → z=e) →
        ¬ ev_fit (Links K) (ev_relay (Links K) x e) e b) ∧ ¬ ev_shared (Links K)
```
