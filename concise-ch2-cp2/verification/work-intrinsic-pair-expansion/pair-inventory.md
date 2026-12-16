# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [pair-audit.json](pair-audit.json).

## PairCell

### [pp_cells](PairCell.lean#L37)

Definition

```lean
def pp_cells (K : X → X → X → Prop) (e : X) :=
  ∀ x y d, K x y d → ∃ a b s t u,
    K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ (x=y → a=b)
```

### [pp_emit](PairCell.lean#L42)

Theorem

```lean
theorem pp_emit (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (cube : Cube (Links K) e a d) : ∃ b, K b e d
```

### [pp_history](PairCell.lean#L81)

Theorem

```lean
theorem pp_history (r : ReturnsAt K e f o) (c : pp_cells K e) : script_sign_history K
```

### [pp_orthogonal](PairCell.lean#L69)

Theorem

```lean
theorem pp_orthogonal (r : ReturnsAt K e f o) (c : pp_cells K e)
    (xy : K x y d) (de : K d e o) :
    ∃ a b s t, K a b s ∧ K b a t ∧ K s t o ∧ s≠t ∧ a≠b
```

### [pp_pole](PairCell.lean#L51)

Theorem

```lean
theorem pp_pole (r : ReturnsAt K e f o) :
    ∃ x d, K x e d ∧ K e x d ∧ K d e o ∧ x≠e
```

## PairRoots

### [pp_iff](PairRoots.lean#L78)

Theorem

```lean
theorem pp_iff (r : ReturnsAt K e f o) : pp_cells K e ↔ script_sign_history K
```

### [pp_refine](PairRoots.lean#L64)

Theorem

```lean
theorem pp_refine (r : ReturnsAt K e f o) (h : script_sign_history K)
    (xy : K x y d) : ∃ a b s t, K a b s ∧ K b a t ∧
      Times (Links K) e f s s d ∧ (x=y → a=b)
```

### [pp_root](PairRoots.lean#L36)

Theorem

```lean
theorem pp_root (r : ReturnsAt K e f o) (h : script_sign_history K)
    (xy : K x y d) : ∃ a s t,
      K a e s ∧ K e a t ∧ Times (Links K) e f s s d
```

### [pp_square](PairRoots.lean#L55)

Theorem

```lean
theorem pp_square (r : ReturnsAt K e f o) (ab : K a b x) (ba : K b a y)
    (sq : Times (Links K) e f x x d) : ∃ u, K x y u ∧ K d e u
```

## PairOpen

### [pp_emit_root](PairOpen.lean#L36)

Theorem

```lean
theorem pp_emit_root (r : ReturnsAt K e f o)
    (xy : K x y d) (nd : ¬ Origin (Links K) d)
    (bb : Times (Links K) e f b b d) : ∃ a, K a e b
```

### [pp_open_batch](PairOpen.lean#L74)

Theorem

```lean
theorem pp_open_batch (r : ReturnsAt K e f o) (h : script_sign_history K)
    {S : X → Prop} (batch : Batch S) (inh : ∃ d, S d)
    (cells : ∀ d, S d → d≠o ∧ ∃ x y, K x y d) :
    ∃ d a s t u, S d ∧ K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧
      Times (Links K) e f s s d ∧ ¬ S s
```

### [pp_sites](PairOpen.lean#L56)

Theorem

```lean
theorem pp_sites (p : Spine Q e f o) {S : X → Prop} (batch : Batch S)
    (rad : ∀ x, S x → Radial Q e x) :
    ∃ U, FiniteSites U ∧ ∀ x, S x ↔ U x
```

## PairDiagonal

### [pp_between](PairDiagonal.lean#L34)

Theorem

```lean
theorem pp_between {s : X} (r : ReturnsAt K e f o) (ne : d≠e) (aa : K a a s)
    (sq : Times (Links K) e f s s d) :
    NormLess (Links K) e e s ∧ NormLess (Links K) e s d
```

### [pp_diag_batch](PairDiagonal.lean#L50)

Theorem

```lean
theorem pp_diag_batch (r : ReturnsAt K e f o) (h : script_sign_history K)
    {S : X → Prop} (batch : Batch S) (inh : ∃ d, S d)
    (cells : ∀ d, S d → d≠e ∧ ∃ x, K x x d) :
    ∃ d a s u, S d ∧ K a a s ∧ K s s u ∧ K d e u ∧
      NormLess (Links K) e e s ∧ NormLess (Links K) e s d ∧ ¬ S s
```

## PairGrowth

### [pp_escape](PairGrowth.lean#L43)

Theorem

```lean
theorem pp_escape (r : ReturnsAt K e f o) (h : script_sign_history K) : pp_grows K e o
```

### [pp_grows](PairGrowth.lean#L37)

Definition

```lean
def pp_grows (K : X → X → X → Prop) (e o : X) :=
  ∀ (diag : Bool) (S : X → Prop), Batch S → (∃ d, S d) →
    (∀ d, S d → d≠o ∧ d≠e ∧ ∃ x y, K x y d ∧ (diag=true → x=y)) →
    ∃ d a b s t u, S d ∧ (diag=true → a=b) ∧
      K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ s≠o ∧ s≠e ∧ ¬ S s
```

### [pp_growth_iff](PairGrowth.lean#L103)

Theorem

```lean
theorem pp_growth_iff (r : ReturnsAt K e f o) :
    pp_grows K e o ↔ pp_cells K e
```

### [pp_singleton](PairGrowth.lean#L71)

Theorem

```lean
theorem pp_singleton (r : ReturnsAt K e f o) (grow : pp_grows K e o) :
    script_sign_history K
```

## PairReflectCross

### [px_cross](PairReflectCross.lean#L38)

Definition

```lean
def px_cross (K : X → X → X → Prop) (e f : X) :=
  ∃ x z D y, Links K e x ∧ Links K f x ∧ Links K e z ∧ Links K f z ∧
    Coupled K D ∧ D x z ∧ D e y ∧ ∀ a, Partner K e a → ¬ Links K y a
```

### [px_edges](PairReflectCross.lean#L74)

Theorem

```lean
theorem px_edges (ho : Origin (Links K) o) (cov : AxisCover K e o)
    (g : OrbitEquation K e f o) (et : Links K e t) (pt : Partner K e t)
    (near : lg_near K e) (test : px_cross K e f) : LocalEdges K e f
```

### [px_inverse](PairReflectCross.lean#L55)

Theorem

```lean
theorem px_inverse (ho : Origin (Links K) o) (s : Productive K e f o)
    (c : Coupled K D) (ey : D e y) (je : D j e)
    (row : SameRow (Links K) f y) (a : X) (pa : Partner K e a) : ¬ Links K j a
```

### [px_many](PairReflectCross.lean#L42)

Theorem

```lean
theorem px_many (test : px_cross K e f) : ∃ a b : X, a≠b
```

### [px_reflect](PairReflectCross.lean#L65)

Theorem

```lean
theorem px_reflect (c : Coupled K D) (ey : D e y) (je : D j e)
    (fy : SameRow (Links K) f y) (fj : SameRow (Links K) f j)
    (uv : D u v) : ReflectsAt K e f u v
```

### [px_same](PairReflectCross.lean#L47)

Theorem

```lean
theorem px_same (ay : Aligned (Links K) f y) (fz : Links K f z) (yz : Links K y z) :
    SameRow (Links K) f y
```

## PairReflectReturn

### [px_contact](PairReflectReturn.lean#L34)

Theorem

```lean
theorem px_contact (r : ReturnsAt K e f o) : ∃ x, Links K e x ∧ Links K f x
```

### [px_cross_of_return](PairReflectReturn.lean#L44)

Theorem

```lean
theorem px_cross_of_return (r : ReturnsAt K e f o) : px_cross K e f
```

### [px_exact](PairReflectReturn.lean#L69)

Theorem

```lean
theorem px_exact :
    (OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧ px_cross K e f) ↔
      ReturnsAt K e f o ∧ script_sign_history K
```

### [px_expansion](PairReflectReturn.lean#L82)

Theorem

```lean
theorem px_expansion (ex : Expands K (SaturatedRead K e f (JointRead K e f o)))
    (rep : lg_repeat K e o) (near : lg_near K e) :
    lr_first K e f ↔ px_cross K e f
```

### [px_first](PairReflectReturn.lean#L78)

Theorem

```lean
theorem px_first (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (test : px_cross K e f) : lr_first K e f
```

### [px_iff](PairReflectReturn.lean#L88)

Theorem

```lean
theorem px_iff :
    (OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧ px_cross K e f) ↔
      lg_input K e f o
```

### [px_return](PairReflectReturn.lean#L53)

Theorem

```lean
theorem px_return (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (test : px_cross K e f) :
    ReturnsAt K e f o ∧ script_sign_history K
```

## PairReflectScale

### [px_corner](PairReflectScale.lean#L42)

Theorem

```lean
theorem px_corner (p : Spine Q e f o) (gi : Grid Q e f o d i) (ni : ¬ Origin Q i)
    (k : X) : Corner Q e i k ↔ Grid Q e f e d k
```

### [px_grid](PairReflectScale.lean#L57)

Theorem

```lean
theorem px_grid (p : Spine Q e f o) (gi : Grid Q e f o d i) (ni : ¬ Origin Q i)
    (prod : Times Q e f b d j) (a x : X) :
    Grid Q e i a b x ↔ Grid Q e f a j x
```

### [px_height](PairReflectScale.lean#L38)

Theorem

```lean
theorem px_height (p : Spine Q e f o) (gi : Grid Q e f o d i) (ni : ¬ Origin Q i)
    (x y : X) : Same Q i x y ↔ Same Q f x y
```

### [px_panel_scale](PairReflectScale.lean#L75)

Theorem

```lean
theorem px_panel_scale (p : Spine (Links K) e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (prod : Times (Links K) e f b d j) (a c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a j c d
```

## PairReflectPanel

### [px_cancel](PairReflectPanel.lean#L43)

Theorem

```lean
theorem px_cancel (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d)
    (ra : Radial (Links K) e a) (rb : Radial (Links K) e b) (rc : Radial (Links K) e c) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e
```

### [px_class](PairReflectPanel.lean#L34)

Theorem

```lean
theorem px_class (r : ReturnsAt K e f o)
    (ab : Times (Links K) e f a b x) (cd : Times (Links K) e f c d y) :
    JointPanel K e f o a b c d ↔ x=y
```

### [px_panel](PairReflectPanel.lean#L58)

Theorem

```lean
theorem px_panel (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (a b c : X) :
    JointPanel K e i o a b c e ↔ JointPanel K e f o a b c e
```

### [px_track](PairReflectPanel.lean#L69)

Theorem

```lean
theorem px_track (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (a b z t : X) :
    JointTrack K e i o a b z t ↔ JointTrack K e f o a b z t
```

## PairReflectEquation

### [px_entry](PairReflectEquation.lean#L34)

Theorem

```lean
theorem px_entry (same : ∀ x y, Same (Links K) i x y ↔ Same (Links K) f x y) (a b z : X) :
    JointEntry K e i o a b z ↔ JointEntry K e f o a b z
```

### [px_read](PairReflectEquation.lean#L55)

Theorem

```lean
theorem px_read (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) (x y z : X) :
    JointRead K e i o x y z ↔ JointRead K e f o x y z
```

### [px_rescale](PairReflectEquation.lean#L66)

Theorem

```lean
theorem px_rescale (r : ReturnsAt K e f o) (gi : Grid (Links K) e f o d i)
    (ni : ¬ Origin (Links K) i) (nd : ¬ Origin (Links K) d) : OrbitEquation K e i o
```

### [px_stop](PairReflectEquation.lean#L42)

Theorem

```lean
theorem px_stop (same : ∀ x y, Same (Links K) i x y ↔ Same (Links K) f x y) (t : X) :
    JointStop K e i o t ↔ JointStop K e f o t
```

## PairReflectDouble

### [px_double](PairReflectDouble.lean#L58)

Theorem

```lean
theorem px_double (r : ReturnsAt K e f o) :
    ∃ t i, Plus (Links K) e f e e t ∧ Grid (Links K) e f o t i ∧
      ¬ Origin (Links K) i ∧ OrbitEquation K e i o ∧
      Expands K (SaturatedRead K e i (JointRead K e i o)) ∧ ¬ ReturnsAt K e i o
```

### [px_gap](PairReflectDouble.lean#L75)

Theorem

```lean
theorem px_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o i t : X),
      lg_input K e f o ∧ Plus (Links K) e f e e t ∧ Grid (Links K) e f o t i ∧
      Expands K (SaturatedRead K e i (JointRead K e i o)) ∧
      lg_repeat K e o ∧ lg_near K e ∧ ¬ lr_first K e i ∧ ¬ px_cross K e i ∧
      ¬ ReturnsAt K e i o
```

### [px_not_normal](PairReflectDouble.lean#L36)

Theorem

```lean
theorem px_not_normal (p : Spine Q e f o) (anc : Anchor Q e) (two : Plus Q e f e e t) :
    ¬ Normal Q t
```

## PairAxis

### [pp_axis](PairAxis.lean#L37)

Definition

```lean
def pp_axis (K : X → X → X → Prop) (e o : X) :=
  ∀ a, Aligned (Links K) e a → a=o ∨ ∃ M N, LinkedPair K M N ∧
    ∀ y, (∃ x, SameRow (Links K) e x ∧ M x y) ↔ y=a
```

### [pp_axis_of](PairAxis.lean#L41)

Theorem

```lean
theorem pp_axis_of (r : ReturnsAt K e f o) : pp_axis K e o
```

### [pp_base](PairAxis.lean#L79)

Theorem

```lean
theorem pp_base :
    (OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧ px_cross K e f) ↔
      ReturnsAt K e f o
```

### [pp_cover](PairAxis.lean#L54)

Theorem

```lean
theorem pp_cover (h : pp_axis K e o) : AxisCover K e o
```

### [pp_orbit](PairAxis.lean#L62)

Theorem

```lean
theorem pp_orbit (h : pp_axis K e o) (ho : Origin (Links K) o)
    (ne : ¬ Origin (Links K) e) : AxisOrbit K e o
```

## PairSymmetric

### [pp_exact](PairSymmetric.lean#L71)

Theorem

```lean
theorem pp_exact : pp_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K
```

### [pp_growth](PairSymmetric.lean#L86)

Theorem

```lean
theorem pp_growth : pp_input K e f o ↔ ReturnsAt K e f o ∧ pp_grows K e o
```

### [pp_input](PairSymmetric.lean#L68)

Definition

```lean
def pp_input (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧ px_cross K e f ∧ pp_symmetric K e
```

### [pp_local](PairSymmetric.lean#L80)

Theorem

```lean
theorem pp_local : pp_input K e f o ↔ lg_input K e f o
```

### [pp_obstruction](PairSymmetric.lean#L59)

Theorem

```lean
theorem pp_obstruction (r : ReturnsAt K e f o) (F : X → X) :
    ¬ ∀ x y d l, K x y d → K y x l → d=l →
      ∃ u, K (F d) (F l) u ∧ K d e u
```

### [pp_sufficient](PairSymmetric.lean#L41)

Theorem

```lean
theorem pp_sufficient (r : ReturnsAt K e f o) : pp_symmetric K e ↔ pp_cells K e
```

### [pp_symmetric](PairSymmetric.lean#L37)

Definition

```lean
def pp_symmetric (K : X → X → X → Prop) (e : X) :=
  ∀ x y d, K x y d → K y x d → ∃ a b s t u,
    K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧ (x=y → a=b)
```

### [pp_unmarked](PairSymmetric.lean#L83)

Theorem

```lean
theorem pp_unmarked : (∃ e f o, pp_input K e f o) ↔ WholeComparison K ∧ script_sign_history K
```

## PairPhase

### [pp_phase_read](PairPhase.lean#L52)

Theorem

```lean
theorem pp_phase_read (r : ReturnsAt K e f o) (de : K d e o)
    {I : Rc} {s : X} (si : I.val s) :
    ordered_phase r.spine I ↔ ∃ a b t u,
      K a b s ∧ K b a t ∧ K s t u ∧ K d e u
```

### [pp_products](PairPhase.lean#L69)

Theorem

```lean
theorem pp_products (r : ReturnsAt K e f o) (de : K d e o) (D : V → V) :
    ordered_products r.spine D ↔
    ∃ (I : Rc) (s a b t u : X), I.val s ∧ K a b s ∧ K b a t ∧ K s t u ∧ K d e u ∧
      ∀ v, ordered_eq2 (D v) (ordered_scale r.spine I v)
```

### [pp_two](PairPhase.lean#L84)

Theorem

```lean
theorem pp_two (h : pp_input K e f o) :
    ∃ x d s t, K x e d ∧ K e x d ∧ K d e o ∧ x≠e ∧
      (∃ a b, K a b s ∧ K b a t ∧ K s t o ∧ a≠b) ∧
      s≠t ∧ Adjoint (Links K) e f s t ∧ Times (Links K) e f s t e ∧
      Plus (Links K) e f s t o ∧
      ∀ v, (∃ a b w u, K a b v ∧ K b a w ∧ K v w u ∧ K d e u) ↔ v=s ∨ v=t
```

## PairOperators

### [pp_operators](PairOperators.lean#L52)

Theorem

```lean
theorem pp_operators (r : ReturnsAt K e f o) (de : K d e o)
    {I : Rc} {s : X} (si : I.val s) (ab : K a b s) (ba : K b a t)
    (st : K s t u) (du : K d e u) :
    let p := r.spine
    let H := ordered_h p
    let P := joint_positive p
    let N := joint_negative p
    let i := I
    ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
    let G := fun a : A => cond a.1 (ordered_compact p (ordered_scale p i a.2)) (ordered_boost p a.2)
    (∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
      let w := ordered_scale p i v
      (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v) ∧
      eqc (ordered_split_trace p (H v w)) (Z p) ∧ ¬ eqc (H v w) (Z p) ∧
      (∀ x, ordered_eq3 (G (true,v) x) (ordered_act p i (G (false,v) x))) ∧
      ∀ c s : Bool, let D := G (c,v)
        ((∀ x y, eqc (P (D x) y) (cond s (neg p (P x (D y))) (P x (D y)))) ↔ s=c) ∧
        ((∀ x y, eqc (N (D x) y) (cond s (neg p (N x (D y))) (N x (D y)))) ↔ s=(!c))) ∧
    ∀ (as' : List A) (x y : W),
      let rev := as'.foldl (fun u a => G a u) y
      let minusP := as'.foldr (fun a b => cond a.1 (!b) b) false
      let minusN := as'.foldr (fun a b => cond a.1 b (!b)) false
      let factor := fun (a : A) (b : Rc) => cond a.1 (mul p i b) b
      let B := fun a : A => ordered_boost p a.2
      eqc (P (as'.foldr G x) y) (cond minusP (neg p (P x rev)) (P x rev)) ∧
      eqc (N (as'.foldr G x) y) (cond minusN (neg p (N x rev)) (N x rev)) ∧
      ordered_eq3 (as'.foldr G x) (ordered_act p (as'.foldr factor E) (as'.foldr B x))
```

### [pp_reproduction](PairOperators.lean#L105)

Theorem

```lean
theorem pp_reproduction (d : pp_input K e f o) :
    let Q := Links K
    let L := Dual Q e false
    pp_cells K e ∧ pp_grows K e o ∧ lg_repeat K e o ∧ lr_first K e f ∧
    Start Q e f o ∧ pr_basis Q e f o ∧ Partners K L e f o ∧
    sd_reproduce K L ∧ contact_least Q K e f o ∧ Expands K K ∧
    joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

## PairEntry

### [pp_existence](PairEntry.lean#L73)

Theorem

```lean
theorem pp_existence :
    ∃ (Y : Type) (T : Y → Y → Y → Prop) (a b c : Y), pp_input T a b c ∧
      pp_grows T a c ∧ (∀ n, fold_record T n (pp_input T a b c)) ∧
      ∃ r : ReturnsAt T a b c, let p := r.spine
        let one := polar_code_one (Links T) a
        let v := (one,Z p)
        let base := (one,Z p,Z p)
        let zero := (Z p,Z p,Z p)
        let P := joint_positive p
        let N := joint_negative p
        ∃ i, ordered_phase p i ∧
          (∃ x d s y z t, T x a d ∧ T a x d ∧ T d a c ∧ i.val s ∧
            T y z s ∧ T z y t ∧ T s t c) ∧
          let B := ordered_boost p v
          let C := ordered_compact p (ordered_scale p i v)
          ¬ ordered_eq3 (B base) zero ∧ ¬ ordered_eq3 (C base) zero ∧
          ¬ ordered_eq3 (B base) (C base) ∧
          (∀ x y, eqc (P (B x) y) (P x (B y)) ∧ eqc (P (C x) y) (neg p (P x (C y))) ∧
            eqc (N (B x) y) (neg p (N x (B y))) ∧ eqc (N (C x) y) (N x (C y))) ∧
          ∀ x, ordered_eq3 (C x) (ordered_act p i (B x)) ∧
            ordered_eq3 (C (B x)) (B (C x)) ∧
            ordered_eq3 (C (C x)) (ordered_act p (neg p one) (B (B x)))
```

### [pp_model_gap](PairEntry.lean#L106)

Theorem

```lean
theorem pp_model_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x y, ∃ z, K x y z) ∧ OrbitEquation K e f o ∧ pp_axis K e o ∧
      lg_near K e ∧ px_cross K e f ∧ ReturnsAt K e f o ∧ Expands K K ∧
      (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧ ¬ pp_symmetric K e ∧ ¬ pp_grows K e o
```

### [pp_record](PairEntry.lean#L51)

Theorem

```lean
theorem pp_record (n : Nat) :
    let R := fold_record K n
    pp_input K e f o ↔
      R (OrbitEquation K e f o) ∧ R (pp_axis K e o) ∧ R (lg_near K e) ∧
      R (px_cross K e f) ∧ R (pp_symmetric K e) ∧
      R (ReturnsAt K e f o) ∧ R (pp_grows K e o) ∧ R (Start (Links K) e f o) ∧
      R (Expands K K) ∧ R (pp_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K) ∧
      R (pp_input K e f o ↔ ReturnsAt K e f o ∧ pp_grows K e o) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [pp_scale_gap](PairEntry.lean#L121)

Theorem

```lean
theorem pp_scale_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o i t : X),
      pp_input K e f o ∧ Plus (Links K) e f e e t ∧ Grid (Links K) e f o t i ∧
      OrbitEquation K e i o ∧ pp_axis K e o ∧ lg_near K e ∧ pp_symmetric K e ∧
      pp_grows K e o ∧ Expands K (SaturatedRead K e i (JointRead K e i o)) ∧
      ¬ px_cross K e i ∧ ¬ ReturnsAt K e i o
```

## PairSquares

### [pp_self_square](PairSquares.lean#L50)

Theorem

```lean
theorem pp_self_square (r : ReturnsAt K e f o) (c : Bool) (v : V) (x y : W) :
    let p := r.spine
    let D := joint_generator p c v
    let P := joint_positive p
    let N := joint_negative p
    eqc (P (D (D x)) y) (P x (D (D y))) ∧
    eqc (N (D (D x)) y) (N x (D (D y)))
```

### [pp_squares](PairSquares.lean#L70)

Theorem

```lean
theorem pp_squares (h : pp_input K e f o) :
    ∃ r : ReturnsAt K e f o, let p := r.spine
      let P := joint_positive p
      let N := joint_negative p
      let base := (E,Z p,Z p)
      let zero := (Z p,Z p,Z p)
      ∃ i, ordered_phase p i ∧ ∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
        let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        let b := B (B base)
        let c := C (C base)
        ¬ ordered_eq3 b zero ∧ ¬ ordered_eq3 c zero ∧ ¬ ordered_eq3 b c ∧
        eqc b.1 (ordered_h p v v) ∧ eqc c.1 (neg p (ordered_h p v v)) ∧
        (∀ x, ordered_eq3 (C (C x)) (ordered_act p (neg p E) (B (B x)))) ∧
        ∀ x y, eqc (N (B x) y) (neg p (N x (B y))) ∧
          eqc (N (B (B x)) y) (N x (B (B y))) ∧
          eqc (P (C x) y) (neg p (P x (C y))) ∧
          eqc (P (C (C x)) y) (P x (C (C y)))
```
