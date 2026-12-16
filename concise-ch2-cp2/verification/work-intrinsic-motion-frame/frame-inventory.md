# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [frame-audit.json](frame-audit.json).

## MotionFrameProbe

### [mf_contacts](MotionFrameProbe.lean#L37)

Definition

```lean
def mf_contacts (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Aligned (Links K) e x →
    (x=o ∧ x≠e) ∨
    ∃ M N z t, LinkedPair K M N ∧ M e z ∧ M z t ∧ Links K x t ∧
      (x=e → z≠t) ∧ ∀ y, Aligned (Links K) e y → Links K y t → y=x
```

### [mf_contrast](MotionFrameProbe.lean#L67)

Theorem

```lean
theorem mf_contrast (h : mf_contacts K e o) : Contrast K
```

### [mf_coverage](MotionFrameProbe.lean#L56)

Theorem

```lean
theorem mf_coverage (h : mf_contacts K e o) : AxisCover K e o
```

### [mf_probe](MotionFrameProbe.lean#L43)

Theorem

```lean
theorem mf_probe (h : mf_contacts K e o) :
    ∃ t, Partner K e t ∧ Links K e t ∧
      (∀ y, Aligned (Links K) e y → Links K y t → y=e) ∧ ¬ RowStill K e
```

### [mf_transverse](MotionFrameProbe.lean#L73)

Theorem

```lean
theorem mf_transverse (h : mf_contacts K e o) (loc : LocalEdges K e f) :
    ¬ RowStill K f
```

## MotionFrameOrigin

### [mf_active](MotionFrameOrigin.lean#L60)

Theorem

```lean
theorem mf_active (h : mf_contacts K e o) : ¬ Origin (Links K) e
```

### [mf_full_contact](MotionFrameOrigin.lean#L64)

Theorem

```lean
theorem mf_full_contact (h : mf_contacts K e o) (ho : Origin (Links K) o) :
    ContactTest K e o
```

### [mf_orient](MotionFrameOrigin.lean#L34)

Theorem

```lean
theorem mf_orient (h : mf_contacts K e o) (rot : RawOrient K e)
    (g : OrbitEquation K e f o) : Orient K e
```

### [mf_origin](MotionFrameOrigin.lean#L41)

Theorem

```lean
theorem mf_origin (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) :
    Origin (Links K) o
```

### [mf_rows](MotionFrameOrigin.lean#L74)

Theorem

```lean
theorem mf_rows (h : mf_contacts K e o) (ho : Origin (Links K) o)
    (a : Orient K e) (x : X) : Origin (Links K) x ∨ ∃ y, Links K x y
```

## MotionFrameExchange

### [mf_exchange](MotionFrameExchange.lean#L57)

Theorem

```lean
theorem mf_exchange (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) :
    Bridge (Links K) (Links K) (ReflectsAt K e f)
```

### [mf_glue](MotionFrameExchange.lean#L36)

Theorem

```lean
theorem mf_glue (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o)
    (a : ReflectsAt K e f x y) (b : ReflectsAt K e f x z) : SameRow (Links K) y z
```

### [mf_return](MotionFrameExchange.lean#L77)

Theorem

```lean
theorem mf_return (h : mf_contacts K e o) (rot : RawOrient K e)
    (loc : LocalEdges K e f) (g : OrbitEquation K e f o) : ReturnsAt K e f o
```

## MotionFrameHistory

### [mf_back](MotionFrameHistory.lean#L48)

Theorem

```lean
theorem mf_back (r : ReturnsAt K e f o) (history : script_sign_history K) :
    mf_contacts K e o
```

### [mf_exact](MotionFrameHistory.lean#L64)

Theorem

```lean
theorem mf_exact : mf_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K
```

### [mf_expands](MotionFrameHistory.lean#L84)

Theorem

```lean
theorem mf_expands (h : mf_contacts K e o) (a : RawOrient K e) (s : LocalEdges K e f) :
    OrbitEquation K e f o ↔ Expands K (SaturatedRead K e f (JointRead K e f o))
```

### [mf_history](MotionFrameHistory.lean#L36)

Theorem

```lean
theorem mf_history (r : ReturnsAt K e f o) (h : mf_contacts K e o) :
    script_sign_history K
```

### [mf_input](MotionFrameHistory.lean#L61)

Definition

```lean
def mf_input (K : X → X → X → Prop) (e f o : X) :=
  mf_contacts K e o ∧ RawOrient K e ∧ LocalEdges K e f ∧ OrbitEquation K e f o
```

### [mf_unmarked](MotionFrameHistory.lean#L72)

Theorem

```lean
theorem mf_unmarked :
    (∃ e f o, mf_input K e f o) ↔ WholeComparison K ∧ script_sign_history K
```

## MotionFrameQuarter

### [mf_action](MotionFrameQuarter.lean#L59)

Theorem

```lean
theorem mf_action (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    {i : polar_code_carrier (Links K) e} (ph : ordered_phase r.spine i)
    (lift : ∀ x u, (M x u ∨ N x u) → ordered_geometry_action r.spine i x u) :
    CentralMotion K (fun x y => M x y ∨ N x y)
```

### [mf_both](MotionFrameQuarter.lean#L40)

Theorem

```lean
theorem mf_both (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    ∃ i : polar_code_carrier (Links K) e, i.val z ∧ ordered_phase r.spine i ∧
      ∀ x u, (M x u ∨ N x u) → ordered_geometry_action r.spine i x u
```

### [mf_quarter](MotionFrameQuarter.lean#L75)

Theorem

```lean
theorem mf_quarter (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    let Q := Links K
    let A := fun x y => M x y ∨ N x y
    CentralMotion K A ∧
    (∀ s, Transport (Projective.form Q e s) A ∧ Transport (Dual Q e s) A ∧
      Transport (Projective.quadrance Q e s) A ∧ Transport (Projective.spread Q e s) A) ∧
    (∀ x y u, A x y → A y u → IntrinsicSum Q x u o) ∧
    (∀ x y u v w, A x y → A y u → A u v → A v w → SameRow Q x w) ∧
    (∀ x y u v a b, A x u → A y v → Projective.pairing Q e u y a →
       Projective.pairing Q e x v b → Plus Q e f a b o)
```

### [mf_trial](MotionFrameQuarter.lean#L34)

Theorem

```lean
theorem mf_trial (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) : pr_trial (Links K) e z t
```

## MotionFrameSigns

### [mf_live](MotionFrameSigns.lean#L87)

Theorem

```lean
theorem mf_live (r : ReturnsAt K e f o) {i : Rc} (ph : ordered_phase r.spine i)
    {v : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    ¬ ordered_eq2 (ordered_scale r.spine i v) (Z r.spine,Z r.spine)
```

### [mf_opposite](MotionFrameSigns.lean#L57)

Theorem

```lean
theorem mf_opposite (r : ReturnsAt K e f o) (c : Bool) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let G := joint_generator p c v
    let x := (E,Z p,Z p)
    let y := (Z p,v)
    let P := joint_positive p
    let N := joint_negative p
    ∀ s : Bool,
      (eqc (P (G x) y) (cond s (neg p (P x (G y))) (P x (G y))) ↔ s=c) ∧
      (eqc (N (G x) y) (cond s (neg p (N x (G y))) (N x (G y))) ↔ s=(!c))
```

### [mf_sign](MotionFrameSigns.lean#L42)

Theorem

```lean
theorem mf_sign (p : Spine (Links K) e f o) {a b : Rc} {c s : Bool}
    (nz : ¬ eqc a (Z p)) (good : eqc a (cond c (neg p b) b)) :
    eqc a (cond s (neg p b) b) ↔ s=c
```

## MotionFrameOperators

### [mf_forced](MotionFrameOperators.lean#L43)

Theorem

```lean
theorem mf_forced (r : ReturnsAt K e f o) (c : Bool) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let G := joint_generator p c v
    let P := joint_positive p
    let N := joint_negative p
    ∀ s : Bool,
      ((∀ x y, eqc (P (G x) y) (cond s (neg p (P x (G y))) (P x (G y)))) ↔ s=c) ∧
      ((∀ x y, eqc (N (G x) y) (cond s (neg p (N x (G y))) (N x (G y)))) ↔ s=(!c))
```

### [mf_generators](MotionFrameOperators.lean#L64)

Theorem

```lean
theorem mf_generators (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    let p := r.spine
    ∃ i : Rc, i.val z ∧ ordered_phase p i ∧
      (∀ x u, (M x u ∨ N x u) → ordered_geometry_action p i x u) ∧
      ordered_products p (ordered_scale p i) ∧
      ∀ v, let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p i v)
        (∀ x y, joint_read p false x (B x) y (B y)) ∧
        (∀ x y, joint_read p true x (C x) y (C y)) ∧
        (∀ x, ordered_eq3 (C x) (ordered_act p i (B x))) ∧
        (¬ ordered_eq2 v (Z p,Z p) →
          joint_trace p (fun x y => y=B x) (fun x y => y=C x) ∧
          ∀ c : Bool, let G := cond c C B
            let P := joint_positive p
            let H := joint_negative p
            ∀ s : Bool,
              ((∀ x y, eqc (P (G x) y) (cond s (neg p (P x (G y))) (P x (G y)))) ↔ s=c) ∧
              ((∀ x y, eqc (H (G x) y) (cond s (neg p (H x (G y))) (H x (G y)))) ↔ s=(!c)))
```

## MotionFrameEntry

### [mf_choices](MotionFrameEntry.lean#L50)

Theorem

```lean
theorem mf_choices (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ez : M e z) (zt : M z t) (hit : Links K e t) :
    let Q := Links K
    (¬ ∀ u v, Adjoint Q e f u v → u=v) ∧
    ∃ k, z≠k ∧ Adjoint Q e f z k ∧ Plus Q e f z k o ∧
      ∀ x, (∃ a, pr_trial Q e x a ∧ Q e a) ↔ x=z ∨ x=k
```

### [mf_entry](MotionFrameEntry.lean#L61)

Theorem

```lean
theorem mf_entry (d : mf_input K e f o) :
    ∃ r : ReturnsAt K e f o, ∃ M N z t, LinkedPair K M N ∧ M e z ∧ M z t ∧ Links K e t ∧
      CentralMotion K (fun x y => M x y ∨ N x y) ∧
      (¬ ∀ u v, Adjoint (Links K) e f u v → u=v) ∧
      ∃ i : polar_code_carrier (Links K) e, i.val z ∧ ordered_phase r.spine i ∧
        (∀ x u, (M x u ∨ N x u) → ordered_geometry_action r.spine i x u) ∧
        ordered_products r.spine (ordered_scale r.spine i)
```

### [mf_exists](MotionFrameEntry.lean#L102)

Theorem

```lean
theorem mf_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      mf_input K e f o ∧ ¬ Repeat.Law K e f o
```

### [mf_gap](MotionFrameEntry.lean#L110)

Theorem

```lean
theorem mf_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      RawOrient K e ∧ LocalEdges K e f ∧ OrbitEquation K e f o ∧
      ReturnsAt K e f o ∧ Expands K K ∧ History.Continues K e f o ∧
      (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧ ¬ ordered_cycle K ∧ ¬ mf_contacts K e o
```

### [mf_geometry](MotionFrameEntry.lean#L36)

Theorem

```lean
theorem mf_geometry (d : mf_input K e f o) :
    let Q := Links K
    let L := Dual Q e false
    Start Q e f o ∧ pr_basis Q e f o ∧ Partners K L e f o ∧
    sd_reproduce K L ∧ contact_least Q K e f o ∧ Expands K K
```

### [mf_record](MotionFrameEntry.lean#L85)

Theorem

```lean
theorem mf_record (n : Nat) :
    let R := fold_record K n
    mf_input K e f o ↔
      R (mf_contacts K e o) ∧ R (RawOrient K e) ∧ R (LocalEdges K e f) ∧
      R (OrbitEquation K e f o) ∧ R (Start (Links K) e f o) ∧
      R (mf_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [mf_thermal](MotionFrameEntry.lean#L75)

Theorem

```lean
theorem mf_thermal (d : mf_input K e f o) :
    joint_bound K e f o ∧ ¬ Temperature.Decays K e f 1 1 ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w
```

## MotionFramePencil

### [mf_difference](MotionFramePencil.lean#L53)

Theorem

```lean
theorem mf_difference (r : ReturnsAt K e f o) {a b : Rc} :
    eqc (add r.spine a (neg r.spine b)) (Z r.spine) ↔ eqc a b
```

### [mf_hermitian](MotionFramePencil.lean#L45)

Theorem

```lean
theorem mf_hermitian (r : ReturnsAt K e f o) (v w : V) :
    eqc (ordered_h r.spine v w) (star r.spine (ordered_h r.spine w v))
```

### [mf_line](MotionFramePencil.lean#L66)

Theorem

```lean
theorem mf_line (r : ReturnsAt K e f o) {v w : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ↔
      ∃ a : Rc, ordered_eq2 w (ordered_scale p a v)
```

## MotionFrameOrthogonal

### [mf_cyclic](MotionFrameOrthogonal.lean#L100)

Theorem

```lean
theorem mf_cyclic (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) (s : Rc) :
    let p := r.spine
    let H := ordered_h p
    let B := ordered_boost p v
    let C := ordered_compact p w
    let x := (s,v)
    let minus := ordered_act p (neg p E)
    ((∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
      ordered_eq2 (C (B x)).2 (B (C x)).2 ∧
      ordered_eq2 (C (C x)).2 (minus (B (B x))).2
```

### [mf_normal](MotionFrameOrthogonal.lean#L47)

Theorem

```lean
theorem mf_normal (r : ReturnsAt K e f o) {v w : V} {a : Rc}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine))
    (line : ordered_eq2 w (ordered_scale r.spine a v)) :
    let p := r.spine
    let H := ordered_h p
    (eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔ ordered_phase p a
```

### [mf_orthogonal](MotionFrameOrthogonal.lean#L83)

Theorem

```lean
theorem mf_orthogonal (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    ((∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
    ∃ a : Rc, ordered_phase p a ∧ ordered_eq2 w (ordered_scale p a v)
```

## MotionFrameSolution

### [mf_real_part](MotionFrameSolution.lean#L47)

Theorem

```lean
theorem mf_real_part (r : ReturnsAt K e f o) {v w : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine))
    (perp : ∀ u, eqc (ordered_h r.spine u v) (Z r.spine) → eqc (ordered_h r.spine u w) (Z r.spine))
    (orth : eqc (ordered_h r.spine v w) (neg r.spine (ordered_h r.spine w v)))
    (norm : eqc (ordered_h r.spine w w) (ordered_h r.spine v v)) :
    let p := r.spine
    let b := ordered_h p v w
    eqc (ordered_split_trace p b) (Z p) ∧ ¬ eqc b (Z p)
```

### [mf_solution](MotionFrameSolution.lean#L114)

Theorem

```lean
theorem mf_solution (d : mf_input K e f o) :
    ∃ r : ReturnsAt K e f o, let p := r.spine
      let H := ordered_h p
      ∃ i : Rc, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
        ∀ v : V, ¬ ordered_eq2 v (Z p,Z p) →
          let w := ordered_scale p i v
          let B := ordered_boost p v
          let C := ordered_compact p w
          (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
          eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v) ∧
          eqc (ordered_split_trace p (H v w)) (Z p) ∧ ¬ eqc (H v w) (Z p) ∧
          (∀ x y, joint_read p false x (B x) y (B y)) ∧
          (∀ x y, joint_read p true x (C x) y (C y)) ∧
          (∀ x, ordered_eq3 (C x) (ordered_act p i (B x))) ∧
          joint_trace p (fun x y => y=B x) (fun x y => y=C x)
```

### [mf_test](MotionFrameSolution.lean#L96)

Theorem

```lean
theorem mf_test (r : ReturnsAt K e f o) {v : V}
    (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    (∃ w, (∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
      eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
      ∃ d, ordered_products p d
```

### [mf_two](MotionFrameSolution.lean#L69)

Theorem

```lean
theorem mf_two (r : ReturnsAt K e f o) {i : Rc} (ph : ordered_phase r.spine i)
    {v : V} (live : ¬ ordered_eq2 v (Z r.spine,Z r.spine)) :
    let p := r.spine
    let H := ordered_h p
    let j := ordered_scale p i v
    let k := ordered_scale p (neg p i) v
    ¬ ordered_eq2 j k ∧ ∀ w,
      ((∀ u, eqc (H u v) (Z p) → eqc (H u w) (Z p)) ∧
        eqc (H v w) (neg p (H w v)) ∧ eqc (H w w) (H v v)) ↔
        ordered_eq2 w j ∨ ordered_eq2 w k
```
