# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [sym-audit.json](sym-audit.json).

## ReturnSymFixed

### [sy_fixed](ReturnSymFixed.lean#L37)

Theorem

```lean
theorem sy_fixed (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (xx : Times Q e f x x a) :
    Adjoint Q e f x x
```

### [sy_roots](ReturnSymFixed.lean#L63)

Theorem

```lean
theorem sy_roots (r : ReturnsAt K e f o) :
    (∀ a, Adjoint (Links K) e f a a → ∃ x, Times (Links K) e f x x a) ↔ cl_full K
```

### [sy_skew](ReturnSymFixed.lean#L51)

Theorem

```lean
theorem sy_skew (p : Spine Q e f o) (ab : Abelian Q e f)
    (neg : Plus Q e f e a o) (xx : Times Q e f x x a) :
    AxialPhase Q e f o x
```

## ReturnSymStar

### [sy_ratio](ReturnSymStar.lean#L36)

Theorem

```lean
theorem sy_ratio (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h)
    (xy : K x y d) (yx : K y x d) :
    ∃ j a t, ¬ SameRow (Links K) j h ∧ K j h a ∧ K h j a ∧ K h h t ∧
      SameProbes (Links K) a t d e
```

### [sy_star](ReturnSymStar.lean#L56)

Definition

```lean
def sy_star (K : X → X → X → Prop) (h : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ j a t, ¬ SameRow (Links K) j h ∧ K j h a ∧ K h j a ∧ K h h t ∧
      ProbeHit (Links K) M a t) →
    ∃ z w u v, K z w u ∧ K w z v ∧ ProbeHit (Links K) M u v
```

### [sy_star_iff](ReturnSymStar.lean#L62)

Theorem

```lean
theorem sy_star_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_star K h ↔ cl_full K
```

## ReturnSymGrowth

### [sy_growth](ReturnSymGrowth.lean#L53)

Theorem

```lean
theorem sy_growth (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_pair K h ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

### [sy_pair](ReturnSymGrowth.lean#L36)

Definition

```lean
def sy_pair (K : X → X → X → Prop) (h : X) :=
  ∀ x d, ¬ SameRow (Links K) x h → K x h d → K h x d →
    ∃ T, cl_larger K (fun z => z=h ∨ z=x) T
```

### [sy_pair_iff](ReturnSymGrowth.lean#L48)

Theorem

```lean
theorem sy_pair_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_pair K h ↔ cl_full K
```

### [sy_store](ReturnSymGrowth.lean#L40)

Theorem

```lean
theorem sy_store (grow : sy_pair K h) : sy_star K h
```

### [sy_unmarked](ReturnSymGrowth.lean#L57)

Theorem

```lean
theorem sy_unmarked : cl_datum K ↔ WholeComparison K ∧ ∃ h x, Links K h x ∧ sy_pair K h
```

## ReturnSymSeed

### [sy_break](ReturnSymSeed.lean#L68)

Theorem

```lean
theorem sy_break (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    ∃ x, let S := fun z => z=h ∨ z=x
      ¬ SameRow (Links K) x h ∧
      (∀ a b d, S a → S b → K a b d → K b a d) ∧
      ∀ T, cl_larger K S T → ¬ ∀ a b d, T a → T b → K a b d → K b a d
```

### [sy_force](ReturnSymSeed.lean#L47)

Theorem

```lean
theorem sy_force (r : ReturnsAt K e f o) (sa : cl_emits K S a) (st : cl_emits K S t)
    (at' : Links K a t) (ext : cl_larger K S T) :
    ∃ x y i j, T x ∧ T y ∧ T i ∧ T j ∧ cl_bound K S y ∧
      (∀ z, Growth.Step K S z → ¬ SameRow (Links K) x z) ∧
      K x y i ∧ K y x j ∧ Links K i j ∧ i≠j ∧
      Adjoint (Links K) e f i j ∧ Plus (Links K) e f i j o ∧ Times (Links K) e f i j e ∧
      nr_reversal K i ∧ nr_reversal K j ∧
      ∀ z, (∃ w, Cycle.OrthogonalOutputs K z w) ↔ z=i ∨ z=j
```

### [sy_seed](ReturnSymSeed.lean#L36)

Theorem

```lean
theorem sy_seed (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    ∃ x a t, ¬ SameRow (Links K) x h ∧ K x h a ∧ K h x a ∧ K h h t ∧ Links K a t
```

## ReturnSymMixed

### [sy_products](ReturnSymMixed.lean#L46)

Theorem

```lean
theorem sy_products (r : ReturnsAt K e f o) {F : Vec → Vec}
    (law : ordered_products r.spine F) (v : Vec) :
    let p := r.spine
    let B := ordered_boost p v
    let C := ordered_compact p (F v)
    let S := fun x => B (B x)
    let A := fun x => C (B x)
    (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
      ordered_eq3 (A (A x)) (ordered_act p (ng p Ec) (S (S x)))) ∧
    ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
      ∀ x y, eqc (H (S x) y) (H x (S y)) ∧
        eqc (H (A x) y) (ng p (H x (A y)))
```

### [sy_ratio_phase](ReturnSymMixed.lean#L75)

Theorem

```lean
theorem sy_ratio_phase (r : ReturnsAt K e f o) {I : Rc} (ph : ordered_phase r.spine I)
    {v u : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine))
    (iu : ordered_eq2 u (ordered_scale r.spine I v)) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    let B := ordered_boost p v
    let C := ordered_compact p u
    let s := (B (B base)).1
    let a := (C (B base)).1
    ¬ eqc s (Zc p) ∧ ¬ eqc a (Zc p) ∧
      ∀ j, eqc a (polar_code_mul p j s) ↔ eqc j I
```

## ReturnSymOrient

### [sy_chosen](ReturnSymOrient.lean#L71)

Theorem

```lean
theorem sy_chosen (r : ReturnsAt K e f o) (edge : Cycle.OrthogonalOutputs K i j) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    ∃ I : Rc, I.val i ∧ (ng p I).val j ∧ ordered_phase p I ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ v, ¬ ordered_eq2 v (Zc p,Zc p) →
        let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p I v)
        let s := (B (B base)).1
        let a := (C (B base)).1
        ¬ eqc s (Zc p) ∧ ¬ eqc a (Zc p) ∧
          ∀ J, eqc a (polar_code_mul p J s) ↔ J.val i
```

### [sy_orient](ReturnSymOrient.lean#L45)

Theorem

```lean
theorem sy_orient (r : ReturnsAt K e f o) {F G : Vec → Vec}
    (law : ordered_products r.spine F) (other : ordered_products r.spine G)
    {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    let z := ordered_boost p v base
    let C := ordered_compact p
    eqc (C (F v) z).1 (C (G v) z).1 ↔ ∀ u, ordered_eq2 (F u) (G u)
```

## ReturnSymCube

### [sy_cube_build](ReturnSymCube.lean#L50)

Theorem

```lean
theorem sy_cube_build (r : ReturnsAt K e f o) (hist : script_sign_history K) :
    sy_cube_test K e o
```

### [sy_cube_pole](ReturnSymCube.lean#L43)

Theorem

```lean
theorem sy_cube_pole (r : ReturnsAt K e f o) (he : K h e j) (je : K j e o) :
    Plus (Links K) e f e j o
```

### [sy_cube_read](ReturnSymCube.lean#L75)

Theorem

```lean
theorem sy_cube_read (r : ReturnsAt K e f o) (he : K h e j) (je : K j e o)
    (fd : Adjoint (Links K) e f d d) (ae : K a e x) (ea : K e a y)
    (xy : K x y u) (de : K d e u) (part : x=y ∨ ∃ v, K x x v ∧ K d j v) :
    (∃ z, Adjoint (Links K) e f z z ∧ Times (Links K) e f z z d) ∨
    ∃ b, Plus (Links K) e f d b o ∧ SquareValue (Links K) e f b
```

### [sy_cube_test](ReturnSymCube.lean#L37)

Definition

```lean
def sy_cube_test (K : X → X → X → Prop) (e o : X) :=
  ∃ h j, K h e j ∧ K j e o ∧
    ∀ x d, K x e d → K e x d → ∃ a s t u,
      K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧
        (s=t ∨ ∃ v, K s s v ∧ K d j v)
```

## ReturnSymCubeLaw

### [sy_cube_full](ReturnSymCubeLaw.lean#L103)

Theorem

```lean
theorem sy_cube_full (r : ReturnsAt K e f o) :
    sy_cube_test K e o ↔ cl_full K := (sy_cube_iff r).trans (cl_iff r).symm

#print axioms sy_cube_reduce
#print axioms sy_cube_heat
#print axioms sy_cube_iff
#print axioms sy_cube_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
```

### [sy_cube_heat](ReturnSymCubeLaw.lean#L72)

Theorem

```lean
theorem sy_cube_heat (r : ReturnsAt K e f o) (test : sy_cube_test K e o) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [sy_cube_iff](ReturnSymCubeLaw.lean#L90)

Theorem

```lean
theorem sy_cube_iff (r : ReturnsAt K e f o) :
    sy_cube_test K e o ↔ script_sign_history K
```

### [sy_cube_reduce](ReturnSymCubeLaw.lean#L37)

Theorem

```lean
theorem sy_cube_reduce (r : ReturnsAt K e f o) (test : sy_cube_test K e o)
    (fa : Adjoint (Links K) e f a a) :
    (∃ z, Adjoint (Links K) e f z z ∧ Times (Links K) e f z z a) ∨
    ∃ c, Plus (Links K) e f a c o ∧ SquareValue (Links K) e f c
```

## ReturnSymCubePeak

### [sy_cube_equal](ReturnSymCubePeak.lean#L34)

Theorem

```lean
theorem sy_cube_equal (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Times Q e f x x a) (yy : Times Q e f y y b) (xy : Times Q e f x y c)
    (sum : Plus Q e f a b d) (twice : Plus Q e f c c d) : x=y
```

### [sy_cube_peak](ReturnSymCubePeak.lean#L59)

Theorem

```lean
theorem sy_cube_peak (r : ReturnsAt K e f o) (adj : Adjoint (Links K) e f x y)
    (cross : K x y d) (diag : K x x d) : x=y
```

## ReturnSymCubeOnly

### [sy_cube_columns](ReturnSymCubeOnly.lean#L38)

Definition

```lean
def sy_cube_columns (K : X → X → X → Prop) (e o : X) :=
  ∃ h j, K h e j ∧ K j e o ∧
    ∀ x d, K x e d → K e x d → ∃ a s t u v,
      K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧ K s s v ∧ (K d e v ∨ K d j v)
```

### [sy_cube_columns_iff](ReturnSymCubeOnly.lean#L43)

Theorem

```lean
theorem sy_cube_columns_iff (r : ReturnsAt K e f o) :
    sy_cube_columns K e o ↔ cl_full K
```

### [sy_cube_off](ReturnSymCubeOnly.lean#L66)

Theorem

```lean
theorem sy_cube_off (r : ReturnsAt K e f o) {S : X → Prop} (fin : Batch S) :
    (∃ h j, K h e j ∧ K j e o ∧
      ∀ x d, (∀ y, S y → ¬ SameRow (Links K) x y) → K x e d → K e x d → ∃ a s t u v,
        K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧ K s s v ∧ (K d e v ∨ K d j v)) ↔
      cl_full K
```

## ReturnSymTable

### [sy_exact](ReturnSymTable.lean#L52)

Theorem

```lean
theorem sy_exact : cl_datum K ↔ WholeComparison K ∧ sy_table K
```

### [sy_expand](ReturnSymTable.lean#L62)

Theorem

```lean
theorem sy_expand (r : ReturnsAt K e f o) (test : sy_table K) :
    (∃ D, ordered_products r.spine D) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [sy_table](ReturnSymTable.lean#L37)

Definition

```lean
def sy_table (K : X → X → X → Prop) :=
  ∃ o e, (∀ x, K o x e) ∧ sy_cube_columns K e o
```

### [sy_table_growth](ReturnSymTable.lean#L67)

Theorem

```lean
theorem sy_table_growth (r : ReturnsAt K e f o) :
    sy_table K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T
```

### [sy_table_iff](ReturnSymTable.lean#L40)

Theorem

```lean
theorem sy_table_iff (r : ReturnsAt K e f o) : sy_table K ↔ cl_full K
```

### [sy_table_pair](ReturnSymTable.lean#L71)

Theorem

```lean
theorem sy_table_pair (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    sy_table K ↔ sy_pair K h
```

## ReturnSymHistory

### [sy_history](ReturnSymHistory.lean#L62)

Theorem

```lean
theorem sy_history (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) (test : sy_table K) :
    ∃ b, let S := fun z => z=h ∨ z=b
      ¬ SameRow (Links K) b h ∧
      (∀ x y d, S x → S y → K x y d → K y x d) ∧
      (∀ n : Nat, ∃ A : Nat → X → Prop, A 0 = S ∧
        ∀ k, k<n → cl_larger K (A k) (A (k+1))) ∧
      ∀ (A : Nat → X → Prop) (n : Nat), A 0 = S →
        (∀ k, k<n → cl_larger K (A k) (A (k+1))) →
        ∀ k, k<n → ∃ x y i j, A (k+1) x ∧ A (k+1) y ∧
          (∀ z, Growth.Step K (A k) z → ¬ SameRow (Links K) x z) ∧
          K x y i ∧ K y x j ∧ i≠j ∧ Links K i j ∧
          ∀ u v, Cycle.OrthogonalOutputs K u v →
            A (k+1) u ∧ ((K x y u ∧ K y x v) ∨ (K x y v ∧ K y x u))
```

### [sy_successor](ReturnSymHistory.lean#L39)

Theorem

```lean
theorem sy_successor (r : ReturnsAt K e f o)
    (sa : cl_emits K S a) (st : cl_emits K S t) (at' : Links K a t)
    (ext : cl_larger K S T) :
    ∃ x y i j, T x ∧ T y ∧ (∀ z, Growth.Step K S z → ¬ SameRow (Links K) x z) ∧
      K x y i ∧ K y x j ∧ i≠j ∧ Links K i j ∧
      ∀ u v, Cycle.OrthogonalOutputs K u v →
        T u ∧ ((K x y u ∧ K y x v) ∨ (K x y v ∧ K y x u))
```

## ReturnSymShift

### [sy_shift_all](ReturnSymShift.lean#L111)

Theorem

```lean
theorem sy_shift_all (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (base : sy_shift_base Q e o P) (paths : sy_shift_paths Q e o A)
    (h : ¬ ¬ sy_shift_edges Q e P A) (sel : A D T)
    (kind : sc_pair Q D T ∨ (Bridge Q Q D ∧ T=D))
    (seed : A M N) (m : sc_pair Q M N)
    (xy : Q x y) (xz : M x z) (zv : D z v) (yw : T y w) (wt : N w t) : Q v t
```

### [sy_shift_base](ReturnSymShift.lean#L40)

Definition

```lean
def sy_shift_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  ∃ a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t
```

### [sy_shift_binary](ReturnSymShift.lean#L208)

Theorem

```lean
theorem sy_shift_binary :
    sy_shift_datum Q ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e)
```

### [sy_shift_datum](ReturnSymShift.lean#L177)

Definition

```lean
def sy_shift_datum (Q : X → X → Prop) :=
  ∃ e o P A, e≠o ∧ sy_shift_base Q e o P ∧ sy_shift_paths Q e o A ∧
    ¬ ¬ ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)
```

### [sy_shift_decide](ReturnSymShift.lean#L78)

Theorem

```lean
theorem sy_shift_decide (s : ¬ ¬ (∀ x y, Q x y → Q y x)) (neq : e≠o)
    (base : sy_shift_base Q e o P) (paths : sy_shift_paths Q e o A)
    (h : ¬ ¬ sy_shift_edges Q e P A) (x t : X) : Q x t ∨ ¬ Q x t
```

### [sy_shift_edges](ReturnSymShift.lean#L54)

Definition

```lean
def sy_shift_edges (Q : X → X → Prop) (e : X) (P : X → X → Prop)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) :=
  (∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, P u v ∧ Q u t ∧ Q v t) ∧
  ∀ D T, A D T → (sc_pair Q D T ∨ (Bridge Q Q D ∧ T=D)) →
    nr_axis_cross Q (fun M N => A M N ∧ sc_pair Q M N) D T
```

### [sy_shift_equiv](ReturnSymShift.lean#L201)

Theorem

```lean
theorem sy_shift_equiv : sy_shift_datum Q ↔ ir_datum Q
```

### [sy_shift_extract](ReturnSymShift.lean#L138)

Theorem

```lean
theorem sy_shift_extract (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (base : sy_shift_base Q e o P) (paths : sy_shift_paths Q e o A)
    (h : ¬ ¬ sy_shift_edges Q e P A) : sy_shift_edges Q e P A
```

### [sy_shift_marked](ReturnSymShift.lean#L181)

Theorem

```lean
theorem sy_shift_marked :
    (∃ P A, e≠o ∧ sy_shift_base Q e o P ∧ sy_shift_paths Q e o A ∧
      ¬ ¬ ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)) ↔
    ir_base Q e o ∧ sc_cycle Q e o
```

### [sy_shift_paths](ReturnSymShift.lean#L47)

Definition

```lean
def sy_shift_paths (Q : X → X → Prop) (e o : X)
    (A : (X → X → Prop) → (X → X → Prop) → Prop) :=
  (∀ a, Radial Q e a → a=o ∨ ∃ M N S, A M N ∧ sc_pair Q N M ∧
    ge_walk Q e M S a ∧ S a ∧ ∀ x, S x → Radial Q a x) ∧
  ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Radial Q e y ∧ A D D
```

### [sy_shift_stable](ReturnSymShift.lean#L164)

Theorem

```lean
theorem sy_shift_stable (neq : e≠o) (base : sy_shift_base Q e o P)
    (paths : sy_shift_paths Q e o A) :
    (¬ ¬ ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)) ↔
    ((∀ x y, Q x y → Q y x) ∧ sy_shift_edges Q e P A)
```

### [sy_shift_unpack](ReturnSymShift.lean#L60)

Theorem

```lean
theorem sy_shift_unpack (sym : ∀ x y, Q x y → Q y x) (base : sy_shift_base Q e o P)
    (paths : sy_shift_paths Q e o A) (h : sy_shift_edges Q e P A) :
    ge_shift Q e o ∧ nr_axis_test Q e o (fun M N => A M N ∧ sc_pair Q M N) ∧
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧
      nr_axis_cross Q (fun M N => A M N ∧ sc_pair Q M N) D D
```

## ReturnSymEntry

### [sy_example](ReturnSymEntry.lean#L73)

Theorem

```lean
theorem sy_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let Z := polar_code_zero p
      let E := polar_code_one (Links K) e
      let base := (E,Z,Z)
      let U := (E,Z)
      WholeComparison K ∧ sy_table K ∧ sy_shift_datum (Links K) ∧
      (∀ n, fold_record K n (sy_table K ∧
        (cl_datum K ↔ WholeComparison K ∧ sy_table K) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ b a T i j, ∃ I : polar_code_carrier (Links K) e, K b e a ∧ K e b a ∧ cl_larger K (fun z => z=e ∨ z=b) T ∧
        T i ∧ T j ∧ i≠j ∧ Cycle.OrthogonalOutputs K i j ∧
        I.val i ∧ (polar_code_neg p I).val j ∧ ordered_phase p I ∧
        ordered_products p (ordered_scale p I) ∧
        let B := ordered_boost p U
        let C := ordered_compact p (ordered_scale p I U)
        let S := fun x => B (B x)
        let A := fun x => C (B x)
        ¬ polar_code_eq (S base).1 Z ∧ ¬ polar_code_eq (A base).1 Z ∧
        (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
          ordered_eq3 (A (A x)) (ordered_act p (polar_code_neg p E) (S (S x)))) ∧
        ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
          ∀ x y, polar_code_eq (H (S x) y) (H x (S y)) ∧
            polar_code_eq (H (A x) y) (polar_code_neg p (H x (A y)))
```

### [sy_fold](ReturnSymEntry.lean#L38)

Theorem

```lean
theorem sy_fold (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (WholeComparison K) ∧ R (sy_table K) ∧
      R (sy_shift_datum (Links K)) ∧
      R (cl_datum K ↔ WholeComparison K ∧ sy_table K) ∧
      R (∀ e f o, ReturnsAt K e f o →
        (sy_table K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [sy_gap](ReturnSymEntry.lean#L60)

Theorem

```lean
theorem sy_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      WholeComparison K ∧ Expands K K ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      ¬ sy_table K ∧ ∀ h, ¬ Origin (Links K) h → ¬ sy_pair K h
```
