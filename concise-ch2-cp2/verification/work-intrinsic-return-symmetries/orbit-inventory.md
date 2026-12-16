# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [orbit-audit.json](orbit-audit.json).

## ReturnOrbitObserve

### [ro_blind](ReturnOrbitObserve.lean#L36)

Definition

```lean
def ro_blind (Q : X → X → Prop) (S : X → Prop) :=
  ∀ M N, sc_pair Q M N → ∀ x, (∃ y, M x y ∧ S y) ↔ (∃ z, M z x ∧ S z)
```

### [ro_blind_iff](ReturnOrbitObserve.lean#L75)

Theorem

```lean
theorem ro_blind_iff :
    ro_blind Q S ↔ ∀ M N, sc_pair Q M N → ∀ x y z, M x y → M y z → S x → S z
```

### [ro_inverse](ReturnOrbitObserve.lean#L45)

Theorem

```lean
theorem ro_inverse (m : sc_pair Q M N) : sc_pair Q (Reverse M) (Reverse N)
```

### [ro_law](ReturnOrbitObserve.lean#L40)

Definition

```lean
def ro_law (Q : X → X → Prop) :=
  ∀ S, ro_blind Q S → ∀ M N, sc_pair Q M N → ∀ x y, M x y → S x → S y
```

### [ro_rows](ReturnOrbitObserve.lean#L52)

Theorem

```lean
theorem ro_rows (s : ro_blind Q S) (row : SameRow Q x y) (sx : S x) : S y
```

### [ro_shift](ReturnOrbitObserve.lean#L70)

Theorem

```lean
theorem ro_shift (s : ro_blind Q S) (m : sc_pair Q M N) (xy : M x y) (yz : M y z)
    (sx : S x) : S z
```

## ReturnOrbitGrow

### [ro_any](ReturnOrbitGrow.lean#L41)

Theorem

```lean
theorem ro_any (law : ro_law Q) (A B : X → Prop) : ro_keep Q A B
```

### [ro_keep](ReturnOrbitGrow.lean#L36)

Definition

```lean
def ro_keep (Q : X → X → Prop) (A B : X → Prop) :=
  ∀ S, ro_blind Q S → ∀ a, A a →
    (∀ M N, sc_pair Q M N → ∀ x, A x → M a x → S x) →
    ∀ M N, sc_pair Q M N → ∀ y, B y → M a y → S y
```

### [ro_propagate](ReturnOrbitGrow.lean#L55)

Theorem

```lean
theorem ro_propagate (A : Nat → X → Prop) (init : ∀ x, A 0 x ↔ x=e)
    (grow : ∀ n x, A n x → A (n+1) x)
    (keep : ∀ n, ro_keep Q (A n) (A (n+1)))
    (cover : ∀ M N, sc_pair Q M N → ∀ x, M e x → ∃ n, A n x) :
    ∀ S, ro_blind Q S → S e → ∀ M N, sc_pair Q M N → ∀ x, M e x → S x
```

### [ro_two](ReturnOrbitGrow.lean#L46)

Theorem

```lean
theorem ro_two :
    ro_law Q ↔ ∀ a b, ro_keep Q (fun x => x=a) (fun x => x=a ∨ x=b)
```

## ReturnOrbitDetect

### [ro_detect](ReturnOrbitDetect.lean#L36)

Theorem

```lean
theorem ro_detect (p : Spine Q e f o) (ab : Abelian Q e f) :
    ro_blind Q (fun x => ∃ t, Times Q e f t t x)
```

### [ro_full](ReturnOrbitDetect.lean#L65)

Theorem

```lean
theorem ro_full (r : ReturnsAt K e f o) (law : ro_law (Links K)) : cl_full K
```

### [ro_test](ReturnOrbitDetect.lean#L50)

Theorem

```lean
theorem ro_test (r : ReturnsAt K e f o)
    (obs : ∀ S, ro_blind (Links K) S → S e → ∀ M N, sc_pair (Links K) M N →
      ∀ a, M e a → S a) : cl_full K
```

## ReturnOrbitFactor

### [ro_factor](ReturnOrbitFactor.lean#L36)

Theorem

```lean
theorem ro_factor (r : ReturnsAt K e f o) (full : cl_full K)
    (m : sc_pair (Links K) M N) :
    ∃ U V, sc_pair (Links K) U V ∧
      (∀ x y z w, M x y → U x z → U z w → SameRow (Links K) y w) ∧
      (∀ x y z w, N x y → V x z → V z w → SameRow (Links K) y w)
```

### [ro_invariant](ReturnOrbitFactor.lean#L54)

Theorem

```lean
theorem ro_invariant (r : ReturnsAt K e f o) (full : cl_full K) :
    ro_law (Links K)
```

## ReturnOrbitGraph

### [ro_binary](ReturnOrbitGraph.lean#L59)

Theorem

```lean
theorem ro_binary :
    sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ ro_law Q
```

### [ro_exact](ReturnOrbitGraph.lean#L39)

Theorem

```lean
theorem ro_exact : cl_datum K ↔ WholeComparison K ∧ ro_law (Links K)
```

### [ro_iff](ReturnOrbitGraph.lean#L36)

Theorem

```lean
theorem ro_iff (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ cl_full K := ⟨ro_full r,ro_invariant r⟩

theorem ro_exact : cl_datum K ↔ WholeComparison K ∧ ro_law (Links K)
```

### [ro_marked](ReturnOrbitGraph.lean#L71)

Theorem

```lean
theorem ro_marked (st : Start Q e f o) : ro_law Q ↔ sc_cycle Q e o
```

### [ro_move](ReturnOrbitGraph.lean#L55)

Theorem

```lean
theorem ro_move (s : Equivalent Q D) (law : ro_law Q) : ro_law D
```

### [ro_pair_move](ReturnOrbitGraph.lean#L48)

Theorem

```lean
theorem ro_pair_move (s : Equivalent Q D) (m : sc_pair Q M N) : sc_pair D M N
```

## ReturnOrbitSingle

### [ro_square](ReturnOrbitSingle.lean#L37)

Theorem

```lean
theorem ro_square (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) :
    ro_keep (Links K) (fun x => x=e) (fun x => x=e ∨ x=a) ↔
    ∃ w, Times (Links K) e f w w a
```

## ReturnOrbitOperators

### [ro_mixed](ReturnOrbitOperators.lean#L65)

Theorem

```lean
theorem ro_mixed (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (edge : Links K e a) (keep : ro_keep (Links K) (fun x => x=e) (fun x => x=e ∨ x=a)) :
    let p := r.spine
    ∃ I, ordered_phase p I ∧ ordered_products p (ordered_scale p I) ∧
      ∀ (v : Vec) (x y : Vec3),
        let C := ordered_compact p (ordered_scale p I v)
        let B := ordered_boost p v
        let P := joint_positive p
        let H := joint_negative p
        eqc (P (C (B x)) y) (ng p (P x (C (B y)))) ∧
        eqc (H (C (B x)) y) (ng p (H x (C (B y))))
```

### [ro_operators](ReturnOrbitOperators.lean#L45)

Theorem

```lean
theorem ro_operators (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (edge : Links K e a) :
    ro_keep (Links K) (fun x => x=e) (fun x => x=e ∨ x=a) ↔
      ∃ d, ordered_products r.spine d
```

## ReturnOrbitHeat

### [ro_heat](ReturnOrbitHeat.lean#L36)

Theorem

```lean
theorem ro_heat (r : ReturnsAt K e f o) (cell : K x x d)
    (tt : Times (Links K) e f t t d)
    (keep : ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t)) :
    ∃ w, Temperature.Response K e f x 3 2 w
```

### [ro_heat_point](ReturnOrbitHeat.lean#L53)

Theorem

```lean
theorem ro_heat_point (r : ReturnsAt K e f o) (roots : FixedRoots (Links K) e f)
    (cell : K x x d) :
    (∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∃ t, Times (Links K) e f t t d ∧
      ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t)
```

### [ro_midpoint](ReturnOrbitHeat.lean#L64)

Theorem

```lean
theorem ro_midpoint (r : ReturnsAt K e f o) (nd : ¬ Origin (Links K) d) :
    Times (Links K) e f t t d ↔
      ∃ M N, sc_pair (Links K) M N ∧ M e t ∧ M t d
```

## ReturnOrbitDiagonal

### [ro_diagonal](ReturnOrbitDiagonal.lean#L39)

Definition

```lean
def ro_diagonal (K : X → X → X → Prop) (e : X) :=
  ∀ x d, K x x d →
    ro_keep (Links K) (fun y => y=e) (fun y => y=e ∨ y=d ∨
      ∃ M N, sc_pair (Links K) M N ∧ M e y ∧ M y d)
```

### [ro_joint](ReturnOrbitDiagonal.lean#L81)

Theorem

```lean
theorem ro_joint (r : ReturnsAt K e f o) :
    ro_diagonal K e ↔ ro_law (Links K)
```

### [ro_response](ReturnOrbitDiagonal.lean#L66)

Theorem

```lean
theorem ro_response (r : ReturnsAt K e f o) (test : ro_diagonal K e) (x : X) :
    ∃ w, Temperature.Response K e f x 3 2 w
```

### [ro_restrict](ReturnOrbitDiagonal.lean#L44)

Theorem

```lean
theorem ro_restrict {A B C : X → Prop} (k : ro_keep Q A B)
    (sub : ∀ x, C x → B x) : ro_keep Q A C
```

### [ro_tables](ReturnOrbitDiagonal.lean#L89)

Theorem

```lean
theorem ro_tables {L : X → X → X → Prop} (du : Partners K L e f o) :
    ro_diagonal K e ↔ nx_return K L
```

### [ro_turn](ReturnOrbitDiagonal.lean#L50)

Theorem

```lean
theorem ro_turn (r : ReturnsAt K e f o) (test : ro_diagonal K e) :
    ∃ d, ordered_products r.spine d
```

## ReturnOrbitHistory

### [ro_fold](ReturnOrbitHistory.lean#L61)

Theorem

```lean
theorem ro_fold (r : ReturnsAt K e f o) (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (ro_diagonal K e) ∧ R (ro_law (Links K)) ∧
      R (ro_diagonal K e ↔ ro_law (Links K)) ∧
      R (cl_datum K ↔ WholeComparison K ∧ ro_law (Links K)) ∧
      R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P)
```

### [ro_history](ReturnOrbitHistory.lean#L38)

Theorem

```lean
theorem ro_history (r : ReturnsAt K e f o)
    (A : Nat → X → Prop) (init : ∀ x, A 0 x ↔ x=e)
    (grow : ∀ n x, A n x → A (n+1) x)
    (keep : ∀ n, ro_keep (Links K) (A n) (A (n+1)))
    (cover : ∀ M N, sc_pair (Links K) M N → ∀ x, M e x → ∃ n, A n x) :
    cl_datum K
```

### [ro_run](ReturnOrbitHistory.lean#L48)

Theorem

```lean
theorem ro_run (du : Partners K L e f o) (idx : X → Nat) (back : ∀ x, put (idx x)=x)
    (law : ro_law (Links K)) :
    ∃ A : Nat → X → Prop, (∀ x, A 0 x ↔ x=e) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ro_keep (Links K) (A n) (A (n+1))
```

## ReturnOrbitSignSum

### [ro_sign_add](ReturnOrbitSignSum.lean#L49)

Theorem

```lean
theorem ro_sign_add (p : Spine Q e f o)
    (sum : IntrinsicSum Q x y z) (other : IntrinsicSum Q x' y' z') :
    (SameProbes Q z w z' w' → (SameProbes Q x w x' w' ↔ SameProbes Q y w y' w')) ∧
    (SameProbes Q z w w' z' → (SameProbes Q x w w' x' ↔ SameProbes Q y w w' y'))
```

### [ro_sign_cancel](ReturnOrbitSignSum.lean#L39)

Theorem

```lean
theorem ro_sign_cancel (p : Spine Q e f o)
    (l : Plus Q e f a b c) (r : Plus Q e f d h c) : a=d ↔ b=h
```

### [ro_sign_flip](ReturnOrbitSignSum.lean#L72)

Theorem

```lean
theorem ro_sign_flip (p : Spine Q e f o) (h : SameProbes Q x y u v) :
    SameProbes Q y x v u
```

### [ro_sign_join](ReturnOrbitSignSum.lean#L84)

Theorem

```lean
theorem ro_sign_join {P R S T : Prop} (x : P ∨ R) (y : S ∨ T)
    (sum : (P ↔ S) ∨ (R ↔ T)) : (P ∧ S) ∨ (R ∧ T)
```

## ReturnOrbitSignTrace

### [ro_sign_tr_add](ReturnOrbitSignTrace.lean#L77)

Theorem

```lean
theorem ro_sign_tr_add (p : Spine Q e f o)
    (s : IntrinsicSum Q x y z)
    (l : ro_sign_trace Q e f x w a) (r : ro_sign_trace Q e f y w b)
    (t : Plus Q e f a b c) : ro_sign_trace Q e f z w c
```

### [ro_sign_tr_axis](ReturnOrbitSignTrace.lean#L61)

Theorem

```lean
theorem ro_sign_tr_axis (l : ro_sign_trace Q e f x y a) : Radial Q e a
```

### [ro_sign_tr_cancel](ReturnOrbitSignTrace.lean#L88)

Theorem

```lean
theorem ro_sign_tr_cancel (p : Spine Q e f o)
    (s : IntrinsicSum Q x y z)
    (l : ro_sign_trace Q e f x w a) (r : ro_sign_trace Q e f z w a) :
    ro_sign_trace Q e f y w o
```

### [ro_sign_tr_flip](ReturnOrbitSignTrace.lean#L56)

Theorem

```lean
theorem ro_sign_tr_flip (p : Spine Q e f o)
    (l : ro_sign_trace Q e f x y a) : ro_sign_trace Q e f y x a
```

### [ro_sign_tr_full](ReturnOrbitSignTrace.lean#L41)

Theorem

```lean
theorem ro_sign_tr_full (p : Spine Q e f o) (x y : X) :
    ∃ a, ro_sign_trace Q e f x y a
```

### [ro_sign_tr_keep](ReturnOrbitSignTrace.lean#L65)

Theorem

```lean
theorem ro_sign_tr_keep (p : Spine Q e f o)
    (l : ro_sign_trace Q e f x y a)
    (h : SameProbes Q x y u v ∨ SameProbes Q x y v u) : ro_sign_trace Q e f u v a
```

### [ro_sign_tr_unique](ReturnOrbitSignTrace.lean#L48)

Theorem

```lean
theorem ro_sign_tr_unique (p : Spine Q e f o)
    (l : ro_sign_trace Q e f x y a) (r : ro_sign_trace Q e f x y b) : a=b
```

### [ro_sign_tr_zero](ReturnOrbitSignTrace.lean#L98)

Theorem

```lean
theorem ro_sign_tr_zero (p : Spine Q e f o) (s : ro_sign_trace Q e f x x o) :
    x=o
```

### [ro_sign_trace](ReturnOrbitSignTrace.lean#L38)

Definition

```lean
def ro_sign_trace (Q : X → X → Prop) (e f x y a : X) : Prop :=
  ∃ u v, Projective.pairing Q e x y u ∧ Projective.pairing Q e y x v ∧ Plus Q e f u v a
```

## ReturnOrbitSignImage

### [ro_sign_push](ReturnOrbitSignImage.lean#L54)

Theorem

```lean
theorem ro_sign_push (p : Spine Q e f o)
    (cell : ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v ∨ SameProbes Q x y v u)
    (dx : D x x') (dy : D y y') (dz : D z z') (sum : IntrinsicSum Q x y z) :
    IntrinsicSum Q x' y' z'
```

### [ro_sign_residual](ReturnOrbitSignImage.lean#L39)

Theorem

```lean
theorem ro_sign_residual (p : Spine Q e f o)
    (cell : ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v ∨ SameProbes Q x y v u)
    (dx : D x x') (dy : D y y') (dz : D z z') (dw : D w w')
    (sum : IntrinsicSum Q x y z) (other : IntrinsicSum Q x' y' u)
    (gap : IntrinsicSum Q u d z') : ro_sign_trace Q e f d w' o
```

## ReturnOrbitSignRow

### [ro_sign_cell](ReturnOrbitSignRow.lean#L43)

Theorem

```lean
theorem ro_sign_cell (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x u) (dy : D y v) :
    SameProbes (Links K) x y u v ∨ SameProbes (Links K) x y v u
```

### [ro_sign_column](ReturnOrbitSignRow.lean#L55)

Theorem

```lean
theorem ro_sign_column (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (dy : D y y') (dw : D w w') :
    (SameProbes (Links K) x w x' w' ∧ SameProbes (Links K) y w y' w') ∨
    (SameProbes (Links K) x w w' x' ∧ SameProbes (Links K) y w w' y')
```

### [ro_sign_motion](ReturnOrbitSignRow.lean#L39)

Definition

```lean
def ro_sign_motion (K L : X → X → X → Prop) (D : X → X → Prop) : Prop :=
  (∀ x, ∃ u, D x u) ∧
  ∀ {x y u v}, D x u → D y v → nx_echo K x y u v ∧ nx_echo L x y u v
```

### [ro_sign_rectangle](ReturnOrbitSignRow.lean#L78)

Theorem

```lean
theorem ro_sign_rectangle (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (dy : D y y') (ds : D u u') (dt : D v v') :
    (SameProbes (Links K) x u x' u' ∧ SameProbes (Links K) y v y' v') ∨
    (SameProbes (Links K) x u u' x' ∧ SameProbes (Links K) y v v' y')
```

### [ro_sign_row](ReturnOrbitSignRow.lean#L67)

Theorem

```lean
theorem ro_sign_row (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (ds : D u u') (dt : D v v') :
    (SameProbes (Links K) x u x' u' ∧ SameProbes (Links K) x v x' v') ∨
    (SameProbes (Links K) x u u' x' ∧ SameProbes (Links K) x v v' x')
```

### [ro_sign_sum](ReturnOrbitSignRow.lean#L50)

Theorem

```lean
theorem ro_sign_sum (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : D x x') (dy : D y y') (dz : D z z') (sum : IntrinsicSum (Links K) x y z) :
    IntrinsicSum (Links K) x' y' z'
```

## ReturnOrbitSignGlobal

### [ro_sign_chain](ReturnOrbitSignGlobal.lean#L119)

Theorem

```lean
theorem ro_sign_chain {s t : Bool} (g : ro_sign_exact Q M s) (k : ro_sign_exact Q N t) :
    ro_sign_exact Q (Chain M N) (s == t)
```

### [ro_sign_exact](ReturnOrbitSignGlobal.lean#L39)

Definition

```lean
def ro_sign_exact (Q D : X → X → Prop) (s : Bool) : Prop :=
  ∀ {x y u v}, D x u → D y v →
    if s then SameProbes Q x y u v else SameProbes Q x y v u
```

### [ro_sign_exclusive](ReturnOrbitSignGlobal.lean#L54)

Theorem

```lean
theorem ro_sign_exclusive (r : ReturnsAt K e f o)
    (ab : K a b x) (ba : K b a y) (ne : x ≠ y)
    (g : SameProbes (Links K) a b i j) (k : SameProbes (Links K) a b j i) : False
```

### [ro_sign_global](ReturnOrbitSignGlobal.lean#L72)

Theorem

```lean
theorem ro_sign_global (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (m : ro_sign_motion K L D) :
    (ro_sign_exact (Links K) D true ∨ ro_sign_exact (Links K) D false) ∧
    ¬(ro_sign_exact (Links K) D true ∧ ro_sign_exact (Links K) D false)
```

### [ro_sign_labels](ReturnOrbitSignGlobal.lean#L84)

Theorem

```lean
theorem ro_sign_labels (du : Partners K L e f o) (g : SameProbes (Links K) x y u v)
    (z : X) : (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)
```

### [ro_sign_square](ReturnOrbitSignGlobal.lean#L131)

Theorem

```lean
theorem ro_sign_square (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (m : ro_sign_motion K L D) (dx : Chain D D x u) (dy : Chain D D y v) (z : X) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)
```

### [ro_sign_tables](ReturnOrbitSignGlobal.lean#L91)

Theorem

```lean
theorem ro_sign_tables (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (full : ∀ x, ∃ u, D x u) :
    ro_sign_motion K L D ↔
    (∀ {x y u v}, D x u → D y v → ∀ z, (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)) ∨
    (∀ {x y u v}, D x u → D y v → ∀ z, (K x y z ↔ K v u z) ∧ (L x y z ↔ L v u z))
```

### [ro_sign_test](ReturnOrbitSignGlobal.lean#L60)

Theorem

```lean
theorem ro_sign_test (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (ab : K a b x) (ba : K b a y) (ne : x ≠ y) (di : D a i) (dj : D b j) :
    (ro_sign_exact (Links K) D true ↔ SameProbes (Links K) a b i j) ∧
    (ro_sign_exact (Links K) D false ↔ SameProbes (Links K) a b j i)
```

### [ro_sign_witness](ReturnOrbitSignGlobal.lean#L44)

Theorem

```lean
theorem ro_sign_witness (r : ReturnsAt K e f o) (prod : ∃ d, ordered_products r.spine d) :
    ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t
```

## ReturnOrbitSignScale

### [ro_sign_pairing](ReturnOrbitSignScale.lean#L38)

Theorem

```lean
theorem ro_sign_pairing (p : Spine Q e f o) {s : Bool} (h : ro_sign_exact Q D s)
    (dx : D x x') (dy : D y y')
    (l : Projective.pairing Q e x y a) (r : Projective.pairing Q e x' y' b) :
    if s then a=b else Adjoint Q e f a b
```

### [ro_sign_scale](ReturnOrbitSignScale.lean#L76)

Theorem

```lean
theorem ro_sign_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    {s : Bool} (h : ro_sign_exact Q D s) (dx : D x x') (dy : D y y')
    (sc : ProjectiveScale Q e a x y) (ad : if s then a=b else Adjoint Q e f a b) :
    ProjectiveScale Q e b x' y'
```

### [ro_sign_semilinear](ReturnOrbitSignScale.lean#L97)

Theorem

```lean
theorem ro_sign_semilinear (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (m : ro_sign_motion K L D) :
    (∀ {a x y u v}, D x u → D y v → ProjectiveScale (Links K) e a x y →
      ProjectiveScale (Links K) e a u v) ∨
    (∀ {a b x y u v}, D x u → D y v → ProjectiveScale (Links K) e a x y →
      Adjoint (Links K) e f a b → ProjectiveScale (Links K) e b u v)
```

### [ro_sign_solution](ReturnOrbitSignScale.lean#L125)

Theorem

```lean
theorem ro_sign_solution (d : cl_datum K) :
    ∃ L e f o, Partners K L e f o ∧ nx_return K L ∧
      ∀ D, ro_sign_motion K L D → ∃ s : Bool, ro_sign_exact (Links K) D s ∧
        (∀ t, ro_sign_exact (Links K) D t → t=s) ∧
        (∀ {x y z u v w}, D x u → D y v → D z w →
          IntrinsicSum (Links K) x y z → IntrinsicSum (Links K) u v w) ∧
        (∀ {x y u v a b}, D x u → D y v →
          Projective.pairing (Links K) e x y a → Projective.pairing (Links K) e u v b →
          if s then a=b else Adjoint (Links K) e f a b) ∧
        (∀ {x y u v a b}, D x u → D y v → ProjectiveScale (Links K) e a x y →
          (if s then a=b else Adjoint (Links K) e f a b) → ProjectiveScale (Links K) e b u v)
```

### [ro_sign_test_scale](ReturnOrbitSignScale.lean#L47)

Theorem

```lean
theorem ro_sign_test_scale (p : Spine Q e f o) (ab : Abelian Q e f)
    {s : Bool} (h : ro_sign_exact Q D s) (dx : D x x') (dy : D y y') (dw : D w w')
    (sc : ProjectiveScale Q e a x y) (ad : if s then a=b else Adjoint Q e f a b)
    (tc : ProjectiveScale Q e b x' u) : SameProbes Q y' w' u w'
```

### [ro_sign_test_zero](ReturnOrbitSignScale.lean#L65)

Theorem

```lean
theorem ro_sign_test_zero (p : Spine Q e f o) (sum : IntrinsicSum Q u d y)
    (h : SameProbes Q y w u w) : Projective.pairing Q e w d o
```

### [ro_sign_twice](ReturnOrbitSignScale.lean#L114)

Theorem

```lean
theorem ro_sign_twice (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (dx : Chain D D x u) (dy : Chain D D y v) : SameProbes (Links K) x y u v
```

## ReturnOrbitExample

### [ro_example](ReturnOrbitExample.lean#L36)

Theorem

```lean
theorem ro_example :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ Partners K L e f o ∧ ro_diagonal K e ∧ ro_law (Links K) ∧
      (∀ n, fold_record K n (ro_diagonal K e ↔ ro_law (Links K))) ∧
      (∀ x, A 0 x ↔ x=e) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ro_keep (Links K) (A n) (A (n+1))
```

## ReturnOrbitObstruction

### [ro_failure](ReturnOrbitObstruction.lean#L38)

Theorem

```lean
theorem ro_failure (r : ReturnsAt K e f o) (g : ordered_grows K e)
    (miss : ∀ w, ¬ Temperature.Response K e f x 3 2 w) :
    (∀ y d, K y y d → ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=d)) ∧
    ∃ d t M N, K x x d ∧ sc_pair (Links K) M N ∧ M e t ∧ M t d ∧
      ¬ ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t) ∧
      ∃ S, ro_blind (Links K) S ∧ S e ∧ S d ∧ ¬ S t
```

### [ro_rigid](ReturnOrbitObstruction.lean#L63)

Theorem

```lean
theorem ro_rigid {L : X → X → X → Prop} (du : Partners K L e f o)
    (g : ordered_grows K e) (m : ro_sign_motion K L D) :
    (ro_sign_exact (Links K) D true ∨ ro_sign_exact (Links K) D false) ∧
      ¬ (ro_sign_exact (Links K) D true ∧ ro_sign_exact (Links K) D false)
```

## ReturnOrbitEntry

### [ro_gap](ReturnOrbitEntry.lean#L38)

Theorem

```lean
theorem ro_gap :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      Partners K L e f o ∧ Expands K K ∧ History.Continues K e f o ∧ ordered_grows K e ∧
      (∃ d, ordered_products r.spine d) ∧
      (∀ D, ro_sign_motion K L D →
        (ro_sign_exact (Links K) D true ∨ ro_sign_exact (Links K) D false) ∧
        ¬ (ro_sign_exact (Links K) D true ∧ ro_sign_exact (Links K) D false)) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ x n, ∃ w, Temperature.Response K e f x (n+2) 1 w) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ ro_diagonal K e ∧ ¬ ro_law (Links K) ∧
      (∀ x d, K x x d → ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=d)) ∧
      ∃ d t M N, K e e d ∧ sc_pair (Links K) M N ∧ M e t ∧ M t d ∧
        ¬ ro_keep (Links K) (fun z => z=e) (fun z => z=e ∨ z=t) ∧
        ∃ S, ro_blind (Links K) S ∧ S e ∧ S d ∧ ¬ S t
```
