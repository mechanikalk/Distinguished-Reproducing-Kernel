# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [core-audit.json](core-audit.json).

## SymmetryCorePair

### [sc_basic](SymmetryCorePair.lean#L59)

Theorem

```lean
theorem sc_basic (m : rl_pair Q M N) : sc_pair Q M N
```

### [sc_line](SymmetryCorePair.lean#L81)

Theorem

```lean
theorem sc_line (s : Equivalent Q (Links K)) (m : LineMotion Q M) :
    LineMotion (Links K) M
```

### [sc_link](SymmetryCorePair.lean#L86)

Theorem

```lean
theorem sc_link (sym : ∀ x y, Q x y → Q y x) (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : sc_pair Q M N) : LinkedPair (sx_edges Q e o) M N
```

### [sc_origin](SymmetryCorePair.lean#L62)

Theorem

```lean
theorem sc_origin (m : sc_pair Q M N) (xu : M x u) :
    Origin Q x ↔ Origin Q u
```

### [sc_pair](SymmetryCorePair.lean#L36)

Definition

```lean
def sc_pair (Q M N : X → X → Prop) :=
  LineMotion Q M ∧ LineMotion Q N ∧
  ∀ {x y u v}, M x u → N y v → (Q x y ↔ Q u v)
```

### [sc_pair_of](SymmetryCorePair.lean#L92)

Theorem

```lean
theorem sc_pair_of (s : Equivalent Q (Links K)) (m : LinkedPair K M N) : sc_pair Q M N
```

### [sc_refl](SymmetryCorePair.lean#L54)

Theorem

```lean
theorem sc_refl (Q : X → X → Prop) : sc_pair Q Eq Eq
```

### [sc_repeat](SymmetryCorePair.lean#L49)

Definition

```lean
def sc_repeat (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧
    ∀ U V, sc_pair Q U V → ∀ b,
      U a b ↔ ∃ t u v, U e t ∧ M t u ∧ M u v ∧ SameRow Q v b
```

### [sc_row](SymmetryCorePair.lean#L76)

Theorem

```lean
theorem sc_row (m : sc_pair Q M N) (xy : M x y) (xz : M x z) : SameRow Q y z
```

### [sc_swap](SymmetryCorePair.lean#L72)

Theorem

```lean
theorem sc_swap (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) : sc_pair Q N M
```

### [sc_turn](SymmetryCorePair.lean#L42)

Definition

```lean
def sc_turn (Q D : X → X → Prop) :=
  (∀ x, ∃ y, D x y) ∧ (∀ y, ∃ x, D x y) ∧
    ∀ {x y u v}, D x u → D y v → ∀ M N, sc_pair Q M N →
      (ProbeHit Q M x y ↔ ProbeHit Q M u v)
```

## SymmetryCoreAxis

### [sc_axis](SymmetryCoreAxis.lean#L69)

Theorem

```lean
theorem sc_axis (sym : ∀ x y, Q x y → Q y x)
    (s : Equivalent Q (Links (sx_edges Q e o))) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (rep : sc_repeat Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [sc_coupled](SymmetryCoreAxis.lean#L38)

Theorem

```lean
theorem sc_coupled (s : Equivalent Q (Links K)) (m : sc_turn Q D) : Coupled K D
```

### [sc_fixed](SymmetryCoreAxis.lean#L54)

Theorem

```lean
theorem sc_fixed (p : Spine Q e f o) (m : sc_pair Q M N) : M o o
```

### [sc_parallel](SymmetryCoreAxis.lean#L48)

Theorem

```lean
theorem sc_parallel (p : Spine Q e f o) (m : sc_pair Q M N) :
    Generation.Parallel Q M
```

### [sc_probe](SymmetryCoreAxis.lean#L34)

Theorem

```lean
theorem sc_probe (s : Equivalent Q (Links K)) :
    ProbeHit Q M x y ↔ ProbeHit (Links K) M x y
```

### [sc_target](SymmetryCoreAxis.lean#L58)

Theorem

```lean
theorem sc_target (rep : sc_repeat Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N z, sc_pair Q M N ∧ M e z ∧ M z a) ∧ ∀ b, SameRow Q a b → b=a
```

### [sc_turn_of](SymmetryCoreAxis.lean#L42)

Theorem

```lean
theorem sc_turn_of (sym : ∀ x y, Q x y → Q y x) (s : Equivalent Q (Links (sx_edges Q e o)))
    (m : ProbeSymmetry Q D) : sc_turn Q D
```

## SymmetryCoreProducts

### [sc_abelian](SymmetryCoreProducts.lean#L61)

Theorem

```lean
theorem sc_abelian (p : Spine Q e f o) (rep : sc_repeat Q e o) : Abelian Q e f
```

### [sc_double](SymmetryCoreProducts.lean#L34)

Theorem

```lean
theorem sc_double (m : sc_pair Q M N) : sc_pair Q (Chain M M) (Chain N N)
```

### [sc_product](SymmetryCoreProducts.lean#L47)

Theorem

```lean
theorem sc_product (p : Spine Q e f o) (m : sc_pair Q M N) (ea : M e a)
    (rx : Radial Q e x) (xu : M x u) : Times Q e f a x u
```

### [sc_repeat_of](SymmetryCoreProducts.lean#L82)

Theorem

```lean
theorem sc_repeat_of (st : Start Q e f o) (rep : rl_round Q e o) : sc_repeat Q e o
```

### [sc_squares](SymmetryCoreProducts.lean#L52)

Theorem

```lean
theorem sc_squares (p : Spine Q e f o) (rep : sc_repeat Q e o) (a : X)
    (ra : Radial Q e a) : ∃ t, Times Q e f t t a
```

## SymmetryCoreReciprocity

### [sc_at](SymmetryCoreReciprocity.lean#L36)

Theorem

```lean
theorem sc_at (ho : Origin L o) (ax : AxisOrbit K e o)
    (nx : ¬ Origin L x) (a : Aligned L e x) : Partner K e x
```

### [sc_orbit](SymmetryCoreReciprocity.lean#L40)

Theorem

```lean
theorem sc_orbit (ho : Origin L o) (ax : AxisOrbit K e o) (rot : Orient K e)
    (nx : ¬ Origin L x) (ny : ¬ Origin L y) (a : Aligned L x y) : Partner K x y
```

### [sc_orient](SymmetryCoreReciprocity.lean#L73)

Theorem

```lean
theorem sc_orient (s : Equivalent Q (Links (sx_edges Q e o)))
    (rot : RawOrient (sx_edges Q e o) e) : Orient (sx_edges Q e o) e
```

### [sc_position](SymmetryCoreReciprocity.lean#L67)

Theorem

```lean
theorem sc_position (s : Equivalent Q (Links K))
    (turn : ∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) : RawOrient K e
```

### [sc_reverse](SymmetryCoreReciprocity.lean#L54)

Theorem

```lean
theorem sc_reverse (ho : Origin L o) (ax : AxisOrbit K e o) (rot : Orient K e)
    (ny : ¬ Origin L y) (h : sx_quiet L x y) : sx_quiet L y x
```

### [sc_transfer](SymmetryCoreReciprocity.lean#L63)

Theorem

```lean
theorem sc_transfer (s : Equivalent Q (Links K)) : sx_quiet Q x y ↔ sx_quiet (Links K) x y
```

## SymmetryCoreShift

### [sc_live](SymmetryCoreShift.lean#L57)

Theorem

```lean
theorem sc_live (sym : ∀ x y, Q x y → Q y x) (sh : sc_shift Q e o) :
    ¬ Origin Q e
```

### [sc_shift](SymmetryCoreShift.lean#L37)

Definition

```lean
def sc_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    ∀ x, ∃ T y, Generation.Parallel Q T ∧ T o x ∧ T e y ∧ M x y
```

### [sc_shift_of](SymmetryCoreShift.lean#L47)

Theorem

```lean
theorem sc_shift_of (st : Start Q e f o) : sc_shift Q e o
```

### [sc_step](SymmetryCoreShift.lean#L62)

Theorem

```lean
theorem sc_step (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (sh : sc_shift Q e o) (rot : RawOrient (sx_edges Q e o) e)
    (ax : AxisOrbit (sx_edges Q e o) e o) : sx_step Q e o
```

### [sc_translate](SymmetryCoreShift.lean#L41)

Theorem

```lean
theorem sc_translate (p : Spine Q e f o) (a : X) :
    Generation.Parallel Q (IntrinsicSum Q a)
```

## SymmetryCoreChart

### [sc_local](SymmetryCoreChart.lean#L34)

Theorem

```lean
theorem sc_local (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (step : sx_step Q e o) (r : sx_return Q e) (s : Equivalent Q (Links K))
    (ax : AxisOrbit K e o) (rot : Orient K e) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (xy : sx_quiet Q x y) (yz : sx_quiet Q y z) : Aligned Q x z
```

### [sc_reach](SymmetryCoreChart.lean#L57)

Theorem

```lean
theorem sc_reach (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (step : sx_step Q e o) (r : sx_return Q e) (s : Equivalent Q (Links K))
    (ax : AxisOrbit K e o) (rot : Orient K e)
    (resolve : ∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f) : sx_reach Q e f
```

### [sc_spine](SymmetryCoreChart.lean#L65)

Theorem

```lean
theorem sc_spine (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (thin : Thin Q)
    (s : Equivalent Q (Links (sx_edges Q e o)))
    (ax : AxisOrbit (sx_edges Q e o) e o) (rot : RawOrient (sx_edges Q e o) e)
    (sl : Slide Q f M) (oe : M o e) (ao : M a o) (ae : Q a e) (reach : sx_reach Q e f) :
    ∃ i, Spine Q e i o ∧ Anchor Q e
```

## SymmetryCoreBase

### [sc_base](SymmetryCoreBase.lean#L46)

Definition

```lean
def sc_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)
```

### [sc_base_of](SymmetryCoreBase.lean#L51)

Theorem

```lean
theorem sc_base_of (st : Start Q e f o) : sc_base Q e o
```

### [sc_build](SymmetryCoreBase.lean#L59)

Theorem

```lean
theorem sc_build (g : sc_base Q e o) (r : sx_return Q e) (rep : sc_repeat Q e o) :
    ∃ f, Start Q e f o ∧ rl_round Q e o
```

### [sc_round](SymmetryCoreBase.lean#L34)

Theorem

```lean
theorem sc_round (st : Start Q e f o) (rep : sc_repeat Q e o) : rl_round Q e o
```

### [sc_short](SymmetryCoreBase.lean#L76)

Theorem

```lean
theorem sc_short :
    sc_base Q e o ∧ sx_return Q e ∧ sc_repeat Q e o ↔ ∃ f, Start Q e f o ∧ rl_round Q e o
```

## SymmetryCoreRun

### [sc_cycle](SymmetryCoreRun.lean#L50)

Definition

```lean
def sc_cycle (Q : (X → X → Prop)) (e o : X) :=
  ∃ S W, sc_run Q e S W ∧ S e ∧ (∀ x, S x → Aligned Q e x) ∧ sc_read Q e o W
```

### [sc_join](SymmetryCoreRun.lean#L56)

Theorem

```lean
theorem sc_join {U V : (X → X → Prop)} (m : sc_pair Q M N) (n : sc_pair Q U V) :
    sc_pair Q (Chain M U) (Chain N V)
```

### [sc_layer](SymmetryCoreRun.lean#L53)

Theorem

```lean
theorem sc_layer (run : sc_run Q e S W) : sx_layer Q e S
```

### [sc_pair_run](SymmetryCoreRun.lean#L72)

Theorem

```lean
theorem sc_pair_run (run : sc_run Q e S W) (m : sc_pair Q M N) :
    sc_pair Q (W M) (W N)
```

### [sc_read](SymmetryCoreRun.lean#L45)

Definition

```lean
def sc_read (Q : (X → X → Prop)) (e o : X) (W : (X → X → Prop) → (X → X → Prop)) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧
    ∀ U V, sc_pair Q U V → ∀ b,
      U a b ↔ ∃ t v, U e t ∧ W M t v ∧ SameRow Q v b
```

### [sc_run](SymmetryCoreRun.lean#L39)

Definition

```lean
def sc_run (Q : (X → X → Prop)) (e : X) (S : X → Prop) (W : (X → X → Prop) → (X → X → Prop)) :=
  ∀ P : (X → Prop) → ((X → X → Prop) → (X → X → Prop)) → Prop, P (sx_quiet Q e) (fun M => M) →
    (∀ A B, P A B → P (sx_next Q A) (fun M => Chain (B M) M)) → P S W
```

### [sc_run_axis](SymmetryCoreRun.lean#L78)

Theorem

```lean
theorem sc_run_axis (sym : ∀ x y, Q x y → Q y x)
    (s : Equivalent Q (Links (sx_edges Q e o))) (zero : Origin Q o) (ne : ¬ Origin Q e)
    (run : sc_run Q e S W) (read : sc_read Q e o W) : AxisOrbit (sx_edges Q e o) e o
```

## SymmetryCoreHalve

### [sc_collapse](SymmetryCoreHalve.lean#L89)

Theorem

```lean
theorem sc_collapse (g : sc_base Q e o) (c : sc_cycle Q e o) :
    sx_return Q e ∧ sc_repeat Q e o
```

### [sc_extend](SymmetryCoreHalve.lean#L42)

Theorem

```lean
theorem sc_extend {T : X → X → Prop} (m : sc_pair Q M N) (sq : sc_factor Q M T) :
    sc_factor Q M (Chain (Chain T M) M)
```

### [sc_factor](SymmetryCoreHalve.lean#L38)

Definition

```lean
def sc_factor (Q M T : X → X → Prop) :=
  ∃ H J, sc_pair Q H J ∧ (∀ x y, Chain H M x y ↔ Chain M H x y) ∧
    ∀ x y, T x y ↔ Chain H H x y
```

### [sc_halve](SymmetryCoreHalve.lean#L66)

Theorem

```lean
theorem sc_halve (run : sc_run Q e S W) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (fe : sx_quiet Q f e) (off : ¬ S f) (m : sc_pair Q M N) :
    sc_factor Q M (W M)
```

### [sc_shorten](SymmetryCoreHalve.lean#L77)

Theorem

```lean
theorem sc_shorten (g : sc_base Q e o) (run : sc_run Q e S W) (atE : S e)
    (ret : ∀ x, S x → Aligned Q e x) (read : sc_read Q e o W) :
    ∀ M N, sc_pair Q M N → sc_factor Q M (W M)
```

## SymmetryCoreRecover

### [sc_cycle_of](SymmetryCoreRecover.lean#L48)

Theorem

```lean
theorem sc_cycle_of (st : Start Q e f o) (rep : rl_round Q e o) : sc_cycle Q e o
```

### [sc_datum](SymmetryCoreRecover.lean#L63)

Definition

```lean
def sc_datum (Q : X → X → Prop) :=
  ∃ e o, sc_base Q e o ∧ sc_cycle Q e o
```

### [sc_iff](SymmetryCoreRecover.lean#L75)

Theorem

```lean
theorem sc_iff :
    sc_datum Q ↔ ∃ A : X → X → X → Prop, Equivalent Q (Links A) ∧ cl_datum A
```

### [sc_joint](SymmetryCoreRecover.lean#L87)

Theorem

```lean
theorem sc_joint (st : Start Q e f o) :
    let A := Dual Q e true
    let r := (sx_dual st).1
    sc_cycle Q e o ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A e f x (n+n+1) (m+m) w
```

### [sc_marked](SymmetryCoreRecover.lean#L79)

Theorem

```lean
theorem sc_marked (st : Start Q e f o) :
    sc_cycle Q e o ↔ rl_round Q e o
```

### [sc_previous](SymmetryCoreRecover.lean#L66)

Theorem

```lean
theorem sc_previous : sc_datum Q ↔ sx_datum Q
```

### [sc_recover](SymmetryCoreRecover.lean#L55)

Theorem

```lean
theorem sc_recover :
    sc_base Q e o ∧ sc_cycle Q e o ↔ ∃ f, Start Q e f o ∧ rl_round Q e o
```

### [sc_square](SymmetryCoreRecover.lean#L38)

Theorem

```lean
theorem sc_square (rep : sc_repeat Q e o) :
    sc_read Q e o (fun M => Chain M M)
```

### [sc_twice](SymmetryCoreRecover.lean#L34)

Theorem

```lean
theorem sc_twice (Q : X → X → Prop) (e : X) :
    sc_run Q e (sx_next Q (sx_quiet Q e)) (fun M => Chain M M)
```

## SymmetryCoreSeparate

### [sc_first](SymmetryCoreSeparate.lean#L34)

Theorem

```lean
theorem sc_first (Q : X → X → Prop) (e : X) :
    sc_run Q e (sx_quiet Q e) (fun M => M) := fun _ first _ => first

theorem sc_single {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (r : sc_read Q e o W) : sc_read Q e o (fun M => M)
```

### [sc_first_abelian](SymmetryCoreSeparate.lean#L65)

Theorem

```lean
theorem sc_first_abelian (p : Spine Q e f o) (r : sc_read Q e o (fun M => M)) :
    Abelian Q e f
```

### [sc_first_of](SymmetryCoreSeparate.lean#L42)

Theorem

```lean
theorem sc_first_of (st : Start Q e f o) : sc_read Q e o (fun M => M)
```

### [sc_plain](SymmetryCoreSeparate.lean#L93)

Theorem

```lean
theorem sc_plain :
    sc_base Q e o ∧ sc_separate Q e o ↔ ∃ i, Start Q e i o
```

### [sc_separate](SymmetryCoreSeparate.lean#L90)

Definition

```lean
def sc_separate (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∃ S W, sc_run Q e S W ∧ sc_read Q e o W
```

### [sc_single](SymmetryCoreSeparate.lean#L37)

Theorem

```lean
theorem sc_single {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (r : sc_read Q e o W) : sc_read Q e o (fun M => M)
```

## SymmetryCoreThin

### [sc_thin_aligned](SymmetryCoreThin.lean#L85)

Theorem

```lean
theorem sc_thin_aligned (x' y' : Option X) :
    Aligned R x' y' ↔ Aligned Q (πf x') (πf y')
```

### [sc_thin_copy](SymmetryCoreThin.lean#L255)

Theorem

```lean
theorem sc_thin_copy (s : Start Q e f o) (rep : rl_round Q e o) :
    (∀ x y, R x y → R y x) ∧ Origin R (some o) ∧ (∀ x, Origin R x → x=some o) ∧
    sx_step R (some e) (some o) ∧
    (∀ x, ∃ y D, ProbeSymmetry R D ∧ D x y ∧ Aligned R (some e) y) ∧
    (∀ x, (∃ t, Radial R (some e) t ∧ R x t) ∨ sx_quiet R (some e) x) ∧
    sx_return R (some e) ∧ rl_round R (some e) (some o) ∧ ¬ Thin R
```

### [sc_thin_counterexample](SymmetryCoreThin.lean#L273)

Theorem

```lean
theorem sc_thin_counterexample :
    ∃ (Y : Type) (P : Y → Y → Prop) (e o : Y),
      (∀ x y, P x y → P y x) ∧ Origin P o ∧ (∀ x, Origin P x → x=o) ∧
      sx_step P e o ∧
      (∀ x, ∃ y D, ProbeSymmetry P D ∧ D x y ∧ Aligned P e y) ∧
      (∀ x, (∃ t, Radial P e t ∧ P x t) ∨ sx_quiet P e x) ∧
      sx_return P e ∧ rl_round P e o ∧ ¬ Thin P
```

### [sc_thin_down](SymmetryCoreThin.lean#L39)

Definition

```lean
def sc_thin_down (f : X) (D : Option X → Option X → Prop) (x y : X) :=
  ∃ a b, sc_thin_name f a=x ∧ sc_thin_name f b=y ∧ D a b
```

### [sc_thin_down_hit](SymmetryCoreThin.lean#L114)

Theorem

```lean
theorem sc_thin_down_hit (sy : ∀ x y, Q x y → Q y x) (p : Dilation R D')
    (x' y' : Option X) :
    ProbeHit R D' x' y' ↔ ProbeHit Q (sc_thin_down f D') (πf x') (πf y')
```

### [sc_thin_down_line](SymmetryCoreThin.lean#L171)

Theorem

```lean
theorem sc_thin_down_line (p : LineMotion R M') : LineMotion Q (sc_thin_down f M')
```

### [sc_thin_down_pair](SymmetryCoreThin.lean#L190)

Theorem

```lean
theorem sc_thin_down_pair (sy : ∀ x y, Q x y → Q y x) (p : rl_pair R M' N') :
    rl_pair Q (sc_thin_down f M') (sc_thin_down f N')
```

### [sc_thin_down_probe](SymmetryCoreThin.lean#L103)

Theorem

```lean
theorem sc_thin_down_probe (p : Dilation R D') : Dilation Q (sc_thin_down f D')
```

### [sc_thin_fails](SymmetryCoreThin.lean#L47)

Theorem

```lean
theorem sc_thin_fails : ¬ Thin R
```

### [sc_thin_name](SymmetryCoreThin.lean#L34)

Definition

```lean
def sc_thin_name (f : X) (x : Option X) : X := x.getD f
```

### [sc_thin_origin](SymmetryCoreThin.lean#L54)

Theorem

```lean
theorem sc_thin_origin (x' : Option X) : Origin R x' ↔ Origin Q (πf x')
```

### [sc_thin_probes](SymmetryCoreThin.lean#L129)

Theorem

```lean
theorem sc_thin_probes (sy : ∀ x y, Q x y → Q y x) (x' y' u' v' : Option X) :
    SameProbes R x' y' u' v' ↔ SameProbes Q (πf x') (πf y') (πf u') (πf v')
```

### [sc_thin_pull](SymmetryCoreThin.lean#L36)

Definition

```lean
def sc_thin_pull (f : X) (Q : X → X → Prop) (x y : Option X) :=
  Q (sc_thin_name f x) (sc_thin_name f y)
```

### [sc_thin_quiet](SymmetryCoreThin.lean#L77)

Theorem

```lean
theorem sc_thin_quiet (x' y' : Option X) :
    sx_quiet R x' y' ↔ sx_quiet Q (πf x') (πf y')
```

### [sc_thin_radial](SymmetryCoreThin.lean#L61)

Theorem

```lean
theorem sc_thin_radial (r : Radial R x' y') : Radial Q (πf x') (πf y')
```

### [sc_thin_ray](SymmetryCoreThin.lean#L64)

Theorem

```lean
theorem sc_thin_ray (r : Radial Q (πf x') y) : ∃ b', πf b'=y ∧ Radial R x' b'
```

### [sc_thin_return](SymmetryCoreThin.lean#L233)

Theorem

```lean
theorem sc_thin_return (s : Start Q e f o) : sx_return R (some e)
```

### [sc_thin_round](SymmetryCoreThin.lean#L197)

Theorem

```lean
theorem sc_thin_round (s : Start Q e f o) (rep : rl_round Q e o) :
    rl_round R (some e) (some o)
```

### [sc_thin_row](SymmetryCoreThin.lean#L57)

Theorem

```lean
theorem sc_thin_row (x' y' : Option X) :
    SameRow R x' y' ↔ SameRow Q (πf x') (πf y')
```

### [sc_thin_same](SymmetryCoreThin.lean#L69)

Theorem

```lean
theorem sc_thin_same (k' x' y' : Option X) :
    Same R k' x' y' ↔ Same Q (πf k') (πf x') (πf y')
```

### [sc_thin_unique](SymmetryCoreThin.lean#L94)

Theorem

```lean
theorem sc_thin_unique (s : Start Q e f o) (ra : Radial Q e (πf x')) :
    x'=some (πf x')
```

### [sc_thin_up_line](SymmetryCoreThin.lean#L166)

Theorem

```lean
theorem sc_thin_up_line (p : LineMotion Q M) : LineMotion R (sc_thin_pull f M)
```

### [sc_thin_up_motion](SymmetryCoreThin.lean#L228)

Theorem

```lean
theorem sc_thin_up_motion (sy : ∀ x y, Q x y → Q y x) (p : ProbeSymmetry Q D) :
    ProbeSymmetry R (sc_thin_pull f D)
```

### [sc_thin_up_onto](SymmetryCoreThin.lean#L161)

Theorem

```lean
theorem sc_thin_up_onto (p : ∀ y, ∃ x, M x y) (y : Option X) :
    ∃ x, sc_thin_pull f M x y
```

### [sc_thin_up_pair](SymmetryCoreThin.lean#L183)

Theorem

```lean
theorem sc_thin_up_pair (sy : ∀ x y, Q x y → Q y x) (p : rl_pair Q M N) :
    rl_pair R (sc_thin_pull f M) (sc_thin_pull f N)
```

### [sc_thin_up_step](SymmetryCoreThin.lean#L217)

Theorem

```lean
theorem sc_thin_up_step (h : sx_step Q e o) : sx_step R (some e) (some o)
```

### [sc_thin_up_total](SymmetryCoreThin.lean#L156)

Theorem

```lean
theorem sc_thin_up_total (p : ∀ x, ∃ y, M x y) (x : Option X) :
    ∃ y, sc_thin_pull f M x y
```

### [sc_thin_zero](SymmetryCoreThin.lean#L247)

Theorem

```lean
theorem sc_thin_zero (s : Start Q e f o) (h : Origin R x') : x'=some o
```

## SymmetryCoreCopy

### [sc_copy_all](SymmetryCoreCopy.lean#L85)

Theorem

```lean
theorem sc_copy_all (s : Start Q e f o) (rep : rl_round Q e o) :
    (∀ x y, R x y → R y x) ∧ Origin R (some o) ∧ (∀ x, Origin R x → x=some o) ∧
    sx_step R (some e) (some o) ∧
    (∀ x, ∃ y D, sc_turn R D ∧ D x y ∧ Aligned R (some e) y) ∧
    (∀ x, (∃ t, Radial R (some e) t ∧ R x t) ∨ sx_quiet R (some e) x) ∧
    sx_return R (some e) ∧ sc_repeat R (some e) (some o) ∧ ¬ Thin R
```

### [sc_copy_down](SymmetryCoreCopy.lean#L43)

Theorem

```lean
theorem sc_copy_down (p : sc_pair R M' N') :
    sc_pair Q (sc_thin_down f M') (sc_thin_down f N')
```

### [sc_copy_exact](SymmetryCoreCopy.lean#L51)

Theorem

```lean
theorem sc_copy_exact (s : Start Q e f o) (p : sc_pair R M' N')
    (ra : Radial Q e (πf a')) :
    sc_thin_down f M' (πf a') (πf b') ↔ M' a' b'
```

### [sc_copy_failure](SymmetryCoreCopy.lean#L99)

Theorem

```lean
theorem sc_copy_failure :
    ∃ (Y : Type) (P : Y → Y → Prop) (e o : Y),
      (∀ x y, P x y → P y x) ∧ Origin P o ∧ (∀ x, Origin P x → x=o) ∧
      sx_step P e o ∧
      (∀ x, ∃ y D, sc_turn P D ∧ D x y ∧ Aligned P e y) ∧
      (∀ x, (∃ t, Radial P e t ∧ P x t) ∨ sx_quiet P e x) ∧
      sx_return P e ∧ sc_repeat P e o ∧ ¬ Thin P
```

### [sc_copy_repeat](SymmetryCoreCopy.lean#L67)

Theorem

```lean
theorem sc_copy_repeat (s : Start Q e f o) (rep : sc_repeat Q e o) :
    sc_repeat R (some e) (some o)
```

### [sc_copy_up](SymmetryCoreCopy.lean#L39)

Theorem

```lean
theorem sc_copy_up (p : sc_pair Q M N) :
    sc_pair R (sc_thin_pull f M) (sc_thin_pull f N)
```

## SymmetryCoreDuplicate

### [sc_copy_cycle](SymmetryCoreDuplicate.lean#L52)

Theorem

```lean
theorem sc_copy_cycle (s : Start Q e f o) (rep : rl_round Q e o) :
    sc_cycle R (some e) (some o)
```

### [sc_copy_parallel](SymmetryCoreDuplicate.lean#L38)

Theorem

```lean
theorem sc_copy_parallel (p : Generation.Parallel Q M) :
    Generation.Parallel R (sc_thin_pull f M)
```

### [sc_copy_shift](SymmetryCoreDuplicate.lean#L45)

Theorem

```lean
theorem sc_copy_shift (h : sc_shift Q e o) : sc_shift R (some e) (some o)
```

### [sc_duplicate](SymmetryCoreDuplicate.lean#L71)

Theorem

```lean
theorem sc_duplicate :
    ∃ (Y : Type) (P : Y → Y → Prop) (e o : Y),
      (∀ x y, P x y → P y x) ∧ Origin P o ∧ (∀ x, Origin P x → x=o) ∧
      sc_shift P e o ∧
      (∀ x, ∃ y D, sc_turn P D ∧ D x y ∧ Aligned P e y) ∧
      (∀ x, (∃ t, Radial P e t ∧ P x t) ∨ sx_quiet P e x) ∧
      sc_cycle P e o ∧ ¬ Thin P ∧ ¬ sc_datum P
```

## SymmetryCoreExamples

### [sc_real](SymmetryCoreExamples.lean#L37)

Theorem

```lean
theorem sc_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    let p := r.spine
    let P := joint_positive p
    let N := joint_negative p
    let B := ordered_boost p
    let C := ordered_compact p
    sc_base (Links K) e o ∧ sc_separate (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sc_datum (Links K) ∧
    (∀ v x y, polar_code_eq (P (B v x) y) (P x (B v y)) ∧
      polar_code_eq (P (C v x) y) (polar_code_neg p (P x (C v y))) ∧
      polar_code_eq (N (B v x) y) (polar_code_neg p (N x (B v y))) ∧
      polar_code_eq (N (C v x) y) (N x (C v y))) ∧
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
    (¬ ∃ d, ordered_products p d) ∧ ¬ ∃ a, ordered_phase p a
```

### [sc_skew](SymmetryCoreExamples.lean#L59)

Theorem

```lean
theorem sc_skew :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
    sc_base (Links K) e o ∧ sc_separate (Links K) e o ∧
    (∀ x z, ¬ Origin (Links K) x →
      (sx_next (Links K) (sx_quiet (Links K) x) z ↔ Aligned (Links K) x z)) ∧
    ¬ sc_datum (Links K) ∧
    (∃ d, ordered_products r.spine d) ∧
    (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
    ∀ (n m : Nat) (w : X), ¬ Temperature.Response K e f e (n+n+1) (m+m) w
```

## SymmetryCoreSymmetry

### [sc_compare](SymmetryCoreSymmetry.lean#L37)

Theorem

```lean
theorem sc_compare (st : Start Q e f o) (m : sc_pair Q M N)
    (xu : M x u) (yv : N y v) {T U : X → X → Prop} (t : sc_pair Q T U) :
    ProbeHit Q T x y ↔ ProbeHit Q T u v
```

### [sc_compare_all](SymmetryCoreSymmetry.lean#L59)

Theorem

```lean
theorem sc_compare_all (st : Start Q e f o) (m : sc_pair Q M N)
    (xu : M x u) (yv : N y v) : SameProbes Q x y u v
```

### [sc_pair_iff](SymmetryCoreSymmetry.lean#L67)

Theorem

```lean
theorem sc_pair_iff (st : Start Q e f o) :
    sc_pair Q M N ↔ rl_pair Q M N
```

### [sc_symmetries](SymmetryCoreSymmetry.lean#L76)

Theorem

```lean
theorem sc_symmetries (st : Start Q e f o) :
    let A := Dual Q e true
    (∀ D, sc_turn Q D ↔ Transport A D) ∧
    ∀ M N, sc_pair Q M N ↔ LinkedPair A M N
```

## SymmetryCoreOperators

### [sc_adjoints](SymmetryCoreOperators.lean#L37)

Theorem

```lean
theorem sc_adjoints (st : Start Q e f o) :
    let A := Dual Q e true
    let p := (sx_dual st).1.spine
    let R := polar_code_carrier (Links A) e
    let V := R × R × R
    sc_cycle Q e o ↔
      (∃ D T : V → V → Prop, (∀ x, ∃ y, D x y) ∧ (∀ x, ∃ y, T x y) ∧
        joint_tests p false D ∧ joint_tests p true T ∧ joint_trace p D T) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A e f x (n+n+1) (m+m) w
```

### [sc_admissible](SymmetryCoreOperators.lean#L78)

Theorem

```lean
theorem sc_admissible :
    sc_base Q e o ∧ sc_cycle Q e o ↔ ∃ f, br_law Q e f o ∧ rl_round Q e o
```

### [sc_rotate](SymmetryCoreOperators.lean#L54)

Theorem

```lean
theorem sc_rotate (st : Start Q e f o) (c : sc_cycle Q e o) :
    let p := (sx_dual st).1.spine
    let P := joint_positive p
    let N := joint_negative p
    ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
      (∀ v x, ordered_eq3 (ordered_compact p (ordered_scale p i v) x)
        (ordered_act p i (ordered_boost p v x))) ∧
      (∀ x y, polar_code_eq (P (ordered_act p i x) y) (polar_code_neg p (P x (ordered_act p i y))) ∧
        polar_code_eq (N (ordered_act p i x) y) (polar_code_neg p (N x (ordered_act p i y)))) ∧
      ∀ v x y,
        let B := ordered_boost p v
        let C := ordered_compact p v
        polar_code_eq (P (B x) y) (P x (B y)) ∧
        polar_code_eq (N (B x) y) (polar_code_neg p (N x (B y))) ∧
        polar_code_eq (P (C x) y) (polar_code_neg p (P x (C y))) ∧
        polar_code_eq (N (C x) y) (N x (C y))
```

### [sc_units](SymmetryCoreOperators.lean#L89)

Theorem

```lean
theorem sc_units (g : sc_base Q e o) (c : sc_cycle Q e o) (a b : X) :
    sc_base Q a b ∧ sc_cycle Q a b ↔
      b=o ∧ DistinctAxis Q a ∧ ∃ D, sc_turn Q D ∧ D e a
```

## SymmetryCoreRecord

### [sc_record](SymmetryCoreRecord.lean#L58)

Theorem

```lean
theorem sc_record (n : Nat) :
    cl_datum K ↔ ∃ e o,
      let Q := Links K
      let R := fold_record K n
      R (sc_base Q e o) ∧ R (sc_cycle Q e o) ∧ R (Agree K (Dual Q e true)) ∧
      R (sc_base Q e o ∧ sc_cycle Q e o ↔ ∃ f, Start Q e f o ∧ rl_round Q e o) ∧
      R (sc_datum Q) ∧ R (cl_datum K) ∧
      R (cl_datum K ↔ ∃ a b, sc_base Q a b ∧ sc_cycle Q a b ∧ Agree K (Dual Q a true)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P)
```

### [sc_table](SymmetryCoreRecord.lean#L36)

Theorem

```lean
theorem sc_table :
    cl_datum K ↔ ∃ e o, sc_base (Links K) e o ∧ sc_cycle (Links K) e o ∧
      Agree K (Dual (Links K) e true)
```

## SymmetryCoreEntry

### [sc_exists](SymmetryCoreEntry.lean#L59)

Theorem

```lean
theorem sc_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let A := Dual Q e true
      sc_base Q e o ∧ sc_cycle Q e o ∧ Equivalent Q (Links A) ∧ cl_datum A ∧
      (∀ D, sc_turn Q D ↔ Transport A D) ∧ (∀ M N, sc_pair Q M N ↔ LinkedPair A M N) ∧
      (∀ n : Nat, fold_record A n (sc_datum Q)) ∧
      ∃ a, a≠e ∧ sc_base Q a o ∧ sc_cycle Q a o ∧ ¬ Agree A (Dual Q a true)
```

### [sc_outcome](SymmetryCoreEntry.lean#L37)

Theorem

```lean
theorem sc_outcome (g : sc_base Q e o) (c : sc_cycle Q e o) :
    let A := Dual Q e true
    ∃ f, Start Q e f o ∧ Equivalent Q (Links A) ∧ cl_datum A ∧
      sc_read Q e o (fun M => Chain M M) ∧
      (∀ x y, ¬ Origin Q x → (sx_quiet Q x y ↔ Projective.pairing Q e x y o)) ∧
      (∀ x y, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) y ↔ Aligned Q x y)) ∧
      Agree (ReadQ A) (Projective.quadrance Q e true) ∧
      Agree (ReadS A) (Projective.spread Q e true) ∧
      (∀ n : Nat, fold_record A n (sc_datum Q)) ∧
      ∃ r : ReturnsAt A e f o,
        (∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
          Temperature.Response A e f x (n+n+1) (m+m) w) ∧
        ∃ i, ordered_phase r.spine i ∧ ordered_products r.spine (ordered_scale r.spine i)
```
