# New statements and definitions

The statements use the notation of the source modules. The proof links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [ext-audit.json](ext-audit.json).

## ReturnExtPositive

### [ex_positive_fixed](ReturnExtPositive.lean#L69)

Theorem

```lean
theorem ex_positive_fixed (r : ReturnsAt K e f o)
    (sb : SquareValue (Links K) e f b) (sc : SquareValue (Links K) e f c)
    (ud : UnitFactor (Links K) e f d) (uu : UnitFactor (Links K) e f u)
    (bd : Times (Links K) e f b d a) (cu : Times (Links K) e f c u a) : b=c
```

### [ex_positive_norm](ReturnExtPositive.lean#L53)

Theorem

```lean
theorem ex_positive_norm (r : ReturnsAt K e f o)
    (fix : Adjoint (Links K) e f b b) (ud : UnitFactor (Links K) e f d)
    (bd : Times (Links K) e f b d a)
    (ax : Adjoint (Links K) e f a x) (ay : Times (Links K) e f a x y) :
    Times (Links K) e f b b y
```

### [ex_positive_unique](ReturnExtPositive.lean#L36)

Theorem

```lean
theorem ex_positive_unique (r : ReturnsAt K e f o)
    (sa : SquareValue (Links K) e f a) (sb : SquareValue (Links K) e f b)
    (aa : Times (Links K) e f a a x) (bb : Times (Links K) e f b b x) : a=b
```

### [ex_positive_unit](ReturnExtPositive.lean#L42)

Theorem

```lean
theorem ex_positive_unit (r : ReturnsAt K e f o)
    (pos : SquareValue (Links K) e f a) (unit : UnitFactor (Links K) e f a) : a=e
```

## ReturnExtBase

### [ex_base](ReturnExtBase.lean#L36)

Theorem

```lean
theorem ex_base :
    sc_base Q e o ∧ sx_return Q e ∧ sc_read Q e o (fun M => M) ↔ ∃ f, Start Q e f o
```

### [ex_push](ReturnExtBase.lean#L46)

Theorem

```lean
theorem ex_push (st : Start Q e f o) (m : sc_pair Q M N) (ea : M e a) :
    ∀ U V, sc_pair Q U V → ∀ b, U a b ↔ ∃ t v, U e t ∧ M t v ∧ SameRow Q v b
```

## ReturnExtFirst

### [ex_distinct](ReturnExtFirst.lean#L39)

Theorem

```lean
theorem ex_distinct (g : ir_base Q e o) (h : sc_read Q e o (fun M => M)) :
    DistinctAxis Q e
```

### [ex_read_map](ReturnExtFirst.lean#L58)

Theorem

```lean
theorem ex_read_map (p : DistinctAxis Q e) (s : DistinctAxis R E)
    (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (h : sc_read Q e o (fun M => M)) : sc_read R E O (fun M => M)
```

### [ex_return_map](ReturnExtFirst.lean#L87)

Theorem

```lean
theorem ex_return_map (d : Bridge Q R G) (de : G e E) (r : sx_return Q e) :
    sx_return R E
```

## ReturnExtNames

### [ex_coordinates](ReturnExtNames.lean#L36)

Theorem

```lean
theorem ex_coordinates (g : ir_base Q e o) (r : sx_return Q e)
    (read : sc_read Q e o (fun M => M)) :
    ∃ D, sc_turn Q D ∧ (∀ x, ∃ p, ir_coord Q D e x p) ∧
      ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q)
```

### [ex_names](ReturnExtNames.lean#L78)

Theorem

```lean
theorem ex_names (g : ir_base Q e o) (r : sx_return Q e) (h : sc_read Q e o (fun M => M)) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ DistinctAxis Q e ∧
      G e E ∧ G o O ∧ Start R E F O
```

## ReturnExtMeet

### [ex_forget](ReturnExtMeet.lean#L64)

Theorem

```lean
theorem ex_forget (h : ex_twice Q) : ex_once Q
```

### [ex_local](ReturnExtMeet.lean#L58)

Theorem

```lean
theorem ex_local (h : ex_whole Q H) : ex_meet Q H
```

### [ex_meet](ReturnExtMeet.lean#L40)

Definition

```lean
def ex_meet (Q : X → X → Prop) (H : (X → X → Prop) → Prop) :=
  ∀ M N, sc_pair Q M N → ∀ x y, M x y →
    ∃ U V D z b, sc_pair Q U V ∧ H D ∧ U x z ∧ V b z ∧ D b y
```

### [ex_once](ReturnExtMeet.lean#L45)

Definition

```lean
def ex_once (Q : X → X → Prop) := ex_meet Q (fun D => sc_pair Q D D)
```

### [ex_twice](ReturnExtMeet.lean#L48)

Definition

```lean
def ex_twice (Q : X → X → Prop) :=
  ex_meet Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C)
```

### [ex_whole](ReturnExtMeet.lean#L53)

Definition

```lean
def ex_whole (Q : X → X → Prop) (H : (X → X → Prop) → Prop) :=
  ∀ M N, sc_pair Q M N → ∃ U V D, sc_pair Q U V ∧ H D ∧
    (∀ x y, M x y → ∃ z b, U x z ∧ V b z ∧ D b y) ∧
    (∀ x y, N x y → ∃ z b, V x z ∧ U b z ∧ D b y)
```

## ReturnExtDivide

### [ex_divide](ReturnExtDivide.lean#L36)

Theorem

```lean
theorem ex_divide (r : ReturnsAt K e f o)
    (na : ¬ Origin (Links K) a) (ax : Adjoint (Links K) e f a x)
    (ay : Times (Links K) e f a x y)
    (sb : SquareValue (Links K) e f b) (bb : Times (Links K) e f b b y) :
    ¬ Origin (Links K) b ∧ ∃ d, UnitFactor (Links K) e f d ∧ Times (Links K) e f d b a
```

### [ex_polar](ReturnExtDivide.lean#L55)

Theorem

```lean
theorem ex_polar (r : ReturnsAt K e f o) (ra : Radial (Links K) e a)
    (na : ¬ Origin (Links K) a) (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) :
    ∃ b d, SquareValue (Links K) e f b ∧ ¬ Origin (Links K) b ∧
      UnitFactor (Links K) e f d ∧ Times (Links K) e f d b a
```

## ReturnExtRadius

### [ex_draw](ReturnExtRadius.lean#L50)

Theorem

```lean
theorem ex_draw (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b) :
    ∃ U V z, sc_pair (Links K) U V ∧ U e z ∧ V b z
```

### [ex_read](ReturnExtRadius.lean#L39)

Theorem

```lean
theorem ex_read (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (ez : U e z) (bz : V b z) :
    ∃ k, Adjoint (Links K) e f z k ∧ Times (Links K) e f z k b
```

### [ex_unit](ReturnExtRadius.lean#L65)

Theorem

```lean
theorem ex_unit (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (ez : U e z) (bz : V b z) (s : sc_pair (Links K) D D) (ba : D b a) :
    SquareValue (Links K) e f b ∧
      ∃ d, D e d ∧ UnitFactor (Links K) e f d ∧ Times (Links K) e f d b a
```

## ReturnExtSample

### [ex_pad](ReturnExtSample.lean#L66)

Theorem

```lean
theorem ex_pad (sym : ∀ x y, Q x y → Q y x) {C : X → X → Prop}
    (c : sc_pair Q C C) (h : D = Chain C C) :
    sc_pair Q D D ∧ ∃ E, (∃ F, sc_pair Q F F ∧ E = Chain F F) ∧
      ∀ x y z, D x y → SameRow Q y z → E x z
```

### [ex_pick](ReturnExtSample.lean#L44)

Theorem

```lean
theorem ex_pick (nx : ¬ Origin Q x) (h : ex_meet Q H) : ex_sample Q H
```

### [ex_rows](ReturnExtSample.lean#L50)

Theorem

```lean
theorem ex_rows (sym : ∀ x y, Q x y → Q y x) : sc_pair Q (SameRow Q) (SameRow Q)
```

### [ex_sample](ReturnExtSample.lean#L39)

Definition

```lean
def ex_sample (Q : X → X → Prop) (H : (X → X → Prop) → Prop) :=
  ∀ M N, sc_pair Q M N →
    ∃ x y U V D z b, ¬ Origin Q x ∧ M x y ∧
      sc_pair Q U V ∧ H D ∧ U x z ∧ V b z ∧ D b y
```

## ReturnExtSpread

### [ex_global](ReturnExtSpread.lean#L61)

Theorem

```lean
theorem ex_global (r : ReturnsAt K e f o)
    (pad : ∀ D, H D → sc_pair (Links K) D D ∧
      ∃ T, H T ∧ ∀ x y z, D x y → SameRow (Links K) y z → T x z) :
    ex_sample (Links K) H ↔ ex_whole (Links K) H
```

### [ex_global_one](ReturnExtSpread.lean#L72)

Theorem

```lean
theorem ex_global_one (r : ReturnsAt K e f o) :
    ex_sample (Links K) (fun D => sc_pair (Links K) D D) ↔
      ex_whole (Links K) (fun D => sc_pair (Links K) D D)
```

### [ex_global_two](ReturnExtSpread.lean#L79)

Theorem

```lean
theorem ex_global_two (r : ReturnsAt K e f o) :
    ex_sample (Links K) (fun D => ∃ C, sc_pair (Links K) C C ∧ D = Chain C C) ↔
      ex_whole (Links K) (fun D => ∃ C, sc_pair (Links K) C C ∧ D = Chain C C)
```

### [ex_spread](ReturnExtSpread.lean#L39)

Theorem

```lean
theorem ex_spread (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (nx : ¬ Origin (Links K) x) (xy : M x y) (u : sc_pair (Links K) U V)
    (d : sc_pair (Links K) D D) (xz : U x z) (bz : V b z) (by' : D b y)
    (pad : ∀ x y z, D x y → SameRow (Links K) y z → T x z) :
    (∀ x y, M x y → ∃ z b, U x z ∧ V b z ∧ T b y) ∧
    (∀ x y, N x y → ∃ z b, V x z ∧ U b z ∧ T b y)
```

## ReturnExtHeat

### [ex_heat](ReturnExtHeat.lean#L50)

Theorem

```lean
theorem ex_heat (r : ReturnsAt K e f o) (h : ex_once (Links K)) :
    ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [ex_lock](ReturnExtHeat.lean#L66)

Theorem

```lean
theorem ex_lock (r : ReturnsAt K e f o)
    (g : sc_pair (Links K) U V) (ez : U e z) (bz : V b z)
    (s : sc_pair (Links K) D D) (ba : D b a) (ua : UnitFactor (Links K) e f a) :
    b=e
```

### [ex_square](ReturnExtHeat.lean#L40)

Theorem

```lean
theorem ex_square (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (ez : U e z) (bz : V b z) (s : sc_pair (Links K) D D) (ba : D b a)
    (ax : Adjoint (Links K) e f a x) (ay : Times (Links K) e f a x y) :
    SquareValue (Links K) e f b ∧ Times (Links K) e f b b y
```

## ReturnExtConstruct

### [ex_from_heat](ReturnExtConstruct.lean#L55)

Theorem

```lean
theorem ex_from_heat (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) :
    ex_whole (Links K) (fun D => sc_pair (Links K) D D)
```

### [ex_make](ReturnExtConstruct.lean#L41)

Theorem

```lean
theorem ex_make (r : ReturnsAt K e f o)
    (heat : ∀ x, ∃ w, Temperature.Response K e f x 3 2 w)
    (m : sc_pair (Links K) M N) (ea : M e a) :
    ∃ U V D z b, sc_pair (Links K) U V ∧ sc_pair (Links K) D D ∧
      U e z ∧ V b z ∧ D b a
```

## ReturnExtRound

### [ex_common](ReturnExtRound.lean#L46)

Theorem

```lean
theorem ex_common (r : ReturnsAt K e f o) (h : ex_twice (Links K)) :
    mi_common (Links K)
```

### [ex_repeat](ReturnExtRound.lean#L65)

Theorem

```lean
theorem ex_repeat (r : ReturnsAt K e f o) (h : ex_once (Links K))
    (s : mi_common (Links K)) : ex_twice (Links K)
```

### [ex_split](ReturnExtRound.lean#L72)

Theorem

```lean
theorem ex_split (r : ReturnsAt K e f o) :
    ex_twice (Links K) ↔ ex_once (Links K) ∧ mi_common (Links K)
```

### [ex_thermal](ReturnExtRound.lean#L39)

Theorem

```lean
theorem ex_thermal (r : ReturnsAt K e f o) :
    ex_once (Links K) ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

## ReturnExtCommon

### [ex_observe](ReturnExtCommon.lean#L56)

Theorem

```lean
theorem ex_observe (st : Start Q e f o) (h : ex_once Q) (c : mi_common Q) :
    ro_law Q
```

### [ex_product](ReturnExtCommon.lean#L40)

Theorem

```lean
theorem ex_product (st : Start Q e f o) (g : sc_pair Q U V) :
    sc_pair Q (Chain V U) (Chain V U)
```

## ReturnExtLaw

### [ex_all](ReturnExtLaw.lean#L67)

Theorem

```lean
theorem ex_all (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ ex_whole (Links K)
      (fun D => ∃ C, sc_pair (Links K) C C ∧ D = Chain C C)
```

### [ex_law](ReturnExtLaw.lean#L60)

Theorem

```lean
theorem ex_law (r : ReturnsAt K e f o) : ex_twice (Links K) ↔ ro_law (Links K)
```

### [ex_sample_one](ReturnExtLaw.lean#L40)

Theorem

```lean
theorem ex_sample_one (r : ReturnsAt K e f o) (law : ro_law (Links K)) :
    ex_sample (Links K) (fun D => sc_pair (Links K) D D)
```

## ReturnExtBinary

### [ex_binary](ReturnExtBinary.lean#L47)

Theorem

```lean
theorem ex_binary (st : Start Q e f o) : ex_twice Q ↔ ro_law Q
```

### [ex_datum](ReturnExtBinary.lean#L52)

Theorem

```lean
theorem ex_datum :
    sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ ex_twice Q
```

### [ex_move](ReturnExtBinary.lean#L42)

Theorem

```lean
theorem ex_move (s : Equivalent Q D) (h : ex_twice Q) : ex_twice D
```

### [ex_one_move](ReturnExtBinary.lean#L37)

Theorem

```lean
theorem ex_one_move (s : Equivalent Q D) (h : ex_once Q) : ex_once D
```

### [ex_table](ReturnExtBinary.lean#L61)

Theorem

```lean
theorem ex_table : cl_datum K ↔ WholeComparison K ∧ ex_twice (Links K)
```

## ReturnExtParity

### [ex_advance](ReturnExtParity.lean#L43)

Theorem

```lean
theorem ex_advance (d : sc_pair Q D D) (h : ex_half Q D M) :
    ex_half Q D (Chain (Chain M D) D)
```

### [ex_half](ReturnExtParity.lean#L39)

Definition

```lean
def ex_half (Q D T : X → X → Prop) :=
  ∃ C, sc_pair Q C C ∧ (∀ x y, Chain C D x y ↔ Chain D C x y) ∧
    ∀ x y, T x y ↔ Chain C C x y
```

### [ex_halve](ReturnExtParity.lean#L77)

Theorem

```lean
theorem ex_halve (st : Start Q e f o) (run : sc_run Q e S W)
    (ret : ∀ x, S x → Aligned Q e x) (d : sc_pair Q D D) : ex_half Q D (W D)
```

### [ex_parity](ReturnExtParity.lean#L66)

Theorem

```lean
theorem ex_parity (run : sc_run Q e S W) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (fe : sx_quiet Q f e) (off : ¬ S f) (d : sc_pair Q D D) :
    ex_half Q D (W D)
```

## ReturnExtRead

### [ex_chain](ReturnExtRead.lean#L48)

Theorem

```lean
theorem ex_chain (sym : ∀ x y, Q x y → Q y x) (u : sc_pair Q U V) (d : sc_pair Q D D) :
    sc_pair Q (Chain (Chain U (Reverse V)) D) (Chain (Chain V (Reverse U)) D)
```

### [ex_initial](ReturnExtRead.lean#L63)

Theorem

```lean
theorem ex_initial (sym : ∀ x y, Q x y → Q y x) (run : sc_run Q e S W)
    (h : ex_readout Q e o W) : sc_read Q e o (fun M => M)
```

### [ex_paths](ReturnExtRead.lean#L52)

Theorem

```lean
theorem ex_paths :
    (∃ t v, M e t ∧ Chain (Chain U (Reverse V)) D t v ∧ SameRow Q v y) ↔
    (∃ x z b v, M e x ∧ U x z ∧ V b z ∧ D b v ∧ SameRow Q v y)
```

### [ex_readout](ReturnExtRead.lean#L42)

Definition

```lean
def ex_readout (Q : X → X → Prop) (e o : X)
    (W : (X → X → Prop) → X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ U V D, sc_pair Q U V ∧ sc_pair Q D D ∧
    ∀ M N, sc_pair Q M N → ∀ y, M a y ↔
      ∃ x z b v, M e x ∧ U x z ∧ V b z ∧ W D b v ∧ SameRow Q v y
```

### [ex_write](ReturnExtRead.lean#L71)

Theorem

```lean
theorem ex_write (st : Start Q e f o)
    (rule : ∀ M N, sc_pair Q M N → ∀ a, M e a →
      ∃ U V D z b, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ W D b a)
    (run : sc_run Q e S W) : ex_readout Q e o W
```

## ReturnExtLift

### [ex_lift_branch](ReturnExtLift.lean#L52)

Theorem

```lean
theorem ex_lift_branch (d : Bridge Q R G)
    (h : ∀ x y, ir_push (fun u x => G x u) A x y →
      ∃ z b, U x z ∧ V b z ∧ Chain D D b y) :
    ∀ u v, A u v → ∃ z b, ir_push G U u z ∧ ir_push G V b z ∧
      Chain (ir_push G D) (ir_push G D) b v
```

### [ex_lift_sample](ReturnExtLift.lean#L39)

Theorem

```lean
theorem ex_lift_sample (d : Bridge Q R G)
    (h : ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)) :
    ex_sample R (fun D => ∃ T, sc_pair R T T ∧ D = Chain T T)
```

### [ex_lift_whole](ReturnExtLift.lean#L66)

Theorem

```lean
theorem ex_lift_whole (d : Bridge Q R G)
    (h : ex_whole Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)) :
    ex_whole R (fun D => ∃ T, sc_pair R T T ∧ D = Chain T T)
```

## ReturnExtExtract

### [ex_axis](ReturnExtExtract.lean#L39)

Theorem

```lean
theorem ex_axis (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ex_readout Q e o W) (m : sc_pair Q M N) (ea : M e a) :
    ∃ U V D z b, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ W D b a
```

### [ex_force](ReturnExtExtract.lean#L57)

Theorem

```lean
theorem ex_force (g : ir_base Q e o) (run : sc_run Q e S W)
    (atE : S e) (ret : ∀ x, S x → Aligned Q e x) (h : ex_readout Q e o W) :
    ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T)
```

## ReturnExtPresent

### [ex_chart](ReturnExtPresent.lean#L46)

Theorem

```lean
theorem ex_chart (st : Start Q e f o) :
    ex_sample Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C) ↔ rl_round Q e o
```

### [ex_equiv](ReturnExtPresent.lean#L39)

Theorem

```lean
theorem ex_equiv (s : Equivalent Q D) : Bridge Q D Eq
```

### [ex_frame](ReturnExtPresent.lean#L58)

Theorem

```lean
theorem ex_frame (st : Start Q e f o) (rep : rl_round Q e o) :
    ex_whole Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C)
```

### [ex_recover](ReturnExtPresent.lean#L66)

Theorem

```lean
theorem ex_recover (g : ir_base Q e o) (run : sc_run Q e S W)
    (atE : S e) (ret : ∀ x, S x → Aligned Q e x) (h : ex_readout Q e o W) :
    sc_cycle Q e o
```

## ReturnExtSync

### [ex_input](ReturnExtSync.lean#L78)

Theorem

```lean
theorem ex_input : ir_datum Q ↔ ∃ e o, ir_base Q e o ∧ ex_sync Q e o
```

### [ex_replace](ReturnExtSync.lean#L42)

Theorem

```lean
theorem ex_replace (sym : ∀ x y, Q x y → Q y x) (init : sc_read Q e o (fun M => M))
    (h : ex_whole Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C)) :
    ex_readout Q e o (fun C => Chain C C)
```

### [ex_replay](ReturnExtSync.lean#L64)

Theorem

```lean
theorem ex_replay (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ex_readout Q e o (fun C => Chain C C)
```

### [ex_sync](ReturnExtSync.lean#L39)

Definition

```lean
def ex_sync (Q : X → X → Prop) (e o : X) :=
  ∃ S W, sc_run Q e S W ∧ S e ∧ (∀ x, S x → Aligned Q e x) ∧ ex_readout Q e o W
```

### [ex_sync_iff](ReturnExtSync.lean#L70)

Theorem

```lean
theorem ex_sync_iff (g : ir_base Q e o) : ex_sync Q e o ↔ sc_cycle Q e o
```

## ReturnExtIndependent

### [ex_difference](ReturnExtIndependent.lean#L80)

Theorem

```lean
theorem ex_difference (r : ReturnsAt K e f o) :
    ex_sync (Links K) e o ↔
      ex_independent (Links K) e o ∧ ∃ u, mi_quarter r.spine u
```

### [ex_first](ReturnExtIndependent.lean#L46)

Theorem

```lean
theorem ex_first (r : ReturnsAt K e f o) :
    ex_readout (Links K) e o (fun M => M) ↔ ex_once (Links K)
```

### [ex_independent](ReturnExtIndependent.lean#L39)

Definition

```lean
def ex_independent (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∃ S W, sc_run Q e S W ∧ ex_readout Q e o W
```

### [ex_independent_iff](ReturnExtIndependent.lean#L61)

Theorem

```lean
theorem ex_independent_iff (r : ReturnsAt K e f o) :
    ex_independent (Links K) e o ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w
```

### [ex_sync_law](ReturnExtIndependent.lean#L87)

Theorem

```lean
theorem ex_sync_law (r : ReturnsAt K e f o) :
    ex_sync (Links K) e o ↔ ex_twice (Links K)
```

### [ex_synchronized](ReturnExtIndependent.lean#L71)

Theorem

```lean
theorem ex_synchronized (r : ReturnsAt K e f o) :
    ex_sync (Links K) e o ↔ positive_joint K
```

### [ex_weaken](ReturnExtIndependent.lean#L42)

Theorem

```lean
theorem ex_weaken (h : ex_sync Q e o) : ex_independent Q e o
```

## ReturnExtModels

### [ex_gap](ReturnExtModels.lean#L59)

Theorem

```lean
theorem ex_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      ir_base Q e o ∧ sx_return Q e ∧ Expands K K ∧ History.Continues K e f o ∧
      mi_common Q ∧ (∃ u, mi_quarter r.spine u) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ w, ¬ Temperature.Response K e f e 3 2 w) ∧
      ¬ mi_two Q ∧ ¬ ex_once Q ∧ ¬ ex_independent Q e o ∧ ¬ ex_sync Q e o
```

### [ex_real](ReturnExtModels.lean#L37)

Theorem

```lean
theorem ex_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      ir_base Q e o ∧ ex_independent Q e o ∧ ex_once Q ∧ mi_two Q ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (¬ ∃ u, mi_quarter r.spine u) ∧ ¬ mi_common Q ∧
      ¬ ex_sync Q e o ∧ ¬ ex_twice Q ∧ ¬ ir_datum Q
```

## ReturnExtRigid

### [ex_rigid](ReturnExtRigid.lean#L57)

Theorem

```lean
theorem ex_rigid (r : ReturnsAt K e f o) (g : sc_pair (Links K) U V)
    (k : sc_pair (Links K) R S) (d : sc_pair (Links K) D D) (q : sc_pair (Links K) F F)
    (nx : ¬ Origin (Links K) x)
    (xz : U x z) (bz : V b z) (by' : D b y)
    (xw : R x w) (cw : S c w) (cy : F c y) :
    (∀ i a t, D i a → F i t → SameRow (Links K) a t) ∧
    ∀ i a t, Chain U (Reverse V) i a → Chain R (Reverse S) i t → SameRow (Links K) a t
```

### [ex_unique](ReturnExtRigid.lean#L41)

Theorem

```lean
theorem ex_unique (r : ReturnsAt K e f o) (na : ¬ Origin (Links K) a)
    (sb : SquareValue (Links K) e f b) (sc : SquareValue (Links K) e f c)
    (ud : UnitFactor (Links K) e f d) (uu : UnitFactor (Links K) e f u)
    (db : Times (Links K) e f d b a) (uc : Times (Links K) e f u c a) :
    b=c ∧ d=u
```

## ReturnExtOne

### [ex_independent_chart](ReturnExtOne.lean#L59)

Theorem

```lean
theorem ex_independent_chart (g : ir_base Q e o) (h : ex_independent Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let L := Dual R E true
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ G e E ∧ G o O ∧
      DistinctAxis Q e ∧ ReturnsAt L E F O ∧
      (∀ x, ∃ w, Temperature.Response L E F x 3 2 w) ∧
      (ex_sync Q e o ↔ ∃ u, mi_quarter (sx_dual st).1.spine u)
```

### [ex_one_across](ReturnExtOne.lean#L47)

Theorem

```lean
theorem ex_one_across (d : Bridge Q R G) (h : ex_once Q) : ex_once R
```

### [ex_one_sample](ReturnExtOne.lean#L36)

Theorem

```lean
theorem ex_one_sample (d : Bridge Q R G)
    (h : ex_sample Q (fun D => sc_pair Q D D)) :
    ex_sample R (fun D => sc_pair R D D)
```

## ReturnExtSolution

### [ex_solution](ReturnExtSolution.lean#L38)

Theorem

```lean
theorem ex_solution (g : ir_base Q e o) (h : ex_sync Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
      let K := Dual R E true
      let L := Dual R E false
      let p := (sx_dual st).1.spine
      Bridge Q R G ∧ G e E ∧ G o O ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ sign, ir_carry G (Dual Q e sign) (Dual R E sign)) ∧
      Partners K L E F O ∧ IntrinsicChart K E F O ∧ PointLogic K ∧ cl_datum K ∧
      (∀ x, ∃ w, Temperature.Response K E F x 3 2 w) ∧
      (∃ x, mi_grow R x) ∧ mi_two R ∧
      ∃ I, ordered_phase p I ∧ ¬ polar_code_eq (polar_code_star p I) I ∧
        mi_quarter p (I,polar_code_zero p) ∧ ordered_products p (ordered_scale p I)
```

## ReturnExtFeedback

### [ex_feedback](ReturnExtFeedback.lean#L37)

Theorem

```lean
theorem ex_feedback (g : ir_base Q e o) (h : ex_sync Q e o) :
    let K := Dual Q e true
    Equivalent Q (Links K) ∧ ir_base (Links K) e o ∧ ex_sync (Links K) e o ∧
    (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
    Agree (Seed.Rebuild K) K ∧ ir_table K ∧
    Agree (ReadQ K) (Projective.quadrance Q e true) ∧
    Agree (ReadS K) (Projective.spread Q e true)
```

### [ex_generated](ReturnExtFeedback.lean#L49)

Theorem

```lean
theorem ex_generated (g : ir_base Q e o) (h : ex_sync Q e o) (n : Nat) :
    let K := Dual Q e true
    let S := Growth.Stage K n
    let T := Growth.Stage K (n+1)
    (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
    (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
    ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z
```

### [ex_record](ReturnExtFeedback.lean#L60)

Theorem

```lean
theorem ex_record (g : ir_base Q e o) (h : ex_sync Q e o) (n : Nat) :
    let K := Dual Q e true
    fold_record K n (ir_base Q e o ∧ ex_sync Q e o ∧
      (ex_sync Q e o ↔ sc_cycle Q e o) ∧
      (ir_datum Q ↔ ∃ a b, ir_base Q a b ∧ ex_sync Q a b) ∧
      Equivalent Q (Links K) ∧ ir_base (Links K) e o ∧ ex_sync (Links K) e o ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧ Agree (Seed.Rebuild K) K ∧
      (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))
```

## ReturnExtEntry

### [ex_example](ReturnExtEntry.lean#L38)

Theorem

```lean
theorem ex_example :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X),
      let K := Dual Q e true
      ir_base Q e o ∧ ex_sync Q e o ∧ ¬ Thin Q ∧
      Equivalent Q (Links K) ∧ ex_sync (Links K) e o ∧ Agree (Seed.Rebuild K) K ∧
      (∀ sign, Agree (Dual Q e sign) (Dual (Links K) e sign)) ∧
      (∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y) (st : Start R E F O),
        let A := Dual R E true
        Bridge Q R G ∧ IntrinsicChart A E F O ∧ PointLogic A ∧ cl_datum A ∧
        (∀ x, ∃ w, Temperature.Response A E F x 3 2 w) ∧
        ∃ u, mi_quarter (sx_dual st).1.spine u) ∧
      ∀ n, let S := Growth.Stage K n
           let T := Growth.Stage K (n+1)
           fold_record K n (ex_sync Q e o ∧ (ex_sync Q e o ↔ sc_cycle Q e o)) ∧
           (∀ x y z, S x → S y → S z → (Growth.Seen K T x y z ↔ Growth.Seen K S x y z)) ∧
           (∀ x, Range.Hull K S x → Range.Hull K T x) ∧
           ∃ m z, S m ∧ Growth.Seen K T m m z ∧ ¬ Range.Hull K S z
```
