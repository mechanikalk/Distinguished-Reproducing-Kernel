# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [keep-audit.json](keep-audit.json).

## ReturnKeepRows

### [kp_rows](ReturnKeepRows.lean#L41)

Theorem

```lean
theorem kp_rows (w : Trial K e f o) (ne : ¬ Origin (Links K) e) :
    Transport K (SameRow (Links K))
```

### [kp_variation](ReturnKeepRows.lean#L60)

Theorem

```lean
theorem kp_variation (K : X → X → X → Prop) (e f o : X) :
    Transport (SaturatedRead K e f (JointRead K e f o)) (Variation K e f)
```

### [kp_bridge](ReturnKeepRows.lean#L70)

Theorem

```lean
theorem kp_bridge (v : Transport L (Variation K e f))
    (eq : Equivalent (Links K) (Links L)) : Bridge (Links K) (Links K) (Variation K e f)
```

## ReturnKeepExpand

### [kp_awake](ReturnKeepExpand.lean#L42)

Theorem

```lean
theorem kp_awake (w : Trial K e f o) (v : Transport L (Variation K e f))
    (eq : Equivalent (Links K) (Links L)) (row : ConstantRow L c a) :
    ¬ Origin (Links K) e
```

### [kp_restore](ReturnKeepExpand.lean#L57)

Theorem

```lean
theorem kp_restore (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (old : ConstantRow (SaturatedRead K e f (JointRead K e f o)) c a) :
    Transport K (Variation K e f) ∧
    Agree (SaturatedRead K e f (JointRead K e f o)) (JointRead K e f o)
```

### [kp_free_expand](ReturnKeepExpand.lean#L73)

Theorem

```lean
theorem kp_free_expand (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (old : ConstantRow (SaturatedRead K e f (JointRead K e f o)) c a) :
    Expansion (Links K) (SaturatedRead K e f (JointRead K e f o)) e f o (JointStop K e f o)
```

### [kp_expand](ReturnKeepExpand.lean#L91)

Theorem

```lean
theorem kp_expand (w : Trial K e f o)
    (eq : Equivalent (Links K) (Links (SaturatedRead K e f (JointRead K e f o))))
    (old : ConstantRow (SaturatedRead K e f (JointRead K e f o)) o e) :
    Expansion (Links K) (SaturatedRead K e f (JointRead K e f o)) e f o (JointStop K e f o)
```

## ReturnKeepTotal

### [kp_total](ReturnKeepTotal.lean#L41)

Theorem

```lean
theorem kp_total {T : X → Prop} (g : Expansion Q K e f o T) (x y : X) :
    ∃ z, K x y z
```

## ReturnKeepQuiet

### [kp_quiet](ReturnKeepQuiet.lean#L37)

Theorem

```lean
theorem kp_quiet (p : Spine (Links K) e f o) (l : LabelOrbit K e x) (r : LabelOrbit K e y)
    (a : Still (Links K) (Remain (Links K) (Transport K) x)) :
    Still (Links K) (Remain (Links K) (Transport K) y)
```

## ReturnKeepScan

### [kp_normal](ReturnKeepScan.lean#L40)

Theorem

```lean
theorem kp_normal (p : Spine (Links K) e f o) (a : Anchor (Links K) e)
    (visit : LabelOrbit K e x) : Normal (Links K) x
```

### [kp_cases](ReturnKeepScan.lean#L48)

Theorem

```lean
theorem kp_cases (p : Spine (Links K) e f o) (a : Anchor (Links K) e)
    (w : Trial K e f o) (g : JointStop K e f o t) :
    (t=e ∧ Still (Links K) (Transport K)) ∨
    (Plus (Links K) e f e e t ∧ ∃ x, LabelOrbit K e x ∧
      Still (Links K) (Remain (Links K) (Transport K) x)) ∨
    (Exhaustion (Links K) e f o t ∧ ∃ x, LabelOrbit K e x ∧
      ¬ Still (Links K) (Remain (Links K) (Transport K) x))
```

## ReturnKeepSingle

### [kp_closed](ReturnKeepSingle.lean#L38)

Theorem

```lean
theorem kp_closed {B : X → Prop} (g : Expansion Q K e f o B) (ab : Abelian Q e f) :
    DiagonalClosed Q K e f o
```

### [kp_single](ReturnKeepSingle.lean#L44)

Theorem

```lean
theorem kp_single (g : Expansion Q K e f o (K e e)) (ab : Abelian Q e f)
    (one : ∀ t u, K e e t → K e e u → t=u)
    (x y z w : X) (l : K x y z) (r : K x y w) : z=w
```

## ReturnKeepStops

### [kp_stop](ReturnKeepStops.lean#L43)

Theorem

```lean
theorem kp_stop (w : Trial K e f o) (g : Expansion (Links K) L e f o (JointStop K e f o))
    (a : JointStop K e f o x) (b : JointStop K e f o y) : x=y
```

### [kp_commute](ReturnKeepStops.lean#L60)

Theorem

```lean
theorem kp_commute {T : X → Prop} (g : Expansion Q L e f o T)
    (un : ∀ z, ConstantRow L o z → z=e) : Abelian Q e f
```

### [kp_functional](ReturnKeepStops.lean#L69)

Theorem

```lean
theorem kp_functional (w : Trial K e f o)
    (g : Expansion (Links K) L e f o (JointStop K e f o))
    (un : ∀ z, ConstantRow L o z → z=e) (x y z u : X) (k : L x y z) (l : L x y u) :
    z=u
```

## ReturnKeepForward

### [kp_keep](ReturnKeepForward.lean#L43)

Definition

```lean
def kp_keep (K L : X → X → X → Prop) :=
  FullReply K L ∧ Subtable K L ∧ ∀ x y, Links L x y → Links K x y
```

### [kp_inc](ReturnKeepForward.lean#L46)

Theorem

```lean
theorem kp_inc (sub : Subtable K L) (x y : X) : Links K x y → Links L x y
```

### [kp_links](ReturnKeepForward.lean#L52)

Theorem

```lean
theorem kp_links (h : kp_keep K L) : Equivalent (Links K) (Links L)
```

### [kp_reply](ReturnKeepForward.lean#L55)

Theorem

```lean
theorem kp_reply (h : kp_keep K L) :
    ∃ e f o, Trial K e f o ∧ Expansion (Links K) L e f o (JointStop K e f o)
```

### [kp_complete](ReturnKeepForward.lean#L61)

Theorem

```lean
theorem kp_complete (h : kp_keep K L) (x y : X) : ∃ z, L x y z
```

### [kp_roles](ReturnKeepForward.lean#L67)

Theorem

```lean
theorem kp_roles (reply : FullReply K L) (eq : Equivalent (Links K) (Links L))
    (same : Role K x y) : SameRow (Links K) x y
```

### [kp_unit](ReturnKeepForward.lean#L76)

Theorem

```lean
theorem kp_unit (g : Expansion (Links K) L e f o (JointStop K e f o))
    (eq : Equivalent (Links K) (Links L))
    (reply : FullReply L A) (next : Equivalent (Links L) (Links A))
    (z : X) (row : ConstantRow L o z) : z=e
```

### [kp_unique](ReturnKeepForward.lean#L85)

Theorem

```lean
theorem kp_unique (h : kp_keep K L) (reply : FullReply L A)
    (next : Equivalent (Links L) (Links A)) (x y z u : X)
    (k : L x y z) (l : L x y u) : z=u
```

### [kp_exact](ReturnKeepForward.lean#L91)

Theorem

```lean
theorem kp_exact (h : kp_keep K L) (reply : FullReply L A)
    (next : Equivalent (Links L) (Links A)) (all : ∀ x y, ∃ z, K x y z) :
    Agree K L
```

## ReturnKeepConverge

### [kp_whole](ReturnKeepConverge.lean#L39)

Theorem

```lean
theorem kp_whole (r : FullReply K L) (same : Agree K L) : WholeComparison K
```

### [kp_retain](ReturnKeepConverge.lean#L43)

Theorem

```lean
theorem kp_retain (w : WholeComparison K) (r : FullReply K L) : kp_keep K L
```

### [kp_whole_iff](ReturnKeepConverge.lean#L51)

Theorem

```lean
theorem kp_whole_iff : WholeComparison K ↔
    (∀ x y, ∃ z, K x y z) ∧ ∃ L A, kp_keep K L ∧ FullReply L A ∧
      Equivalent (Links L) (Links A)
```

### [kp_order](ReturnKeepConverge.lean#L65)

Theorem

```lean
theorem kp_order (p : Spine Q e f o) (s : Spine M e j o) (v : Equivalent Q M)
    (ab : Abelian Q e f) : Abelian M e j
```

### [kp_converge](ReturnKeepConverge.lean#L75)

Theorem

```lean
theorem kp_converge (h : kp_keep K L) (s : kp_keep L A) :
    WholeComparison L ∧ Agree L A
```

## ReturnKeepGauge

### [kp_gauge](ReturnKeepGauge.lean#L39)

Theorem

```lean
theorem kp_gauge (p : Spine Q e f o) (rz : Radial Q e z) (nz : ¬ Origin Q z) :
    Measure Q z true o o o z
```

## ReturnKeepFlat

### [kp_flat](ReturnKeepFlat.lean#L41)

Theorem

```lean
theorem kp_flat (g : Expansion Q L e f o T) : Equivalent (TableEdges L) Q
```

### [kp_live](ReturnKeepFlat.lean#L51)

Theorem

```lean
theorem kp_live (g : Expansion Q L e f o T) (row : ConstantRow L o z) : ¬ Origin Q z
```

## ReturnKeepMeasure

### [kp_meter](ReturnKeepMeasure.lean#L43)

Theorem

```lean
theorem kp_meter {T : X → Prop} (g : Expansion Q L e f o T)
    (row : ConstantRow L o z) : ReadS L o o z
```

### [kp_one](ReturnKeepMeasure.lean#L48)

Theorem

```lean
theorem kp_one (h : kp_keep K L) (all : ∀ x y, ∃ z, K x y z)
    (cal : ∀ v a, ConstantRow K v a → ∀ z, ReadS L v v z → z=a) :
    WholeComparison K ∧ Agree K L
```

### [kp_calibrated](ReturnKeepMeasure.lean#L61)

Theorem

```lean
theorem kp_calibrated : WholeComparison K ↔
    (∀ x y, ∃ z, K x y z) ∧
    ∃ L, kp_keep K L ∧ ∀ v a, ConstantRow K v a → ∀ z, ReadS L v v z → z=a
```

## ReturnKeepSeed

### [kp_seed](ReturnKeepSeed.lean#L40)

Definition

```lean
def kp_seed (Q : X → X → Prop) (e o x y z : X) :=
  (Q x y ∧ z=o) ∨ (x=o ∧ z=e)
```

### [kp_seed_row](ReturnKeepSeed.lean#L43)

Theorem

```lean
theorem kp_seed_row (p : Spine Q e f o) :
    ConstantRow (kp_seed Q e o) x z ↔ x=o ∧ z=e
```

### [kp_seed_edge](ReturnKeepSeed.lean#L48)

Theorem

```lean
theorem kp_seed_edge (p : Spine Q e f o) : Equivalent Q (KernelEdges (kp_seed Q e o))
```

### [kp_seed_links](ReturnKeepSeed.lean#L56)

Theorem

```lean
theorem kp_seed_links (p : Spine Q e f o) : Equivalent Q (Links (kp_seed Q e o))
```

## ReturnKeepTrial

### [kp_cell](ReturnKeepTrial.lean#L36)

Theorem

```lean
theorem kp_cell (p : Spine Q e f o) (hit : Q x y ↔ Q u v)
    (zero : Origin Q x ↔ Origin Q u) (z : X) :
    kp_seed Q e o x y z ↔ kp_seed Q e o u v z
```

### [kp_link](ReturnKeepTrial.lean#L43)

Theorem

```lean
theorem kp_link (p : Spine Q e f o) (m : sc_pair Q M N) :
    LinkedPair (kp_seed Q e o) M N
```

### [kp_trial](ReturnKeepTrial.lean#L52)

Theorem

```lean
theorem kp_trial (st : Start Q e f o) : Trial (kp_seed Q e o) e f o
```

## ReturnKeepSeedRows

### [kp_seed_lift](ReturnKeepSeedRows.lean#L37)

Theorem

```lean
theorem kp_seed_lift (p : Spine Q e f o) (d : Bridge Q Q D) :
    Transport (kp_seed Q e o) D
```

### [kp_seed_roles](ReturnKeepSeedRows.lean#L46)

Theorem

```lean
theorem kp_seed_roles (p : Spine Q e f o) (r : Role (kp_seed Q e o) x y) : SameRow Q x y
```

### [kp_seed_no_probes](ReturnKeepSeedRows.lean#L58)

Theorem

```lean
theorem kp_seed_no_probes (p : Spine Q e f o) :
    ¬ PreservesProbes Q (kp_seed Q e o)
```

## ReturnKeepOrbit

### [kp_orbit](ReturnKeepOrbit.lean#L41)

Theorem

```lean
theorem kp_orbit (p : Spine Q e f o) (a : Anchor Q e) (eq : Equivalent Q (KernelEdges K))
    (lift : ∀ D, ProbeSymmetry Q D → Transport K D) (t : X) :
    TableReturnTo Q K e f o t ↔ Exhaustion Q e f o t
```

## ReturnKeepRead

### [kp_read](ReturnKeepRead.lean#L42)

Theorem

```lean
theorem kp_read (w : Trial K e f o) (h : Start (Links K) e f o)
    (roles : ∀ {x y}, Role K x y → SameRow (Links K) x y)
    (clock : ∀ t, TableReturnTo (Links K) K e f o t ↔ Exhaustion (Links K) e f o t) :
    Agree (SaturatedRead K e f (JointRead K e f o)) (Dual (Links K) e true)
```

## ReturnKeepReframe

### [kp_rebase](ReturnKeepReframe.lean#L41)

Theorem

```lean
theorem kp_rebase (d : DualTests (Links K) e f o) (w : Trial K e j o)
    (s : Productive K e j o) : Start (Links K) e j o
```

## ReturnKeepFill

### [kp_fill](ReturnKeepFill.lean#L45)

Theorem

```lean
theorem kp_fill (st : Start Q e f o) :
    let S := kp_seed Q e o
    Agree (SaturatedRead S e f (JointRead S e f o)) (Dual Q e true)
```

### [kp_seed_old](ReturnKeepFill.lean#L64)

Theorem

```lean
theorem kp_seed_old (st : Start Q e f o) :
    Subtable (kp_seed Q e o) (Dual Q e true)
```

### [kp_seed_reply](ReturnKeepFill.lean#L71)

Theorem

```lean
theorem kp_seed_reply (st : Start Q e f o) :
    ∃ L, FullReply (kp_seed Q e o) L ∧ Agree L (Dual Q e true)
```

### [kp_link_eq](ReturnKeepFill.lean#L78)

Theorem

```lean
theorem kp_link_eq (v : Agree K L) : Equivalent (Links K) (Links L)
```

### [kp_proper](ReturnKeepFill.lean#L83)

Theorem

```lean
theorem kp_proper (st : Start Q e f o) :
    ∃ L, kp_keep (kp_seed Q e o) L ∧ Agree L (Dual Q e true) ∧
      WholeComparison L ∧ (∃ z, L e e z) ∧ ¬ ∃ z, kp_seed Q e o e e z
```

## ReturnKeepAnswer

### [kp_answer](ReturnKeepAnswer.lean#L41)

Definition

```lean
def kp_answer (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  FullReply (kp_seed Q e o) L ∧ Subtable (kp_seed Q e o) L ∧
    ∀ x y, Links L x y → Q x y
```

### [kp_mark](ReturnKeepAnswer.lean#L45)

Theorem

```lean
theorem kp_mark (w : Trial (kp_seed Q e o) a f c) : c=o ∧ a=e
```

### [kp_input](ReturnKeepAnswer.lean#L49)

Theorem

```lean
theorem kp_input (h : kp_answer Q e o L) :
    kp_keep (kp_seed Q e o) L ∧ Equivalent Q (Links (kp_seed Q e o))
```

### [kp_accepted](ReturnKeepAnswer.lean#L56)

Theorem

```lean
theorem kp_accepted (st : Start Q e f o) :
    ∃ L, kp_answer Q e o L ∧ WholeComparison L ∧ Agree L (Dual Q e true)
```

### [kp_recover](ReturnKeepAnswer.lean#L64)

Theorem

```lean
theorem kp_recover (h : kp_answer Q e o L) (unit : ∀ z, ReadS L o o z → z=e) :
    (∃ f, Start Q e f o) ∧ Agree L (Dual Q e true) ∧ WholeComparison L
```

### [kp_meter_iff](ReturnKeepAnswer.lean#L77)

Theorem

```lean
theorem kp_meter_iff : dg_base Q e o ↔
    ∃ L, kp_answer Q e o L ∧ ∀ z, ReadS L o o z → z=e
```

## ReturnKeepEvery

### [kp_reframe](ReturnKeepEvery.lean#L42)

Theorem

```lean
theorem kp_reframe (st : Start Q e f o) (w : Trial (kp_seed Q e o) e j o)
    (s : Productive (kp_seed Q e o) e j o) : Start Q e j o
```

### [kp_every](ReturnKeepEvery.lean#L51)

Theorem

```lean
theorem kp_every (base : dg_base Q e o) (r : FullReply (kp_seed Q e o) L) :
    Agree L (Dual Q e true)
```

### [kp_every_accepted](ReturnKeepEvery.lean#L58)

Theorem

```lean
theorem kp_every_accepted (base : dg_base Q e o) (r : FullReply (kp_seed Q e o) L) :
    kp_answer Q e o L ∧ WholeComparison L ∧
    (∀ a, dg_uniform L a ↔ a=e) ∧ Agree (sh_table L) (Dual Q e false)
```

## ReturnKeepSecond

### [kp_seen](ReturnKeepSecond.lean#L39)

Theorem

```lean
theorem kp_seen (h : kp_answer Q e o L) : Equivalent Q (Links L)
```

### [kp_again](ReturnKeepSecond.lean#L44)

Theorem

```lean
theorem kp_again (h : kp_answer Q e o L) (s : FullReply L A)
    (same : Equivalent Q (Links A)) : dg_base Q e o
```

### [kp_twice](ReturnKeepSecond.lean#L56)

Theorem

```lean
theorem kp_twice : dg_base Q e o ↔
    ∃ L A, kp_answer Q e o L ∧ FullReply L A ∧ Equivalent Q (Links A)
```

### [kp_twice_old](ReturnKeepSecond.lean#L65)

Theorem

```lean
theorem kp_twice_old : dg_base Q e o ↔ ∃ L A, kp_answer Q e o L ∧ kp_keep L A
```

## ReturnKeepWitness

### [kp_witness](ReturnKeepWitness.lean#L42)

Theorem

```lean
theorem kp_witness (h : kp_answer Q e o L)
    (cell : L i j y) (contact : ∀ z, L i j z → Q x z) : dg_base Q e o
```

### [kp_witness_iff](ReturnKeepWitness.lean#L52)

Theorem

```lean
theorem kp_witness_iff : dg_base Q e o ↔
    ∃ L, kp_answer Q e o L ∧ ∃ i j x y, L i j y ∧ ∀ z, L i j z → Q x z
```

### [kp_local](ReturnKeepWitness.lean#L66)

Theorem

```lean
theorem kp_local (h : kp_answer Q e o L) (s : FullReply L A)
    (cell : L i j y) (touch : Links A x y)
    (back : ∀ z, L i j z → Links A x z → Q x z) : dg_base Q e o
```

## ReturnKeepStrong

### [kp_cells](ReturnKeepStrong.lean#L42)

Theorem

```lean
theorem kp_cells (w : WholeComparison L) (v : Equivalent Q (Links L)) :
    (Thin Q ∧ ir_datum Q) ↔ ptl_cells L
```

### [kp_strong](ReturnKeepStrong.lean#L50)

Theorem

```lean
theorem kp_strong : Thin Q ∧ ir_datum Q ↔
    ∃ e o L A, kp_answer Q e o L ∧ FullReply L A ∧
      Equivalent Q (Links A) ∧ ptl_cells L
```

### [kp_strong_meter](ReturnKeepStrong.lean#L63)

Theorem

```lean
theorem kp_strong_meter : Thin Q ∧ ir_datum Q ↔
    ∃ e o L, kp_answer Q e o L ∧ (∀ z, ReadS L o o z → z=e) ∧ ptl_cells L
```

### [kp_strong_steps](ReturnKeepStrong.lean#L72)

Theorem

```lean
theorem kp_strong_steps (h : kp_answer Q e o L) (s : FullReply L A)
    (same : Equivalent Q (Links A)) :
    (Thin Q ∧ ir_datum Q) ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T
```

## ReturnKeepFree

### [kp_edges_back](ReturnKeepFree.lean#L42)

Theorem

```lean
theorem kp_edges_back (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L)) :
    Equivalent Q (Links (kp_seed Q e o))
```

### [kp_automatic](ReturnKeepFree.lean#L62)

Theorem

```lean
theorem kp_automatic (r : FullReply (kp_seed Q e o) L) (eq : Equivalent Q (Links L))
    (row : ConstantRow L c a) : kp_answer Q e o L
```

### [kp_back](ReturnKeepFree.lean#L75)

Theorem

```lean
theorem kp_back (r : FullReply (kp_seed Q e o) L) (s : FullReply L A)
    (v : Equivalent Q (Links L)) : kp_answer Q e o L
```

### [kp_repeat](ReturnKeepFree.lean#L82)

Theorem

```lean
theorem kp_repeat : dg_base Q e o ↔
    ∃ L A, FullReply (kp_seed Q e o) L ∧ FullReply L A ∧
      Equivalent Q (Links L) ∧ Equivalent Q (Links A)
```

## ReturnKeepFixed

### [kp_one_meter](ReturnKeepFixed.lean#L42)

Theorem

```lean
theorem kp_one_meter : dg_base Q e o ↔
    ∃ L u, FullReply (kp_seed Q e o) L ∧ Equivalent Q (Links L) ∧
      ∀ z, ReadS L o o z ↔ z=u
```

### [kp_force](ReturnKeepFixed.lean#L61)

Theorem

```lean
theorem kp_force (r : FullReply (kp_seed Q e o) L) (s : FullReply L A)
    (v : Equivalent Q (Links L)) (w : Equivalent Q (Links A)) :
    dg_base Q e o ∧
    ∀ K, FullReply (kp_seed Q e o) K →
      Subtable (kp_seed Q e o) K ∧ ¬ Subtable K (kp_seed Q e o) ∧
      WholeComparison K ∧ Agree K (Dual Q e true) ∧
      Agree (sh_table K) (Dual Q e false) ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      ∀ B, dg_run K B → Agree K B ∧ WholeComparison B ∧
        ∃ C, FullReply B C ∧ dg_run K C ∧ Expands B C
```

### [kp_datum](ReturnKeepFixed.lean#L81)

Theorem

```lean
theorem kp_datum : Thin Q ∧ ir_datum Q ↔
    ∃ e o L A, FullReply (kp_seed Q e o) L ∧ FullReply L A ∧
      Equivalent Q (Links L) ∧ Equivalent Q (Links A) ∧ ptl_cells L
```

## ReturnKeepRaw

### [kp_after](ReturnKeepRaw.lean#L43)

Theorem

```lean
theorem kp_after (g : Expansion (Links K) L e f o (JointStop K e f o))
    (v : Equivalent (Links K) (Links L)) (s : FullReply L A)
    (next : Equivalent (Links L) (Links A)) :
    Start (Links K) e f o ∧ ∀ B, FullReply L B → Agree B (Dual (Links K) e true)
```

### [kp_raw](ReturnKeepRaw.lean#L69)

Theorem

```lean
theorem kp_raw (r : FullReply K L) (s : FullReply L A)
    (v : Equivalent (Links K) (Links L)) (next : Equivalent (Links L) (Links A)) :
    ∃ e f o, Start (Links K) e f o ∧ ConstantRow K o e ∧
      (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧
      (∀ x y, ∃ z, L x y z ∧ ∀ t, L x y t → t=z) ∧
      ∀ B, FullReply L B → Agree B (Dual (Links K) e true)
```

## ReturnKeepLoop

### [kp_loop](ReturnKeepLoop.lean#L42)

Definition

```lean
def kp_loop (K L A : X → X → X → Prop) :=
  FullReply K L ∧ FullReply L A ∧
    Equivalent (Links K) (Links L) ∧ Equivalent (Links L) (Links A)
```

### [kp_select](ReturnKeepLoop.lean#L48)

Theorem

```lean
theorem kp_select (h : kp_loop K L A) :
    ∃ e f o, Start (Links K) e f o ∧ ConstantRow K o e ∧
      (∀ x z, ConstantRow L x z ↔ x=o ∧ z=e) ∧
      (∀ x y, ∃ z, L x y z ∧ ∀ t, L x y t → t=z) ∧
      ∀ B, FullReply L B → Agree B A ∧ ReturnsAt B e f o ∧ WholeComparison B ∧
        Agree B (Dual (Links K) e true) ∧
        Agree (sh_table B) (Dual (Links K) e false) ∧
        Partners B (sh_table B) e f o ∧
        (∀ a, dg_uniform B a ↔ a=e) ∧
        ∀ C, FullReply B C → Agree B C ∧ Expands B C
```

### [kp_returns](ReturnKeepLoop.lean#L76)

Theorem

```lean
theorem kp_returns (h : kp_loop K L A) : WholeComparison A
```

### [kp_shorten](ReturnKeepLoop.lean#L80)

Theorem

```lean
theorem kp_shorten (h : kp_loop K L A) : FullReply L A ∧ WholeComparison A ∧
    Equivalent (Links K) (Links A)
```

### [kp_geometry](ReturnKeepLoop.lean#L86)

Theorem

```lean
theorem kp_geometry : (∃ e o, dg_base Q e o) ↔
    ∃ K L A, Equivalent Q (Links K) ∧ kp_loop K L A
```

## ReturnKeepCompare

### [kp_compare](ReturnKeepCompare.lean#L43)

Theorem

```lean
theorem kp_compare (h : kp_loop K L A) (g : kp_loop U V B)
    (v : Equivalent (Links K) (Links U)) (x y : X) :
    (∃ a, ReadS A x x a ∧ ReadS B y y a) ↔
      Agree A B ∧ Agree (sh_table A) (sh_table B)
```

### [kp_independent](ReturnKeepCompare.lean#L65)

Theorem

```lean
theorem kp_independent (h : kp_loop K L A) (g : kp_loop K V B)
    (single : ∀ x y z t, K x y z → K x y t → z=t) :
    Agree A B ∧ Agree (sh_table A) (sh_table B)
```

## ReturnKeepCore

### [kp_complete_datum](ReturnKeepCore.lean#L39)

Theorem

```lean
theorem kp_complete_datum : Thin Q ∧ ir_datum Q ↔
    ∃ K L A, Equivalent Q (Links K) ∧ kp_loop K L A ∧ ptl_cells A
```

### [kp_record](ReturnKeepCore.lean#L54)

Theorem

```lean
theorem kp_record (h : kp_loop K L A) :
    ∃ e f o, ∀ n : Nat,
      fold_record A n (kp_loop K L A ∧ Start (Links K) e f o ∧
        ReturnsAt A e f o ∧ WholeComparison A ∧ Agree A (Dual (Links K) e true) ∧
        Agree (sh_table A) (Dual (Links K) e false) ∧ Partners A (sh_table A) e f o ∧
        (∀ a, dg_uniform A a ↔ a=e) ∧ IntrinsicChart A e f o ∧ PointLogic A ∧
        ((Thin (Links K) ∧ ir_datum (Links K)) ↔ ptl_cells A)) ∧
      fold_record A n (∀ k : Nat, ∀ P : Prop, fold_record A k P ↔ P)
```

### [kp_start_run](ReturnKeepCore.lean#L72)

Theorem

```lean
theorem kp_start_run (r : ReturnsAt K e f o) :
    ∃ L A, kp_loop (kp_seed (Links K) e o) L A ∧ Agree L K ∧ Agree A K ∧
      Subtable (kp_seed (Links K) e o) L ∧ ¬ Subtable L (kp_seed (Links K) e o)
```

## ReturnKeepModels

### [kp_model](ReturnKeepModels.lean#L39)

Theorem

```lean
theorem kp_model :
    ∃ (X : Type) (K L A : X → X → X → Prop) (e f o : X),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ ReturnsAt K e f o ∧
      kp_loop (kp_seed (Links K) e o) L A ∧ Agree L K ∧ Agree A K ∧
      Subtable (kp_seed (Links K) e o) L ∧ ¬ Subtable L (kp_seed (Links K) e o) ∧
      ptl_cells A ∧ ir_datum (Links K)
```

### [kp_gap](ReturnKeepModels.lean#L53)

Theorem

```lean
theorem kp_gap :
    ∃ (X : Type) (K L A : X → X → X → Prop) (e f o : X),
      kp_loop (kp_seed (Links K) e o) L A ∧ Agree L K ∧ Agree A K ∧
      Subtable (kp_seed (Links K) e o) L ∧ ¬ Subtable L (kp_seed (Links K) e o) ∧
      Partners K (sh_table K) e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) ∧
      ¬ ptl_cells A ∧ ¬ ir_datum (Links K)
```
