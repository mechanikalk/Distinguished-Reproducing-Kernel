# New statements and definitions

The statements use the local notation of the source modules. The links give the source lines. Every entry has an empty axiom list. The full dependency signatures, including imported declarations, are in [edge-audit.json](edge-audit.json).

## ReturnEdgePhase

### [er_back](ReturnEdgePhase.lean#L49)

Theorem

```lean
theorem er_back (g : lm_base Q e o) : sx_next Q (sx_quiet Q e) e
```

### [er_parity](ReturnEdgePhase.lean#L62)

Theorem

```lean
theorem er_parity (g : lm_base Q e o) {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) :
    (∀ x, sx_quiet Q e x → S x) ∨
      ((∀ x, sx_next Q (sx_quiet Q e) x → S x) ∧
       ∀ M N, sc_pair Q M N → sc_factor Q M (W M))
```

### [er_even](ReturnEdgePhase.lean#L82)

Theorem

```lean
theorem er_even (g : lm_base Q e o) {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (off : ∃ f, sx_quiet Q e f ∧ ¬ S f) :
    (∀ x, sx_next Q (sx_quiet Q e) x → S x) ∧
    ∀ M N, sc_pair Q M N → sc_factor Q M (W M)
```

## ReturnEdgeDecide

### [er_decide](ReturnEdgeDecide.lean#L49)

Theorem

```lean
theorem er_decide (g : lm_base Q e o) (x : X) : x=e ∨ x≠e
```

### [er_separate](ReturnEdgeDecide.lean#L65)

Theorem

```lean
theorem er_separate (g : lm_base Q e o) (h : ∀ k, Q e k → Q z k → z=e) :
    Aligned Q e z
```

## ReturnEdgePositive

### [er_project](ReturnEdgePositive.lean#L49)

Theorem

```lean
theorem er_project (g : lm_base Q e o) (a1 : Aligned Q e a) (a2 : Aligned Q e b)
    (ak : Q a k) (bk : Q b k) : a=b
```

### [er_positive](ReturnEdgePositive.lean#L62)

Theorem

```lean
theorem er_positive (g : lm_base Q e o) (ra : Radial Q e a) (ak : Q a k)
    (m : sc_pair Q M N)
    (h : ∀ A B, sc_pair Q A B → ∃ t v j, A e t ∧ M t v ∧ B k j ∧ Q v j) :
    ∀ A B, sc_pair Q A B → ∀ b, A a b ↔ ∃ t v, A e t ∧ M t v ∧ SameRow Q v b
```

### [er_positive_back](ReturnEdgePositive.lean#L87)

Theorem

```lean
theorem er_positive_back (_g : lm_base Q e o) (_ra : Radial Q e a) (ak : Q a k)
    (_m : sc_pair Q M N)
    (h : ∀ A B, sc_pair Q A B → ∀ b, A a b ↔ ∃ t v, A e t ∧ M t v ∧ SameRow Q v b) :
    ∀ A B, sc_pair Q A B → ∃ t v j, A e t ∧ M t v ∧ B k j ∧ Q v j
```

## ReturnEdgeWalk

### [er_walk](ReturnEdgeWalk.lean#L50)

Definition

```lean
def er_walk (Q : X → X → Prop) (F : (X → Prop) → X → Prop)
    (W : (X → X → Prop) → X → X → Prop) :=
  ∀ P : ((X → Prop) → X → Prop) → ((X → X → Prop) → X → X → Prop) → Prop,
    P (sx_next Q) (fun M => M) →
    (∀ H V, P H V → P (fun S => sx_next Q (H S)) (fun M => Chain (V M) M)) → P F W
```

### [er_cell](ReturnEdgeWalk.lean#L58)

Definition

```lean
def er_cell (Q : X → X → Prop) (e a k : X) :=
  ∃ F W M N, ∃ I : X → Prop, er_walk Q F W ∧ sc_pair Q M N ∧
    I e ∧ (∀ z, F I z → I z) ∧ (∀ z, I z → Q z k → z=a) ∧
    ∀ A B, sc_pair Q A B → ∃ t v j, A e t ∧ W M t v ∧ B k j ∧ Q v j ∧ F (Eq e) v
```

### [er_trials](ReturnEdgeWalk.lean#L65)

Definition

```lean
def er_trials (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ (∃ k, Q a k) ∧ ∀ k, Q a k → er_cell Q e a k
```

### [er_motion](ReturnEdgeWalk.lean#L70)

Theorem

```lean
theorem er_motion (r : er_walk Q Φ Ω) (m : sc_pair Q M N) :
    sc_pair Q (Ω M) (Ω N)
```

### [er_increase](ReturnEdgeWalk.lean#L74)

Theorem

```lean
theorem er_increase (r : er_walk Q Φ Ω) {I J : X → Prop} (le : ∀ z, I z → J z) :
    ∀ z, Φ I z → Φ J z
```

### [er_saturated](ReturnEdgeWalk.lean#L81)

Theorem

```lean
theorem er_saturated (r : er_walk Q Φ Ω) {I : X → Prop}
    (xv : Φ I x) (row : SameRow Q x v) : Φ I v
```

### [er_axis_cell](ReturnEdgeWalk.lean#L88)

Theorem

```lean
theorem er_axis_cell (c : er_cell Q e a k) :
    (∃ M N, sc_pair Q M N ∧ M e a) ∧ (∀ b, SameRow Q a b → b=a) ∧ Q a k
```

### [er_axis](ReturnEdgeWalk.lean#L97)

Theorem

```lean
theorem er_axis (h : er_trials Q e o) : pj_axis Q e o
```

## ReturnEdgeContact

### [er_contact](ReturnEdgeContact.lean#L51)

Definition

```lean
def er_contact (Q : X → X → Prop) (e a b : X) :=
  ∃ M N A B S k j u v, sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧
    rb_walk Q e b M S u v ∧ S u ∧ Q u k ∧ (∀ z, S z → Q z k → z=a) ∧ B k j ∧ Q v j
```

### [er_answers](ReturnEdgeContact.lean#L55)

Definition

```lean
def er_answers (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨ er_contact Q e a b
```

### [er_axis_of](ReturnEdgeContact.lean#L58)

Theorem

```lean
theorem er_axis_of (p : er_answers Q e o) : pj_axis Q e o
```

### [er_last](ReturnEdgeContact.lean#L70)

Theorem

```lean
theorem er_last {S : X → Prop} (h : sx_layer Q e S) (ne : ¬ Origin Q e) (se : S e) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q f e ∧ ∀ z, sx_quiet Q f z → S z
```

## ReturnEdgeStage

### [er_stage](ReturnEdgeStage.lean#L49)

Definition

```lean
def er_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o
```

### [er_stage_of](ReturnEdgeStage.lean#L53)

Theorem

```lean
theorem er_stage_of (g : lm_base Q e o) : er_stage Q e o
```

### [er_axes](ReturnEdgeStage.lean#L57)

Theorem

```lean
theorem er_axes (g : er_stage Q e o) : AxisOrbit (sx_edges Q e o) e o
```

### [er_distinct](ReturnEdgeStage.lean#L68)

Theorem

```lean
theorem er_distinct (g : er_stage Q e o) : DistinctAxis Q e
```

### [er_split](ReturnEdgeStage.lean#L82)

Theorem

```lean
theorem er_split (g : er_stage Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x
```

### [er_resolve](ReturnEdgeStage.lean#L94)

Theorem

```lean
theorem er_resolve (g : er_stage Q e o) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y
```

## ReturnEdgeOrigin

### [er_seed](ReturnEdgeOrigin.lean#L49)

Definition

```lean
def er_seed (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ (∃ M, ex_shift Q e o M ∧ ¬ M e e) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ er_answers Q e o
```

### [er_seed_live](ReturnEdgeOrigin.lean#L53)

Theorem

```lean
theorem er_seed_live (g : er_seed Q e o) : ¬ Origin Q e ∧ e≠o
```

### [er_seed_contact](ReturnEdgeOrigin.lean#L57)

Theorem

```lean
theorem er_seed_contact (g : er_seed Q e o) : er_contact Q e e e
```

### [er_seed_all](ReturnEdgeOrigin.lean#L61)

Theorem

```lean
theorem er_seed_all (g : er_seed Q e o) (x : X) : Aligned Q x o
```

### [er_seed_row](ReturnEdgeOrigin.lean#L79)

Theorem

```lean
theorem er_seed_row (g : er_seed Q e o) (ok : Q o k) (xk : Q x k) :
    SameRow Q x o
```

### [er_seed_rich](ReturnEdgeOrigin.lean#L89)

Theorem

```lean
theorem er_seed_rich (g : er_seed Q e o) :
    ¬ (∀ x y, Q e x → Q e y → SameRow Q x y)
```

### [er_seed_off](ReturnEdgeOrigin.lean#L116)

Theorem

```lean
theorem er_seed_off (g : er_seed Q e o) (p : sc_pair Q M N) (ea : M e a) : ¬ Q o a
```

### [er_seed_loop](ReturnEdgeOrigin.lean#L126)

Theorem

```lean
theorem er_seed_loop (g : er_seed Q e o) : ¬ Q o o
```

### [er_seed_origin](ReturnEdgeOrigin.lean#L147)

Theorem

```lean
theorem er_seed_origin (g : er_seed Q e o) : Origin Q o
```

## ReturnEdgeLayers

### [er_layers](ReturnEdgeLayers.lean#L50)

Theorem

```lean
theorem er_layers (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z) (x : X) :
    (sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    (sx_next Q (Aligned Q e) x ↔ sx_quiet Q e x)
```

### [er_alternate](ReturnEdgeLayers.lean#L75)

Theorem

```lean
theorem er_alternate (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z)
    {S : X → Prop} {W : (X → X → Prop) → X → X → Prop} (run : sc_run Q e S W) :
    (∀ z, S z ↔ sx_quiet Q e z) ∨ (∀ z, S z ↔ Aligned Q e z)
```

### [er_square](ReturnEdgeLayers.lean#L89)

Theorem

```lean
theorem er_square (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z)
    {S : X → Prop} {W : (X → X → Prop) → X → X → Prop} (run : sc_run Q e S W)
    (sa : S a) (na : ¬ Origin Q a) (ea : Aligned Q e a) :
    ∀ M N, sc_pair Q M N → sc_factor Q M (W M)
```

## ReturnEdgeInvariant

### [er_run](ReturnEdgeInvariant.lean#L51)

Theorem

```lean
theorem er_run (g : lm_base Q e o) (r : er_walk Q Φ Ω) :
    ∃ S, sc_run Q e S Ω ∧ ∀ z, Φ (Eq e) z ↔ S z
```

### [er_invariant](ReturnEdgeInvariant.lean#L66)

Theorem

```lean
theorem er_invariant (g : lm_base Q e o) (r : er_walk Q Φ Ω) {I : X → Prop}
    (ie : I e) (step : ∀ z, Φ I z → I z) : ∀ z, sx_next Q (sx_quiet Q e) z → I z
```

### [er_rank](ReturnEdgeInvariant.lean#L90)

Theorem

```lean
theorem er_rank (g : lm_base Q e o)
    (h : ∀ k, Q e k → er_cell Q e e k) (z : X)
    (p : sx_next Q (sx_quiet Q e) z) : Aligned Q e z
```

### [er_at_ref](ReturnEdgeInvariant.lean#L98)

Theorem

```lean
theorem er_at_ref (g : lm_base Q e o) (h : er_trials Q e o) :
    ∀ k, Q e k → er_cell Q e e k
```

### [er_turn](ReturnEdgeInvariant.lean#L103)

Theorem

```lean
theorem er_turn (g : lm_base Q e o) (h : er_trials Q e o) : sx_return Q e
```

## ReturnEdgePairs

### [er_keep](ReturnEdgePairs.lean#L52)

Definition

```lean
def er_keep (Q : X → X → Prop) (e a k : X) (F : (X → Prop) → X → Prop) :=
  ∃ I : X → Prop, I e ∧ (∀ z, F I z → I z) ∧ ∀ z, I z → Q z k → z=a
```

### [er_guard](ReturnEdgePairs.lean#L57)

Definition

```lean
def er_guard (Q : X → X → Prop) (e : X) :=
  ∀ k, Q e k → ∃ F W, er_walk Q F W ∧ er_keep Q e e k F
```

### [er_match](ReturnEdgePairs.lean#L62)

Definition

```lean
def er_match (Q : X → X → Prop) (e a b : X) :=
  ∃ F W M N A B k j u v,
    er_walk Q F W ∧ sc_pair Q M N ∧ sc_pair Q A B ∧ A e b ∧
    er_keep Q e a k F ∧ W M e u ∧ F (Eq e) u ∧ Q u k ∧
    W M b v ∧ B k j ∧ Q v j
```

### [er_pairs](ReturnEdgePairs.lean#L68)

Definition

```lean
def er_pairs (Q : X → X → Prop) (e o : X) :=
  ∀ a b, Radial Q e a → Radial Q e b → a=o ∨ b=o ∨ er_match Q e a b
```

### [er_guard_of](ReturnEdgePairs.lean#L71)

Theorem

```lean
theorem er_guard_of (g : lm_base Q e o) (h : er_trials Q e o) : er_guard Q e
```

### [er_pairs_of](ReturnEdgePairs.lean#L76)

Theorem

```lean
theorem er_pairs_of (h : er_trials Q e o) : er_pairs Q e o
```

### [er_pin](ReturnEdgePairs.lean#L88)

Theorem

```lean
theorem er_pin (r : er_walk Q Φ Ω) (p : er_keep Q e a k Φ)
    (su : Φ (Eq e) u) (uk : Q u k) : u=a ∧ ∀ b, SameRow Q a b → b=a
```

### [er_access](ReturnEdgePairs.lean#L95)

Theorem

```lean
theorem er_access (h : er_pairs Q e o) : pj_axis Q e o
```

### [er_direction](ReturnEdgePairs.lean#L104)

Theorem

```lean
theorem er_direction (g : lm_base Q e o) (h : er_guard Q e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

## ReturnEdgeRecover

### [er_diagram](ReturnEdgeRecover.lean#L51)

Theorem

```lean
theorem er_diagram (g : lm_base Q e o) (h : er_guard Q e)
    (_ra : Radial Q e a) (rb : Radial Q e b) (c : er_match Q e a b) :
    ∃ H J A B t w v, sc_pair Q H J ∧ sc_pair Q A B ∧ A e b ∧ A a v ∧
      H e t ∧ H t a ∧ H b w ∧ H w v
```

### [er_squares](ReturnEdgeRecover.lean#L69)

Theorem

```lean
theorem er_squares (g : lm_base Q e o) (h : er_guard Q e) (p : er_pairs Q e o) :
    rb_square Q e o
```

### [er_local](ReturnEdgeRecover.lean#L73)

Theorem

```lean
theorem er_local (g : lm_base Q e o) (h : er_guard Q e) (p : er_pairs Q e o) :
    rb_local Q e o
```

### [er_recover](ReturnEdgeRecover.lean#L94)

Theorem

```lean
theorem er_recover (g : lm_base Q e o) (h : er_guard Q e) (p : er_pairs Q e o) :
    lm_law Q e o
```

## ReturnEdgeRebuild

### [er_two](ReturnEdgeRebuild.lean#L48)

Theorem

```lean
theorem er_two (Q : X → X → Prop) :
    er_walk Q (fun I => sx_next Q (sx_next Q I)) (fun M => Chain M M)
```

### [er_closed](ReturnEdgeRebuild.lean#L52)

Theorem

```lean
theorem er_closed (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_next Q (Aligned Q e)) z → Aligned Q e z
```

### [er_end](ReturnEdgeRebuild.lean#L58)

Theorem

```lean
theorem er_end (g : lm_base Q e o)
    (h : ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z)
    (ez : Aligned Q e z) : sx_next Q (sx_next Q (Eq e)) z
```

### [er_guard_iff](ReturnEdgeRebuild.lean#L65)

Theorem

```lean
theorem er_guard_iff (g : lm_base Q e o) :
    er_guard Q e ↔ ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

### [er_rebuild](ReturnEdgeRebuild.lean#L74)

Theorem

```lean
theorem er_rebuild (l : lm_law Q e o) : er_trials Q e o
```

## ReturnEdgeSingle

### [er_reverse](ReturnEdgeSingle.lean#L50)

Theorem

```lean
theorem er_reverse (g : er_stage Q e o) (ny : ¬ Origin Q y)
    (xy : sx_quiet Q x y) : sx_quiet Q y x
```

### [er_line_test](ReturnEdgeSingle.lean#L58)

Theorem

```lean
theorem er_line_test (g : er_stage Q e o) (nx : ¬ Origin Q x) (k : X) :
    (∃ t, Radial Q x t ∧ Q k t) ∨ sx_quiet Q x k
```

### [er_along](ReturnEdgeSingle.lean#L75)

Theorem

```lean
theorem er_along (g : er_stage Q e o) (nx : ¬ Origin Q x)
    (nt : ¬ Origin Q t) (xt : Radial Q x t) (q : sx_quiet Q f x) : sx_quiet Q f t
```

### [er_one_line](ReturnEdgeSingle.lean#L89)

Theorem

```lean
theorem er_one_line (g : er_stage Q e o) (ek : Q e k)
    (nf : ¬ Origin Q f) (fe : sx_quiet Q f e)
    (pin : ∀ z, sx_quiet Q f z → Q z k → z=e) :
    ∀ z, sx_quiet Q f z → Aligned Q e z
```

### [er_one](ReturnEdgeSingle.lean#L119)

Theorem

```lean
theorem er_one (g : er_stage Q e o) (ek : Q e k)
    (pin : ∀ z, sx_next Q (sx_quiet Q e) z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

### [er_only_pair](ReturnEdgeSingle.lean#L125)

Theorem

```lean
theorem er_only_pair (g : lm_base Q e o) (c : er_match Q e e e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

## ReturnEdgePropagate

### [er_on_line](ReturnEdgePropagate.lean#L47)

Theorem

```lean
theorem er_on_line (g : er_stage Q e o) (x y : X)
    (ex : Aligned Q e x) (ey : Aligned Q e y) : Aligned Q x y
```

### [er_turn_quiet](ReturnEdgePropagate.lean#L58)

Theorem

```lean
theorem er_turn_quiet (g : er_stage Q e o) (nf : ¬ Origin Q f) :
    ∃ D, Bridge Q Q D ∧ ∀ x u, D x u → (sx_quiet Q f x ↔ sx_quiet Q e u)
```

### [er_propagate](ReturnEdgePropagate.lean#L74)

Theorem

```lean
theorem er_propagate (g : er_stage Q e o) (nf : ¬ Origin Q f)
    (only : ∀ z, sx_quiet Q f z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

## ReturnEdgeUnify

### [er_one_time](ReturnEdgeUnify.lean#L53)

Theorem

```lean
theorem er_one_time (g : er_stage Q e o) {S : X → Prop}
    (r : sx_layer Q e S) (se : S e) (ek : Q e k)
    (pin : ∀ z, S z → Q z k → z=e) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z
```

### [er_reference](ReturnEdgeUnify.lean#L61)

Theorem

```lean
theorem er_reference (g : lm_base Q e o) (c : er_contact Q e e e) :
    er_guard Q e
```

### [er_default](ReturnEdgeUnify.lean#L68)

Theorem

```lean
theorem er_default (g : lm_base Q e o) (p : er_answers Q e o) : er_guard Q e
```

### [er_normalize](ReturnEdgeUnify.lean#L75)

Theorem

```lean
theorem er_normalize (g : lm_base Q e o) (h : er_guard Q e)
    (ra : Radial Q e a) (c : er_contact Q e a b) : er_match Q e a b
```

### [er_upgrade](ReturnEdgeUnify.lean#L88)

Theorem

```lean
theorem er_upgrade (g : lm_base Q e o) (p : er_answers Q e o) : er_pairs Q e o
```

### [er_law](ReturnEdgeUnify.lean#L91)

Theorem

```lean
theorem er_law (g : lm_base Q e o) (p : er_answers Q e o) : lm_law Q e o
```

### [er_answers_of](ReturnEdgeUnify.lean#L94)

Theorem

```lean
theorem er_answers_of (l : lm_law Q e o) : er_answers Q e o
```

## ReturnEdgeFlow

### [er_flow](ReturnEdgeFlow.lean#L50)

Definition

```lean
def er_flow (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧
    er_answers Q e o ∧ ∀ x, Radial Q e x → ¬ M x x
```

### [er_stage_seed](ReturnEdgeFlow.lean#L55)

Theorem

```lean
theorem er_stage_seed (g : er_seed Q e o) : er_stage Q e o
```

### [er_initial](ReturnEdgeFlow.lean#L62)

Theorem

```lean
theorem er_initial (g : er_seed Q e o) : ct_axis Q e o
```

### [er_dichotomy](ReturnEdgeFlow.lean#L73)

Theorem

```lean
theorem er_dichotomy (g : er_seed Q e o) (m : ex_shift Q e o M) :
    (∃ x, Radial Q e x ∧ M x x) ∨ gr_return Q e o M
```

### [er_forward](ReturnEdgeFlow.lean#L87)

Theorem

```lean
theorem er_forward (h : er_flow Q e o M) : gr_return Q e o M
```

### [er_backward](ReturnEdgeFlow.lean#L92)

Theorem

```lean
theorem er_backward (h : gr_return Q e o M) : er_flow Q e o M
```

### [er_return](ReturnEdgeFlow.lean#L96)

Theorem

```lean
theorem er_return : er_flow Q e o M ↔ gr_return Q e o M
```

## ReturnEdgeGrowth

### [er_fresh](ReturnEdgeGrowth.lean#L49)

Definition

```lean
def er_fresh (Q : X → X → Prop) (e : X) (M : X → X → Prop) :=
  ∀ x, Radial Q e x → ∃ y k,
    (∀ P : X → Prop, P x → (∀ u v, P u → M u v → P v) → P y) ∧ Q y k ∧ ¬ Q x k
```

### [er_never](ReturnEdgeGrowth.lean#L53)

Theorem

```lean
theorem er_never (sy : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M)
    (fresh : er_fresh Q e M) : ∀ x, Radial Q e x → ¬ M x x
```

### [er_window](ReturnEdgeGrowth.lean#L63)

Theorem

```lean
theorem er_window (h : gr_return Q e o M) (x : X) (n : Nat) :
    ∃ i t, (i=n+1 ∨ i=n+2) ∧ Radial Q e t ∧
      ∀ j z, gr_path M x j z → (Q z t ↔ j=i)
```

### [er_past](ReturnEdgeGrowth.lean#L75)

Theorem

```lean
theorem er_past (h : gr_return Q e o M) (x : X) (n : Nat) :
    ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path M x i y ∧ Radial Q e t ∧ Q y t ∧
      (∀ z, gr_past Q M x n z → ¬ Q z t) ∧
      ∀ j z, gr_path M x j z → (Q z t ↔ j=i)
```

### [er_fresh_of](ReturnEdgeGrowth.lean#L90)

Theorem

```lean
theorem er_fresh_of (h : gr_return Q e o M) : er_fresh Q e M
```

### [er_growth](ReturnEdgeGrowth.lean#L98)

Theorem

```lean
theorem er_growth (g : er_flow Q e o M) (x : X) (n : Nat) :
    let S := gr_past Q M x n
    let T := gr_past Q M x (n+1)
    (∀ u, S u → T u) ∧
    (∀ K : X → X → X → Prop, ∀ u v w, S u → S v → S w →
      (Growth.Seen K T u v w ↔ Growth.Seen K S u v w)) ∧
    (∃ y, T y ∧ ¬ S y ∧ ∀ z, (T z ∧ ¬ S z) ↔ SameRow Q y z) ∧
    ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path M x i y ∧ Radial Q e t ∧ Q y t ∧
      (∀ z, S z → ¬ Q z t) ∧ ∀ j z, gr_path M x j z → (Q z t ↔ j=i)
```

## ReturnEdgeDatum

### [er_process](ReturnEdgeDatum.lean#L49)

Definition

```lean
def er_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧
    er_answers Q e o ∧ er_fresh Q e M
```

### [er_test](ReturnEdgeDatum.lean#L54)

Definition

```lean
def er_test (Q : X → X → Prop) (e o : X) (D M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧ er_process (ProbeHit Q D) e o M
```

### [er_datum](ReturnEdgeDatum.lean#L57)

Definition

```lean
def er_datum (Q : X → X → Prop) := ∃ e o D M, er_test Q e o D M
```

### [er_progress](ReturnEdgeDatum.lean#L59)

Theorem

```lean
theorem er_progress : er_process Q e o M ↔ er_flow Q e o M
```

### [er_same_motion](ReturnEdgeDatum.lean#L66)

Theorem

```lean
theorem er_same_motion : er_process Q e o M ↔ gr_return Q e o M
```

### [er_geometry](ReturnEdgeDatum.lean#L69)

Theorem

```lean
theorem er_geometry : (∃ M, er_process Q e o M) ↔ lm_law Q e o
```

### [er_marked](ReturnEdgeDatum.lean#L72)

Theorem

```lean
theorem er_marked : (∃ M, er_test Q e o D M) ↔ lm_test Q e o D
```

### [er_exact](ReturnEdgeDatum.lean#L81)

Theorem

```lean
theorem er_exact : er_datum Q ↔ lm_datum Q
```

### [er_projective](ReturnEdgeDatum.lean#L84)

Theorem

```lean
theorem er_projective : er_datum Q ↔ pj_datum Q
```

### [er_solution](ReturnEdgeDatum.lean#L86)

Theorem

```lean
theorem er_solution : er_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K)
```

### [er_equation](ReturnEdgeDatum.lean#L89)

Theorem

```lean
theorem er_equation :
    rf_solution Q e K L ↔ (∃ o D M, er_test Q e o D M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)
```

### [er_respond](ReturnEdgeDatum.lean#L94)

Theorem

```lean
theorem er_respond (p : er_test Q e o D M) : rf_solution Q e (Dual Q e true) (Dual Q e false)
```

### [er_invert](ReturnEdgeDatum.lean#L97)

Theorem

```lean
theorem er_invert (p : rf_solution Q e K L) : ∃ o D M, er_test Q e o D M
```

## ReturnEdgeFreeze

### [er_base_answers](ReturnEdgeFreeze.lean#L47)

Theorem

```lean
theorem er_base_answers (l : gr_base Q e o M) : er_answers Q e o
```

### [er_freeze](ReturnEdgeFreeze.lean#L68)

Theorem

```lean
theorem er_freeze (h : er_flow Q e o M) :
    ∃ a N, Radial Q e a ∧ a≠e ∧ ex_shift Q a o N ∧
      (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q a y) ∧
      er_answers Q a o ∧
      (∀ n, ∃ z, gr_past Q N o (n+1) z ∧ ¬ gr_past Q N o n z) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ er_fresh Q a N ∧ ¬ ∃ i T, er_flow Q a i T
```

## ReturnEdgeChart

### [er_chart_fresh](ReturnEdgeChart.lean#L49)

Theorem

```lean
theorem er_chart_fresh (s : Start Q e f o) (c : tr_chart Q e o M) :
    er_fresh Q e M
```

## ReturnEdgeRecord

### [er_joint](ReturnEdgeRecord.lean#L51)

Theorem

```lean
theorem er_joint (p : er_process Q e o M) :
    Origin Q o ∧ tr_step Q e o M ∧ pj_axis Q e o ∧
    lm_support Q e ∧ lm_bound Q e ∧ lm_mobile Q e ∧
    er_guard Q e ∧ er_trials Q e o ∧
    (∀ z, sx_next Q (sx_quiet Q e) z ↔ Aligned Q e z) ∧
    sc_read Q e o (fun H => Chain H H) ∧
    lm_echo Q e (Dual Q e true)
```

### [er_unique](ReturnEdgeRecord.lean#L65)

Theorem

```lean
theorem er_unique {R' : X → X → Prop} (p : er_test Q e o D M) (q : er_test Q a b N R') :
    o=b ∧ (∃ T, Bridge Q Q T ∧ T e a) ∧
    ∀ x y z, D x y → N x z → SameRow Q y z
```

### [er_record](ReturnEdgeRecord.lean#L70)

Theorem

```lean
theorem er_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∃ o D M, er_test Q e o D M ∧ Equivalent (ProbeHit Q D) (Links K) ∧
        tr_step (ProbeHit Q D) e o M ∧ sc_read (ProbeHit Q D) e o (fun H => Chain H H) ∧
        ∀ x i, ∃ j y t, (j=i+1 ∨ j=i+2) ∧ gr_path M x j y ∧ Radial (ProbeHit Q D) e t ∧
          ProbeHit Q D y t ∧ ∀ z, gr_past (ProbeHit Q D) M x i z → ¬ ProbeHit Q D z t) ∧
      (∃ a D M, er_test (Links K) e a D M) ∧ (∃ b D M, er_test (Links L) e b D M) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), er_datum R ↔ pj_datum R) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
        rf_solution R E A B ↔ (∃ O D M, er_test R E O D M) ∧
          Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P))))
```

## ReturnEdgeExamples

### [er_no_match](ReturnEdgeExamples.lean#L51)

Theorem

```lean
theorem er_no_match :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop),
      (∀ x y, Links K x y → Links K y x) ∧ ex_shift (Links K) e o M ∧
      (∀ x, ∃ y D, sc_turn (Links K) D ∧ D o o ∧ D x y ∧ Aligned (Links K) e y) ∧
      er_fresh (Links K) e M ∧ Expands K K ∧ (∀ u, dg_uniform K u ↔ u=e) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧ ¬ er_answers (Links K) e o
```

### [er_missing](ReturnEdgeExamples.lean#L67)

Theorem

```lean
theorem er_missing :
    ∃ (X : Type) (Q : X → X → Prop) (e f o i : X),
      er_datum Q ∧ rf_law Q e o ∧ Start Q e f o ∧ AxialPhase Q e f o i ∧
      hr_unbounded Q e f ∧ ¬ (hr_hit Q e o ∧ sd_fixed Q e f o)
```

### [er_examples](ReturnEdgeExamples.lean#L74)

Theorem

```lean
theorem er_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (C : Y → Y → Y → Prop)
      (e f d : X) (E F b : Y),
      er_datum (Links K) ∧ er_datum (Links C) ∧
      rf_solution (Links K) e K (cs_face_other K) ∧
      rf_solution (Links C) E C (cs_face_other C) ∧
      Plus (Links K) e f e e d ∧ Plus (Links C) E F E E b ∧
      ¬ bs_open (Links K) (cs_face_other K) d ∧ bs_open (Links C) (cs_face_other C) b
```
