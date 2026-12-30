import Init

/-!
A small standalone companion to “Logic must reproduce”.
Sections 1-3 do not introduce incidence. Section 4 tests the first return,
using copies of the exact local predicates of the project. No geometry,
classical choice, or particular evaluation algorithm is used in the proofs.
The account of logical authority is not an assumption of this file.
-/
set_option autoImplicit false
namespace Renewal

/-! ## 1. What complete production of the domain says about an update. -/
variable {X : Type} {f : X → X} {D : X → Prop}

def Produced (f : X → X) (D : X → Prop) (y : X) : Prop :=
  ∃ x, D x ∧ f x = y

def Full (f : X → X) (D : X → Prop) : Prop :=
  ∀ y, D y ↔ Produced f D y

theorem next_admitted (h : Full f D) {x : X} (hx : D x) : D (f x) :=
  (h _).mpr ⟨x,hx,rfl⟩

/-- Fix a candidate update. The union of all full domains is itself full.
    This is a maximum, not a claim that every admissible domain is maximal. -/
def Largest (f : X → X) (x : X) : Prop :=
  ∃ A : X → Prop, Full f A ∧ A x

theorem largest_full (f : X → X) :
    Full f (Largest f) ∧ (∀ A, Full f A → ∀ x, A x → Largest f x) := by
  refine ⟨?_,fun A h x hx => ⟨A,h,hx⟩⟩
  intro y
  constructor
  · rintro ⟨A,h,hy⟩
    obtain ⟨x,hx,e⟩ := (h y).mp hy
    exact ⟨x,⟨A,h,hx⟩,e⟩
  · rintro ⟨x,⟨A,h,hx⟩,e⟩
    exact ⟨A,h,(h y).mpr ⟨x,hx,e⟩⟩

/-- When the complete next state equals the returned rule, exact return
    is idempotence. Prior production then makes the update stationary. -/
theorem no_motion (h : Full f D) (twice : ∀ x, D x → f (f x) = f x) :
    ∀ y, D y → f y = y := by
  intro y hy
  obtain ⟨x,hx,eq⟩ := (h y).mp hy
  exact eq ▸ twice x hx

/-- Even a possibly lossy observation which is stable along every step
    forces stationarity if it separates admitted states. -/
theorem visible_change {R : Type} (read : X → R) (h : Full f D)
    (stable : ∀ x, D x → read (f x) = read x)
    (separates : ∀ x y, D x → D y → read x = read y → x = y) :
    ∀ x, D x → f x = x :=
  fun x hx => separates _ _ (next_admitted h hx) hx (stable x hx)

/-! ## 2. Which tests see a distinction? -/
variable {Edge : X → X → Prop}

/-- A test having a uniform answer, expressed without deciding the answer. -/
def Uniform (P : X → Prop) := ∀ a b, P a ↔ P b

def SomeNext (E : X → X → Prop) (P : X → Prop) (x : X) :=
  ∃ y, E x y ∧ P y

def EveryNext (E : X → X → Prop) (P : X → Prop) (x : X) :=
  ∀ y, E x y → P y

theorem next_tests (total : ∀ x, ∃ y, Edge x y) (P : X → Prop) (u : Uniform P) :
    (∀ x, SomeNext Edge P x ↔ P x) ∧ (∀ x, EveryNext Edge P x ↔ P x) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := total x
    exact ⟨fun ⟨z,_,pz⟩ => (u z x).mp pz,fun px => ⟨y,xy,(u x y).mp px⟩⟩
  · intro x
    obtain ⟨y,xy⟩ := total x
    exact ⟨fun all => (u y x).mp (all y xy),fun px z _ => (u x z).mp px⟩

/-- Once a family of tests is specified, the full answers give exactly
    the coarsest identification allowing ALL tests to be read consistently. -/
def Indist {I : Type} (p : I → X → Prop) (x y : X) := ∀ i, p i x ↔ p i y

theorem exact_substitution {I Y : Type} (p : I → X → Prop) (code : X → Y) :
    (∃ read : I → Y → Prop, ∀ i x, read i (code x) ↔ p i x) ↔
      ∀ x y, code x = code y → Indist p x y := by
  constructor
  · rintro ⟨r,h⟩ x y e i
    exact (h i x).symm.trans ((show r i (code x) ↔ r i (code y) from
      e ▸ Iff.rfl).trans (h i y))
  · intro good
    refine ⟨fun i y => ∃ x, code x = y ∧ p i x,?_⟩
    intro i x
    exact ⟨fun ⟨z,h,pz⟩ => (good z x h i).mp pz,fun px => ⟨x,rfl,px⟩⟩

/-! ## 3. Exact transfer of the two roles of a successor. -/
def Onto (f : X → X) := ∀ y, ∃ x, f x = y
def Cancels (f : X → X) := ∀ a b, f a = f b → a = b
def Roles (f d : X → X) := ∀ x t, f x = t ↔ f t = d x

theorem roles_iff (past : Onto f) (d : X → X) :
    Roles f d ↔ Cancels f ∧ ∀ x, d x = f (f x) := by
  constructor
  · intro h
    have square : ∀ x, d x = f (f x) := fun x => ((h x _).mp rfl).symm
    refine ⟨?_,square⟩
    intro a b ab
    obtain ⟨x,e⟩ := past a
    exact e.symm.trans ((h x b).mpr
      (ab.symm.trans ((congrArg f e.symm).trans (square x).symm)))
  · rintro ⟨cancel,square⟩ x t
    exact ⟨fun e => (congrArg f e.symm).trans (square x).symm,
      fun h => cancel _ _ ((square x).symm.trans h.symm)⟩

theorem role_symmetry {Q : X → X → Prop} {d : X → X}
    (h : ∀ x y, Q x y ↔ Q y (d x)) : ∀ x y, Q x y ↔ Q (d x) (d y) :=
  fun x y => (h x y).trans (h y (d x))

theorem reciprocal_iff {Q : X → X → Prop} {d : X → X}
    (h : ∀ x y, Q x y ↔ Q y (d x)) :
    (∀ x y, Q x y ↔ Q y x) ↔ (∀ x t, Q t (d x) ↔ Q t x) :=
  ⟨fun sym x t => (h x t).symm.trans (sym x t),
   fun cols x t => (h x t).trans (cols x t)⟩

/-- A nontrivial two-way change of roles forces four different positions
    in a deterministic successor orbit. It does not force a metric. -/
theorem four_positions {d : X → X} (roles : Roles f d)
    (twice : ∀ x, d (d x) = x) (x : X) (moved : d x ≠ x) :
    f (f (f (f x))) = x ∧ f x ≠ x ∧ f (f x) ≠ x ∧ f (f (f x)) ≠ x := by
  have sq : ∀ a, f (f a) = d a := fun a => (roles a _).mp rfl
  have two : f (f x) ≠ x := fun e => moved ((sq x).symm.trans e)
  have four := (sq (f (f x))).trans ((congrArg d (sq x)).trans (twice x))
  have one : f x ≠ x := fun e => two ((congrArg f e).trans e)
  exact ⟨four,one,two,fun e => one ((congrArg f e).symm.trans four)⟩

end Renewal

/-! ## 4. A necessary condition on a proposed comparison.
    Definitions extracted from the local sources, checked by verify.py. -/
namespace Contact

variable {X : Type} (Q : X → X → Prop)

/-- Two names have the same row. -/
def Row (x y : X) := ∀ t, Q x t ↔ Q y t

/-- (4) The direction determined by k. -/
def A (k x : X) := Row Q x k ∨ ¬ ∃ t, Q k t ∧ Q x t

/-- (5) Agreement in that direction. -/
def Agree (k x y : X) := ∀ t, A Q k t → (Q x t ↔ Q y t)

end Contact
namespace Renewal
variable {X : Type} {Q : X → X → Prop}

def Origin (P : X → X → Prop) (x : X) : Prop := ∀ y, ¬ P x y

/-- Joint projection uses a direction on which f is silent and k is not.
    There is no prescribed positive entry for the reading by k. -/
def ActiveLink (Q : X → X → Prop) (x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ e, Q e e → ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, ¬ (∀ t, Contact.A Q e t → ¬ Q k t) → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)

def Projection (Q : X → X → Prop) : Prop :=
  ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z

def HasYes (Q : X → X → Prop) : Prop := ∃ x y, Q x y
def Rectangular (Q : X → X → Prop) : Prop :=
  ∀ x y a b, Q x a → Q y a → Q x b → Q y b

theorem blank (n : HasYes Q) (p : Projection Q) : ∃ o, Origin Q o := by
  obtain ⟨x,y,xy⟩ := n
  obtain ⟨o,_,_,zero,_⟩ := (p x x y).mp xy
  exact ⟨o,zero⟩

/-- No choosing a first projection from an implicit path. Use the invariant
    "a blank second component supplies a live silent probe" instead. -/
theorem silent (n : HasYes Q) (p : Projection Q) :
    ∃ e f i, Q e e ∧ Q f i ∧ ∀ t, Contact.A Q e t → ¬ Q f t := by
  obtain ⟨x,y,xy⟩ := n
  obtain ⟨o,d,_,zero,link,_⟩ := (p x x y).mp xy
  let P := ∃ e f i, Q e e ∧ Q f i ∧ ∀ t, Contact.A Q e t → ¬ Q f t
  have inv := link (fun _ s => Origin Q s → P)
    (fun e ee f i fi quiet _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ _ => ⟨e,f,i,ee,fi,quiet⟩,fun _ _ => ⟨e,f,i,ee,fi,quiet⟩⟩)
  exact (inv.mp (fun ox => False.elim (ox y xy))) zero

theorem no_rectangle_law (n : HasYes Q) (p : Projection Q) :
    ¬ Rectangular Q := by
  intro r
  obtain ⟨e,f,i,_,fi,quiet⟩ := silent n p
  apply quiet i _ fi
  right
  rintro ⟨a,ea,ia⟩
  exact quiet i (.inl (fun b =>
    ⟨r i e a b ia ea,r e i a b ea ia⟩)) fi

theorem no_partial_function (n : HasYes Q) (p : Projection Q)
    (single : ∀ x a b, Q x a → Q x b → a = b) : False := by
  apply no_rectangle_law n p
  intro x y a b xa ya xb
  exact (single x a b xa xb) ▸ ya

theorem no_code_match {Y : Type} (n : HasYes Q) (p : Projection Q)
    (u v : X → Y) (matchQ : ∀ x t, Q x t ↔ u x = v t) : False := by
  apply no_rectangle_law n p
  intro x y a b xa ya xb
  exact (matchQ y b).mpr (((matchQ y a).mp ya).trans
    (((matchQ x a).mp xa).symm.trans ((matchQ x b).mp xb)))

/-- No nonempty invariant observation on a single transitive orbit. -/
theorem no_transitive_action (n : HasYes Q) (p : Projection Q)
    (moves : ∀ a b, ∃ g : X → X, g a = b ∧ ∀ x y, Q x y → Q (g x) (g y)) :
    False := by
  obtain ⟨o,zero⟩ := blank n p
  obtain ⟨x,y,xy⟩ := n
  obtain ⟨g,h,keep⟩ := moves x o
  exact zero (g y) (h ▸ keep x y xy)

/-! ## 5. No test shared by all the live rows. -/
variable {x y z t r s u v : X}

theorem link_reverse (l : ActiveLink Q x y u v) : ActiveLink Q u v x y :=
  fun B h => (l B h).symm

theorem link_trans (l : ActiveLink Q x y u v) (m : ActiveLink Q u v r s) :
    ActiveLink Q x y r s := fun B h => (l B h).trans (m B h)

theorem symmetry (p : Projection Q) (xy : Q x y) : Q y x := by
  obtain ⟨_,_,a,_,_,_,ya⟩ := (p x x y).mp xy
  obtain ⟨o,d,_,zero,l,_⟩ := (p x y a).mp ya
  exact (p x y x).mpr ⟨o,d,y,zero,l,link_reverse l,xy⟩

theorem no_transitive_comparison (n : HasYes Q) (p : Projection Q)
    (tr : ∀ a b c, Q a b → Q b c → Q a c) : False := by
  apply no_rectangle_law n p
  exact fun a b c d ac bc ad => tr b a d (tr b c a bc (symmetry p ac)) ad

theorem link_cancellation (p : Projection Q) (l : ActiveLink Q x r x s)
    (rt : Q r t) : Q s t := by
  obtain ⟨o,d,a,zero,first,last,ta⟩ := (p x r t).mp rt
  exact (p x s t).mpr ⟨o,d,a,zero,link_trans (link_reverse l) first,last,ta⟩

def Live (Q : X → X → Prop) (r : X) := ∃ t, Q r t
def Common (Q : X → X → Prop) (d : X) := ∀ r, Live Q r → Q r d

theorem agree_at_common {d : X} (p : Projection Q) (all : Common Q d)
    (a : Live Q x) (b : Live Q y) : Contact.Agree Q d x y := by
  intro t h
  cases h with
  | inl row =>
    exact ⟨fun _ => symmetry p ((row y).mpr (symmetry p (all y b))),
           fun _ => symmetry p ((row x).mpr (symmetry p (all x a)))⟩
  | inr disj =>
    have absent : ∀ z, ¬ Q z t := by
      intro z zt
      have dz := symmetry p (all z ⟨t,zt⟩)
      exact disj ⟨z,dz,symmetry p zt⟩
    exact ⟨fun h => (absent x h).elim,fun h => (absent y h).elim⟩

/-- In the presence of a common yes, any two live rows agreeing in a
    silent direction can be projected together to the identical pair. -/
theorem diagonal_link {d e f i : X} (p : Projection Q) (all : Common Q d)
    (ee : Q e e) (fi : Q f i) (quiet : ∀ t, Contact.A Q e t → ¬ Q f t)
    (a : Live Q x) (b : Live Q y) (agree : Contact.Agree Q f x y) :
    ActiveLink Q x y e e := by
  intro B inv
  have dir : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have active : ¬ (∀ j, Contact.A Q e j → ¬ Q d j) :=
    fun silentD => silentD e dir (symmetry p (all e ⟨e,ee⟩))
  exact inv e ee f i fi quiet d x y e e active agree dir dir
    (agree_at_common p all a ⟨e,ee⟩) (agree_at_common p all b ⟨e,ee⟩)

/-- When d is a universal question, it cannot be an output on any
    usable projection axis. A pair (d,s) with s live but missing one
    yes cannot be an input either, by cancellation. -/
theorem no_common_column (n : HasYes Q) (p : Projection Q) (d : X) :
    ¬ Common Q d := by
  intro all
  obtain ⟨g,b,j,gg,bj,silentB⟩ := silent n p
  have dg := symmetry p (all g ⟨g,gg⟩)
  have bg : ¬ Q b g := silentB g (.inl (fun _ => Iff.rfl))
  let Bad := fun a c => a = d ∧ Live Q c ∧ ¬ Q c g
  obtain ⟨o,k,_,zero,link,_⟩ := (p d b j).mp bj
  have stay : Bad d b ↔ Bad k o := by
    apply link Bad
    intro e ee f i fi quiet m a c r s _ agree ar _ _ _
    constructor
    · rintro ⟨eq,hc,bad⟩
      subst a
      have l := diagonal_link p all ee fi quiet (x:=d) (y:=d)
        ⟨g,dg⟩ ⟨g,dg⟩ (fun _ _ => Iff.rfl)
      have h := diagonal_link p all ee fi quiet ⟨g,dg⟩ hc agree
      exact (bad (link_cancellation p (link_trans l (link_reverse h)) dg)).elim
    · rintro ⟨eq,_,_⟩
      subst r
      have de := symmetry p (all e ⟨e,ee⟩)
      cases ar with
      | inl row =>
        have ef := (row f).mp (symmetry p (all f ⟨i,fi⟩))
        exact (quiet e (.inl (fun _ => Iff.rfl)) (symmetry p ef)).elim
      | inr disj => exact (disj ⟨e,ee,de⟩).elim
  obtain ⟨_,⟨t,ot⟩,_⟩ := stay.mp ⟨rfl,⟨j,bj⟩,bg⟩
  exact zero t ot

/-! ## 6. Test a proposed derivation of the questions themselves.
    R can branch. C marks any fixed eligibility condition, such as carrying
    the same basis properly. No closure operator or chosen set of names is needed. -/
def Recurrent (R : X → X → Prop) (C D : X → Prop) :=
  (∀ x, D x → C x) ∧ (∀ x, D x → ∃ y, R x y) ∧
  (∀ y, D y ↔ ∃ x, D x ∧ R x y)

def Available (R : X → X → Prop) (C : X → Prop) (x : X) :=
  ∃ D, Recurrent R C D ∧ D x

theorem union_domain {I : Type} {R : X → X → Prop} {C : X → Prop}
    (F : I → X → Prop) (each : ∀ i, Recurrent R C (F i)) :
    Recurrent R C (fun x => ∃ i, F i x) := by
  refine ⟨fun x ⟨i,h⟩ => (each i).1 x h,fun x ⟨i,h⟩ => (each i).2.1 x h,?_⟩
  intro y
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,hx,xy⟩ := ((each i).2.2 y).mp h
    exact ⟨x,⟨i,hx⟩,xy⟩
  · rintro ⟨x,⟨i,hx⟩,xy⟩
    exact ⟨i,((each i).2.2 y).mpr ⟨x,hx,xy⟩⟩

theorem largest_recurrent (R : X → X → Prop) (C : X → Prop) :
    Recurrent R C (Available R C) ∧
    ∀ D, Recurrent R C D → ∀ x, D x → Available R C x := by
  refine ⟨⟨fun x ⟨_,h,hx⟩ => h.1 x hx,fun x ⟨_,h,hx⟩ => h.2.1 x hx,?_⟩,
    fun D h x hx => ⟨D,h,hx⟩⟩
  intro y
  constructor
  · rintro ⟨D,h,hy⟩
    obtain ⟨x,hx,xy⟩ := (h.2.2 y).mp hy
    exact ⟨x,⟨D,h,hx⟩,xy⟩
  · rintro ⟨x,⟨D,h,hx⟩,xy⟩
    exact ⟨D,h,(h.2.2 y).mpr ⟨x,hx,xy⟩⟩

/-- If all columns are recurrent domains for one action, their union is
    another such domain, nonempty, and cannot be a column of this table. -/
theorem missing_domain (n : HasYes Q) (p : Projection Q)
    (R : X → X → Prop) (C : X → Prop)
    (sound : ∀ t, Recurrent R C (fun x => Q x t)) :
    ∃ D, Recurrent R C D ∧ (∃ x, D x) ∧ ¬ ∃ t, ∀ x, D x ↔ Q x t := by
  obtain ⟨x,y,xy⟩ := n
  refine ⟨Live Q,union_domain (fun t x => Q x t) sound,⟨x,y,xy⟩,?_⟩
  rintro ⟨t,rep⟩
  exact no_common_column ⟨x,y,xy⟩ p t (fun a ha => (rep a).mp ha)

/-- In a single indecomposable domain, an invariant test with a witness
    is true everywhere on the domain. This is conditional minimality. -/
theorem one_domain {R : X → X → Prop} {C D : X → Prop}
    (h : Recurrent R C D)
    (minimal : ∀ A, Recurrent R C A → (∀ x, A x → D x) →
      (∃ x, A x) → ∀ x, D x → A x)
    (P : X → Prop) (inv : ∀ x y, D x → R x y → (P x ↔ P y)) :
    ∀ x y, D x → D y → P x → P y := by
  have closed : Recurrent R C (fun x => D x ∧ P x) := by
    refine ⟨fun a ha => h.1 a ha.1,fun a ha => h.2.1 a ha.1,?_⟩
    intro b
    constructor
    · rintro ⟨hb,pb⟩
      obtain ⟨a,ha,ab⟩ := (h.2.2 b).mp hb
      exact ⟨a,⟨ha,(inv a b ha ab).mpr pb⟩,ab⟩
    · rintro ⟨a,⟨ha,pa⟩,ab⟩
      exact ⟨(h.2.2 b).mpr ⟨a,ha,ab⟩,(inv a b ha ab).mp pa⟩
  intro a b ha hb pa
  exact (minimal _ closed (fun _ u => u.1) ⟨a,ha,pa⟩ b hb).2

/-- Two live answer patterns cannot suffice even with aliases. -/
theorem more_than_two_live (n : HasYes Q) (p : Projection Q) (a b : X)
    (cover : ∀ x, Live Q x → Contact.Row Q x a ∨ Contact.Row Q x b) : False := by
  have impossible : ∀ d, Q a d → Q b d → False := by
    intro d ad bd
    apply no_common_column n p d
    intro x hx
    exact (cover x hx).elim (fun h => (h d).mpr ad) (fun h => (h d).mpr bd)
  apply no_rectangle_law n p
  intro x y d t xd yd xt
  rcases cover x ⟨d,xd⟩ with xa | xb <;> rcases cover y ⟨d,yd⟩ with ya | yb
  · exact (ya t).mpr ((xa t).mp xt)
  · exact (impossible d ((xa d).mp xd) ((yb d).mp yd)).elim
  · exact (impossible d ((ya d).mp yd) ((xb d).mp xd)).elim
  · exact (yb t).mpr ((xb t).mp xt)

/-! ## 7. Recovering the basis among candidates. -/
variable {K : Type} {occurs : K → X → Prop}

def Readable (occurs : K → X → Prop) : Prop :=
  ∃ read : X → K → Prop, ∀ b x, occurs b x → ∀ c, read x c ↔ c = b

theorem recovery_iff :
    Readable occurs ↔ ∀ b c x, occurs b x → occurs c x → b = c := by
  constructor
  · rintro ⟨read,h⟩ b c x bx cx
    exact (h c x cx b).mp ((h b x bx b).mpr rfl)
  · intro disjoint
    refine ⟨fun x b => occurs b x,?_⟩
    intro b x bx c
    exact ⟨fun cx => disjoint c b x cx bx,fun h => h.symm ▸ bx⟩

theorem basis_separates {Y : Type} (view : X → Y)
    (read : Y → K → Prop)
    (ok : ∀ b x, occurs b x → ∀ c, read (view x) c ↔ c = b)
    {b c : K} (neq : b ≠ c) (bx : occurs b x) (cy : occurs c y) :
    view x ≠ view y := by
  intro e
  have hx := (ok b x bx b).mpr rfl
  rw [e] at hx
  exact neq ((ok c y cy b).mp hx)

/-- No nullary step means no first event by finite inductive generation. -/
inductive Generated (R : X → X → Prop) : X → Prop
  | next (x y : X) : Generated R x → R x y → Generated R y

theorem no_first_step {R : X → X → Prop} (y : X) : ¬ Generated R y := by
  intro gen
  induction gen with
  | next _ _ _ _ ih => exact ih

/-! ## 8. The finest unchanged observation of a history. -/
inductive Zig (R : X → X → Prop) : X → X → Prop
  | here (x : X) : Zig R x x
  | step {x y : X} : R x y → Zig R x y
  | back {x y : X} : Zig R x y → Zig R y x
  | join {x y z : X} : Zig R x y → Zig R y z → Zig R x z

theorem stable_iff (R : X → X → Prop) (b : X → K) :
    (∀ x y, R x y → b x = b y) ↔ (∀ x y, Zig R x y → b x = b y) := by
  refine ⟨?_,fun h a t e => h a t (.step e)⟩
  intro h a t path
  induction path with
  | here => rfl
  | step e => exact h _ _ e
  | back _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

theorem component_full {R : X → X → Prop} {C D : X → Prop}
    (h : Recurrent R C D) (a : X) :
    Recurrent R C (fun x => D x ∧ Zig (fun i j => D i ∧ R i j) a x) := by
  refine ⟨fun x hx => h.1 x hx.1,fun x hx => h.2.1 x hx.1,?_⟩
  intro y
  constructor
  · rintro ⟨hy,path⟩
    obtain ⟨x,hx,e⟩ := (h.2.2 y).mp hy
    exact ⟨x,⟨hx,.join path (.back (.step ⟨hx,e⟩))⟩,e⟩
  · rintro ⟨x,⟨hx,path⟩,e⟩
    exact ⟨(h.2.2 y).mpr ⟨x,hx,e⟩,.join path (.step ⟨hx,e⟩)⟩

/-- If every comparison is carried unchanged, one connected history
    on the same carrier cannot give the first law with a positive cell. -/
theorem no_connected_history (n : HasYes Q) (p : Projection Q)
    (R : X → X → Prop) (connected : ∀ a b, Zig R a b)
    (stable : ∀ a b, R a b → Contact.Row Q a b) : False := by
  obtain ⟨x,t,yes⟩ := n
  obtain ⟨o,zero⟩ := blank ⟨x,t,yes⟩ p
  have carry : ∀ a b, Zig R a b → (Q a t ↔ Q b t) := by
    intro a b path
    induction path with
    | here => exact Iff.rfl
    | step e => exact stable _ _ e t
    | back _ ih => exact ih.symm
    | join _ _ ih jh => exact ih.trans jh
  exact zero t ((carry x o (connected x o)).mp yes)

/-! ## 9. Recovering how to continue can be weaker than identifying a rule.
    X is a state, K indexes candidates and Y is the space of possible outputs. -/
theorem common_action_iff {Y : Type} (has : K → X → Prop) (act : K → X → Y → Prop) :
    (∃ go : X → Y → Prop, ∀ k x, has k x → ∀ y, go x y ↔ act k x y) ↔
    (∀ k l x, has k x → has l x → ∀ y, act k x y ↔ act l x y) := by
  constructor
  · rintro ⟨go,h⟩ k l x kx lx y
    exact (h k x kx y).symm.trans (h l x lx y)
  · intro agree
    refine ⟨fun x y => ∃ k, has k x ∧ act k x y,?_⟩
    intro k x kx y
    exact ⟨fun ⟨l,lx,a⟩ => (agree l k x lx kx y).mp a,fun a => ⟨k,kx,a⟩⟩

/-! ## 10. A first distinction among admitted states of ONE candidate.
    Here X consists of whole admitted states, over one returned basis.
    R records possible steps. No algorithm deciding R is required. -/
variable {R : X → X → Prop}

def Renewing (R : X → X → Prop) : Prop :=
  (∀ x, ∃ y, R x y) ∧ (∀ y, ∃ x, R x y)

/-- Restrict the earlier domain formulation to its admitted carrier. -/
theorem within_domain {C D : X → Prop} (h : Recurrent R C D) :
    Renewing (fun a b : Subtype D => R a.val b.val) := by
  constructor
  · intro a
    obtain ⟨y,ay⟩ := h.2.1 a.val a.property
    exact ⟨⟨y,(h.2.2 y).mpr ⟨a.val,a.property,ay⟩⟩,ay⟩
  · intro b
    obtain ⟨x,hx,xb⟩ := (h.2.2 b.val).mp b.property
    exact ⟨⟨x,hx⟩,xb⟩

/-- One particular destination separates two menus. -/
def Contrast (R : X → X → Prop) : Prop := ∃ a b t, R a t ∧ ¬ R b t

/-- Two menus have no destination in common. -/
def Conflict (R : X → X → Prop) : Prop :=
  ∃ a b, ¬ ∃ t, R a t ∧ R b t

def Single (R : X → X → Prop) : Prop :=
  ∀ a b c, R a b → R a c → b = c

/-- Without prior production the target must be known to occur. -/
theorem contrast_iff_produced :
    Contrast R ↔ ∃ b t, (∃ a, R a t) ∧ ¬ R b t :=
  ⟨fun ⟨a,b,t,h,no⟩ => ⟨b,t,⟨a,h⟩,no⟩,
   fun ⟨b,t,⟨a,h⟩,no⟩ => ⟨a,b,t,h,no⟩⟩

/-- Prior production makes one missing step necessary and sufficient. -/
theorem contrast_iff_missing (prior : ∀ t, ∃ a, R a t) :
    Contrast R ↔ ∃ b t, ¬ R b t := by
  apply Iff.trans contrast_iff_produced
  exact ⟨fun ⟨b,t,_,no⟩ => ⟨b,t,no⟩,fun ⟨b,t,no⟩ => ⟨b,t,prior t,no⟩⟩

theorem conflict_implies_contrast (next : ∀ x, ∃ y, R x y) (h : Conflict R) :
    Contrast R := by
  obtain ⟨a,b,separate⟩ := h
  obtain ⟨t,at'⟩ := next a
  exact ⟨a,b,t,at',fun bt => separate ⟨t,at',bt⟩⟩

/-- Distinct destinations suffice under single-valuedness and prior production.
    The two predecessors need not have been named in advance. -/
theorem deterministic_conflict_iff (renew : Renewing R) (single : Single R) :
    Conflict R ↔ ∃ u v : X, u ≠ v := by
  constructor
  · intro h
    obtain ⟨a,b,t,yes,no⟩ := conflict_implies_contrast renew.1 h
    exact ⟨a,b,fun e => no (e ▸ yes)⟩
  · rintro ⟨u,v,ne⟩
    obtain ⟨a,au⟩ := renew.2 u
    obtain ⟨b,bv⟩ := renew.2 v
    refine ⟨a,b,?_⟩
    rintro ⟨t,at',bt⟩
    exact ne ((single a u t au at').trans (single b t v bt bv))

/-- A single changed event suffices even without assuming determinism, provided
    its source cannot stay where it is. Disjointness uses determinism. -/
theorem forced_move_contrast (renew : Renewing R) {x : X} (move : ¬ R x x) :
    Contrast R := (contrast_iff_missing renew.2).mpr ⟨x,x,move⟩

theorem one_changed_step (renew : Renewing R) (single : Single R)
    (step : R x y) (change : x ≠ y) :
    ∃ a, R a x ∧ ¬ ∃ t, R a t ∧ R x t := by
  obtain ⟨a,ax⟩ := renew.2 x
  refine ⟨a,ax,?_⟩
  rintro ⟨t,at',xt⟩
  exact change ((single a x t ax at').trans (single x t y xt step))

/-- Exact reporting and making any one legal move have different obligations. -/
theorem exact_report_separates {Y : Type} (code : X → Y) (decode : Y → X → Prop)
    (faithful : ∀ a t, decode (code a) t ↔ R a t)
    (yes : R x t) (no : ¬ R y t) : code x ≠ code y := by
  intro same
  have h := (faithful x t).mpr yes
  rw [same] at h
  exact no ((faithful y t).mp h)

theorem one_move_separates {Y : Type} (code : X → Y) (go : Y → X)
    (legal : ∀ a, R a (go (code a))) (apart : ¬ ∃ t, R x t ∧ R y t) :
    code x ≠ code y := by
  intro same
  have h := legal x
  rw [same] at h
  exact apart ⟨_,h,legal y⟩

/-! ## 11. Countermodels. The delivered rule may itself be carried as content.
    Some R stores the relation R literally. None is a further item.
    Proper carriage is modelled by strict inclusion of predicates. -/
def StrictPart {A : Type} (B S : A → Prop) : Prop :=
  (∀ i, B i → S i) ∧ ∃ i, S i ∧ ¬ B i

theorem proper_roles {A : Type} {B S : A → Prop} (h : StrictPart B S) :
    B ≠ S ∧ ¬ StrictPart B B := by
  obtain ⟨i,si,bi⟩ := h.2
  refine ⟨fun eq => bi (eq.symm ▸ si),?_⟩
  rintro ⟨_,j,bj,nj⟩
  exact nj bj

def Stored (R : X → X → Prop) (i : Option (X → X → Prop)) := i = some R

def Packet (R : X → X → Prop) (i : Option (X → X → Prop)) :=
  Stored R i ∨ i = none

def OutputStep (R : X → X → Prop) (x : X) (k : X → X → Prop) (y : X) :=
  k = R ∧ R x y

/-- Every relation can be carried in this weak sense. This explicitly
    shows why mere carriage is insufficient for intrinsic authority. -/
theorem literal_carriage (R : X → X → Prop) :
    StrictPart (Stored R) (Packet R) ∧
    (∀ k, Packet R (some k) ↔ k = R) ∧
    (∀ x y, R x y ↔ OutputStep R x R y) := by
  refine ⟨⟨fun _ h => .inl h,none,.inr rfl,fun h => nomatch h⟩,?_,?_⟩
  · intro k
    exact ⟨fun h => h.elim (fun e => Option.some.inj e) (fun e => nomatch e),
      fun e => .inl (congrArg some e)⟩
  · exact fun x y => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

def Loop (_ _ : Unit) : Prop := True

theorem carried_loop :
    Renewing Loop ∧ Single Loop ∧ StrictPart (Stored Loop) (Packet Loop) ∧
    (∀ x k y, OutputStep Loop x k y ↔ k = Loop ∧ y = x) ∧
    ¬ Contrast Loop ∧ ¬ Conflict Loop := by
  have renew : Renewing Loop := ⟨fun a => ⟨a,trivial⟩,fun a => ⟨a,trivial⟩⟩
  have none : ¬ Contrast Loop := fun ⟨_,_,_,_,no⟩ => no trivial
  exact ⟨renew,fun _ _ _ _ _ => rfl,(literal_carriage Loop).1,
    fun _ _ _ => ⟨fun h => ⟨h.1,rfl⟩,fun h => ⟨h.1,trivial⟩⟩,
    none,fun h => none (conflict_implies_contrast renew.1 h)⟩

/-- Even arbitrarily many possible destinations need not depend on the source. -/
theorem all_moves (X : Type) :
    Renewing (fun _ _ : X => True) ∧ ¬ Contrast (fun _ _ : X => True) :=
  ⟨⟨fun x => ⟨x,trivial⟩,fun y => ⟨y,trivial⟩⟩,fun ⟨_,_,_,_,no⟩ => no trivial⟩

/-- Distinct menus, yet a single common move always works. -/
def Overlap (a t : Bool) : Prop := a = false ∨ t = false

theorem shared_move :
    Renewing Overlap ∧ Contrast Overlap ∧ (∀ x, Overlap x false) ∧ ¬ Conflict Overlap :=
  ⟨⟨fun _ => ⟨false,.inr rfl⟩,fun _ => ⟨false,.inl rfl⟩⟩,
   ⟨false,true,true,.inl rfl,fun h => h.elim (fun e => nomatch e) (fun e => nomatch e)⟩,
   fun _ => .inr rfl,fun ⟨_,_,h⟩ => h ⟨false,.inr rfl,.inr rfl⟩⟩

/-! ## 12. Can distinguishability itself be reproduced without a first test?
    Match successors only up to the same proposed indistinguishability.
    This is a test of one possible recursive reading, not a new premise. -/

def Matches (R E : X → X → Prop) (a b : X) : Prop :=
  (∀ u, R a u → ∃ v, R b v ∧ E u v) ∧ (∀ v, R b v → ∃ u, R a u ∧ E u v)

def SelfMatch (R E : X → X → Prop) : Prop :=
  ∀ a b, E a b ↔ Matches R E a b

theorem indiscrete_match (next : ∀ a, ∃ u, R a u) :
    SelfMatch R (fun _ _ => True) := by
  intro a b
  obtain ⟨u,au⟩ := next a
  obtain ⟨v,bv⟩ := next b
  exact ⟨fun _ => ⟨fun _ _ => ⟨v,bv,trivial⟩,fun _ _ => ⟨u,au,trivial⟩⟩,fun _ => trivial⟩

theorem match_both_ways (h : Renewing R) :
    SelfMatch R (fun _ _ => True) ∧
    SelfMatch (fun a b => R b a) (fun _ _ => True) :=
  ⟨indiscrete_match h.1,indiscrete_match h.2⟩

/-- Every state maps to the only state of Loop. Every source step is sent
    to a loop step, which can be lifted from either end at any given state. -/
theorem collapse_to_loop (h : Renewing R) (existsState : ∃ _ : X, True) :
    ∃ q : X → Unit, (∀ t, ∃ x, q x = t) ∧
      (∀ a b, R a b → Loop (q a) (q b)) ∧
      (∀ a t, Loop (q a) t → ∃ b, R a b ∧ q b = t) ∧
      (∀ b t, Loop t (q b) → ∃ a, R a b ∧ q a = t) := by
  obtain ⟨a,_⟩ := existsState
  refine ⟨fun _ => (),fun _ => ⟨a,rfl⟩,fun _ _ _ => trivial,?_,?_⟩
  · intro x _ _
    obtain ⟨y,xy⟩ := h.1 x
    exact ⟨y,xy,rfl⟩
  · intro y _ _
    obtain ⟨x,xy⟩ := h.2 y
    exact ⟨x,xy,rfl⟩

def Toggle (a t : Bool) := t = !a

/-- The very same two-cycle has two different self-consistent readings,
    despite having disjoint sets of exact destinations. -/
theorem two_readings :
    Renewing Toggle ∧ Single Toggle ∧ Conflict Toggle ∧
    SelfMatch Toggle Eq ∧ SelfMatch Toggle (fun _ _ => True) ∧
    ¬ ((false : Bool) = true) := by
  have back : ∀ a : Bool, (!(!a)) = a := by intro a; cases a <;> rfl
  have h : Renewing Toggle := ⟨fun a => ⟨!a,rfl⟩,fun a => ⟨!a,(back a).symm⟩⟩
  have single : Single Toggle := fun _ _ _ e f => Eq.trans e (Eq.symm f)
  have ne : false ≠ true := fun e => nomatch e
  refine ⟨h,single,(deterministic_conflict_iff h single).mpr ⟨false,true,ne⟩,
    ?_,indiscrete_match h.1,ne⟩
  intro a b
  constructor
  · intro e
    subst b
    exact ⟨fun u hu => ⟨u,hu,rfl⟩,fun v hv => ⟨v,hv,rfl⟩⟩
  · intro m
    obtain ⟨v,bv,av⟩ := m.1 (!a) rfl
    exact (back a).symm.trans ((congrArg Bool.not (av.trans bv)).trans (back b))

/-- A finite attempt to ground a difference using only a step which
    the other state cannot match. Both future and past steps are allowed.
    There is deliberately no initial observation separating two states. -/
inductive Apart (R : X → X → Prop) : X → X → Prop
  | future {a b u : X} (e : R a u) (all : ∀ v, R b v → Apart R u v) : Apart R a b
  | past {a b u : X} (e : R u a) (all : ∀ v, R v b → Apart R u v) : Apart R a b
  | reverse {a b : X} (h : Apart R a b) : Apart R b a

theorem no_grounded_difference (h : Renewing R) (a b : X) : ¬ Apart R a b := by
  intro proof
  induction proof with
  | @future _ b _ _ _ ih =>
    obtain ⟨v,bv⟩ := h.1 b
    exact ih v bv
  | @past _ b _ _ _ ih =>
    obtain ⟨v,vb⟩ := h.2 b
    exact ih v vb
  | reverse _ ih => exact ih

/-- A supplied observation can propagate a distinction without an
    identifying name for a particular successor. -/
theorem test_lifts (p : X → Prop) (yes : R x t) (pt : p t)
    (no : ∀ v, R y v → ¬ p v) : SomeNext R p x ∧ ¬ SomeNext R p y :=
  ⟨⟨t,yes,pt⟩,fun ⟨v,yv,pv⟩ => no v yv pv⟩

/-! ## 13. Even one legal step can force a distinction. No decoder is chosen.
    The same reading must make at least one common literal next state possible
    for all its realizations. Quantifiers do not assume a global choice function. -/
def Usable {Y : Type} (R : X → X → Prop) (code : X → Y) : Prop :=
  ∀ a, ∃ t, ∀ b, code b = code a → R b t

theorem single_reading_iff (a : X) :
    Usable R (fun _ => ()) ↔ ∃ t, ∀ b, R b t := by
  constructor
  · intro good
    obtain ⟨t,ok⟩ := good a
    exact ⟨t,fun b => ok b rfl⟩
  · rintro ⟨t,ok⟩
    exact fun _ => ⟨t,fun b _ => ok b⟩

/-- A useful reading at a must be distinguishable from some admissible
    destination if repeating any state is forbidden. No prior step is used. -/
theorem must_change_separates {Y : Type} {code : X → Y}
    (good : Usable R code) (move : ∀ s, ¬ R s s) (a : X) :
    ∃ t, R a t ∧ code a ≠ code t := by
  obtain ⟨t,ok⟩ := good a
  exact ⟨t,ok a rfl,fun e => move t (ok t e.symm)⟩

/-- Even if no pair has disjoint moves, all three states together can
    prevent a single reading from supporting one legal response. -/
inductive Place where
  | A | B | C

def Third (a b : Place) : Prop := a ≠ b

theorem three_way :
    Renewing Third ∧ ¬ Conflict Third ∧ ¬ Usable Third (fun _ => ()) := by
  have shared : ∀ a b, ∃ t, Third a t ∧ Third b t := by
    intro a b
    cases a <;> cases b
    · exact ⟨.B,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.C,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.B,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.C,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.A,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.A,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.B,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.A,(fun e => nomatch e),(fun e => nomatch e)⟩
    · exact ⟨.A,(fun e => nomatch e),(fun e => nomatch e)⟩
  have out : ∀ a, ∃ b, Third a b := by
    intro a
    obtain ⟨b,h⟩ := shared a a
    exact ⟨b,h.1⟩
  refine ⟨⟨out,?_⟩,fun ⟨a,b,h⟩ => h (shared a b),?_⟩
  · intro a
    obtain ⟨b,h⟩ := out a
    exact ⟨b,fun e => h e.symm⟩
  · intro good
    obtain ⟨t,ok⟩ := (single_reading_iff (R:=Third) .A).mp good
    exact ok t rfl

/-- Rejection of outsiders does not separate admitted inputs by the
    success or failure of their next state. -/
theorem admission_uniform {C D : X → Prop} (h : Recurrent R C D)
    (a : X) (ha : D a) : SomeNext R D a ∧ EveryNext R D a := by
  have all : EveryNext R D a := fun b ab => (h.2.2 b).mpr ⟨a,ha,ab⟩
  obtain ⟨b,ab⟩ := h.2.1 a ha
  exact ⟨⟨b,ab,all b ab⟩,all⟩

/-! ## 14. The first negative judgment. A rule, a step, and a proposed
    replacement rule have different roles. X consists of the admitted states
    in the candidate under consideration. No decision procedure is assumed. -/

def OpenRule (X : Type) (_ _ : X) := True
def SilentRule (X : Type) (_ _ : X) := False

/-- Failure of continuation refutes the proposal at one admitted state.
    Only the forward part of reproduction is used. -/
theorem no_dead_end (next : ∀ x, ∃ y, R x y) (a : X) :
    ¬ (∀ t, ¬ R a t) := by
  obtain ⟨t,at'⟩ := next a
  exact fun none => none t at'

/-- Exhibits a refuted proposal in the ambient space of relations even
    on one state. The alternative need not be a state of the candidate. -/
theorem first_exclusion (a : X) :
    Renewing (OpenRule X) ∧ ¬ Renewing (SilentRule X) ∧
      (∀ x y : X, OpenRule X x y) :=
  ⟨(all_moves X).1,fun h => no_dead_end h.1 a (fun _ impossible => impossible),
    fun _ _ => trivial⟩

/-- Two sides of a carried basis. Full permission at the level of the
    next state does not permit changing the separately returned basis. -/
theorem all_destinations_wrong_basis (a b : X) :
    OutputStep (OpenRule X) a (OpenRule X) b ∧
    ¬ OutputStep (OpenRule X) a (SilentRule X) b := by
  refine ⟨⟨rfl,trivial⟩,?_⟩
  intro bad
  have yes : OpenRule X a b := trivial
  have no : SilentRule X a b := bad.1.symm ▸ yes
  exact no

/-- A proposed return which omits one given ability is not an exact
    return of that ability. This need not track historical state cells. -/
theorem excludes_lost_ability {I : Type} {has returned : I → Prop} {i : I}
    (yes : has i) (loss : ¬ returned i) :
    ¬ (∀ j, has j ↔ returned j) :=
  fun same => loss ((same i).mp yes)

/-- Removing just B→B from universal permission on {A,B} still allows
    prior and future production. It changes the rule if the permitted
    transitions themselves are exactly what is to be reproduced. -/
theorem viable_substitute :
    Renewing (OpenRule Bool) ∧ Renewing Overlap ∧
    (∀ x y, Overlap x y → OpenRule Bool x y) ∧
    ¬ (∀ x y, OpenRule Bool x y ↔ Overlap x y) ∧
    ¬ OutputStep (OpenRule Bool) false Overlap true := by
  have no : ¬ Overlap true true := fun h =>
    h.elim (fun e => nomatch e) (fun e => nomatch e)
  have change : ¬ (∀ x y, OpenRule Bool x y ↔ Overlap x y) :=
    fun h => no ((h true true).mp trivial)
  refine ⟨(all_moves Bool).1,shared_move.1,fun _ _ _ => trivial,change,?_⟩
  intro h
  have yes : OpenRule Bool true true := trivial
  exact no (h.1.symm ▸ yes)

/-! ## 15. A classification of all partial patterns of permitted and
    prohibited steps under renewal. This is a comparison of proposals
    on one admitted carrier, not a modification of one fixed basis. -/

def Completable (P F : X → X → Prop) :=
  ∃ S : X → X → Prop, Renewing S ∧
    (∀ x y, P x y → S x y) ∧ (∀ x y, F x y → ¬ S x y)

/-- An explicit largest completion allows everything not banned. The
    conditions require actual available witnesses, even constructively. -/
theorem completion_iff (P F : X → X → Prop) :
    Completable P F ↔
    (∀ x y, P x y → ¬ F x y) ∧
    (∀ x, ∃ y, ¬ F x y) ∧ (∀ y, ∃ x, ¬ F x y) := by
  constructor
  · rintro ⟨S,h,keep,ban⟩
    refine ⟨fun x y p f => ban x y f (keep x y p),?_,?_⟩
    · intro x
      obtain ⟨y,xy⟩ := h.1 x
      exact ⟨y,fun f => ban x y f xy⟩
    · intro y
      obtain ⟨x,xy⟩ := h.2 y
      exact ⟨x,fun f => ban x y f xy⟩
  · rintro ⟨consistent,next,prior⟩
    exact ⟨fun x y => ¬ F x y,⟨next,prior⟩,consistent,fun _ _ f ok => ok f⟩

theorem positives_never_force_no (P : X → X → Prop) :
    Completable P (SilentRule X) :=
  ⟨OpenRule X,(all_moves X).1,fun _ _ _ => trivial,fun _ _ h => False.elim h⟩

theorem renewal_upward {S : X → X → Prop} (h : Renewing R)
    (more : ∀ a b, R a b → S a b) : Renewing S := by
  constructor
  · intro a
    obtain ⟨b,ab⟩ := h.1 a
    exact ⟨b,more a b ab⟩
  · intro b
    obtain ⟨a,ab⟩ := h.2 b
    exact ⟨a,more a b ab⟩

/-! ## 16. What universal permission actually does when used in succession.
    This operation records two possible successive steps only. No algorithm
    is postulated that selects one of the possible intermediate states. -/
def Via (R S : X → X → Prop) (a c : X) : Prop := ∃ b, R a b ∧ S b c

def SameSteps (R S : X → X → Prop) := ∀ a b, R a b ↔ S a b

theorem via_renewing {S : X → X → Prop} (r : Renewing R) (s : Renewing S) :
    Renewing (Via R S) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := r.1 x
    obtain ⟨z,yz⟩ := s.1 y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := s.2 z
    obtain ⟨x,xy⟩ := r.2 y
    exact ⟨x,y,xy,yz⟩

theorem identity_in_sequence (R : X → X → Prop) :
    SameSteps (Via Eq R) R ∧ SameSteps (Via R Eq) R := by
  constructor
  · intro a b
    exact ⟨fun ⟨_,e,h⟩ => e.symm ▸ h,fun h => ⟨a,rfl,h⟩⟩
  · intro a b
    exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨b,h,rfl⟩⟩

theorem unrestricted_in_sequence (r : Renewing R) :
    (∀ a b, Via R (OpenRule X) a b) ∧ (∀ a b, Via (OpenRule X) R a b) := by
  constructor
  · intro a _
    obtain ⟨t,h⟩ := r.1 a
    exact ⟨t,h,trivial⟩
  · intro _ b
    obtain ⟨t,h⟩ := r.2 b
    exact ⟨t,trivial,h⟩

/-- Among all renewing step relations, the absorbing element for succession
    is precisely the relation allowing every pair. -/
theorem absorbing_iff_open (r : Renewing R) :
    (∀ S : X → X → Prop, Renewing S → SameSteps (Via R S) R ∧ SameSteps (Via S R) R)
      ↔ ∀ a b, R a b := by
  constructor
  · intro h a b
    exact ((h (OpenRule X) (all_moves X).1).1 a b).mp
      ((unrestricted_in_sequence r).1 a b)
  · intro all S s
    constructor
    · intro a b
      obtain ⟨u,ub⟩ := s.2 b
      exact ⟨fun _ => all a b,fun _ => ⟨u,all a u,ub⟩⟩
    · intro a b
      obtain ⟨u,au⟩ := s.1 a
      exact ⟨fun _ => all a b,fun _ => ⟨u,au,all u b⟩⟩

/-- If we additionally choose to ask some/every successor questions, the
    unrestricted step ranges over the entire carrier. -/
theorem unrestricted_questions (p : X → Prop) (a : X) :
    (SomeNext (OpenRule X) p a ↔ ∃ y, p y) ∧
    (EveryNext (OpenRule X) p a ↔ ∀ y, p y) :=
  ⟨⟨fun ⟨y,_,py⟩ => ⟨y,py⟩,fun ⟨y,py⟩ => ⟨y,trivial,py⟩⟩,
   ⟨fun h y => h y trivial,fun h y _ => h y⟩⟩

/-! ## 17. When does carrying an answer force actual forbidden steps? -/
def Kept (R : X → X → Prop) (p : X → Prop) :=
  ∀ a b, R a b → (p a ↔ p b)

theorem carried_no {p : X → Prop} (h : Kept R p) (yes : p x) (no : ¬ p y) :
    ¬ R x y ∧ ¬ R y x :=
  ⟨fun e => no ((h x y e).mp yes),fun e => no ((h y x e).mpr yes)⟩

/-- With fixed answers on the two sides, this is the largest possible
    step relation. It has predecessors and successors even on an infinite X. -/
def SameAnswer (p : X → Prop) (a b : X) := p a ↔ p b

theorem largest_preserving (p : X → Prop) :
    Renewing (SameAnswer p) ∧ Kept (SameAnswer p) p ∧
    ∀ S : X → X → Prop, Kept S p → ∀ a b, S a b → SameAnswer p a b :=
  ⟨⟨fun a => ⟨a,Iff.rfl⟩,fun b => ⟨b,Iff.rfl⟩⟩,
    fun _ _ e => e,fun _ h a b e => h a b e⟩

theorem invariant_separates_iff (R : X → X → Prop) (a b : X) :
    (∃ p, Kept R p ∧ p a ∧ ¬ p b) ↔ ¬ Zig R a b := by
  constructor
  · rintro ⟨p,h,pa,pb⟩ path
    have transfer : ∀ x y, Zig R x y → (p x ↔ p y) := by
      intro x y w
      induction w with
      | here => exact Iff.rfl
      | step e => exact h _ _ e
      | back _ ih => exact ih.symm
      | join _ _ ih jh => exact ih.trans jh
    exact pb ((transfer a b path).mp pa)
  · intro missing
    refine ⟨Zig R a,?_,.here a,missing⟩
    intro u v e
    exact ⟨fun w => .join w (.step e),fun w => .join w (.back (.step e))⟩

/-- One missing transition can give different options while leaving
    every invariant answer uniform. Both inputs can reach false. -/
theorem missing_but_no_stable_test :
    Contrast Overlap ∧ (∀ p, Kept Overlap p → Uniform p) := by
  refine ⟨shared_move.2.1,?_⟩
  intro p h a b
  exact (h a false (.inr rfl)).trans (h b false (.inr rfl)).symm

/-- Strict inclusion gives a negative membership fact. Turning this into
    a forbidden step by the carried-answer theorem would also require
    variation of that property between admitted states. -/
theorem strict_internal_contrast {A : Type} {B S : A → Prop}
    (proper : StrictPart B S) (inhabited : ∃ i, B i) :
    ∃ i j, S i ∧ S j ∧ B i ∧ ¬ B j ∧ i ≠ j := by
  obtain ⟨i,bi⟩ := inhabited
  obtain ⟨j,sj,nj⟩ := proper.2
  exact ⟨i,j,proper.1 i bi,sj,bi,nj,fun e => nj (e ▸ bi)⟩

/-! ## 18. Storing a candidate description differs from using it as law.
    These implications do not assume that a representation exists. -/
def Described {Y : Type} (read : Y → X → X → Prop) (c : Y) :=
  Renewing (read c)

/-- If two descriptions are present, the very same continuation criterion
    distinguishes them. All moves among the descriptions may still be allowed. -/
theorem mentioned_proposals {Y : Type} (read : Y → X → X → Prop)
    (a b : Y) (x : X)
    (live : SameSteps (read a) (OpenRule X))
    (dead : SameSteps (read b) (SilentRule X)) :
    Described read a ∧ ¬ Described read b ∧ a ≠ b ∧
    Renewing (OpenRule Y) ∧ OpenRule Y a b ∧ ¬ Kept (OpenRule Y) (Described read) := by
  have yes : Described read a := renewal_upward (first_exclusion x).1
    (fun i j h => (live i j).mpr h)
  have no : ¬ Described read b := fun h => (first_exclusion x).2.1
    (renewal_upward h (fun i j p => (dead i j).mp p))
  exact ⟨yes,no,fun e => no (e ▸ yes),(all_moves Y).1,trivial,
    fun invariant => (carried_no invariant yes no).1 trivial⟩

/-- If each description must instead be the functioning law of its carrier,
    no represented description can prescribe silence on a nonempty domain. -/
theorem enacting_excludes_silence {Y : Type} (read : Y → X → X → Prop)
    (enacts : ∀ c, Described read c) (x : X) (b : Y) :
    ¬ SameSteps (read b) (SilentRule X) := by
  intro dead
  exact no_dead_end (enacts b).1 x (fun t h => (dead x t).mp h)

/-! ## 19. Occurrence, rejection and the subject of a report.
    In this section X can contain proposals outside the admitted part.
    Live R x means there exists a valid return from x. This observer's
    statement does not add a question, a code or a detector to x. -/

/-- Requiring that BOTH verdicts occur as correct judgements about the
    carriers' own ability to continue contradicts forward reproduction. -/
theorem no_negative_self_status {D : X → Prop}
    (works : ∀ a, D a → Live R a) :
    ¬ ∃ a, D a ∧ ¬ Live R a :=
  fun ⟨a,ha,dead⟩ => dead (works a ha)

/-- A report about the absence of every valid return must be carried
    elsewhere if the report itself comes by a valid return. -/
theorem report_subject {issued : X → X → Prop}
    (carrier : ∀ a b, issued a b → Live R a)
    (sound : ∀ a b, issued a b → ¬ Live R b)
    (msg : issued x y) : x ≠ y :=
  fun eq => sound x y msg (eq ▸ carrier x y msg)

def OneLive (a b : Bool) : Prop := a = true ∧ b = true

/-- The one admitted loop also arises by restricting a larger candidate
    space. It can carry a report about the outside proposal. -/
theorem other_subject :
    Renewing (fun a b : {x // Live OneLive x} => OneLive a.val b.val) ∧
    (∃ issue : Bool → Bool → Prop, issue true false ∧
      ∀ a b, issue a b → Live OneLive a ∧ ¬ Live OneLive b) := by
  have ok (a : {x // Live OneLive x}) : OneLive a.val a.val := by
    obtain ⟨_,ha,_⟩ := a.property
    exact ⟨ha,ha⟩
  refine ⟨⟨fun a => ⟨a,ok a⟩,fun a => ⟨a,ok a⟩⟩,
    fun a b => a = true ∧ b = false,⟨rfl,rfl⟩,?_⟩
  rintro a b ⟨rfl,rfl⟩
  exact ⟨⟨true,rfl,rfl⟩,fun ⟨_,bad,_⟩ => Bool.false_ne_true bad⟩

/-! ## 20. What must a record preserve? Y is a proposed record space.
    A predicate on Y need not be available inside the system. -/
variable {Y : Type}

def ReadsStatus (R : X → X → Prop) (code : X → Y) : Prop :=
  ∃ p : Y → Prop, ∀ a, p (code a) ↔ Live R a

/-- No decoding function is assumed. Extensional existence is equivalent
    to one uniform status on each collection sharing a record. -/
theorem reads_status_iff (code : X → Y) :
    ReadsStatus R code ↔ ∀ a b, code a = code b → (Live R a ↔ Live R b) := by
  constructor
  · rintro ⟨p,h⟩ a b eq
    exact (h a).symm.trans ((iff_of_eq (congrArg p eq)).trans (h b))
  · intro h
    refine ⟨fun y => ∃ a, code a = y ∧ Live R a,fun b => ?_⟩
    exact ⟨fun ⟨a,eq,ha⟩ => (h a b eq).mp ha,fun hb => ⟨b,rfl,hb⟩⟩

/-- On a productive domain even an empty record suffices for status. -/
theorem constant_success (next : ∀ a, Live R a) :
    ReadsStatus R (fun _ => ()) :=
  ⟨fun _ => True,fun a => ⟨fun _ => next a,fun _ => trivial⟩⟩

/-- The successful carrier, with strict carriage, need not have two
    whole states to encode the status of the proposals under comparison. -/
theorem one_record_limit :
    Renewing Loop ∧ StrictPart (Stored Loop) (Packet Loop) ∧
    (∀ code : Bool → Unit, ¬ ReadsStatus OneLive code) ∧
    ReadsStatus OneLive (fun a => a) := by
  refine ⟨carried_loop.1,carried_loop.2.2.1,?_,⟨Live OneLive,fun _ => Iff.rfl⟩⟩
  intro code h
  obtain ⟨_,bad,_⟩ := ((reads_status_iff code).mp h true false rfl).mp ⟨true,rfl,rfl⟩
  exact Bool.false_ne_true bad

/-- Raw positive evidence is insufficient even with a rejected candidate.
    One record and an always-open rule preserve every successful step.
    A closed rule alone reflects status without allowing any good input. -/
theorem one_sided_limits :
    (∀ a b, OneLive a b → Loop () ()) ∧
    (∀ a, Live (SilentRule Unit) () → Live OneLive a) ∧
    ¬ ReadsStatus OneLive (fun _ => ()) :=
  ⟨fun _ _ _ => trivial,fun _ ⟨_,h⟩ => False.elim h,one_record_limit.2.2.1 _⟩

/-- Partial reproduction on ALL candidates, with exactly the possible
    successor records at each input. No Boolean reader in the definition. -/
def ExactImage (R : X → X → Prop) (code : X → Y) (S : Y → Y → Prop) :=
  ∀ a u, S (code a) u ↔ ∃ b, R a b ∧ code b = u

theorem exact_forces_status {code : X → Y} {S : Y → Y → Prop}
    (h : ExactImage R code S) :
    (∀ a, Live S (code a) ↔ Live R a) ∧ ReadsStatus R code := by
  have ok (a : X) : Live S (code a) ↔ Live R a := by
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨b,hb,_⟩ := (h a u).mp hu
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨code b,(h a _).mpr ⟨b,hb,rfl⟩⟩
  exact ⟨ok, Live S, ok⟩

/-- For this exact task the complete obstruction is a collision between
    unequal sets of possible successor records. -/
theorem exact_image_iff (code : X → Y) :
    (∃ S, ExactImage R code S) ↔ ∀ a b, code a = code b → ∀ u,
      (∃ t, R a t ∧ code t = u) ↔ (∃ t, R b t ∧ code t = u) := by
  constructor
  · rintro ⟨S,h⟩ a b eq u
    exact (h a u).symm.trans ((iff_of_eq (congrArg (fun i => S i u) eq)).trans (h b u))
  · intro h
    refine ⟨fun i u => ∃ a, code a = i ∧ ∃ t, R a t ∧ code t = u, ?_⟩
    exact fun b u => ⟨fun ⟨a,eq,e⟩ => (h a b eq u).mp e,fun e => ⟨b,rfl,e⟩⟩

/-- Even this stronger task gives no distinction when limited to
    candidates which all have a valid return. -/
theorem exact_on_success (next : ∀ a, Live R a) :
    ExactImage R (fun _ => ()) Loop := by
  intro a _
  obtain ⟨b,hb⟩ := next a
  exact ⟨fun _ => ⟨b,hb,rfl⟩,fun _ => trivial⟩

/-! ## 21. Coarsest comparison on proposals when all actual results can
    continue. No detection or decidability of success is assumed. -/

theorem matching_requires_status {E : X → X → Prop} (m : Matches R E x y) :
    Live R x ↔ Live R y := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := m.1 a ha
    exact ⟨b,hb⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha,_⟩ := m.2 b hb
    exact ⟨a,ha⟩

/-- If every actual target can continue, the coarsest matching relation
    is precisely agreement on having any event. No further tests emerge. -/
theorem coarsest_status (closed : ∀ a b, R a b → Live R b) :
    SelfMatch R (SameAnswer (Live R)) ∧
    ∀ E, (∀ a b, E a b → Matches R E a b) →
      ∀ a b, E a b → SameAnswer (Live R) a b := by
  refine ⟨?_,fun _ h _ _ eq => matching_requires_status (h _ _ eq)⟩
  intro a b
  refine ⟨?_,matching_requires_status⟩
  intro same
  constructor
  · intro u hu
    obtain ⟨v,hv⟩ := same.mp ⟨u,hu⟩
    exact ⟨v,hv,fun _ => closed b v hv,fun _ => closed a u hu⟩
  · intro v hv
    obtain ⟨u,hu⟩ := same.mpr ⟨v,hv⟩
    exact ⟨u,hu,fun _ => closed b v hv,fun _ => closed a u hu⟩

/-- A three-proposal example when arbitrary steps, including steps
    to a dead end, are recorded. Status alone need no longer suffice. -/
def Unclosed (a b : Place) : Prop :=
  (a = .A ∧ b = .A) ∨ (a = .B ∧ b = .C)

theorem status_without_closure :
    SameAnswer (Live Unclosed) .A .B ∧
    ¬ Matches Unclosed (SameAnswer (Live Unclosed)) .A .B := by
  have aa : Unclosed .A .A := .inl ⟨rfl,rfl⟩
  have bc : Unclosed .B .C := .inr ⟨rfl,rfl⟩
  refine ⟨⟨fun _ => ⟨_,bc⟩,fun _ => ⟨_,aa⟩⟩,?_⟩
  intro m
  obtain ⟨v,hv,h⟩ := m.1 .A aa
  cases hv with
  | inl impossible => cases impossible.1
  | inr ok =>
    obtain ⟨u,hu⟩ := h.mp ⟨_,aa⟩
    rw [ok.2] at hu
    cases hu with
    | inl bad => cases bad.1
    | inr bad => cases bad.1

/-! ## 22. Extensional truth and a verdict from limited evidence. -/

/-- A always loops. The other proposal loops precisely when P holds.
    Every target has a return and each live source has a predecessor. -/
def OptionalLoop (P : Prop) (a b : Bool) := a = b ∧ (a = true ∨ P)

theorem optional_return (P : Prop) :
    Live (OptionalLoop P) true ∧
    (∀ a b, OptionalLoop P a b → Live (OptionalLoop P) b) ∧
    (∀ a, Live (OptionalLoop P) a → ∃ b, OptionalLoop P b a) ∧
    (Live (OptionalLoop P) false ↔ P) := by
  refine ⟨⟨true,rfl,.inl rfl⟩,?_,?_,?_,fun p => ⟨false,rfl,.inr p⟩⟩
  · rintro a b ⟨rfl,h⟩
    exact ⟨a,rfl,h⟩
  · rintro a ⟨_,_,h⟩
    exact ⟨a,rfl,h⟩
  · rintro ⟨_,_,bad|good⟩
    · cases bad
    · exact good

/-- Logical strength of a universal verdict, even on the restricted
    class with a live source, productive results and prior production.
    No computational claim about decidable inputs. -/
theorem boolean_cost
    (total : ∀ S : Bool → Bool → Prop, Live S true →
      (∀ a b, S a b → Live S b) → (∀ a, Live S a → ∃ b, S b a) →
      ∃ b : Bool, b = true ↔ Live S false) (P : Prop) : P ∨ ¬ P := by
  obtain ⟨ok,next,prior,h⟩ := optional_return P
  obtain ⟨b,hb⟩ := total _ ok next prior
  cases b with
  | true => exact .inl (h.mp (hb.mp rfl))
  | false => exact .inr (fun p => Bool.false_ne_true (hb.mpr (h.mpr p)))

def Eventually (s : Nat → Bool) := ∃ i, s i = true

/-- For every finite wait, a delayed valid signal has the same prefix
    as permanent silence. Time and signal semantics are extra hypotheses. -/
theorem late_signal (n : Nat) :
    ¬ Eventually (fun _ => false) ∧
    ∃ s, (∀ i, i < n → s i = false) ∧ Eventually s := by
  refine ⟨fun ⟨_,h⟩ => Bool.false_ne_true h,fun i => decide (i = n),?_,n,?_⟩
  · intro i h
    exact decide_eq_false (Nat.ne_of_lt h)
  · exact decide_eq_true rfl

theorem no_finite_silence :
    ¬ ∃ n, ∀ s : Nat → Bool, (∀ i, i < n → s i = false) → ¬ Eventually s := by
  rintro ⟨n,stop⟩
  obtain ⟨s,quiet,yes⟩ := (late_signal n).2
  exact stop s quiet yes

/-! ## 23. Reproducing the extension of applicability.
    R is an arbitrary relation on whole candidates, not a decision method.
    In a solution the inputs with valid events coincide with their outputs.
    Names for cases are kept separate from a description of this condition. -/

def Balanced (R : X → X → Prop) :=
  ∀ a, Live R a ↔ ∃ b, R b a

def Regenerates (R : X → X → Prop) (P : X → Prop) :=
  ∀ a, (P a ↔ Live R a) ∧ (P a ↔ ∃ b, R b a)

theorem condition_exists_iff :
    (∃ P, Regenerates R P) ↔ Balanced R := by
  constructor
  · rintro ⟨P,h⟩ a
    exact (h a).1.symm.trans (h a).2
  · exact fun h => ⟨Live R,fun a => ⟨Iff.rfl,h a⟩⟩

theorem same_condition {P Q : X → Prop} (p : Regenerates R P) (q : Regenerates R Q) :
    ∀ a, P a ↔ Q a := fun a => (p a).1.trans (q a).1.symm

/-- Projecting the endpoints of genuine events gives *exactly* the
    applicable cases. It supplies no negative instance. -/
theorem range_of_returns (h : Balanced R) (x : X) :
    (∃ e : {p : X × X // R p.1 p.2}, e.val.2 = x) ↔ Live R x := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,hab⟩,rfl⟩
    exact (h b).mpr ⟨a,hab⟩
  · intro hx
    obtain ⟨a,ha⟩ := (h x).mp hx
    exact ⟨⟨(a,x),ha⟩,rfl⟩

/-- Enrich each actual event with the original relation and its genuine
    applicability condition. Projection onto the final field is the
    designated case. This tests literal carriage, not internal authority. -/
def Returned (R : X → X → Prop) (p : (X → X → Prop) × (X → Prop) × X) :=
  p.1 = R ∧ p.2.1 = Live R ∧ ∃ a, R a p.2.2

theorem literal_condition (h : Balanced R) :
    (∀ a, Live R a ↔ Returned R (R,Live R,a)) ∧
    (∀ p, Returned R p → p.2.1 p.2.2 ∧ Regenerates p.1 p.2.1 ∧
      ∃ b, p.1 p.2.2 b ∧ Returned R (p.1,p.2.1,b)) := by
  constructor
  · exact fun a => ⟨fun ha => ⟨rfl,rfl,(h a).mp ha⟩,fun p => (h a).mpr p.2.2⟩
  · rintro ⟨q,c,a⟩ ⟨eq,ec,prior⟩
    change q = R at eq
    change c = Live R at ec
    subst q
    subst c
    have live := (h a).mpr prior
    obtain ⟨b,ab⟩ := live
    exact ⟨⟨b,ab⟩,fun i => ⟨Iff.rfl,h i⟩,b,ab,rfl,rfl,a,ab⟩

/-- Two alternating successful pairs are the only defining clauses.
    No negative clause and no algorithm is part of this relation. -/
inductive Alternating : Bool × Bool → Bool × Bool → Prop
  | first : Alternating (false,false) (true,true)
  | second : Alternating (true,true) (false,false)

theorem alternating_condition :
    Regenerates Alternating (fun p => p.1 = p.2) := by
  rintro ⟨i,j⟩
  constructor
  · constructor
    · intro e
      change i = j at e
      subst j
      cases i
      · exact ⟨_,.first⟩
      · exact ⟨_,.second⟩
    · rintro ⟨_,h⟩
      cases h <;> rfl
  · constructor
    · intro e
      change i = j at e
      subst j
      cases i
      · exact ⟨_,.second⟩
      · exact ⟨_,.first⟩
    · rintro ⟨_,h⟩
      cases h <;> rfl

theorem selective_carriage :
    Balanced Alternating ∧ ¬ Live Alternating (false,true) ∧
    StrictPart (Stored Alternating) (Packet Alternating) ∧
    (∀ p, Returned Alternating p → Live Alternating p.2.2) := by
  have h := condition_exists_iff.mp ⟨_,alternating_condition⟩
  exact ⟨h,fun e => Bool.false_ne_true ((alternating_condition _).1.mpr e),
    (literal_carriage Alternating).1,fun p hp => (h _).mpr hp.2.2⟩

/-! ## 24. The permitted ways to form a candidate matter.
    Here we close under an arbitrary binary relation of construction.
    A well-typed pair projection onto a whole state just recovers that
    state. No operation converts a basis to a state by default. -/

inductive Formed (start : X → Prop) (make : X → X → X → Prop) : X → Prop
  | seed {a} : start a → Formed start make a
  | combine {a b c} : Formed start make a → Formed start make b →
      make a b c → Formed start make c

theorem formation_safe {P M : X → Prop} {make : X → X → X → Prop}
    (seed : ∀ a, M a → P a) (step : ∀ a b c, P a → P b → make a b c → P c) :
    ∀ a, Formed M make a → P a := by
  intro a h
  induction h with
  | seed ha => exact seed _ ha
  | combine _ _ h pa pb => exact step _ _ _ pa pb h

/-- Start with every applicable example. Safety at arbitrary finite
    depths is equivalent to safety for a single construction. -/
theorem generation_iff {P : X → Prop} {make : X → X → X → Prop} :
    (∀ a, Formed P make a → P a) ↔
      ∀ a b c, P a → P b → make a b c → P c :=
  ⟨fun h _ _ c pa pb e => h c (.combine (.seed pa) (.seed pb) e),
    formation_safe (fun _ h => h)⟩

theorem returns_only (h : Balanced R) {M : X → Prop}
    (seed : ∀ a, M a → Live R a) :
    ∀ c, Formed M (fun a b c => c = a ∨ c = b ∨ R a c ∨ R c a) c → Live R c := by
  apply formation_safe seed
  intro a b c pa pb e
  rcases e with eq | eq | fwd | back
  · exact eq.symm ▸ pa
  · exact eq.symm ▸ pb
  · exact (h _).mpr ⟨a,fwd⟩
  · exact ⟨a,back⟩

/-- If the very same basis may be put in the whole-input role, proper
    carriage already supplies a failed proposal. No new object is needed. -/
theorem basis_as_candidate {I : Type} (B S : I → Prop) (can : (I → Prop) → Prop)
    (named : (I → Prop) → Prop) (proper : ∀ a, can a → StrictPart B a)
    (success : can S) (whole : named S) (quoteBasis : named B) :
    named S ∧ can S ∧ named B ∧ ¬ can B ∧ S ≠ B :=
  ⟨whole,success,quoteBasis,fun h => (proper_roles (proper _ success)).2 (proper _ h),
    (proper_roles (proper _ success)).1.symm⟩

def Cross (a b c : X × Y) := c = (a.1,b.2)

/-- Reassembling parts independently gives precisely the product
    of the two sets of parts represented by successful examples. -/
theorem crossed_pairs (P : X × Y → Prop) (a : X) (b : Y) :
    Formed P Cross (a,b) ↔ (∃ j, P (a,j)) ∧ ∃ i, P (i,b) := by
  constructor
  · let parts := fun c : X × Y => (∃ j, P (c.1,j)) ∧ ∃ i, P (i,c.2)
    apply formation_safe (P:=parts) (M:=P) (make:=Cross) _ _ (a,b)
    · exact fun p hp => ⟨⟨_,hp⟩,⟨_,hp⟩⟩
    · rintro p q r hp hq eq
      exact eq.symm ▸ (show parts (p.1,q.2) from ⟨hp.1,hq.2⟩)
  · rintro ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    exact .combine (.seed hj) (.seed hi) rfl

theorem alternating_cross :
    Formed (Live Alternating) Cross (false,true) ∧ ¬ Live Alternating (false,true) :=
  ⟨.combine (.seed ⟨_,.first⟩) (.seed ⟨_,.second⟩) rfl,selective_carriage.2.1⟩

/-! ## 25. Reconstructing a condition from its answers alone.
    Every extension is a possible competitor here. No algorithm for
    reading answers, no excluded middle and no particular update. -/

def IdentifiesAgainstWidenings (P M : X → Prop) :=
  ∀ Q : X → Prop, (∀ a, P a → Q a) →
    (∀ a, M a → (P a ↔ Q a)) → ∀ a, P a ↔ Q a

/-- Adjoin a single candidate x if naming it would imply its acceptance.
    This is the precise constructive criterion without any decidability. -/
theorem identification_iff (P M : X → Prop) :
    IdentifiesAgainstWidenings P M ↔ ∀ a, (M a → P a) → P a := by
  constructor
  · intro id a hp
    have h := id (fun b => P b ∨ b = a) (fun _ hb => .inl hb)
      (fun b mb => ⟨fun pb => .inl pb,fun v =>
        v.elim (fun pb => pb) (fun e => e.symm ▸ hp (e ▸ mb))⟩)
    exact (h a).mpr (.inr rfl)
  · intro force Q larger seen a
    exact ⟨larger a,fun qa => force a (fun ma => (seen a ma).mpr qa)⟩

theorem named_negatives {P M : X → Prop} (h : IdentifiesAgainstWidenings P M)
    (a : X) (n : ¬ P a) : ¬ ¬ M a :=
  fun missing => n ((identification_iff P M).mp h a (fun m => (missing m).elim))

/-- With decidable membership in the set of named cases, every failure
    must actually be named. No decidability assumption on P. -/
theorem named_with_decidable_cases {P M : X → Prop} [DecidablePred M]
    (h : IdentifiesAgainstWidenings P M) (a : X) (n : ¬ P a) : M a := by
  by_cases m : M a
  · exact m
  · exact (named_negatives h a n m).elim

/-- Concrete separation from every wider competitor that exhibits a new
    admission is equivalent, constructively, to naming each failure. -/
def Exposes (P M : X → Prop) :=
  ∀ Q : X → Prop, (∀ a, P a → Q a) → (∃ a, Q a ∧ ¬ P a) →
    ∃ a, M a ∧ Q a ∧ ¬ P a

theorem exposes_iff (P M : X → Prop) :
    Exposes P M ↔ ∀ a, ¬ P a → M a := by
  constructor
  · intro distinguish a no
    obtain ⟨b,mb,qb,nb⟩ := distinguish (fun b => P b ∨ b = a)
      (fun _ yes => .inl yes) ⟨a,.inr rfl,no⟩
    exact qb.elim (fun yes => (nb yes).elim) (fun e => e ▸ mb)
  · rintro cover Q _ ⟨a,qa,no⟩
    exact ⟨a,cover a no,qa,no⟩

theorem only_successes {P M : X → Prop} (sound : ∀ a, M a → P a)
    (h : IdentifiesAgainstWidenings P M) : ∀ a, P a :=
  fun a => (identification_iff P M).mp h a (sound a)

/-- The wider conditions can themselves be regenerated. This comparison
    changes the law and makes no claim about domains of a fixed action. -/
theorem each_condition_possible (P : X → Prop) :
    Regenerates (fun a b => P a ∧ a = b) P := by
  intro a
  refine ⟨⟨fun pa => ⟨a,pa,rfl⟩,fun ⟨_,pb,_⟩ => pb⟩,?_,?_⟩
  · exact fun pa => ⟨a,pa,rfl⟩
  · exact fun ⟨_,pb,e⟩ => e ▸ pb

/-- With one fixed relation, even a recursive requirement with a unique
    inhabited solution can hold everywhere. -/
def Regains (R : X → X → Prop) (P : X → Prop) :=
  ∀ a, P a ↔ ∃ b, R a b ∧ P b

theorem open_regains (P : X → Prop) (present : ∃ b, P b) :
    Regains (OpenRule X) P ↔ ∀ a, P a := by
  obtain ⟨b,pb⟩ := present
  exact ⟨fun h a => (h a).mpr ⟨b,trivial,pb⟩,
    fun all a => ⟨fun _ => ⟨b,trivial,pb⟩,fun _ => all a⟩⟩

/-- A wider rival can preserve every successful history. It adds only a
    loop at a previously unavailable candidate. -/
def AdjoinLoop (R : X → X → Prop) (z a b : X) :=
  R a b ∨ (a = z ∧ b = z)

theorem unseen_extension (h : Balanced R) (missing : ¬ Live R z) :
    Balanced (AdjoinLoop R z) ∧ Live (AdjoinLoop R z) z ∧
    (∀ a, Live R a → ∀ b, (AdjoinLoop R z a b ↔ R a b) ∧
      (AdjoinLoop R z b a ↔ R b a)) ∧
    ∀ a, Live (AdjoinLoop R z) a ↔ Live R a ∨ a = z := by
  have classify (a : X) : Live (AdjoinLoop R z) a ↔ Live R a ∨ a = z := by
    constructor
    · rintro ⟨b,ab|eq⟩
      · exact .inl ⟨b,ab⟩
      · exact .inr eq.1
    · rintro (⟨b,ab⟩|eq)
      · exact ⟨b,.inl ab⟩
      · exact ⟨z,.inr ⟨eq,rfl⟩⟩
  refine ⟨?_,⟨z,.inr ⟨rfl,rfl⟩⟩,?_,classify⟩
  · intro a
    apply (classify a).trans
    constructor
    · rintro (ha|eq)
      · obtain ⟨b,ba⟩ := (h a).mp ha
        exact ⟨b,.inl ba⟩
      · exact ⟨z,.inr ⟨rfl,eq⟩⟩
    · rintro ⟨b,ba|eq⟩
      · exact .inl ((h a).mpr ⟨b,ba⟩)
      · exact .inr eq.2
  · intro a ha b
    have ne : a ≠ z := fun e => missing (e ▸ ha)
    exact ⟨⟨fun w => w.elim (fun t => t) (fun eq => (ne eq.1).elim),Or.inl⟩,
      ⟨fun w => w.elim (fun t => t) (fun eq => (ne eq.2).elim),Or.inl⟩⟩

/-! ## 26. What re-enters, and in what role?
    X contains whole candidates, R contains successful events. No evaluator
    or ability to ask any particular question is assumed. -/

/-- Each output is available again as a WHOLE. Each of its readings
    therefore occurs on some input. Nothing grants a stand-alone slot. -/
theorem returns_as_input (h : Balanced R) (e : R x y) (read : X → Y) :
    Live R y ∧ ∃ u, Live R u ∧ read u = read y := by
  have hy := (h y).mpr ⟨x,e⟩
  exact ⟨hy,y,hy,rfl⟩

/-- When every output has the same first component, crossing the outer
    pairs (basis, whole) simply selects an existing return. -/
theorem outer_pair (out : X → K × X → Prop) (k : K)
    (kept : ∀ i p, out i p → p.1 = k)
    {p q : K × X} (a : out x p) (b : out y q) :
    (p.1,q.2) = q ∧ out y (p.1,q.2) := by
  have eq := (kept x p a).trans (kept y q b).symm
  rw [eq]
  exact ⟨rfl,b⟩

/-- The availability of both terms is in ONE context. The formation
    rule applies to this input sort. Admission is not a conclusion. -/
theorem ordinary_pairing (has : X × Y → Prop) (left : X → Prop) (right : Y → Prop)
    (take : ∀ p, has p → left p.1 ∧ right p.2)
    (pair : ∀ a b, left a → right b → has (a,b))
    {p q : X × Y} (hp : has p) (hq : has q) :
    has (p.1,q.2) := pair _ _ (take _ hp).1 (take _ hq).2

/-- Same-sort substitution in a proposed step can already give a
    refutation using two successful wholes, without decomposing either. -/
theorem rejected_repeat (h : Balanced R) (unique : Single R)
    (e : R x y) (ne : x ≠ y) (canAsk : X → X → Prop)
    (substitute : ∀ a b, R a b → canAsk a a) :
    Live R x ∧ Live R y ∧ canAsk x x ∧ ¬ R x x :=
  ⟨⟨_,e⟩,(h y).mpr ⟨_,e⟩,substitute x y e,fun xx => ne (unique _ _ _ xx e)⟩

/-- Project events on one part. Balance survives even if the whole
    permits no independent replacement of that part. -/
def ViewSteps (R : X → X → Prop) (read : X → Y) (a b : Y) :=
  ∃ i j, R i j ∧ read i = a ∧ read j = b

theorem view_balanced (h : Balanced R) (read : X → Y) :
    Balanced (ViewSteps R read) := by
  intro a
  constructor
  · rintro ⟨_,i,j,e,rfl,rfl⟩
    obtain ⟨z,zi⟩ := (h i).mp ⟨j,e⟩
    exact ⟨_,z,i,zi,rfl,rfl⟩
  · rintro ⟨_,i,j,e,rfl,rfl⟩
    obtain ⟨z,jz⟩ := (h j).mpr ⟨i,e⟩
    exact ⟨_,j,z,jz,rfl,rfl⟩

/-- On the subtype of successful pairs, either part by itself predicts
    its complete next menu. Neither mixed pair is ever visited. -/
abbrev Joined := {p : Bool × Bool // p.1 = p.2}
def tied (a b : Joined) := Alternating a.val b.val

theorem synchronized_parts :
    Renewing tied ∧ ExactImage tied (fun i => i.val.1) Toggle ∧
    ExactImage tied (fun i => i.val.2) Toggle ∧
    ¬ ∃ i : Joined, i.val = (false,true) := by
  have ex : ExactImage tied (fun i => i.val.1) Toggle := by
    rintro ⟨⟨a,b⟩,h⟩ u
    change a = b at h
    subst b
    constructor
    · intro step
      change u = !a at step
      subst u
      cases a
      · exact ⟨⟨_,rfl⟩,Alternating.first,rfl⟩
      · exact ⟨⟨_,rfl⟩,Alternating.second,rfl⟩
    · rintro ⟨⟨⟨c,d⟩,_⟩,e,rfl⟩
      change Alternating (a,a) (c,d) at e
      cases e <;> rfl
  refine ⟨?_,ex,?_,?_⟩
  · constructor
    · intro i
      exact (exact_forces_status ex).1 i |>.mp ⟨_,rfl⟩
    · rintro ⟨⟨a,b⟩,e⟩
      change a = b at e
      subst b
      cases a
      · exact ⟨⟨_,rfl⟩,Alternating.second⟩
      · exact ⟨⟨_,rfl⟩,Alternating.first⟩
  · intro i u
    change Toggle i.val.2 u ↔ ∃ j, tied i j ∧ j.val.2 = u
    rw [← i.property]
    exact (ex i u).trans
      ⟨fun ⟨j,e,h⟩ => ⟨j,e,j.property.symm.trans h⟩,
       fun ⟨j,e,h⟩ => ⟨j,e,j.property.trans h⟩⟩
  · rintro ⟨i,h⟩
    have eq := i.property
    rw [h] at eq
    exact Bool.false_ne_true eq

/-- Sensitivity to both parts is possible even on a restricted domain:
    all pairs of positions occur in even triples. Any two determine
    the third, and reusing a complete odd triple remains impossible. -/
def EvenTriple (p : Bool × Bool × Bool) := p.2.2 = (p.1 ^^ p.2.1)

theorem all_pairs_not_all_triples :
    (∀ a b, (∃ c, EvenTriple (a,b,c)) ∧ (∃ c, EvenTriple (a,c,b)) ∧
      (∃ c, EvenTriple (c,a,b))) ∧ ¬ EvenTriple (true,true,true) := by
  refine ⟨?_,fun h => Bool.false_ne_true (Eq.symm h)⟩
  intro a b
  refine ⟨⟨a ^^ b,rfl⟩,⟨a ^^ b,?_⟩,⟨a ^^ b,?_⟩⟩ <;> cases a <;> cases b <;> rfl

/-- Once both projections return their exact local possibilities even
    on all RAW pairs, a single success makes every raw pair live. -/
theorem exact_raw_product {T : X × Y → X × Y → Prop} {L : X → X → Prop}
    {H : Y → Y → Prop} (left : ExactImage T Prod.fst L)
    (right : ExactImage T Prod.snd H) {p : X × Y} (one : Live T p) :
    ∀ q, Live T q := by
  intro q
  have first := (exact_forces_status left).1
  have second := (exact_forces_status right).1
  have mid := (first (p.1,q.2)).mp ((first p).mpr one)
  exact (second q).mp ((second (p.1,q.2)).mpr mid)

/-! ## 27. Which combinations are forced without a chosen evaluation?
    The first test quantifies over laws. The second fixes the law and
    eligibility but allows all full domains. -/

theorem safe_for_all_iff (mix : X → X → X) :
    (∀ S : X → X → Prop, Balanced S → ∀ a b, Live S a → Live S b → Live S (mix a b)) ↔
      ∀ a b, mix a b = a ∨ mix a b = b := by
  constructor
  · intro safe a b
    let P (t : X) := t = a ∨ t = b
    have reg := each_condition_possible P
    exact ((reg _).1).mpr (safe _ (condition_exists_iff.mp ⟨_,reg⟩) a b
      ((reg a).1.mp (.inl rfl)) ((reg b).1.mp (.inr rfl)))
  · intro h S _ a b ha hb
    rcases h a b with e | e
    · rw [e]; exact ha
    · rw [e]; exact hb

/-- With one fixed law, two examples cannot jointly oblige a new input
    if each separately can survive without it. Use all successors. -/
theorem avoid_together_iff (R : X → X → Prop) (C : X → Prop) (a b z : X) :
    (∃ W, Recurrent R C W ∧ W a ∧ W b ∧ ¬ W z) ↔
    Available R (fun t => C t ∧ t ≠ z) a ∧ Available R (fun t => C t ∧ t ≠ z) b := by
  constructor
  · rintro ⟨W,h,ha,hb,hz⟩
    have ok : Recurrent R (fun t => C t ∧ t ≠ z) W :=
      ⟨fun t ht => ⟨h.1 t ht,fun eq => hz (eq ▸ ht)⟩,h.2⟩
    exact ⟨⟨_,ok,ha⟩,⟨_,ok,hb⟩⟩
  · rintro ⟨ha,hb⟩
    have h := (largest_recurrent R (fun t => C t ∧ t ≠ z)).1
    exact ⟨_,⟨fun t ht => (h.1 t ht).1,h.2⟩,ha,hb,fun hz => (h.1 z hz).2 rfl⟩

/-- Independent eligibility and simultaneous, independently permitted
    moves. The joint proposal sort is supplied here. -/
def Together (R : X → X → Prop) (S : Y → Y → Prop) (p q : X × Y) :=
  R p.1 q.1 ∧ S p.2 q.2

def Both (C : X → Prop) (G : Y → Prop) (p : X × Y) := C p.1 ∧ G p.2

theorem product_domain {D : X → Prop} {S : Y → Y → Prop} {C : X → Prop} {G H : Y → Prop}
    (h : Recurrent R C D) (k : Recurrent S G H) :
    Recurrent (Together R S) (Both C G) (Both D H) := by
  refine ⟨fun p hp => ⟨h.1 _ hp.1,k.1 _ hp.2⟩,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha⟩ := h.2.1 _ hp.1
    obtain ⟨b,hb⟩ := k.2.1 _ hp.2
    exact ⟨(a,b),ha,hb⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨a,ha,e⟩ := (h.2.2 _).mp hp.1
      obtain ⟨b,hb,f⟩ := (k.2.2 _).mp hp.2
      exact ⟨(a,b),⟨ha,hb⟩,e,f⟩
    · rintro ⟨q,hq,e,f⟩
      exact ⟨(h.2.2 _).mpr ⟨_,hq.1,e⟩,(k.2.2 _).mpr ⟨_,hq.2,f⟩⟩

theorem viable_product_iff {S : Y → Y → Prop} {C : X → Prop} {G : Y → Prop}
    (a : X) (b : Y) :
    Available (Together R S) (Both C G) (a,b) ↔ Available R C a ∧ Available S G b := by
  constructor
  · rintro ⟨W,h,p⟩
    refine ⟨⟨fun i => ∃ j, W (i,j),⟨?_,?_,?_⟩,b,p⟩,
            ⟨fun j => ∃ i, W (i,j),⟨?_,?_,?_⟩,a,p⟩⟩
    · rintro i ⟨j,hij⟩; exact (h.1 _ hij).1
    · rintro i ⟨j,hij⟩
      obtain ⟨q,e,_⟩ := h.2.1 _ hij
      exact ⟨q.1,e⟩
    · intro i
      constructor
      · rintro ⟨j,hij⟩
        obtain ⟨q,hq,e,_⟩ := (h.2.2 _).mp hij
        exact ⟨q.1,⟨q.2,hq⟩,e⟩
      · rintro ⟨l,⟨j,hlj⟩,e⟩
        obtain ⟨q,_,f⟩ := h.2.1 _ hlj
        exact ⟨q.2,(h.2.2 _).mpr ⟨_,hlj,e,f⟩⟩
    · rintro j ⟨i,hij⟩; exact (h.1 _ hij).2
    · rintro j ⟨i,hij⟩
      obtain ⟨q,_,f⟩ := h.2.1 _ hij
      exact ⟨q.2,f⟩
    · intro j
      constructor
      · rintro ⟨i,hij⟩
        obtain ⟨q,hq,_,f⟩ := (h.2.2 _).mp hij
        exact ⟨q.2,⟨q.1,hq⟩,f⟩
      · rintro ⟨l,⟨i,hil⟩,f⟩
        obtain ⟨q,e,_⟩ := h.2.1 _ hil
        exact ⟨q.1,(h.2.2 _).mpr ⟨_,hil,e,f⟩⟩
  · rintro ⟨⟨_,h,ha⟩,⟨_,k,hb⟩⟩
    exact ⟨_,product_domain h k,ha,hb⟩

/-! ## 28. Recognizing independent slots in an unlabelled family.
    E and F mean agreement in two supplied respects. No pair type,
    choice of representatives or procedure for constructing cases is required. -/

def SharePart (E F : X → X → Prop) (i j : X) := E i j ∨ F i j

def TurnCorner (E F : X → X → Prop) :=
  ∀ i j k, F i j → E j k → Via E F i k

theorem exchange_iff {E F : X → X → Prop} (e : Equivalence E) (f : Equivalence F) :
    (∀ i k, Via E F i k) ↔
      (∀ i k, Zig (SharePart E F) i k) ∧ TurnCorner E F := by
  constructor
  · intro all
    refine ⟨?_,fun i _ k _ _ => all i k⟩
    intro i k
    obtain ⟨j,a,b⟩ := all i k
    exact .join (.step (.inl a)) (.step (.inr b))
  · rintro ⟨path,swap⟩ i k
    have p := path i k
    clear path
    induction p with
    | here i => exact ⟨i,e.refl _,f.refl _⟩
    | step a =>
      rcases a with h | h
      · exact ⟨_,h,f.refl _⟩
      · exact ⟨_,e.refl _,h⟩
    | back _ ih =>
      obtain ⟨j,a,b⟩ := ih
      exact swap _ j _ (f.symm b) (e.symm a)
    | join _ _ ih jh =>
      obtain ⟨l,a,b⟩ := ih
      obtain ⟨m,c,d⟩ := jh
      obtain ⟨n,g,h⟩ := swap l _ m b c
      exact ⟨n,e.trans a g,f.trans h d⟩

theorem unique_exchange_iff {E F : X → X → Prop} (e : Equivalence E) (f : Equivalence F) :
    (∀ i k j l, E i j → F j k → E i l → F l k → j = l) ↔
      ∀ j l, E j l → F j l → j = l := by
  constructor
  · exact fun h j l a b => h j l j l (e.refl j) b a (f.refl l)
  · exact fun h _ _ j l a b c d => h j l (e.trans (e.symm a) c) (f.trans b (f.symm d))

/-- For a positive incidence table with the selected first return,
    crossing two successful cells can be refuted constructively. -/
theorem forbidden_cross (n : HasYes Q) (p : Projection Q) :
    ∃ e f i, Q e e ∧ Q f i ∧ ¬ Q f e := by
  obtain ⟨e,f,i,ee,fi,quiet⟩ := silent n p
  exact ⟨e,f,i,ee,fi,quiet e (.inl (fun _ => Iff.rfl))⟩

/-! ## 29. Minimal access and a way to extend it.
    A menu records which whole proposals may be presented. It is required
    only to include the actual outputs. -/

def AcceptsReturns (R : X → X → Prop) (menu : X → Prop) :=
  ∀ i j, R i j → menu j

theorem minimal_menu (h : Balanced R) (a : X) :
    (∀ menu, AcceptsReturns R menu → menu a) ↔ Live R a := by
  constructor
  · exact fun all => all _ (fun i j e => (h j).mpr ⟨i,e⟩)
  · intro live menu ok
    obtain ⟨b,ba⟩ := (h a).mp live
    exact ok b a ba

/-- An absence of events is consistent with either presence or absence
    from the menu, unless another formation requirement is supplied. -/
theorem two_menus (h : Balanced R) (fail : ¬ Live R z) :
    ∃ A B, AcceptsReturns R A ∧ AcceptsReturns R B ∧
      (∀ i, A i → B i) ∧ ¬ A z ∧ B z :=
  ⟨Live R,fun i => Live R i ∨ i = z, fun i j e => (h j).mpr ⟨i,e⟩,
   fun i j e => .inl ((h j).mpr ⟨i,e⟩),fun _ p => .inl p,fail,.inr rfl⟩

/-- Independent timings. At the proposal level either local move may
    run while the partner waits. This is stronger than having independent
    update laws. Reachability uses finitely many directed steps. -/
inductive Walk (T : X → X → Prop) (a : X) : X → Prop
  | start : Walk T a a
  | more {b c} : Walk T a b → T b c → Walk T a c

def Separate (R : X → X → Prop) (S : Y → Y → Prop) (p q : X × Y) :=
  (R p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ S p.2 q.2)

theorem separate_walk_iff {S : Y → Y → Prop} {a b : X} {i j : Y} :
    Walk (Separate R S) (a,i) (b,j) ↔ Walk R a b ∧ Walk S i j := by
  constructor
  · have project : ∀ p, Walk (Separate R S) (a,i) p → Walk R a p.1 ∧ Walk S i p.2 := by
      intro p path
      induction path with
      | start => exact ⟨.start,.start⟩
      | more _ step h =>
        rcases step with ⟨e,same⟩ | ⟨same,e⟩
        · exact ⟨.more h.1 e,same ▸ h.2⟩
        · exact ⟨same ▸ h.1,.more h.2 e⟩
    exact project (b,j)
  · rintro ⟨pa,pi⟩
    have first : Walk (Separate R S) (a,i) (b,i) := by
      induction pa with
      | start => exact .start
      | more _ e ih => exact .more ih (.inl ⟨e,rfl⟩)
    induction pi with
    | start => exact first
    | more _ e ih => exact .more ih (.inr ⟨rfl,e⟩)

/-- Single marks and pairs are inputs of the very same rule. Either
    position of a returned pair can itself be sent back as the next whole. -/
inductive Piece where
  | mark (a : Bool)
  | pair (a b : Bool)

open Piece

inductive Split : Piece → Piece → Prop where
  | make (a : Bool) : Split (mark a) (pair a (!a))
  | first (a : Bool) : Split (pair a (!a)) (mark a)
  | second (a : Bool) : Split (pair a (!a)) (mark (!a))

theorem split_balanced : Balanced Split := by
  intro t
  constructor
  · rintro ⟨u,e⟩
    cases e with
    | make a => exact ⟨_,.first a⟩
    | first a => exact ⟨_,.make a⟩
    | second a => exact ⟨_,.make a⟩
  · rintro ⟨u,e⟩
    cases e with
    | make a => exact ⟨_,.first a⟩
    | first a => exact ⟨_,.make a⟩
    | second a => exact ⟨_,.make (!a)⟩

theorem separate_inputs (a : Bool) :
    Split (mark a) (pair a (!a)) ∧
    Split (pair a (!a)) (mark a) ∧ Split (pair a (!a)) (mark (!a)) ∧
    Live Split (mark a) ∧ Live Split (mark (!a)) ∧
    ¬ Live Split (pair a a) ∧ ¬ (∀ menu, AcceptsReturns Split menu → menu (pair a a)) := by
  have no : ¬ Live Split (pair a a) := by
    rintro ⟨u,h⟩
    cases a <;> cases h
  exact ⟨.make a,.first a,.second a,⟨_,.make a⟩,⟨_,.make (!a)⟩,no,
    fun all => no ((minimal_menu split_balanced _).mp all)⟩

/-- On the very same candidate type, even free replacement in both
    positions and independent updates do not create a single-mark input. -/
inductive Paired : Piece → Piece → Prop where
  | tick (a b : Bool) : Paired (pair a b) (pair (!a) (!b))

theorem paired_balanced : Balanced Paired := by
  intro t
  constructor
  · rintro ⟨u,e⟩
    cases e with
    | tick a b =>
      exact ⟨pair (!a) (!b),by cases a <;> cases b <;> exact .tick _ _⟩
  · rintro ⟨u,e⟩
    cases e with
    | tick a b => exact ⟨_,.tick _ _⟩

theorem all_pairs_without_single_marks (a b : Bool) :
    Live Paired (pair a b) ∧ (∃ t, Paired t (pair a b)) ∧
      ¬ Live Paired (mark a) ∧
      ¬ (∀ menu, AcceptsReturns Paired menu → menu (mark a)) := by
  have h : Live Paired (pair a b) := ⟨_,.tick _ _⟩
  have no : ¬ Live Paired (mark a) := by
    rintro ⟨u,e⟩
    cases e
  exact ⟨h,(paired_balanced _).mp h,no,
    fun all => no ((minimal_menu paired_balanced _).mp all)⟩


/-! ## 30. Having the four cases and being able to go around the square.
    The arrow relations are arbitrary. A step of one kind leaves one
    reading alone. The other reading may or may not govern its options. -/

variable {S : X → X → Prop} {a : X → Y} {b : X → K}

def Keeps (R : X → X → Prop) (b : X → K) := ∀ i j, R i j → b i = b j
def CompletePair (a : X → Y) (b : X → K) :=
  ∀ i j, a i = a j → b i = b j → i = j

/-- All possible values in the slot R can write, at one state. -/
def Offers (R : X → X → Prop) (a : X → Y) (i : X) (v : Y) :=
  ∃ j, R i j ∧ a j = v

def StableOffers (R S : X → X → Prop) (a : X → Y) :=
  ∀ i j, S i j → ∀ v, Offers R a i v ↔ Offers R a j v

/-- A path has another order with the same endpoints. -/
def SwapPath (R S : X → X → Prop) := ∀ i k, Via R S i k → Via S R i k

/-- A choice at the start can be completed from both chosen intermediates. -/
def FinishFork (R S : X → X → Prop) :=
  ∀ i j k, R i j → S i k → ∃ t, S j t ∧ R k t

theorem exchange_of_options (ra : Keeps R b) (sb : Keeps S a)
    (sep : CompletePair a b) (r : StableOffers R S a) (s : StableOffers S R b) :
    SwapPath R S := by
  rintro i k ⟨j,ij,jk⟩
  obtain ⟨l,il,lk⟩ := (s i j ij (b k)).mpr ⟨k,jk,rfl⟩
  obtain ⟨t,lt,tk⟩ := (r i l il (a k)).mp ⟨j,ij,sb j k jk⟩
  have e := sep t k tk ((ra _ _ lt).symm.trans lk)
  exact ⟨l,il,e ▸ lt⟩

theorem finish_of_options (ra : Keeps R b) (sb : Keeps S a)
    (sep : CompletePair a b) (r : StableOffers R S a) (s : StableOffers S R b) :
    FinishFork R S := by
  intro i j k ij ik
  obtain ⟨t,jt,tk⟩ := (s i j ij (b k)).mp ⟨k,ik,rfl⟩
  obtain ⟨u,ku,uj⟩ := (r i k ik (a j)).mp ⟨j,ij,rfl⟩
  have e := sep u t (uj.trans (sb _ _ jt)) ((ra _ _ ku).symm.trans tk.symm)
  exact ⟨t,jt,e ▸ ku⟩

/-- Tracking an existing path backward rules out newly unlocked values.
    Tracking a fork forward rules out lost values. -/
theorem no_unlock (sb : Keeps S a) (sw : SwapPath S R)
    (ij : S x y) (v : Y) (o : Offers R a y v) : Offers R a x v := by
  obtain ⟨t,yt,tv⟩ := o
  obtain ⟨u,xu,ut⟩ := sw _ _ ⟨y,ij,yt⟩
  exact ⟨u,xu,(sb _ _ ut).trans tv⟩

theorem options_iff (ra : Keeps R b) (sb : Keeps S a) (sep : CompletePair a b) :
    (StableOffers R S a ∧ StableOffers S R b) ↔
      SameSteps (Via R S) (Via S R) ∧ FinishFork R S := by
  constructor
  · rintro ⟨r,s⟩
    have rev : CompletePair b a := fun i j p q => sep i j q p
    exact ⟨fun i k => ⟨exchange_of_options ra sb sep r s i k,
      exchange_of_options sb ra rev s r i k⟩,finish_of_options ra sb sep r s⟩
  · rintro ⟨sw,join⟩
    constructor
    · intro i j ij v
      refine ⟨?_,no_unlock sb (fun x y => (sw x y).mpr) ij v⟩
      rintro ⟨k,ik,kv⟩
      obtain ⟨t,kt,jt⟩ := join i k j ik ij
      exact ⟨t,jt,(sb _ _ kt).symm.trans kv⟩
    · intro i j ij v
      refine ⟨?_,no_unlock ra (fun x y => (sw x y).mp) ij v⟩
      rintro ⟨k,ik,kv⟩
      obtain ⟨t,jt,kt⟩ := join i j k ij ik
      exact ⟨t,jt,(ra _ _ kt).symm.trans kv⟩

def CanUndo (S : X → X → Prop) := ∀ i j, S i j → Walk S j i

theorem options_of_return (sb : Keeps S a) (sw : SwapPath S R)
    (back : CanUndo S) : StableOffers R S a := by
  have pull : ∀ i j, Walk S i j → ∀ v, Offers R a j v → Offers R a i v := by
    intro i j h
    induction h with
    | start => exact fun _ o => o
    | more _ step ih => exact fun v o => ih v (no_unlock sb sw step v o)
  exact fun i j ij v => ⟨pull _ _ (back _ _ ij) v,no_unlock sb sw ij v⟩

theorem reversible_options_iff (ra : Keeps R b) (sb : Keeps S a)
    (sep : CompletePair a b) (rr : CanUndo R) (ss : CanUndo S) :
    SameSteps (Via R S) (Via S R) ↔ StableOffers R S a ∧ StableOffers S R b :=
  ⟨fun h => ⟨options_of_return sb (fun i j => (h i j).mpr) ss,
    options_of_return ra (fun i j => (h i j).mp) rr⟩,
   fun pair => ((options_iff ra sb sep).mp pair).1⟩

/-- If the next whole is unique, two genuinely different choices of a
    first whole cannot both be steps of that same relation. -/
theorem one_next_only (T : X → X → Prop) (det : Single T)
    (hr : ∀ i j, R i j → T i j) (hs : ∀ i j, S i j → T i j)
    (ra : Keeps R b) (sb : Keeps S a) (sep : CompletePair a b)
    (ij : R x y) (ik : S x z) : x = y ∧ y = z := by
  have eq := det _ _ _ (hr _ _ ij) (hs _ _ ik)
  exact ⟨sep x y ((sb _ _ ik).trans (congrArg a eq.symm)) (ra _ _ ij),eq⟩

/-! ## 31. A fixed law and changes preserving that law. -/

/-- The graph of an optional transformation, with no assumption that
    the transformation is itself performed by the reproductive law. -/
def Action (f : X → X) (i j : X) := f i = j
def Carries (R : X → X → Prop) (f : X → X) :=
  ∀ i j, R i j → R (f i) (f j)

variable {f : X → X}

theorem action_renewing (past : Onto f) : Renewing (Action f) :=
  ⟨fun _ => ⟨_,rfl⟩,past⟩

theorem carry_iff_swap :
    Carries R f ↔ SwapPath R (Action f) := by
  constructor
  · rintro h i k ⟨j,ij,eq⟩
    change f j = k at eq
    exact ⟨f i,rfl,eq ▸ h i j ij⟩
  · intro sw i j ij
    obtain ⟨k,eq,step⟩ := sw i (f j) ⟨j,ij,rfl⟩
    change f i = k at eq
    exact eq.symm ▸ step

/-- Preserving each event is one direction. Exact return of the possible
    continuations is equivalent to allowing both orders. -/
theorem exact_iff_orders :
    ExactImage R f R ↔ SameSteps (Via R (Action f)) (Via (Action f) R) := by
  constructor
  · intro exacts i j
    constructor
    · intro h
      exact ⟨_,rfl,(exacts _ _).mpr h⟩
    · rintro ⟨u,e,uj⟩
      change f i = u at e
      exact (exacts i j).mp (e.symm ▸ uj)
  · intro sw i j
    constructor
    · intro e
      exact (sw _ _).mpr ⟨_,rfl,e⟩
    · intro h
      obtain ⟨u,e,uj⟩ := (sw _ _).mp h
      change f i = u at e
      exact e.symm ▸ uj

theorem carry_unique_exact (next : ∀ i, Live R i) (det : Single R) (h : Carries R f) :
    ExactImage R f R := by
  intro i t
  constructor
  · intro e
    obtain ⟨j,ij⟩ := next i
    exact ⟨j,ij,det _ _ _ (h _ _ ij) e⟩
  · rintro ⟨j,ij,rfl⟩
    exact h _ _ ij

/-- A change uniquely specified by a property invariant under taking
    corresponding cases must respect those changes of presentation. -/
theorem unique_change_commutes {g : X → X} (P : X → X → Prop)
    (pick : ∀ i, P i (f i)) (only : Single P) (invariant : Carries P g) (i : X) :
    g (f i) = f (g i) :=
  only _ _ _ (invariant _ _ (pick i)) (pick _)

/-- Proof by finite paths, with no choice of a next-state function. -/
def Steps (R : X → X → Prop) (i : X) (n : Nat) : X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun j => i = j)
    (fun _ before k => ∃ j, before j ∧ R j k) n

theorem count_walk (h : Walk R x y) : ∃ n, Steps R x n y := by
  induction h with
  | start => exact ⟨0,rfl⟩
  | more _ e ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨n+1,_,p,e⟩

theorem steps_unique (det : Single R) {n : Nat}
    (h : Steps R x n y) (k : Steps R x n z) : y = z := by
  induction n generalizing y z with
  | zero => exact Eq.trans (Eq.symm h) k
  | succ n ih =>
    obtain ⟨j,q,e⟩ := h
    obtain ⟨l,p,t⟩ := k
    have eq : j = l := ih q p
    exact det _ _ _ (eq ▸ e) t

theorem steps_join {n m : Nat} (p : Steps R x n y) (q : Steps R y m z) :
    Steps R x (n+m) z := by
  induction m generalizing z with
  | zero =>
    change y = z at q
    exact q ▸ p
  | succ m ih =>
    obtain ⟨j,r,e⟩ := q
    exact ⟨j,ih r,e⟩

theorem steps_carry (h : Carries R f) {n : Nat} (p : Steps R x n y) :
    Steps R (f x) n (f y) := by
  induction n generalizing y with
  | zero => exact congrArg f p
  | succ n ih =>
    obtain ⟨j,r,e⟩ := p
    exact ⟨_,ih r,h _ _ e⟩

/-- Both changes stay in the history of this one start. Their delay
    need not be the same at other starts. No global period is required. -/
theorem commute_on_history {g : X → X} (det : Single R) (hf : Carries R f)
    (hg : Carries R g) (p : Walk R x (f x)) (q : Walk R x (g x)) :
    f (g x) = g (f x) := by
  obtain ⟨n,pn⟩ := count_walk p
  obtain ⟨m,qm⟩ := count_walk q
  have v := steps_join qm (steps_carry hg pn)
  rw [Nat.add_comm m n] at v
  exact steps_unique det (steps_join pn (steps_carry hf qm)) v

/-! ## 32. Counterexamples. -/

/-- Every corner occurs on one deterministic cycle. -/
abbrev Board := Bool × Bool
def quarter (p : Board) : Board := (!p.2,p.1)
def horizontal (p q : Board) := Action quarter p q ∧ p.2 = q.2
def vertical (p q : Board) := Action quarter p q ∧ p.1 = q.1

theorem full_square :
    Renewing (Action quarter) ∧ Single (Action quarter) ∧
    (∀ p q, Action quarter p q ↔ horizontal p q ∨ vertical p q) ∧
    Via horizontal vertical (false,false) (true,true) ∧
    ¬ Via vertical horizontal (false,false) (true,true) := by
  refine ⟨action_renewing ?_,fun _ _ _ h k => Eq.trans (Eq.symm h) k,?_,
    ⟨(true,false),⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  · rintro ⟨i,j⟩
    exact ⟨(j,!i),by cases i <;> rfl⟩
  · rintro ⟨i,j⟩ q
    constructor
    · intro h
      change quarter (i,j) = q at h
      subst q
      cases i <;> cases j
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
    · exact fun h => h.elim And.left And.left
  · rintro ⟨u,⟨e,keep⟩,_⟩
    change quarter (false,false) = u at e
    subst u
    exact Bool.false_ne_true keep

/-- Both actions preserve every arrow of the same fixed rule and
    reverse themselves. The two readings miss a third mark. -/
abbrev Marked := Bool × Bool × Bool
def tick (p : Marked) : Marked := (p.1,p.2.1,!p.2.2)
def turnA (p : Marked) : Marked := (!p.1,p.2)
def turnB (p : Marked) : Marked := (p.1,!p.2.1,p.1 ^^ p.2.2)
def face (p : Marked) : Board := (p.1,p.2.1)

theorem carried_marks :
    Renewing (Action tick) ∧ Single (Action tick) ∧
    ExactImage (Action tick) turnA (Action tick) ∧
    ExactImage (Action tick) turnB (Action tick) ∧
    (∀ p, turnA (turnA p) = p ∧ turnB (turnB p) = p) := by
  have r : Renewing (Action tick) := action_renewing (by
    rintro ⟨i,j,k⟩
    exact ⟨(i,j,!k),by cases k <;> rfl⟩)
  have d : Single (Action tick) := fun _ _ _ h k => Eq.trans (Eq.symm h) k
  refine ⟨r,d,carry_unique_exact r.1 d ?_,carry_unique_exact r.1 d ?_,?_⟩
  · intro i j ij
    change tick i = j at ij
    subst j
    rfl
  · rintro ⟨i,j,k⟩ t h
    change tick (i,j,k) = t at h
    subst t
    cases i <;> cases k <;> rfl
  · rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> exact ⟨rfl,rfl⟩

theorem order_recorded (p : Marked) :
    face (turnB (turnA p)) = face (turnA (turnB p)) ∧
    turnB (turnA p) = tick (turnA (turnB p)) ∧ turnB (turnA p) ≠ turnA (turnB p) := by
  rcases p with ⟨i,j,k⟩
  refine ⟨rfl,?_,?_⟩
  · cases i <;> cases k <;> rfl
  · intro h
    have eq := congrArg (fun z : Marked => z.2.2) h
    cases i <;> cases k <;> cases eq

/-! ## 33. Can preservation of the whole rule identify the other change?
    P classifies events of T. It need not be decidable, unique or total. -/

def Kind (T P : X → X → Prop) (i j : X) := T i j ∧ P i j

theorem exact_kind {T P : X → X → Prop} (h : ExactImage T f T)
    (tag : ∀ i j, P i j ↔ P (f i) (f j)) :
    ExactImage (Kind T P) f (Kind T P) := by
  intro i u
  constructor
  · rintro ⟨step,p⟩
    obtain ⟨j,ij,rfl⟩ := (h i u).mp step
    exact ⟨j,⟨ij,(tag i j).mpr p⟩,rfl⟩
  · rintro ⟨j,⟨ij,p⟩,rfl⟩
    exact ⟨(h i _).mpr ⟨j,ij,rfl⟩,(tag i j).mp p⟩

/-- Classify a genuine step by whether it changes a given reading.
    The named change f transports the entire law and leaves this reading
    alone. Exchange with the whole class follows without assuming that
    its members are individually preserved. -/
def Alter (T : X → X → Prop) (b : X → K) := Kind T (fun i j => b i ≠ b j)

theorem class_orders {T : X → X → Prop} (h : ExactImage T f T)
    (kept : ∀ i, b (f i) = b i) :
    SameSteps (Via (Alter T b) (Action f)) (Via (Action f) (Alter T b)) := by
  apply exact_iff_orders.mp
  refine exact_kind h ?_
  intro i j
  change b i ≠ b j ↔ b (f i) ≠ b (f j)
  rw [kept i,kept j]

/-- Even forward preservation suffices when the other move is singled
    out by its effect. The conclusion needs uniqueness only at f x. -/
theorem forced_order {T : X → X → Prop} {g : X → X}
    (h : Carries T f) (kept : ∀ i, b (f i) = b i)
    (gx : Alter T b x (g x))
    (only : ∀ j, Alter T b (f x) j → j = g (f x)) : f (g x) = g (f x) := by
  have ne : b (f x) ≠ b (f (g x)) := by
    rw [kept x,kept (g x)]
    exact gx.2
  exact only _ ⟨h _ _ gx.1,ne⟩

/-- A single connected rule on eight states. A permitted step flips the
    third mark alone or changes exactly one visible mark with either value
    of the third. The two distinguished actions are genuine steps. -/
def Five (p q : Marked) :=
  tick p = q ∨ (p.1 ≠ q.1 ∧ p.2.1 = q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 ≠ q.2.1)

theorem involution_exact {T : X → X → Prop} (h : Carries T f) (undo : ∀ i, f (f i) = i) :
    ExactImage T f T := by
  intro i u
  constructor
  · intro e
    have k := h _ _ e
    rw [undo i] at k
    exact ⟨_,k,undo u⟩
  · rintro ⟨j,e,rfl⟩
    exact h _ _ e

theorem same_five :
    Renewing Five ∧ (∀ i, Five i (turnA i) ∧ Five i (turnB i)) ∧
    ExactImage Five turnA Five ∧ ExactImage Five turnB Five := by
  have inv := carried_marks.2.2.2.2
  have ne : ∀ i : Bool, i ≠ !i := by
    intro i
    cases i
    · exact Bool.false_ne_true
    · exact fun h => Bool.false_ne_true h.symm
  have flip : ∀ i j : Bool, i ≠ j → (!i) ≠ (!j) := by
    intro i j h eq
    have u := congrArg Bool.not eq
    rw [Bool.not_not,Bool.not_not] at u
    exact h u
  have each : ∀ i, Five i (turnA i) ∧ Five i (turnB i) :=
    fun i => ⟨.inr (.inl ⟨ne _,rfl⟩),.inr (.inr ⟨rfl,ne _⟩)⟩
  refine ⟨⟨fun i => ⟨_,(each i).1⟩,?_⟩,each,
    involution_exact ?_ (fun i => (inv i).1),involution_exact ?_ (fun i => (inv i).2)⟩
  · intro i
    have t := (each (turnA i)).1
    rw [(inv i).1] at t
    exact ⟨_,t⟩
  · rintro i j (e|⟨n,p⟩|⟨p,n⟩)
    · subst j
      exact .inl rfl
    · exact .inr (.inl ⟨flip _ _ n,p⟩)
    · exact .inr (.inr ⟨congrArg Bool.not p,n⟩)
  · rintro i j (e|⟨n,p⟩|⟨p,n⟩)
    · subst j
      exact .inl ((carried_marks.2.2.2.1 i _).mpr ⟨_,rfl,rfl⟩)
    · exact .inr (.inl ⟨n,congrArg Bool.not p⟩)
    · exact .inr (.inr ⟨p,flip _ _ n⟩)

/-! ## 34. A sharp bound when each operation always changes just its
    own reading, and the two readings completely identify a state. -/

def ThreeValues (a : X → Y) :=
  ∃ i j k, a i ≠ a j ∧ a i ≠ a k ∧ a j ≠ a k

/-- The two rows sharing any one retained value are distinct, and all
    rows belonging to different retained values are distinct as well. -/
def SixCases (a : X → Y) (b : X → K) :=
  ∃ i j k u v w, (a i ≠ a j ∧ a i ≠ a k ∧ a j ≠ a k) ∧
    (a u = a i ∧ a v = a j ∧ a w = a k) ∧
    (b u ≠ b i ∧ b v ≠ b j ∧ b w ≠ b k)

theorem double_three (h : ThreeValues a) (keep : ∀ i, a (f i) = a i)
    (moves : ∀ i, b (f i) ≠ b i) : SixCases a b := by
  obtain ⟨i,j,k,t⟩ := h
  exact ⟨i,j,k,f i,f j,f k,t,⟨keep i,keep j,keep k⟩,moves i,moves j,moves k⟩

/-- Decidability is used to choose a reading witnessing the discrepancy. -/
theorem disagreement_needs_six {g : X → X} [DecidableEq Y]
    (sep : CompletePair a b) (ma : ∀ i, a (f i) ≠ a i) (kb : ∀ i, b (f i) = b i)
    (mb : ∀ i, b (g i) ≠ b i) (ka : ∀ i, a (g i) = a i)
    (diff : f (g x) ≠ g (f x)) : SixCases a b ∨ SixCases b a := by
  by_cases same : a (f (g x)) = a (g (f x))
  · have other : b (f (g x)) ≠ b (g (f x)) := fun e => diff (sep _ _ same e)
    rw [kb] at other
    have move := mb (f x)
    rw [kb] at move
    exact .inr (double_three ⟨x,g x,g (f x),Ne.symm (mb x),Ne.symm move,other⟩ kb ma)
  · rw [ka] at same
    have move := ma (g x)
    rw [ka] at move
    exact .inl (double_three ⟨x,f (g x),f x,Ne.symm move,Ne.symm (ma x),same⟩ ka mb)

abbrev Dial := Place × Bool
def forward : Place → Place
  | .A => .B
  | .B => .C
  | .C => .A
def backward : Place → Place
  | .A => .C
  | .B => .A
  | .C => .B
def turnDial (p : Dial) : Dial :=
  (if p.2 then backward p.1 else forward p.1,p.2)
def changeColour (p : Dial) : Dial := (p.1,!p.2)

theorem permutation_distinct {g : X → X}
    (undo : ∀ i, g (f i) = i) (redo : ∀ i, f (g i) = i) :
    ExactImage (fun i j => i ≠ j) f (fun i j => i ≠ j) := by
  intro i u
  constructor
  · intro ne
    exact ⟨g u,fun eq => ne ((congrArg f eq).trans (redo u)),redo u⟩
  · rintro ⟨j,ne,rfl⟩ eq
    exact ne ((undo i).symm.trans ((congrArg g eq).trans (undo j)))

/-- For the single rule "move to any different state", these bijections
    are themselves moves and each transports the full rule exactly. -/
theorem six_example :
    let T := fun p q : Dial => p ≠ q
    Renewing T ∧ ExactImage T turnDial T ∧ ExactImage T changeColour T ∧
    (∀ p, T p (turnDial p) ∧ T p (changeColour p) ∧
      (turnDial p).2 = p.2 ∧ (changeColour p).1 = p.1 ∧
      turnDial (changeColour p) ≠ changeColour (turnDial p)) := by
  intro T
  let undo : Dial → Dial := fun p =>
    (if p.2 then forward p.1 else backward p.1,p.2)
  have colour : ∀ p, changeColour (changeColour p) = p := by
    rintro ⟨_,j⟩; cases j <;> rfl
  have moves : ∀ p, T p (changeColour p) := by
    rintro ⟨i,j⟩ h
    have bad := congrArg Prod.snd h
    cases j <;> cases bad
  refine ⟨⟨fun p => ⟨_,moves p⟩, fun p => ⟨_,Ne.symm (moves p)⟩⟩,
    permutation_distinct (g := undo) ?_ ?_,permutation_distinct colour colour,?_⟩
  · rintro ⟨i,j⟩; cases i <;> cases j <;> rfl
  · rintro ⟨i,j⟩; cases i <;> cases j <;> rfl
  · rintro ⟨i,j⟩
    refine ⟨?_,moves _,rfl,rfl,?_⟩ <;> intro eq <;>
      have bad := congrArg Prod.fst eq <;> cases i <;> cases j <;> cases bad


/-! ## 35. A law, a local option, and what could be meant by the same
    option after a return. X contains the admitted wholes. No choice of
    a next-state function is made in the general results. -/

/-- Read the two off-diagonal cells relative to the unique self-yes.
    The allowed patterns are 00,10,11. A step changes one cell. -/
inductive LinkMove : Place → Place → Prop where
  | ab : LinkMove .A .B
  | ba : LinkMove .B .A
  | bc : LinkMove .B .C
  | cb : LinkMove .C .B

def cells : Place → Board
  | .A => (false,false)
  | .B => (true,false)
  | .C => (true,true)

def CanEdit (p : Place) (slot : Board → Bool) :=
  ∃ q, LinkMove p q ∧ slot (cells p) ≠ slot (cells q)

theorem gain_and_loss :
    Renewing LinkMove ∧ (∀ i j, LinkMove i j → LinkMove j i) ∧
    CanEdit .A Prod.fst ∧ ¬ CanEdit .A Prod.snd ∧
    CanEdit .B Prod.fst ∧ CanEdit .B Prod.snd ∧
    ¬ CanEdit .C Prod.fst ∧ CanEdit .C Prod.snd := by
  have undo : ∀ i j, LinkMove i j → LinkMove j i := by
    intro i j e
    cases e
    · exact .ba
    · exact .ab
    · exact .cb
    · exact .bc
  have next : ∀ i, ∃ j, LinkMove i j := by
    intro i
    cases i
    · exact ⟨_,.ab⟩
    · exact ⟨_,.ba⟩
    · exact ⟨_,.cb⟩
  refine ⟨⟨next,?_⟩,undo,⟨_,.ab,Bool.false_ne_true⟩,?_,
    ⟨_,.ba,Ne.symm Bool.false_ne_true⟩,⟨_,.bc,Bool.false_ne_true⟩,?_,
    ⟨_,.cb,Ne.symm Bool.false_ne_true⟩⟩
  · intro i
    obtain ⟨j,e⟩ := next i
    exact ⟨_,undo i j e⟩
  · rintro ⟨_,e,ne⟩
    cases e
    exact ne rfl
  · rintro ⟨_,e,ne⟩
    cases e
    exact ne rfl

/-- The deterministic cycle has exactly the same three admitted cases.
    The possible one-cell alternatives are still defined by LinkMove. -/
theorem moving_context :
    Renewing (Action forward) ∧ Single (Action forward) ∧
    Action forward .A .B ∧ Action forward .B .C ∧ Action forward .C .A ∧
    ¬ CanEdit .A Prod.snd ∧ CanEdit .B Prod.snd := by
  refine ⟨action_renewing ?_,fun _ _ _ h k => Eq.trans (Eq.symm h) k,
    rfl,rfl,rfl,gain_and_loss.2.2.2.1,gain_and_loss.2.2.2.2.2.1⟩
  intro j
  exact ⟨backward j,by cases j <;> rfl⟩

/-- Literally keeping the same destinations at either endpoint makes
    a full event relation a disjoint collection of complete blocks. -/
theorem fixed_rows_iff (h : Renewing R) :
    (∀ i j, R i j → Contact.Row R i j) ↔ Equivalence R := by
  constructor
  · intro same
    have refl : ∀ i, R i i := by
      intro i
      obtain ⟨j,e⟩ := h.2 i
      exact (same j i e i).mp e
    exact ⟨refl,fun {i j} e => (same i j e i).mp (refl i),
      fun {i j k} e d => (same i j e k).mpr d⟩
  · exact fun e _ _ r _ => ⟨e.trans (e.symm r),e.trans r⟩

/-! ## 36. Carry both endpoints. First test the arrow relation itself. -/

def Along (R C : X → X → Prop) :=
  ∀ i j k l, R i j → R k l → (C i k ↔ C j l)

def Column (R : X → X → Prop) (i j : X) := ∀ t, R t i ↔ R t j

def PairedReadings (R : X → X → Prop) :=
  (∀ i j k, R i j → R i k → Contact.Row R j k) ∧
  (∀ i j k, R j i → R k i → Column R j k)

/-- This equivalence needs no productivity, symmetry or finiteness. -/
theorem along_iff_readings : Along R R ↔ PairedReadings R := by
  constructor
  · intro h
    constructor
    · intro i j k ij ik t
      exact ⟨fun jt => (h i k j t ik jt).mp ij,fun kt => (h i j k t ij kt).mp ik⟩
    · intro i j k ji ki t
      exact ⟨fun tj => (h t j k i tj ki).mpr ji,fun tk => (h t k j i tk ji).mpr ki⟩
  · rintro ⟨rows,cols⟩ i j k l ij kl
    exact ⟨fun ik => (rows _ _ _ ij ik l).mpr kl,
      fun jl => (cols _ _ _ jl kl i).mp ij⟩

/-- On a fully reproduced carrier, the two kinds of matching are
    identical and are also detected by just one shared neighbour. -/
theorem shared_iff_rows (h : Renewing R) (p : Along R R) (i j : X) :
    (Contact.Row R i j ↔ ∃ t, R i t ∧ R j t) ∧
    (Column R i j ↔ ∃ t, R t i ∧ R t j) ∧ (Contact.Row R i j ↔ Column R i j) := by
  obtain ⟨r,c⟩ := along_iff_readings.mp p
  obtain ⟨v,iv⟩ := h.1 i
  obtain ⟨u,ui⟩ := h.2 i
  have one : Contact.Row R i j → Column R i j := fun e => c v i j iv ((e v).mp iv)
  have two : Column R i j → Contact.Row R i j := fun e => r u i j ui ((e u).mp ui)
  exact ⟨⟨fun e => ⟨v,iv,(e v).mp iv⟩,fun ⟨t,a,b⟩ => two (c t i j a b)⟩,
    ⟨fun e => ⟨u,ui,(e u).mp ui⟩,fun ⟨t,a,b⟩ => one (r t i j a b)⟩,one,two⟩

theorem classes_advance (h : Renewing R) (p : Along R R) :
    Along R (Contact.Row R) := by
  intro i j k l ij kl
  obtain ⟨r,c⟩ := along_iff_readings.mp p
  constructor
  · intro same
    exact r i j l ij ((same l).mpr kl)
  · intro same
    have cols := (shared_iff_rows h p j l).2.2.mp same
    exact (shared_iff_rows h p i k).2.2.mpr (c l i k ((cols i).mp ij) kl)

theorem along_rectangle (past : ∀ i, ∃ j, R j i) (p : Along R R) :
    Rectangular R := by
  intro i j k l ik jk il
  obtain ⟨u,ui⟩ := past i
  obtain ⟨r,c⟩ := along_iff_readings.mp p
  exact (r u i j ui ((c k i j ik jk u).mp ui) l).mp il

/-- A contact yes is not an unconstrained instruction to advance an
    endpoint. Independent advances would force the forbidden rectangle. -/
theorem contact_not_along (n : HasYes Q) (p : Projection Q) : ¬ Along Q Q := by
  intro h
  apply no_rectangle_law n p
  intro i j k l ik jk il
  exact (h j k l i jk (symmetry p il)).mpr (symmetry p ik)

/-! ## 37. Which option sets are specified using only the arrows? -/

def ReverseOf (R : X → X → Prop) (i j : X) := R j i

/-- An invertible renaming, described relationally. No algorithm for
    constructing a transporter from the starting state is introduced. -/
def Relabel (R H : X → X → Prop) :=
  Renewing H ∧ Single H ∧ Single (ReverseOf H) ∧ Along H R

def InvariantEdit (R M : X → X → Prop) :=
  ∀ H, Relabel R H → Along H M

theorem along_equality_iff :
    Along R Eq ↔ Single R ∧ Single (ReverseOf R) := by
  constructor
  · intro p
    exact ⟨fun i j k ij ik => (p _ _ _ _ ij ik).mp rfl,
           fun i j k ji ki => (p j i k i ji ki).mpr rfl⟩
  · rintro ⟨out,prior⟩ i j k l ij kl
    constructor
    · intro e
      subst k
      exact out _ _ _ ij kl
    · intro e
      subst l
      exact prior _ _ _ ij kl

theorem unique_renames (h : Renewing R) (next : Single R) (past : Single (ReverseOf R)) :
    Relabel R R := by
  refine ⟨h,next,past,along_iff_readings.mpr ⟨?_,?_⟩⟩
  · intro i j k ij ik
    rw [next i j k ij ik]
    exact fun _ => Iff.rfl
  · intro i j k ji ki
    rw [past i j k ji ki]
    exact fun _ => Iff.rfl

/-- Exact preservation of every relation invariant under a relabelling
    of the arrows, with the option of leaving the whole unchanged included. -/
theorem all_invariant_iff (h : Renewing R) :
    (∀ M, InvariantEdit R M → Along R M) ↔ Single R ∧ Single (ReverseOf R) := by
  constructor
  · intro all
    exact along_equality_iff.mp (all Eq (fun _ r =>
      along_equality_iff.mpr ⟨r.2.1,r.2.2.1⟩))
  · exact fun ⟨n,p⟩ _ inv => inv _ (unique_renames h n p)

/-- For any such edit each new option has a single old source. -/
theorem unique_edit_origin (h : Renewing R) (n : Single R) (p : Single (ReverseOf R))
    (inv : InvariantEdit R S) (xy : R x y) (v : X) :
    S y v ↔ ∃ u, S x u ∧ R u v ∧ ∀ w, S x w → R w v → w = u := by
  have m := inv R (unique_renames h n p)
  constructor
  · intro yv
    obtain ⟨u,uv⟩ := h.2 v
    exact ⟨u,(m x y u v xy uv).mpr yv,uv,fun w _ wv => p v w u wv uv⟩
  · rintro ⟨u,xu,uv,_⟩
    exact (m _ _ _ _ xy uv).mp xu

/-- A *fixed* collection of ways to change whole states, each of which
    carries successful events to events. Distinct results may merge. -/
def Alternatives (E : (X → X) → Prop) (i j : X) := ∃ g, E g ∧ g i = j

theorem alternatives_image {E : (X → X) → Prop} (det : Single R)
    (carry : ∀ g, E g → Carries R g) (xy : R x y) (v : X) :
    Alternatives E y v ↔ ∃ u, Alternatives E x u ∧ R u v := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g x,⟨g,hg,rfl⟩,carry g hg _ _ xy⟩
  · rintro ⟨u,⟨g,hg,rfl⟩,uv⟩
    exact ⟨g,hg,det _ _ _ (carry g hg _ _ xy) uv⟩

/-- Identity as the only edit already tests the necessity of uniqueness. -/
theorem alternatives_iff_single :
    (∀ E, (∀ g, E g → Carries R g) → ∀ i j, R i j → ∀ v,
      Alternatives E j v ↔ ∃ u, Alternatives E i u ∧ R u v) ↔ Single R := by
  constructor
  · intro all i j k ij ik
    let E := fun g : X → X => ∀ a, g a = a
    have h : ∀ g, E g → Carries R g := by
      intro g eg a b ab
      rw [eg a,eg b]
      exact ab
    obtain ⟨g,hg,e⟩ := (all E h i j ij k).mpr ⟨i,⟨id,fun _ => rfl,rfl⟩,ik⟩
    exact (hg j).symm.trans e
  · exact fun det _ h _ _ step v => alternatives_image det h step v

/-- A unique next state and a predecessor everywhere do not rule out
    merging on an infinite domain. -/
theorem merger :
    Renewing (Action Nat.pred) ∧ Single (Action Nat.pred) ∧
    ExactImage (Action Nat.pred) id (Action Nat.pred) ∧
    ExactImage (Action Nat.pred) Nat.pred (Action Nat.pred) ∧
    id (1 : Nat) ≠ Nat.pred 1 ∧ id (0 : Nat) = Nat.pred 0 := by
  have h : Renewing (Action Nat.pred) := action_renewing (fun i => ⟨i+1,rfl⟩)
  have n : Single (Action Nat.pred) := fun _ _ _ a b => Eq.trans (Eq.symm a) b
  exact ⟨h,n,carry_unique_exact h.1 n (fun _ _ e => e),
    carry_unique_exact h.1 n (fun _ _ e => congrArg Nat.pred e),(fun e => Bool.false_ne_true (congrArg (fun n => Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) n) e)),rfl⟩

/-! ## 38. Comparing the actual edits to relationship cells.
    readouts identify wholes. A label specifies a possible involution
    on readouts, such as toggling the cells where two tables differ.
    It need not be available at a given state. -/

def CanUse (R : X → X → Prop) (read : X → Y) (edit : K → Y → Y) (i : X) (k : K) :=
  ∃ j, R i j ∧ read j = edit k (read i)

def NoLoss (R : X → X → Prop) (read : X → Y) (edit : K → Y → Y) :=
  ∀ i j, R i j → ∀ k, CanUse R read edit i k → CanUse R read edit j k

variable {edit : K → Y → Y}

/-- If even the edit just performed remains available, a self-inverse
    change can be undone. It is enough for readouts to separate states. -/
theorem repeat_reverses (sep : ∀ i j, a i = a j → i = j)
    (twice : ∀ k v, edit k (edit k v) = v)
    (named : ∀ i j, R i j → ∃ k, a j = edit k (a i))
    (again : ∀ i j k, R i j → a j = edit k (a i) → CanUse R a edit j k)
    (xy : R x y) : R y x := by
  obtain ⟨k,e⟩ := named _ _ xy
  obtain ⟨t,yt,h⟩ := again _ _ k xy e
  rw [e,twice] at h
  exact (sep t x h) ▸ yt

theorem no_loss_exact (sep : ∀ i j, a i = a j → i = j)
    (twice : ∀ k v, edit k (edit k v) = v)
    (named : ∀ i j, R i j → ∃ k, a j = edit k (a i))
    (persist : NoLoss R a edit) (xy : R x y) (k : K) :
    CanUse R a edit x k ↔ CanUse R a edit y k := by
  have back := repeat_reverses sep twice named
    (fun i j l ij e => persist i j ij l ⟨j,ij,e⟩) xy
  exact ⟨persist _ _ xy k,persist _ _ back k⟩

/-- If two edits are possible at x and each survives the other,
    commutation of their effects gives a common accessible end state. -/
theorem edits_meet (sep : ∀ i j, a i = a j → i = j)
    (persist : NoLoss R a edit) (xy : R x y) (xz : R x z)
    {k l : K} (ey : a y = edit k (a x)) (ez : a z = edit l (a x))
    (comm : edit l (edit k (a x)) = edit k (edit l (a x))) :
    ∃ t, R y t ∧ R z t ∧ a t = edit l (a y) ∧ a t = edit k (a z) := by
  obtain ⟨t,yt,ht⟩ := persist x y xy l ⟨z,xz,ez⟩
  obtain ⟨u,zu,hu⟩ := persist x z xz k ⟨y,xy,ey⟩
  have eq : a t = a u := by rw [ht,hu,ey,ez,comm]
  exact ⟨t,yt,(sep t u eq).symm ▸ zu,ht,eq.trans hu⟩

/-- A change of cells is read from two Boolean tables. These equations
    are pointwise and need no function extensionality. -/
theorem bit_laws (i j k : Bool) :
    (i ^^ (i ^^ j)) = j ∧ ((i ^^ j) ^^ j) = i ∧
    ((i ^^ j) ^^ k) = ((i ^^ k) ^^ j) := by
  cases i <;> cases j <;> cases k <;> exact ⟨rfl,rfl,rfl⟩

/-! ## 39. The actual directional views of the incidence table.
    Both definitions below match RHViews.lean. No ReadThrough is used. -/
variable {H G : X → X → Prop}

def VisibleRows (Q : X → X → Prop) (k : X) (p : X → Prop) : Prop :=
  ∃ x, Contact.A Q k x ∧ ∀ t, Q x t ↔ p t

def SameViews (Q R : X → X → Prop) : Prop :=
  (∀ k p, VisibleRows Q k p ↔ VisibleRows R k p) ∧
  (∀ k p, VisibleRows (fun a b => Q b a) k p ↔ VisibleRows (fun a b => R b a) k p)

theorem same_views_self (Q : X → X → Prop) : SameViews Q Q :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem same_views_trans (a : SameViews Q R) (b : SameViews R S) : SameViews Q S :=
  ⟨fun k p => (a.1 k p).trans (b.1 k p),fun k p => (a.2 k p).trans (b.2 k p)⟩

theorem same_views_symm (h : SameViews Q R) : SameViews R Q :=
  ⟨fun k p => (h.1 k p).symm,fun k p => (h.2 k p).symm⟩

theorem same_views_family :
    SameViews Q R ↔ ∀ S, SameViews Q S ↔ SameViews R S :=
  ⟨fun h _ => ⟨same_views_trans (same_views_symm h),same_views_trans h⟩,
   fun h => (h R).mpr (same_views_self R)⟩

/-- The stated promise to lose no positive directional witness in either
    direction suffices. A common table family alone selects no evaluation. -/
def KeepsViews (Q R : X → X → Prop) :=
  (∀ k p, VisibleRows Q k p → VisibleRows R k p) ∧
  (∀ k p, VisibleRows (fun a b => Q b a) k p → VisibleRows (fun a b => R b a) k p)

theorem retains_on_paths {T : (X → X → Prop) → (X → X → Prop) → Prop}
    (h : ∀ i j, T i j → KeepsViews i j) (path : Walk T Q R) : KeepsViews Q R := by
  induction path with
  | start => exact ⟨fun _ _ p => p,fun _ _ p => p⟩
  | more _ e ih =>
    exact ⟨fun k p x => (h _ _ e).1 k p (ih.1 k p x),
      fun k p x => (h _ _ e).2 k p (ih.2 k p x)⟩

theorem views_of_return {T : (X → X → Prop) → (X → X → Prop) → Prop}
    (h : ∀ i j, T i j → KeepsViews i j) (edge : T Q R) (back : Walk T R Q) :
    SameViews Q R := by
  have one := h Q R edge
  have two := retains_on_paths h back
  exact ⟨fun k p => ⟨one.1 k p,two.1 k p⟩,fun k p => ⟨one.2 k p,two.2 k p⟩⟩

theorem views_single (unique : Single Q) (same : SameViews Q R) : Single R := by
  intro i j k ij ik
  have v : VisibleRows R i (R i) := ⟨i,.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  obtain ⟨u,_,matchRow⟩ := (same.1 i (R i)).mpr v
  exact unique u j k ((matchRow j).mpr ij) ((matchRow k).mpr ik)

/-- R and Q allow the same replacements. If one row can land in three
    different columns in Q,R,S, the pattern of cells changed from Q to S
    cannot be reused starting from R. No decidability of cells is needed. -/
def SameEdit (Q S R H : X → X → Prop) :=
  ∀ i j, (Q i j ↔ S i j) ↔ (R i j ↔ H i j)

theorem third_column_blocks (unique : Single Q)
    (qr : SameViews Q R) (qs : SameViews Q S)
    {i j k l : X} (a0 : Q i j) (a1 : R i k) (a2 : S i l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ¬ ∃ H, SameViews R H ∧ SameEdit Q S R H := by
  rintro ⟨H,rh,agree⟩
  have ur := views_single unique qr
  have us := views_single unique qs
  have uh := views_single ur rh
  have qk : ¬ Q i k := fun e => jk (unique _ _ _ a0 e)
  have sk : ¬ S i k := fun e => kl (us _ _ _ e a2)
  have hk := ((agree i k).mp ⟨fun e => (qk e).elim,fun e => (sk e).elim⟩).mp a1
  have rj : ¬ R i j := fun e => jk (ur _ _ _ e a1)
  have hj : ¬ H i j := fun e => jk (uh _ _ _ e hk)
  have sj := ((agree i j).mpr ⟨fun e => (rj e).elim,fun e => (hj e).elim⟩).mp a0
  exact jl (us _ _ _ sj a2)

/-! ## 40. How far can an edit in one family of views reach? -/
theorem shared_yes_row (h : SameViews Q R) (q : Q x y) (r : R x y) :
    ∀ j, Q x j ↔ R x j := by
  have v : VisibleRows R x (R x) := ⟨x,.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  obtain ⟨u,c,e⟩ := (h.1 _ _).mpr v
  rcases c with eq | no
  · exact fun j => (eq j).symm.trans (e j)
  · exact (no ⟨y,q,(e y).mpr r⟩).elim

theorem shared_yes_column (h : SameViews Q R) (q : Q x y) (r : R x y) :
    ∀ i, Q i y ↔ R i y :=
  shared_yes_row (Q := fun a b => Q b a) (R := fun a b => R b a) ⟨h.2,h.1⟩ q r

def Neighbours (Q : X → X → Prop) (p t : X × X) :=
  Q p.1 p.2 ∧ Q t.1 t.2 ∧ (p.1 = t.1 ∨ p.2 = t.2)

/-- Agreement propagates along any finite chain of old yeses sharing
    a row or a column. The symmetry here is between tables, not cells. -/
theorem component_survives {p t : X × X} (h : SameViews Q R)
    (walk : Walk (Neighbours Q) p t) (yes : R p.1 p.2) : R t.1 t.2 := by
  induction walk with
  | start => exact yes
  | @more i j _ step ih =>
    rcases step with ⟨qi,qj,s|s⟩
    · have e := shared_yes_row h qi ih j.2
      rw [s] at e
      exact e.mp qj
    · have e := shared_yes_column h qi ih j.1
      rw [s] at e
      exact e.mp qj

theorem gain_same_row (h : SameViews Q R) (q : Q x y) (lost : ¬ R x y) :
    ∃ k, R x k ∧ ¬ Q x k := by
  have v : VisibleRows (fun a b => Q b a) y (fun i => Q i y) :=
    ⟨y,.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  obtain ⟨k,_,e⟩ := (h.2 _ _).mp v
  have gain := (e x).mpr q
  exact ⟨k,gain,fun a => lost ((shared_yes_row h a gain y).mp q)⟩

/-- The four witnesses are distinct. The last column need not be k. -/
theorem four_changes (h : SameViews Q R) (q : Q x y) (lost : ¬ R x y) :
    ∃ k i m, k ≠ y ∧ i ≠ x ∧ m ≠ y ∧ (R x k ∧ ¬ Q x k) ∧
      (R i y ∧ ¬ Q i y) ∧ (Q i m ∧ ¬ R i m) := by
  obtain ⟨k,rk,nk⟩ := gain_same_row h q lost
  obtain ⟨i,ri,ni⟩ := gain_same_row (Q := fun a b => Q b a)
    (R := fun a b => R b a) ⟨h.2,h.1⟩ q lost
  obtain ⟨m,qm,nm⟩ := gain_same_row (same_views_symm h) ri ni
  exact ⟨k,i,m,fun e => lost (e ▸ rk),fun e => lost (e ▸ ri),
    fun e => ni (e ▸ qm),⟨rk,nk⟩,⟨ri,ni⟩,⟨qm,nm⟩⟩

/-! ## 41. Reusing a change without postulating a composition rule.
    A possible replacement need not actually occur as an event. -/

def Tr (Q : X → X → Prop) := fun a b => Q b a
def Match (Q R : X → X → Prop) (i j : X) := ∀ t, Q i t ↔ R j t
def TableEq (Q R : X → X → Prop) := ∀ i j, Q i j ↔ R i j

theorem flip_views (h : SameViews Q R) : SameViews (Tr Q) (Tr R) := ⟨h.2,h.1⟩

theorem find_reading (h : SameViews Q R) (i : X) : ∃ j, Match Q R i j := by
  obtain ⟨j,_,e⟩ := (h.1 i (Q i)).mp ⟨i,.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  exact ⟨j,fun t => (e t).symm⟩

theorem reading_transfer (h : SameViews Q R) (a : Match Q Q x y) : Match R R x y := by
  intro i
  obtain ⟨j,e⟩ := find_reading (flip_views (same_views_symm h)) i
  exact (e x).trans ((a j).trans (e y).symm)

/-- Compare the observed pairs of before and after readings. -/
def ChangePairs (Q S : X → X → Prop) (p t : X → Prop) :=
  ∃ i, (∀ j, Q i j ↔ p j) ∧ ∀ j, S i j ↔ t j

def SameChange (Q S R H : X → X → Prop) :=
  ∀ p t, ChangePairs Q S p t ↔ ChangePairs R H p t

def FollowsRows (Q S R H : X → X → Prop) :=
  ∀ i j, Match R Q i j → Match H S i j

theorem same_change_iff (qr : SameViews Q R) (qs : SameViews Q S) :
    SameChange Q S R H ↔ FollowsRows Q S R H := by
  constructor
  · intro same i j eq
    obtain ⟨k,r,s⟩ := (same (R i) (H i)).mpr ⟨i,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
    have m := reading_transfer qs (x := k) (y := j) (fun t => (r t).trans (eq t))
    exact fun t => (s t).symm.trans (m t)
  · intro f p t
    constructor
    · rintro ⟨j,a,b⟩
      obtain ⟨i,e⟩ := find_reading qr j
      exact ⟨i,fun k => (e k).symm.trans (a k),
        fun k => (f i j (fun v => (e v).symm) k).trans (b k)⟩
    · rintro ⟨i,a,b⟩
      obtain ⟨j,e⟩ := find_reading (same_views_symm qr) i
      exact ⟨j,fun k => (e k).symm.trans (a k),fun k => (f i j e k).symm.trans (b k)⟩

/-- Copied to identify the resulting expression with the project formula. -/
def ReadThrough (Q R S : X → X → Prop) (x y : X) : Prop :=
  ∃ i, (∀ a, R x a ↔ Q i a) ∧ S i y

theorem through_rows (qs : SameViews Q S) :
    FollowsRows Q S R (ReadThrough Q R S) := by
  intro i j e t
  constructor
  · rintro ⟨k,u,v⟩
    exact (reading_transfer qs (x := k) (y := j)
      (fun a => (u a).symm.trans (e a)) t).mp v
  · exact fun a => ⟨j,e,a⟩

theorem through_columns (qr : SameViews Q R) :
    FollowsRows (Tr Q) (Tr R) (Tr S) (Tr (ReadThrough Q R S)) := by
  intro i j e t
  constructor
  · rintro ⟨k,u,v⟩
    exact (u j).mpr ((e k).mp v)
  · intro a
    obtain ⟨k,u⟩ := find_reading (same_views_symm qr) t
    exact ⟨k,u,(e k).mpr ((u j).mp a)⟩

theorem forced_formula (qr : SameViews Q R) (qs : SameViews Q S) :
    SameChange Q S R H ↔ TableEq H (ReadThrough Q R S) := by
  refine (same_change_iff qr qs).trans ?_
  constructor
  · intro f i t
    obtain ⟨j,e⟩ := find_reading (same_views_symm qr) i
    exact (f i j e t).trans (through_rows qs i j e t).symm
  · exact fun h i j e t => (h i t).trans (through_rows qs i j e t)

theorem visibility_match (total : ∀ i, ∃ j, Match Q R i j)
    (e : Match Q R x y) {p : X → Prop} (v : VisibleRows Q x p) : VisibleRows R y p := by
  obtain ⟨i,c,a⟩ := v
  obtain ⟨j,b⟩ := total i
  refine ⟨j,?_,fun t => (b t).symm.trans (a t)⟩
  rcases c with eq | no
  · exact .inl (fun t => (b t).symm.trans ((eq t).trans (e t)))
  · exact .inr (fun ⟨t,r,s⟩ => no ⟨t,(e t).mpr r,(b t).mpr s⟩)

theorem row_visibility (qr : SameViews Q R) (qs : SameViews Q S)
    (f : FollowsRows Q S R H) (i : X) (p : X → Prop) :
    VisibleRows Q i p ↔ VisibleRows H i p := by
  have a : ∀ u, ∃ v, Match H S u v := by
    intro u
    obtain ⟨v,e⟩ := find_reading (same_views_symm qr) u
    exact ⟨v,f u v e⟩
  have b : ∀ v, ∃ u, Match S H v u := by
    intro v
    obtain ⟨u,e⟩ := find_reading qr v
    exact ⟨u,fun k => (f u v (fun t => (e t).symm) k).symm⟩
  obtain ⟨j,m⟩ := find_reading (same_views_symm qr) i
  have n := f i j m
  have step : VisibleRows R i p ↔ VisibleRows Q j p :=
    ⟨visibility_match (find_reading (same_views_symm qr)) m,
      visibility_match (find_reading qr) (fun t => (m t).symm)⟩
  exact (qr.1 i p).trans (step.trans ((qs.1 j p).trans
    ⟨visibility_match b (fun t => (n t).symm),visibility_match a n⟩))

/-- Closure without symmetry, a chosen representative or a finite carrier. -/
theorem through_closed (qr : SameViews Q R) (qs : SameViews Q S) :
    SameViews Q (ReadThrough Q R S) :=
  ⟨row_visibility qr qs (through_rows qs),
   row_visibility (flip_views qs) (flip_views qr) (through_columns qr)⟩

theorem through_back (qr : SameViews Q R) (qs : SameViews Q S) :
    TableEq (ReadThrough R Q (ReadThrough Q R S)) S := by
  have rh := same_views_trans (same_views_symm qr) (through_closed qr qs)
  intro i t
  obtain ⟨j,m⟩ := find_reading qr i
  exact (through_rows rh i j m t).trans (through_rows qs j i (fun k => (m k).symm) t)

/-- One common positive answer on each nonempty output row.
    There need only be one suitable input match. -/
def MeetOutput (Q S R H : X → X → Prop) :=
  ∀ i t, H i t → ∃ j k, Match R Q i j ∧ H i k ∧ S j k

theorem overlap_iff_change (qr : SameViews Q R) (qs : SameViews Q S)
    (rh : SameViews R H) : MeetOutput Q S R H ↔ SameChange Q S R H := by
  have ht := same_views_trans (same_views_symm (same_views_trans qr rh)) (through_closed qr qs)
  constructor
  · intro overlap
    apply (forced_formula qr qs).mpr
    have hit : ∀ i j, H i j → ∀ k, H i k ↔ ReadThrough Q R S i k := by
      intro i j a
      obtain ⟨u,k,e,b,c⟩ := overlap i j a
      exact shared_yes_row ht b ⟨u,e,c⟩
    intro i j
    refine ⟨fun a => (hit i j a j).mp a,?_⟩
    intro a
    obtain ⟨k,e⟩ := find_reading (flip_views (same_views_symm ht)) j
    exact (hit i k ((e i).mp a) j).mpr a
  · intro same i t a
    obtain ⟨j,e⟩ := find_reading (same_views_symm qr) i
    exact ⟨j,t,e,a,((same_change_iff qr qs).mp same i j e t).mp a⟩

/-- Compare two edits by a one-sided test on available input readings
    and one common yes at each end. No equality of rows is postulated. -/
def WitnessChange (Q S R H : X → X → Prop) :=
  ∀ i t, H i t → ∃ j a b, (∀ p, VisibleRows R i p → VisibleRows Q j p) ∧
    R i a ∧ Q j a ∧ H i b ∧ S j b

theorem visible_hit (v : ∀ p, VisibleRows R x p → VisibleRows Q y p)
    (a : R x z) (b : Q y z) : Match R Q x y := by
  obtain ⟨i,c,r⟩ := v (R x) ⟨x,.inl (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases c with eq | no
  · exact fun t => (r t).symm.trans (eq t)
  · exact (no ⟨z,b,(r z).mpr a⟩).elim

theorem witness_iff_change (qr : SameViews Q R) (qs : SameViews Q S)
    (rh : SameViews R H) : WitnessChange Q S R H ↔ SameChange Q S R H := by
  refine Iff.trans ?_ (overlap_iff_change qr qs rh)
  constructor
  · intro h i t a
    obtain ⟨j,u,k,v,b,c,d,e⟩ := h i t a
    exact ⟨j,k,visible_hit v b c,d,e⟩
  · intro h i t a
    obtain ⟨j,k,m,b,c⟩ := h i t a
    obtain ⟨u,e⟩ := find_reading (flip_views (same_views_symm rh)) t
    have r := (e i).mp a
    exact ⟨j,u,k,fun _ => visibility_match (find_reading (same_views_symm qr)) m,
      r,(m u).mp r,b,c⟩

theorem witness_iff_formula (qr : SameViews Q R) (qs : SameViews Q S)
    (rh : SameViews R H) :
    WitnessChange Q S R H ↔ TableEq H (ReadThrough Q R S) :=
  (witness_iff_change qr qs rh).trans (forced_formula qr qs)


/-! ## 42. Can the ability to change relationships recover the readings?
    U and V are arbitrary sets of possible whole outputs at Q and R.
    U R says only that the step being compared is possible. No evaluation
    function or condition on the other outputs is used. -/
variable {U V : (X → X → Prop) → Prop}

def TurnSet (U : (X → X → Prop) → Prop) := fun T => U (Tr T)

/-- Can a visible row flip its answer at j, with the specified CURRENT
    answers at j and d? Nothing is required of the new answer at d.
    j and d may coincide. The row name and the output are not recorded. -/
def FlipTest (U : (X → X → Prop) → Prop) (Q : X → X → Prop)
    (k j d : X) (a b : Prop) :=
  ∃ S i, U S ∧ Contact.A Q k i ∧ (Q i j ↔ a) ∧ (Q i d ↔ b) ∧ ¬ (Q i j ↔ S i j)

def SameTests (U V : (X → X → Prop) → Prop) (Q R : X → X → Prop) :=
  ∀ k j d a b, FlipTest U Q k j d a b ↔ FlipTest V R k j d a b

def BothTests (U V : (X → X → Prop) → Prop) (Q R : X → X → Prop) :=
  SameTests U V Q R ∧ SameTests (TurnSet U) (TurnSet V) (Tr Q) (Tr R)

theorem turn_tests (e : BothTests U V Q R) :
    BothTests (TurnSet U) (TurnSet V) (Tr Q) (Tr R) := ⟨e.2,e.1⟩

theorem reverse_tests (e : SameTests U V Q R) : SameTests V U R Q :=
  fun k j d a b => (e k j d a b).symm

theorem axis_self (Q : X → X → Prop) (i : X) : Contact.A Q i i :=
  .inl (fun _ => Iff.rfl)

theorem axis_hit (a : Contact.A Q x y) (xj : Q x z) (yj : Q y z) :
    Match Q Q y x := by
  rcases a with eq | disjoint
  · exact eq
  · exact (disjoint ⟨z,xj,yj⟩).elim

theorem axis_swap (a : Contact.A Q x y) : Contact.A Q y x := by
  rcases a with eq | disjoint
  · exact .inl (fun j => (eq j).symm)
  · exact .inr (fun ⟨j,p,q⟩ => disjoint ⟨j,q,p⟩)

/-- A loss at j seen from k, with a yes at (k,j) in the receiving table,
    pins every other answer. The witnessing row can vary with d. -/
theorem loss_at_yes (edge : U R) (e : SameTests U V Q R)
    (a : Contact.A Q x y) (q : Q y z) (r : R x z) (loss : ¬ R y z) :
    Match Q R y x := by
  intro d
  obtain ⟨_,i,_,c,j,b,_⟩ := (e x z d (Q y z) (Q y d)).mp
    ⟨R,y,edge,a,Iff.rfl,Iff.rfl,fun m => loss (m.mp q)⟩
  exact b.symm.trans (axis_hit c r (j.mpr q) d)

/-- Replaying a change with a shared yes as the second answer leaves
    no freedom at the changed cell. The disjunction used below is
    ordinary case distinction on a cell, not a choice of operation. -/
theorem fixed_at_yes (edge : U R) (e : SameTests U V Q R)
    (q : Q x z) (r : R x z) (d : X) (test : (Q x d ↔ R x d) ∨ ¬ (Q x d ↔ R x d)) :
    Q x d ↔ R x d := by
  rcases test with ok | no
  · exact ok
  obtain ⟨_,i,_,c,j,b,_⟩ := (e x d z (Q x d) (Q x z)).mp
    ⟨R,x,edge,axis_self Q x,Iff.rfl,Iff.rfl,no⟩
  exact j.symm.trans (axis_hit c r (b.mpr q) d)

/-- The following general implications use classical case splits
    explicitly. This is reasoning about the model, not an internal test. -/
def CasesOnProps := ∀ p : Prop, p ∨ ¬ p

theorem pin_overlap (split : CasesOnProps) (edge : U R) (e : BothTests U V Q R)
    (a : Contact.A Q x y) (q : Q y z) (r : R x z) : Match Q R y x := by
  rcases split (R y z) with yes | lost
  · have qx := (fixed_at_yes (Q := Tr Q) (R := Tr R) (U := TurnSet U)
      edge e.2 q yes x (split _)).mpr r
    exact fun d => (axis_hit a qx q d).trans (fixed_at_yes edge e.1 qx r d (split _))
  · exact loss_at_yes edge e.1 a q r lost

/-- Replay the single flip at j from the viewpoint of the row itself,
    then transfer every two-answer test of that witness back. -/
theorem old_yes_found (split : CasesOnProps) (edge : U R) (e : BothTests U V Q R)
    (q : Q x z) : ∃ y, Match Q R x y := by
  rcases split (R x z) with r | lost
  · exact ⟨x,fun d => fixed_at_yes edge e.1 q r d (split _)⟩
  obtain ⟨T,y,t,a,j,_,move⟩ := (e.1 x z z (Q x z) (Q x z)).mp
    ⟨R,x,edge,axis_self Q x,Iff.rfl,Iff.rfl,fun m => lost (m.mp q)⟩
  refine ⟨y,?_⟩
  intro d
  obtain ⟨_,i,_,c,k,b,_⟩ := (e.1 x z d (R y z) (R y d)).mpr
    ⟨T,y,t,a,Iff.rfl,Iff.rfl,move⟩
  exact (axis_hit c q (k.mpr (j.mpr q)) d).symm.trans b

/-- For a gain in row x, test the column at the same row address x.
    A new column can witness the test, but it must still change row x.
    Use this move in reverse comparison, without requiring a reverse event. -/
theorem new_yes_found (split : CasesOnProps) (edge : U R) (e : BothTests U V Q R)
    (r : R x z) : ∃ y, Match R Q x y := by
  rcases split (Q x z) with q | gain
  · exact ⟨x,fun d => (fixed_at_yes edge e.1 q r d (split _)).symm⟩
  obtain ⟨T,m,t,_,_,_,move⟩ := (e.2 z x x (Q x z) (Q x z)).mp
    ⟨Tr R,z,edge,axis_self (Tr Q) z,Iff.rfl,Iff.rfl,fun h => gain (h.mpr r)⟩
  obtain ⟨_,y,_,a,_,b,_⟩ := (e.1 x m z (R x m) (R x z)).mpr
    ⟨Tr T,x,t,axis_self R x,Iff.rfl,Iff.rfl,move⟩
  exact ⟨y,fun d => (pin_overlap split edge e a (b.mpr r) r d).symm⟩

/-! ## 43. From populated rows to all readings, including the blank. -/
def CoversRows (Q R : X → X → Prop) := ∀ i, ∃ j, Match Q R i j

theorem cover_blank (split : CasesOnProps)
    (rows : ∀ i j, Q i j → ∃ y, Match Q R i y)
    (cols : ∀ i j, R i j → ∃ k, Match (Tr R) (Tr Q) j k) :
    CoversRows Q R := by
  intro i
  rcases split (∃ j, Q i j) with ⟨j,q⟩ | empty
  · exact rows i j q
  refine ⟨i,fun j => ⟨fun q => (empty ⟨j,q⟩).elim,?_⟩⟩
  intro r
  obtain ⟨k,m⟩ := cols i j r
  exact (empty ⟨k,(m i).mp r⟩).elim

theorem cover_both (split : CasesOnProps) (edge : U R) (e : BothTests U V Q R) :
    CoversRows Q R ∧ CoversRows R Q := by
  have rotated : TurnSet U (Tr R) := edge
  exact ⟨cover_blank split (fun _ _ => old_yes_found split edge e)
      (fun _ _ => new_yes_found split rotated (turn_tests e)),
    cover_blank split (fun _ _ => new_yes_found split edge e)
      (fun _ _ => old_yes_found split rotated (turn_tests e))⟩

theorem axis_from_columns (cols : CoversRows (Tr R) (Tr Q)) (a : Contact.A Q x y) :
    Contact.A R x y := by
  rcases a with eq | disjoint
  · apply Or.inl
    intro t
    obtain ⟨j,m⟩ := cols t
    exact (m y).trans ((eq j).trans (m x).symm)
  · apply Or.inr
    rintro ⟨t,p,q⟩
    obtain ⟨j,m⟩ := cols t
    exact disjoint ⟨j,(m x).mp p,(m y).mp q⟩

def Pins (Q R : X → X → Prop) :=
  ∀ k i j, Contact.A Q k i → Q i j → R k j → Match Q R i k

theorem pin_back (cols : CoversRows (Tr Q) (Tr R)) (p : Pins Q R) : Pins R Q := by
  intro k i j a r q t
  exact (p i k j (axis_swap (axis_from_columns cols a)) q r t).symm

theorem views_from_pins (split : CasesOnProps) (cover : CoversRows Q R) (p : Pins Q R)
    (k : X) (v : X → Prop) (a : VisibleRows Q k v) : VisibleRows R k v := by
  obtain ⟨i,axis,m⟩ := a
  rcases split (∃ j, Q i j ∧ R k j) with ⟨j,q,r⟩ | separate
  · exact ⟨k,axis_self R k,fun t => (p k i j axis q r t).symm.trans (m t)⟩
  obtain ⟨y,b⟩ := cover i
  exact ⟨y,.inr (fun ⟨j,r,q⟩ => separate ⟨j,(b j).mpr q,r⟩),
    fun t => (b t).symm.trans (m t)⟩

theorem tests_give_rows (split : CasesOnProps) (edge : U R) (e : BothTests U V Q R)
    (k : X) (p : X → Prop) : VisibleRows Q k p ↔ VisibleRows R k p := by
  obtain ⟨qr,rq⟩ := cover_both split edge e
  have cols := (cover_both split (U := TurnSet U) edge (turn_tests e)).1
  have pin : Pins Q R := fun _ _ _ => pin_overlap split edge e
  exact ⟨views_from_pins split qr pin k p,views_from_pins split rq (pin_back cols pin) k p⟩

/-- Central implication. No reversibility, finiteness, coverage of all
    possible targets, simultaneous witness or evaluation hypothesis. -/
theorem tests_force_views (split : CasesOnProps) (edge : U R) (e : BothTests U V Q R) :
    SameViews Q R :=
  ⟨tests_give_rows split edge e,tests_give_rows split (U := TurnSet U) edge (turn_tests e)⟩

/-! ## 44. Is a single continuation enough? -/
def Only (S : X → X → Prop) := fun T => T = S

def RepeatTests (Q R S : X → X → Prop) :=
  BothTests (Only R) (Only S) Q R

theorem only_turned (Q S : X → X → Prop) :
    SameTests (TurnSet (Only S)) (Only (Tr S)) (Tr Q) (Tr Q) := by
  intro k j d a b
  constructor
  · rintro ⟨T,i,h,c,p,q,t⟩
    exact ⟨T,i,show T = Tr S from congrArg Tr (show Tr T = S from h),c,p,q,t⟩
  · rintro ⟨T,i,h,c,p,q,t⟩
    exact ⟨T,i,show Tr T = S from congrArg Tr (show T = Tr S from h),c,p,q,t⟩

/-- Replaying a whole row record reproduces the two-answer tests,
    even if the column records would call for another whole table. -/
theorem record_gives_tests (qr : SameViews Q R) (f : FollowsRows Q S R H) :
    SameTests (Only S) (Only H) Q R := by
  intro k j d a b
  constructor
  · rintro ⟨T,i,(h : T = S),c,p,q,t⟩
    subst T
    obtain ⟨y,v,m⟩ := (qr.1 k (Q i)).mp ⟨i,c,fun _ => Iff.rfl⟩
    exact ⟨H,y,rfl,v,(m j).trans p,(m d).trans q,
      fun u => t ((m j).symm.trans (u.trans (f y i m j)))⟩
  · rintro ⟨T,i,(h : T = H),c,p,q,t⟩
    subst T
    obtain ⟨y,v,m⟩ := (qr.1 k (R i)).mpr ⟨i,c,fun _ => Iff.rfl⟩
    exact ⟨S,y,rfl,v,(m j).trans p,(m d).trans q,
      fun u => t ((m j).symm.trans (u.trans (f i y (fun z => (m z).symm) j).symm))⟩

/-- The two orientations agree on the next output when repeating a
    single step, since both arguments of the product are R. -/
theorem repeat_exists (qr : SameViews Q R) : RepeatTests Q R (ReadThrough Q R R) := by
  refine ⟨record_gives_tests qr (through_rows qr),?_⟩
  intro k j d a b
  exact (only_turned Q R k j d a b).trans
    ((record_gives_tests (flip_views qr) (through_columns qr) k j d a b).trans
      (only_turned R (ReadThrough Q R R) k j d a b).symm)

theorem repeat_iff_views (split : CasesOnProps) :
    (∃ S, RepeatTests Q R S) ↔ SameViews Q R :=
  ⟨fun ⟨_,e⟩ => tests_force_views split (U := Only R) rfl e,
    fun h => ⟨_,repeat_exists h⟩⟩

theorem possible_tests_iff (split : CasesOnProps) :
    (∃ U V, U R ∧ BothTests U V Q R) ↔ SameViews Q R :=
  ⟨fun ⟨_,_,u,e⟩ => tests_force_views split u e,
    fun h => ⟨Only R,_,rfl,repeat_exists h⟩⟩

/-- Even if every replacement in the family is offered, retaining two
    answers per change is possible. Different tests may use different outputs. -/
theorem family_row_tests (qr : SameViews Q R) :
    SameTests (SameViews Q) (SameViews R) Q R := by
  have keep : ∀ A B : X → X → Prop, SameViews A B → ∀ k j d a b,
      FlipTest (SameViews A) A k j d a b → FlipTest (SameViews B) B k j d a b := by
    rintro A B h k j d a b ⟨T,i,t,c,p,q,u⟩
    obtain ⟨y,v,m⟩ := (h.1 k (A i)).mp ⟨i,c,fun _ => Iff.rfl⟩
    exact ⟨ReadThrough A B T,y,same_views_trans (same_views_symm h) (through_closed h t),
      v,(m j).trans p,(m d).trans q,fun f => u ((m j).symm.trans (f.trans (through_rows t y i m j)))⟩
  exact fun k j d a b => ⟨keep _ _ qr k j d a b,keep _ _ (same_views_symm qr) k j d a b⟩

theorem family_tests (qr : SameViews Q R) : BothTests (SameViews Q) (SameViews R) Q R := by
  have turn : ∀ A : X → X → Prop, SameTests (TurnSet (SameViews A)) (SameViews (Tr A))
      (Tr A) (Tr A) := by
    intro A k j d a b
    constructor
    · rintro ⟨T,i,h,c,p,q,t⟩
      exact ⟨T,i,flip_views (R := Tr T) h,c,p,q,t⟩
    · rintro ⟨T,i,h,c,p,q,t⟩
      exact ⟨T,i,flip_views h,c,p,q,t⟩
  exact ⟨family_row_tests qr,fun k j d a b =>
    (turn Q k j d a b).trans ((family_row_tests (flip_views qr) k j d a b).trans
      (turn R k j d a b).symm)⟩

/-! ## 45. Is the continuation forced? -/

/-- A positive companion identifies the entire input reading among
    those visible from y. Duplicates have the same output under qs. -/
theorem single_at_hit (qr : SameViews Q R) (qs : SameViews Q S)
    (m : Match Q R x y) (r : R y z) (d : X) :
    FlipTest (Only S) Q y d z (R y d) (R y z) ↔ ¬ (R y d ↔ S x d) := by
  have get : ∀ i, Contact.A Q y i → Q i z → Match Q Q i x := by
    intro i a q
    obtain ⟨j,c,e⟩ := (qr.1 y (Q i)).mp ⟨i,a,fun _ => Iff.rfl⟩
    exact fun t => (e t).symm.trans ((axis_hit c r ((e z).mpr q) t).trans (m t).symm)
  constructor
  · rintro ⟨T,i,(h : T = S),c,p,q,t⟩
    subst T
    have out := reading_transfer qs (get i c (q.mpr r)) d
    exact fun u => t (p.trans (u.trans out.symm))
  · intro no
    obtain ⟨i,c,e⟩ := (qr.1 y (R y)).mpr ⟨y,axis_self R y,fun _ => Iff.rfl⟩
    have out := reading_transfer qs (get i c ((e z).mpr r)) d
    exact ⟨S,i,rfl,c,e d,e z,fun u => no ((e d).symm.trans (u.trans out))⟩

theorem blank_kept (qr : SameViews Q R) (no : ¬ ∃ j, Q x j) (d : X) : ¬ R x d := by
  intro r
  obtain ⟨k,m⟩ := find_reading (flip_views (same_views_symm qr)) d
  exact no ⟨k,(m x).mp r⟩

theorem flip_determines (split : CasesOnProps) {a b c : Prop}
    (h : (¬ (a ↔ b)) ↔ ¬ (a ↔ c)) : b ↔ c := by
  rcases split (a ↔ b) with ab | ab
  · rcases split (a ↔ c) with ac | ac
    · exact ab.symm.trans ac
    · exact ((h.mpr ac) ab).elim
  have ac := h.mp ab
  rcases split a with p | p
  · exact ⟨fun q => (ab ⟨fun _ => q,fun _ => p⟩).elim,
      fun q => (ac ⟨fun _ => q,fun _ => p⟩).elim⟩
  · exact ⟨fun _ => by
              rcases split c with y | n
              · exact y
              · exact (ac ⟨fun t => (p t).elim,fun t => (n t).elim⟩).elim,
           fun _ => by
              rcases split b with y | n
              · exact y
              · exact (ab ⟨fun t => (p t).elim,fun t => (n t).elim⟩).elim⟩

/-- For four tables in one family, the test record of an individual move
    is sufficient to recognize exactly the project row operation. -/
theorem individual_iff_formula (split : CasesOnProps)
    (qr : SameViews Q R) (qs : SameViews Q S) (rh : SameViews R H) :
    SameTests (Only S) (Only H) Q R ↔ TableEq H (ReadThrough Q R S) := by
  refine Iff.trans ?_ (forced_formula qr qs)
  refine Iff.trans ?_ (same_change_iff qr qs).symm
  refine ⟨?_,record_gives_tests qr⟩
  intro e i j m d
  rcases split (∃ z, R i z) with ⟨z,r⟩ | blank
  · have one := single_at_hit qr qs (x := j) (fun t => (m t).symm) r d
    have two := single_at_hit (same_views_self R) rh (x := i) (fun _ => Iff.rfl) r d
    exact flip_determines split (two.symm.trans ((e i d z (R i d) (R i z)).symm.trans one))
  · have empty : ¬ ∃ t, Q j t := fun ⟨t,q⟩ => blank ⟨t,(m t).mpr q⟩
    exact ⟨fun h => (blank_kept rh blank d h).elim,fun s => (blank_kept qs empty d s).elim⟩

/-- Two successive comparisons of the same individual footprint suffice.
    The second comparison supplies the missing views of S. -/
theorem third_step_forces (split : CasesOnProps)
    (e : RepeatTests Q R S) (f : RepeatTests R S H) :
    TableEq S (ReadThrough Q R R) := by
  have qr := (repeat_iff_views split).mp ⟨S,e⟩
  have rs := (repeat_iff_views split).mp ⟨H,f⟩
  exact (individual_iff_formula split qr qr rs).mp e.1

/-! ## 46. Indefinite repetition. A sequence is constructed only in the
    sufficiency proof. The necessity argument starts with observed tests. -/

def RepeatedHistory (Q R : X → X → Prop) :=
  ∃ f : Nat → X → X → Prop, f 0 = Q ∧ f 1 = R ∧
    ∀ n, RepeatTests (f n) (f (n+1)) (f (n+2))

def nextTables (p : (X → X → Prop) × (X → X → Prop)) :=
  (p.2, ReadThrough p.1 p.2 p.2)

def tableChain (Q R : X → X → Prop) : Nat → (X → X → Prop) × (X → X → Prop)
  | 0 => (Q,R)
  | n+1 => nextTables (tableChain Q R n)

theorem chain_views (qr : SameViews Q R) (n : Nat) :
    SameViews (tableChain Q R n).1 (tableChain Q R n).2 := by
  induction n with
  | zero => exact qr
  | succ _ ih => exact same_views_trans (same_views_symm ih) (through_closed ih ih)

theorem repeat_forever (split : CasesOnProps) :
    RepeatedHistory Q R ↔ SameViews Q R := by
  constructor
  · rintro ⟨f,h,k,r⟩
    have e := r 0
    change RepeatTests (f 0) (f 1) (f 2) at e
    rw [h,k] at e
    exact (repeat_iff_views split).mp ⟨_,e⟩
  · intro qr
    exact ⟨fun n => (tableChain Q R n).1,rfl,rfl,fun n => repeat_exists (chain_views qr n)⟩

theorem history_step (split : CasesOnProps) {f : Nat → X → X → Prop}
    (r : ∀ n, RepeatTests (f n) (f (n+1)) (f (n+2))) (n : Nat) :
    TableEq (f (n+2)) (ReadThrough (f n) (f (n+1)) (f (n+1))) :=
  third_step_forces split (r n) (r (n+1))

/-- A reversible change of one cell. The same position flips at every
    step, but even the global inventory of readings changes. -/
def OneCell (p : Bool) : Unit → Unit → Prop := fun _ _ => p = true

theorem reversible_cell :
    SameEdit (OneCell false) (OneCell true) (OneCell true) (OneCell false) ∧
    Renewing (Action Bool.not) ∧ ¬ SameViews (OneCell false) (OneCell true) := by
  refine ⟨fun _ _ => ⟨Iff.symm,Iff.symm⟩,action_renewing ?_,?_⟩
  · exact fun p => ⟨!p,by cases p <;> rfl⟩
  · intro h
    obtain ⟨i,e⟩ := find_reading h ()
    exact Bool.false_ne_true ((e ()).mpr rfl)

/-! ## 47. Classifying the ambiguity after just one comparison.
    A required flip at a position may be witnessed by a different copy
    of the same row. The analogous constraint holds on columns. -/

def CoversFlips (R H S : X → X → Prop) :=
  ∀ i j, (¬ (R i j ↔ H i j)) ↔ ∃ y, Match R R y i ∧ ¬ (R y j ↔ S y j)

theorem only_columns :
    BothTests (Only H) (Only S) R R ↔
    SameTests (Only H) (Only S) R R ∧ SameTests (Only (Tr H)) (Only (Tr S)) (Tr R) (Tr R) := by
  constructor
  · exact fun h => ⟨h.1,fun k j d a b => (only_turned R H k j d a b).symm.trans
      ((h.2 k j d a b).trans (only_turned R S k j d a b))⟩
  · exact fun h => ⟨h.1,fun k j d a b => (only_turned R H k j d a b).trans
      ((h.2 k j d a b).trans (only_turned R S k j d a b).symm)⟩

theorem blank_no_flip (rh : SameViews R H)
    (col : SameTests (Only (Tr H)) (Only (Tr S)) (Tr R) (Tr R))
    (blank : ¬ ∃ j, R x j) (d : X) : ¬ ¬ (R x d ↔ S x d) := by
  intro ch
  obtain ⟨T,i,(h : T = Tr H),_,_,_,bad⟩ :=
    (col d x x (R x d) (R x d)).mpr
      ⟨Tr S,d,rfl,axis_self (Tr R) d,Iff.rfl,Iff.rfl,ch⟩
  subst T
  exact bad ⟨fun p => (blank ⟨i,p⟩).elim,fun p => (blank_kept rh blank i p).elim⟩

theorem tests_cover_flips (split : CasesOnProps) (rh : SameViews R H)
    (row : SameTests (Only H) (Only S) R R)
    (col : SameTests (Only (Tr H)) (Only (Tr S)) (Tr R) (Tr R)) :
    CoversFlips R H S := by
  intro i j
  rcases split (∃ z, R i z) with ⟨z,r⟩ | blank
  · have one := single_at_hit (same_views_self R) rh (x := i) (fun _ => Iff.rfl) r j
    refine one.symm.trans ((row i j z (R i j) (R i z)).trans ?_)
    constructor
    · rintro ⟨T,y,(h : T = S),a,_,p,c⟩
      subst T
      exact ⟨y,axis_hit a r (p.mpr r),c⟩
    · rintro ⟨y,m,c⟩
      exact ⟨S,y,rfl,.inl m,m j,m z,c⟩
  constructor
  · intro ch
    exact (ch ⟨fun q => (blank ⟨j,q⟩).elim,fun q => (blank_kept rh blank j q).elim⟩).elim
  · rintro ⟨y,m,c⟩
    exact (blank_no_flip rh col (x := y)
      (fun ⟨t,q⟩ => blank ⟨t,(m t).mp q⟩) j c).elim

theorem cover_gives_tests (c : CoversFlips R H S) :
    SameTests (Only H) (Only S) R R := by
  intro k j d a b
  constructor
  · rintro ⟨T,i,(h : T = H),axis,p,q,ch⟩
    subst T
    obtain ⟨y,m,t⟩ := (c i j).mp ch
    have ax : Contact.A R k y := by
      rcases axis with eq | dis
      · exact .inl (fun u => (m u).trans (eq u))
      · exact .inr (fun ⟨u,r,s⟩ => dis ⟨u,r,(m u).mp s⟩)
    exact ⟨S,y,rfl,ax,(m j).trans p,(m d).trans q,t⟩
  · rintro ⟨T,i,(h : T = S),axis,p,q,ch⟩
    subst T
    exact ⟨H,i,rfl,axis,p,q,(c i j).mpr ⟨i,fun _ => Iff.rfl,ch⟩⟩

theorem common_tests (u : BothTests U V Q R) {W : (X → X → Prop) → Prop} :
    BothTests U W Q R ↔ BothTests V W R R := by
  exact ⟨fun h => ⟨fun k j d a b => (u.1 k j d a b).symm.trans (h.1 k j d a b),
    fun k j d a b => (u.2 k j d a b).symm.trans (h.2 k j d a b)⟩,
    fun h => ⟨fun k j d a b => (u.1 k j d a b).trans (h.1 k j d a b),
    fun k j d a b => (u.2 k j d a b).trans (h.2 k j d a b)⟩⟩

/-- Exact one-step freedom. In each changed block of identical copies
    every row and column must take part. Outside those blocks no flip is possible. -/
theorem repeat_masks (split : CasesOnProps) (qr : SameViews Q R) :
    RepeatTests Q R S ↔
    CoversFlips R (ReadThrough Q R R) S ∧
    CoversFlips (Tr R) (Tr (ReadThrough Q R R)) (Tr S) := by
  have rh := same_views_trans (same_views_symm qr) (through_closed qr qr)
  refine (common_tests (W := Only S) (repeat_exists qr)).trans (only_columns.trans ?_)
  exact ⟨fun h => ⟨tests_cover_flips split rh h.1 h.2,
      tests_cover_flips split (flip_views rh) h.2 h.1⟩,
    fun h => ⟨cover_gives_tests h.1,cover_gives_tests h.2⟩⟩

theorem distinct_flips (split : CasesOnProps)
    (distinct : ∀ i j, Match R R i j → i = j)
    (cover : CoversFlips R H S) : TableEq S H := by
  intro i j
  apply flip_determines split (a := R i j)
  constructor
  · exact fun ch => (cover i j).mpr ⟨i,fun _ => Iff.rfl,ch⟩
  · intro ch
    obtain ⟨y,m,c⟩ := (cover i j).mp ch
    have eq := distinct y i m
    subst y
    exact c

theorem distinct_repeat (split : CasesOnProps) (e : RepeatTests Q R S)
    (d : (∀ i j, Match R R i j → i = j) ∨ (∀ i j, Match (Tr R) (Tr R) i j → i = j)) :
    TableEq S (ReadThrough Q R R) := by
  have qr := (repeat_iff_views split).mp ⟨_,e⟩
  have c := (repeat_masks split qr).mp e
  rcases d with d | d
  · exact distinct_flips split d c.1
  · exact fun i j => distinct_flips split d c.2 j i


/-! ## 48. A change, its permission, and its effect on other permissions.
    R is arbitrary on the admitted wholes. The labels of bits can be
    cell addresses. Permitted does not require changing a bit in isolation. -/
section
variable {bits : X → K → Bool} {i j : K}

def Permitted (R : X → X → Prop) (bits : X → K → Bool) (i : K) (x : X) :=
  ∃ y, R x y ∧ bits x i ≠ bits y i

def OneAt (bits : X → K → Bool) (x y : X) (i : K) :=
  bits x i ≠ bits y i ∧ ∀ j, j ≠ i → bits x j = bits y j

def SingleEdits (R : X → X → Prop) (bits : X → K → Bool) :=
  ∀ x y, R x y → ∃ i, OneAt bits x y i

def OwnAnswer (R : X → X → Prop) (bits : X → K → Bool) (i : K) :=
  ∀ x y, bits x i = bits y i → (Permitted R bits i x ↔ Permitted R bits i y)

def Conditional (R : X → X → Prop) (bits : X → K → Bool) (i : K) :=
  ∃ x y, bits x i = bits y i ∧ Permitted R bits i x ∧ ¬ Permitted R bits i y

def Influences (R : X → X → Prop) (bits : X → K → Bool) (i j : K) :=
  i ≠ j ∧ ∃ x y, R x y ∧ OneAt bits x y i ∧
    ¬ (Permitted R bits j x ↔ Permitted R bits j y)

theorem own_iff (split : CasesOnProps) :
    OwnAnswer R bits i ↔ ¬ Conditional R bits i := by
  constructor
  · rintro own ⟨x,y,v,p,n⟩
    exact n ((own x y v).mp p)
  · intro no x y v
    constructor
    · intro p
      rcases split (Permitted R bits i y) with q | n
      · exact q
      · exact (no ⟨x,y,v,p,n⟩).elim
    · intro p
      rcases split (Permitted R bits i x) with q | n
      · exact q
      · exact (no ⟨y,x,v.symm,p,n⟩).elim

theorem influence_needs_context (h : Influences R bits i j) : ¬ OwnAnswer R bits j := by
  obtain ⟨ne,x,y,_,atI,diff⟩ := h
  exact fun own => diff (own x y (atI.2 j (Ne.symm ne)))

theorem permission_record (code : X → Y) :
    (∃ read : K → Y → Prop, ∀ i x, read i (code x) ↔ Permitted R bits i x) ↔
      ∀ x y, code x = code y → ∀ i, Permitted R bits i x ↔ Permitted R bits i y :=
  exact_substitution (Permitted R bits) code

theorem indispensable (split : CasesOnProps) (h : Influences R bits i j)
    {watch : K → Prop}
    (exactRead : ∀ x y, (∀ k, watch k → bits x k = bits y k) →
       (Permitted R bits j x ↔ Permitted R bits j y)) : watch i := by
  rcases split (watch i) with yes | no
  · exact yes
  obtain ⟨_,x,y,_,atI,diff⟩ := h
  exact (diff (exactRead x y fun k w => atI.2 k (fun e => no (e ▸ w)))).elim

theorem permission_crossing (split : CasesOnProps) (p : Walk R x y)
    (diff : ¬ (Permitted R bits j x ↔ Permitted R bits j y)) :
    ∃ a b, R a b ∧ ¬ (Permitted R bits j a ↔ Permitted R bits j b) := by
  induction p with
  | start => exact (diff Iff.rfl).elim
  | @more a b _ last ih =>
    rcases split (Permitted R bits j a ↔ Permitted R bits j b) with eq | ne
    · exact ih (fun e => diff (e.trans eq))
    · exact ⟨a,b,last,ne⟩

theorem walk_switch (bits : X → K → Bool) (p : Walk R x y)
    (ne : bits x i ≠ bits y i) :
    ∃ u, bits u i = bits x i ∧ Permitted R bits i u := by
  induction p with
  | start => exact (ne rfl).elim
  | @more a b _ last ih =>
    by_cases eq : bits a i = bits x i
    · exact ⟨a,eq,b,last,fun e => ne (eq.symm.trans e)⟩
    · exact ih (Ne.symm eq)

theorem other_bit {a b c : Bool} (ne : a ≠ b) (diff : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact (ne rfl).elim | exact (diff rfl).elim

/-- A detour back suffices, even if a direct undo is unavailable. -/
theorem usable_everywhere (back : CanUndo R) (own : OwnAnswer R bits i)
    (p : Permitted R bits i x) (y : X) : Permitted R bits i y := by
  obtain ⟨z,edge,ne⟩ := p
  by_cases eq : bits x i = bits y i
  · exact (own x y eq).mp ⟨z,edge,ne⟩
  obtain ⟨u,m,h⟩ := walk_switch bits (back x z edge) (Ne.symm ne)
  exact (own u y (m.trans (other_bit ne eq))).mp h

theorem one_at_of_edit (single : SingleEdits R bits) (edge : R x y)
    (ne : bits x i ≠ bits y i) : OneAt bits x y i := by
  obtain ⟨k,h⟩ := single _ _ edge
  refine ⟨ne,fun j ji => h.2 _ ?_⟩
  intro e
  exact ne (h.2 _ (fun ik => ji (e.trans ik.symm)))

theorem conditional_has_cause (split : CasesOnProps) (single : SingleEdits R bits)
    (undo : ∀ a b, R a b → R b a) (connected : ∀ a b, Walk R a b)
    (h : Conditional R bits j) : ∃ i, Influences R bits i j := by
  obtain ⟨x,y,_,p,n⟩ := h
  obtain ⟨a,b,ab,d⟩ := permission_crossing split (bits := bits) (j := j)
    (connected x y) (fun e => n (e.mp p))
  obtain ⟨i,c⟩ := single _ _ ab
  refine ⟨i,?_,a,b,ab,c,d⟩
  intro eq
  subst i
  exact d ⟨fun _ => ⟨a,undo a b ab,Ne.symm c.1⟩,fun _ => ⟨b,ab,c.1⟩⟩

/-! ## 49. Missing combinations and pure one-cell moves. -/
def CanVary (bits : X → K → Bool) (i : K) := ∃ x y, bits x i ≠ bits y i

theorem assign_finitely (single : SingleEdits R bits) (back : CanUndo R)
    (connected : ∀ a b, Walk R a b) (own : ∀ i, OwnAnswer R bits i)
    (goal : K → Bool) (todo : List K) (x : X)
    (vary : ∀ i, i ∈ todo → CanVary bits i) :
    ∃ y, Walk R x y ∧ ∀ i, i ∈ todo → bits y i = goal i := by
  induction todo generalizing x with
  | nil => exact ⟨x,.start,fun i h => by cases h⟩
  | cons i todo ih =>
    obtain ⟨y,path,ok⟩ := ih x (fun k m => vary k (.tail _ m))
    by_cases eq : bits y i = goal i
    · refine ⟨y,path,?_⟩
      intro k m
      cases m with
      | head => exact eq
      | tail _ t => exact ok _ t
    obtain ⟨a,b,ne⟩ := vary i (.head _)
    obtain ⟨u,_,p⟩ := walk_switch bits (connected a b) ne
    obtain ⟨z,yz,d⟩ := usable_everywhere back (own i) p y
    have atI := one_at_of_edit single yz d
    refine ⟨z,.more path yz,?_⟩
    intro k m
    cases m with
    | head => exact other_bit d eq
    | tail _ t => exact (atI.2 k (by intro h; subst k; exact eq (ok _ t))).symm.trans (ok _ t)

theorem missing_forces_context (split : CasesOnProps) (single : SingleEdits R bits)
    (connected : ∀ a b, Walk R a b) (goal : K → Bool) (todo : List K)
    (x : X) (vary : ∀ i, i ∈ todo → CanVary bits i)
    (missing : ¬ ∃ y, ∀ i, i ∈ todo → bits y i = goal i) :
    ∃ i, Conditional R bits i := by
  rcases split (∃ i, Conditional R bits i) with yes | no
  · exact yes
  have own : ∀ i, OwnAnswer R bits i := fun i =>
    (own_iff split).mpr (fun h => no ⟨i,h⟩)
  obtain ⟨y,_,good⟩ := assign_finitely single (fun _ _ _ => connected _ _) connected own goal todo x vary
  exact (missing ⟨y,good⟩).elim
end

/-! ## 50. A companion is a circumstance of the very same witness.
    A companion may be irrelevant to permission. Existence, necessity and
    variation across the possible witnesses are different questions. -/

def LossWith (U : (X → X → Prop) → Prop) (Q : X → X → Prop) (k j d : X) :=
  ∃ i, Contact.A Q k i ∧ Q i j ∧ Q i d ∧ ∃ S, U S ∧ ¬ S i j

theorem loss_is_positive_test :
    LossWith U Q x y z ↔ FlipTest U Q x y z True True := by
  constructor
  · rintro ⟨i,c,p,q,S,s,n⟩
    exact ⟨S,i,s,c,⟨fun _ => trivial,fun _ => p⟩,⟨fun _ => trivial,fun _ => q⟩,
      fun e => n (e.mp p)⟩
  · rintro ⟨S,i,s,c,p,q,n⟩
    exact ⟨i,c,p.mpr trivial,q.mpr trivial,S,s,
      fun a => n ⟨fun _ => a,fun _ => p.mpr trivial⟩⟩

def ExcludesYes (U : (X → X → Prop) → Prop) (Q : X → X → Prop) (k j d : X) :=
  ∀ i S, Contact.A Q k i → Q i j → U S → ¬ S i j → ¬ Q i d

theorem exclusion_iff : ExcludesYes U Q x y z ↔ ¬ LossWith U Q x y z := by
  constructor
  · rintro h ⟨i,c,p,q,S,s,n⟩
    exact h i S c p s n q
  · exact fun h i S c p s n q => h ⟨i,c,p,q,S,s,n⟩

/-- Importing no new exclusions about a current companion yes preserves
    precisely the existence of each such witnessed opportunity. -/
theorem no_new_exclusions (split : CasesOnProps) :
    (∀ k j d, ExcludesYes V R k j d → ExcludesYes U Q k j d) ↔
      ∀ k j d, LossWith U Q k j d → LossWith V R k j d := by
  constructor
  · intro h k j d w
    rcases split (LossWith V R k j d) with yes | no
    · exact yes
    · exact (exclusion_iff.mp (h k j d (exclusion_iff.mpr no)) w).elim
  · exact fun h k j d n => exclusion_iff.mpr (fun w => exclusion_iff.mp n (h k j d w))

/-! ## 51. Recover the full views from visible pairs of positive answers.
    The addresses j and d may be identical. No move occurs in this lemma. -/

def PositivePair (Q : X → X → Prop) (k j d : X) :=
  ∃ i, Contact.A Q k i ∧ Q i j ∧ Q i d

def CarriesPairs (Q R : X → X → Prop) :=
  ∀ k j d, PositivePair Q k j d → PositivePair R k j d

def PairAgreement (Q R : X → X → Prop) :=
  CarriesPairs Q R ∧ CarriesPairs R Q ∧
  CarriesPairs (Tr Q) (Tr R) ∧ CarriesPairs (Tr R) (Tr Q)

def SharesYes (Q : X → X → Prop) (i k : X) :=
  ∃ j, Q i j ∧ Q k j

theorem reverse_pairs (h : PairAgreement Q R) : PairAgreement R Q :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem turn_pairs (h : PairAgreement Q R) : PairAgreement (Tr Q) (Tr R) :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem pairs_share (c : CarriesPairs (Tr Q) (Tr R)) (a : SharesYes Q x y) :
    SharesYes R x y := by
  obtain ⟨j,p,q⟩ := a
  obtain ⟨t,_,u,v⟩ := c j x y ⟨j,axis_self _ j,p,q⟩
  exact ⟨t,u,v⟩

theorem pair_inclusion (c : CarriesPairs Q R) (ax : Contact.A Q x y)
    (q : Q y z) (r : R x z) (d : X) (a : Q y d) : R x d := by
  obtain ⟨i,v,p,b⟩ := c x z d ⟨y,ax,q,a⟩
  exact (axis_hit v r p d).mp b

theorem pairs_pin (h : PairAgreement Q R) : Pins Q R := by
  intro k i j ax q r d
  refine ⟨pair_inclusion h.1 ax q r d,?_⟩
  rcases ax with eq | disjoint
  · intro a
    have qk := (eq j).mp q
    exact (eq d).mpr (pair_inclusion h.2.1 (axis_self _ k) r qk d a)
  · have other : Contact.A R i k := .inr (fun ⟨t,u,v⟩ =>
      disjoint (pairs_share h.2.2.2 (x := k) (y := i) ⟨t,v,u⟩))
    exact pair_inclusion h.2.1 other r q d

theorem positive_row_copy (h : PairAgreement Q R) (q : Q x y) : ∃ i, Match Q R x i := by
  obtain ⟨i,v,r,_⟩ := h.1 x y y ⟨x,axis_self Q x,q,q⟩
  exact ⟨i,fun d => (pairs_pin (reverse_pairs h) x i y v r q d).symm⟩

theorem positive_covers (split : CasesOnProps) (h : PairAgreement Q R) : CoversRows Q R :=
  cover_blank split (fun _ _ => positive_row_copy h)
    (fun _ _ => positive_row_copy (turn_pairs (reverse_pairs h)))

theorem positive_gives_views (split : CasesOnProps) (h : PairAgreement Q R) : SameViews Q R := by
  have keep : ∀ A B : X → X → Prop, PairAgreement A B →
      ∀ k p, VisibleRows A k p → VisibleRows B k p :=
    fun _ _ t => views_from_pins split (positive_covers split t) (pairs_pin t)
  exact ⟨fun k p => ⟨keep _ _ h k p,keep _ _ (reverse_pairs h) k p⟩,
    fun k p => ⟨keep _ _ (turn_pairs h) k p,keep _ _ (turn_pairs (reverse_pairs h)) k p⟩⟩

theorem views_keep_pairs (h : SameViews Q R) : CarriesPairs Q R := by
  rintro k j d ⟨i,a,q,r⟩
  obtain ⟨y,v,e⟩ := (h.1 k (Q i)).mp ⟨i,a,fun _ => Iff.rfl⟩
  exact ⟨y,v,(e j).mpr q,(e d).mpr r⟩

theorem positive_pairs_iff (split : CasesOnProps) : PairAgreement Q R ↔ SameViews Q R :=
  ⟨positive_gives_views split,fun h => ⟨views_keep_pairs h,views_keep_pairs (same_views_symm h),
    views_keep_pairs (flip_views h),views_keep_pairs (flip_views (same_views_symm h))⟩⟩

/-! ## 52. What must persist along a history? It suffices to keep each
    positive pair that was visible on a row losing one of its yeses.
    The new witness need not itself be able to make that change. -/

def RetainLoss (Q R : X → X → Prop) :=
  ∀ k i j d, Contact.A Q k i → Q i j → Q i d → ¬ R i j → PositivePair R k j d

def BothLosses (Q R : X → X → Prop) :=
  RetainLoss Q R ∧ RetainLoss (Tr Q) (Tr R)

theorem losses_from_opportunities (edge : U R)
    (h : ∀ k j d, LossWith U Q k j d → LossWith V R k j d) : RetainLoss Q R := by
  intro k i j d a q r n
  obtain ⟨y,v,b,c,_⟩ := h k j d ⟨i,a,q,r,R,edge,n⟩
  exact ⟨y,v,b,c⟩

theorem views_retain_losses (qr : SameViews Q R) : BothLosses Q R :=
  ⟨fun k i j d a q r _ => views_keep_pairs qr k j d ⟨i,a,q,r⟩,
   fun k i j d a q r _ => views_keep_pairs (flip_views qr) k j d ⟨i,a,q,r⟩⟩

theorem retain_pair (split : CasesOnProps) (p : RetainLoss Q R)
    (a : Contact.A Q x y) (b : Contact.A R x y)
    (q : Q y z) (r : Q y t) : PositivePair R x z t := by
  rcases split (R y z) with u | n
  · rcases split (R y t) with v | m
    · exact ⟨y,b,u,v⟩
    · obtain ⟨i,c,w,d⟩ := p x y t z a r q m
      exact ⟨i,c,d,w⟩
  · exact p x y z t a q r n

theorem retention_overlap (split : CasesOnProps) (p : RetainLoss (Tr Q) (Tr R))
    (h : SharesYes Q x y) : SharesYes R x y := by
  obtain ⟨j,a,b⟩ := h
  obtain ⟨d,_,u,v⟩ := retain_pair split p (axis_self _ j) (axis_self _ j)
    (z := x) (t := y) a b
  exact ⟨d,u,v⟩

theorem retention_pairs (split : CasesOnProps) (p : RetainLoss Q R)
    (back : ∀ i k, SharesYes R i k → SharesYes Q i k) : CarriesPairs Q R := by
  rintro k j d ⟨i,a,q,r⟩
  rcases a with eq | disjoint
  · exact retain_pair split p (axis_self _ k) (axis_self _ k) ((eq j).mp q) ((eq d).mp r)
  · exact retain_pair split p (.inr disjoint) (.inr (fun e => disjoint (back k i e))) q r

variable {L : (X → X → Prop) → (X → X → Prop) → Prop}

theorem overlap_on_path (split : CasesOnProps) (h : ∀ A B, L A B → BothLosses A B)
    (w : Walk L Q R) :
    (∀ i k, SharesYes Q i k → SharesYes R i k) ∧
    (∀ i k, SharesYes (Tr Q) i k → SharesYes (Tr R) i k) := by
  induction w with
  | start => exact ⟨fun _ _ a => a,fun _ _ a => a⟩
  | more _ e ih =>
    exact ⟨fun i k a => retention_overlap split (h _ _ e).2 (ih.1 i k a),
      fun i k a => retention_overlap split (Q := Tr _) (h _ _ e).1 (ih.2 i k a)⟩

theorem pairs_on_path (split : CasesOnProps) (h : ∀ A B, L A B → BothLosses A B)
    (undo : CanUndo L) (w : Walk L Q R) :
    CarriesPairs Q R ∧ CarriesPairs (Tr Q) (Tr R) := by
  induction w with
  | start => exact ⟨fun _ _ _ a => a,fun _ _ _ a => a⟩
  | more _ e ih =>
    have b := overlap_on_path split h (undo _ _ e)
    exact ⟨fun k j d p => retention_pairs split (h _ _ e).1 b.1 k j d (ih.1 k j d p),
      fun k j d p => retention_pairs split (h _ _ e).2 b.2 k j d (ih.2 k j d p)⟩

theorem loss_return_iff (split : CasesOnProps) (undo : CanUndo L) :
    (∀ A B, L A B → BothLosses A B) ↔ (∀ A B, L A B → SameViews A B) := by
  refine ⟨?_,fun h A B e => views_retain_losses (h A B e)⟩
  intro h A B e
  have f := pairs_on_path split h undo (Walk.more .start e)
  have g := pairs_on_path split h undo (undo A B e)
  exact positive_gives_views split ⟨f.1,g.1,f.2,g.2⟩

/-- The weak requirement, imposed only on circumstances of a loss,
    rules out a step whose only difference is one cell on such a history. -/
theorem loss_requires_company (split : CasesOnProps) (undo : CanUndo L)
    (h : ∀ A B, L A B → BothLosses A B) (edge : L Q R) (q : Q x y) (n : ¬ R x y) :
    ∃ k i m, k ≠ y ∧ i ≠ x ∧ m ≠ y ∧ (R x k ∧ ¬ Q x k) ∧
      (R i y ∧ ¬ Q i y) ∧ (Q i m ∧ ¬ R i m) :=
  four_changes ((loss_return_iff split undo).mp h Q R edge) q n

/-! ## 53. Detecting a real difference in permission. Even the reverse
    of an individual move is unnecessary for finding a local cause. -/
section
variable {bits : X → K → Bool} {i j : K}

theorem enabling_step (split : CasesOnProps) (path : Walk R x y)
    (off : ¬ Permitted R bits j x) (on : Permitted R bits j y) :
    ∃ a b, R a b ∧ bits a j = bits b j ∧ ¬ Permitted R bits j a ∧ Permitted R bits j b := by
  induction path with
  | start => exact (off on).elim
  | @more a b _ edge ih =>
    rcases split (Permitted R bits j a) with p | n
    · exact ih p
    refine ⟨a,b,edge,?_,n,on⟩
    by_cases e : bits a j = bits b j
    · exact e
    · exact (n ⟨b,edge,e⟩).elim

theorem contextual_iff_crossing (split : CasesOnProps) (connected : ∀ a b, Walk R a b) :
    Conditional R bits j ↔ (∃ x, Permitted R bits j x) ∧ (∃ y, ¬ Permitted R bits j y) := by
  constructor
  · rintro ⟨x,y,_,p,n⟩
    exact ⟨⟨x,p⟩,y,n⟩
  · rintro ⟨⟨x,p⟩,y,n⟩
    obtain ⟨a,b,_,eq,h,t⟩ := enabling_step split (connected y x) n p
    exact ⟨b,a,eq.symm,t,h⟩

theorem contextual_iff_influence (split : CasesOnProps) (single : SingleEdits R bits)
    (connected : ∀ a b, Walk R a b) :
    Conditional R bits j ↔ ∃ i, Influences R bits i j := by
  constructor
  · rintro ⟨x,y,_,p,n⟩
    obtain ⟨a,b,e,eq,h,t⟩ := enabling_step split (connected y x) n p
    obtain ⟨i,o⟩ := single _ _ e
    exact ⟨i,fun ij => by subst i; exact o.1 eq,a,b,e,o,fun f => h (f.mpr t)⟩
  · rintro ⟨i,h⟩
    rcases split (Conditional R bits j) with yes | no
    · exact yes
    · exact (influence_needs_context h ((own_iff split).mpr no)).elim

/-- At most one actual successor, one bit per move, two variable
    addresses. Each of those addresses has conditional permission. -/
theorem unique_needs_context (split : CasesOnProps) (single : SingleEdits R bits)
    (det : Single R) (connected : ∀ a b, Walk R a b) (ij : i ≠ j)
    (vi : CanVary bits i) (vj : CanVary bits j) : Conditional R bits j := by
  obtain ⟨x,y,u⟩ := vi
  obtain ⟨s,t,v⟩ := vj
  obtain ⟨a,_,b,e,f⟩ := walk_switch bits (connected x y) u
  obtain ⟨k,_,p⟩ := walk_switch bits (connected s t) v
  apply (contextual_iff_crossing split connected).mpr
  refine ⟨⟨k,p⟩,a,?_⟩
  rintro ⟨c,d,q⟩
  have eq := det a b c e d
  subst c
  exact q ((one_at_of_edit single e f).2 j (Ne.symm ij))

/-- An internal record preserving the full next-step permissions can
    still be coarser than the state. A record sufficient for just one
    label must still distinguish its two sides of an enabling step. -/
theorem conditional_separates {code : X → Y} (h : Conditional R bits j)
    (accurate : ∀ a b, code a = code b → (Permitted R bits j a ↔ Permitted R bits j b)) :
    ∃ a b, bits a j = bits b j ∧ code a ≠ code b := by
  obtain ⟨x,y,e,p,n⟩ := h
  exact ⟨x,y,e,fun c => n ((accurate _ _ c).mp p)⟩

end

/-! ## 54. A change that matters can be unconditional. The first bit
    controls permission to change the second one, never conversely. -/
def twoBits (x : Board) (i : Bool) := if i then x.2 else x.1

def controls (x y : Board) :=
  (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.1 = true ∧ y.1 = true ∧ x.2 ≠ y.2)

theorem first_always (x : Board) : Permitted controls twoBits false x := by
  have ne : x.1 ≠ (!x.1) := by cases x.1 <;> decide
  exact ⟨(!x.1,x.2),.inl ⟨ne,rfl⟩,ne⟩

theorem second_when (x : Board) : Permitted controls twoBits true x ↔ x.1 = true := by
  constructor
  · rintro ⟨y,⟨_,e⟩ | ⟨a,_⟩,ne⟩
    · exact (ne e).elim
    · exact a
  · intro yes
    have ne : x.2 ≠ (!x.2) := by cases x.2 <;> decide
    exact ⟨(true,!x.2),.inr ⟨yes,rfl,ne⟩,ne⟩

theorem control_renews : Renewing controls ∧ SingleEdits controls twoBits := by
  have e : ∀ i j, controls i j → controls j i := by
    rintro i j (⟨n,t⟩|⟨a,b,n⟩)
    · exact .inl ⟨Ne.symm n,t.symm⟩
    · exact .inr ⟨b,a,Ne.symm n⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨j,h,_⟩ := first_always i
    exact ⟨j,h⟩
  · intro i
    obtain ⟨j,h,_⟩ := first_always i
    exact ⟨j,e _ _ h⟩
  · rintro i j (⟨n,t⟩|⟨a,b,n⟩)
    · refine ⟨false,n,?_⟩
      intro k ne
      cases k
      · exact (ne rfl).elim
      · exact t
    · refine ⟨true,n,?_⟩
      intro k ne
      cases k
      · exact a.trans b.symm
      · exact (ne rfl).elim

theorem meaningful_unconditional :
    OwnAnswer controls twoBits false ∧ Influences controls twoBits false true ∧
    Conditional controls twoBits true := by
  have ab : controls (false,false) (true,false) := .inl ⟨Bool.false_ne_true,rfl⟩
  have p := (second_when (true,false)).mpr rfl
  have n : ¬ Permitted controls twoBits true (false,false) :=
    fun h => Bool.false_ne_true ((second_when _).mp h)
  exact ⟨fun _ _ _ => ⟨fun _ => first_always _,fun _ => first_always _⟩,
    ⟨Bool.false_ne_true,(false,false),(true,false),ab,
      one_at_of_edit control_renews.2 ab Bool.false_ne_true,fun f => n (f.mpr p)⟩,
    (true,false),(false,false),rfl,p,n⟩

end Renewal

#print axioms Renewal.next_admitted
#print axioms Renewal.largest_full
#print axioms Renewal.no_motion
#print axioms Renewal.visible_change
#print axioms Renewal.next_tests
#print axioms Renewal.exact_substitution
#print axioms Renewal.roles_iff
#print axioms Renewal.role_symmetry
#print axioms Renewal.reciprocal_iff
#print axioms Renewal.four_positions
#print axioms Renewal.blank
#print axioms Renewal.silent
#print axioms Renewal.no_rectangle_law
#print axioms Renewal.no_partial_function
#print axioms Renewal.no_code_match
#print axioms Renewal.no_transitive_action
#print axioms Renewal.link_reverse
#print axioms Renewal.link_trans
#print axioms Renewal.symmetry
#print axioms Renewal.no_transitive_comparison
#print axioms Renewal.link_cancellation
#print axioms Renewal.agree_at_common
#print axioms Renewal.diagonal_link
#print axioms Renewal.no_common_column
#print axioms Renewal.union_domain
#print axioms Renewal.largest_recurrent
#print axioms Renewal.missing_domain
#print axioms Renewal.one_domain
#print axioms Renewal.more_than_two_live
#print axioms Renewal.recovery_iff
#print axioms Renewal.basis_separates
#print axioms Renewal.no_first_step
#print axioms Renewal.stable_iff
#print axioms Renewal.component_full
#print axioms Renewal.no_connected_history
#print axioms Renewal.common_action_iff
#print axioms Renewal.within_domain
#print axioms Renewal.contrast_iff_produced
#print axioms Renewal.contrast_iff_missing
#print axioms Renewal.conflict_implies_contrast
#print axioms Renewal.deterministic_conflict_iff
#print axioms Renewal.forced_move_contrast
#print axioms Renewal.one_changed_step
#print axioms Renewal.exact_report_separates
#print axioms Renewal.one_move_separates
#print axioms Renewal.proper_roles
#print axioms Renewal.literal_carriage
#print axioms Renewal.carried_loop
#print axioms Renewal.all_moves
#print axioms Renewal.shared_move
#print axioms Renewal.indiscrete_match
#print axioms Renewal.match_both_ways
#print axioms Renewal.collapse_to_loop
#print axioms Renewal.two_readings
#print axioms Renewal.no_grounded_difference
#print axioms Renewal.test_lifts
#print axioms Renewal.single_reading_iff
#print axioms Renewal.must_change_separates
#print axioms Renewal.three_way
#print axioms Renewal.admission_uniform
#print axioms Renewal.no_dead_end
#print axioms Renewal.first_exclusion
#print axioms Renewal.all_destinations_wrong_basis
#print axioms Renewal.excludes_lost_ability
#print axioms Renewal.viable_substitute
#print axioms Renewal.completion_iff
#print axioms Renewal.positives_never_force_no
#print axioms Renewal.renewal_upward
#print axioms Renewal.via_renewing
#print axioms Renewal.identity_in_sequence
#print axioms Renewal.unrestricted_in_sequence
#print axioms Renewal.absorbing_iff_open
#print axioms Renewal.unrestricted_questions
#print axioms Renewal.carried_no
#print axioms Renewal.largest_preserving
#print axioms Renewal.invariant_separates_iff
#print axioms Renewal.missing_but_no_stable_test
#print axioms Renewal.strict_internal_contrast
#print axioms Renewal.mentioned_proposals
#print axioms Renewal.enacting_excludes_silence
#print axioms Renewal.no_negative_self_status
#print axioms Renewal.report_subject
#print axioms Renewal.other_subject
#print axioms Renewal.reads_status_iff
#print axioms Renewal.constant_success
#print axioms Renewal.one_record_limit
#print axioms Renewal.one_sided_limits
#print axioms Renewal.exact_forces_status
#print axioms Renewal.exact_image_iff
#print axioms Renewal.exact_on_success
#print axioms Renewal.matching_requires_status
#print axioms Renewal.coarsest_status
#print axioms Renewal.status_without_closure
#print axioms Renewal.optional_return
#print axioms Renewal.boolean_cost
#print axioms Renewal.late_signal
#print axioms Renewal.no_finite_silence
#print axioms Renewal.condition_exists_iff
#print axioms Renewal.same_condition
#print axioms Renewal.range_of_returns
#print axioms Renewal.literal_condition
#print axioms Renewal.alternating_condition
#print axioms Renewal.selective_carriage
#print axioms Renewal.formation_safe
#print axioms Renewal.generation_iff
#print axioms Renewal.returns_only
#print axioms Renewal.basis_as_candidate
#print axioms Renewal.crossed_pairs
#print axioms Renewal.alternating_cross
#print axioms Renewal.identification_iff
#print axioms Renewal.named_negatives
#print axioms Renewal.named_with_decidable_cases
#print axioms Renewal.exposes_iff
#print axioms Renewal.only_successes
#print axioms Renewal.each_condition_possible
#print axioms Renewal.open_regains
#print axioms Renewal.unseen_extension
#print axioms Renewal.returns_as_input
#print axioms Renewal.outer_pair
#print axioms Renewal.ordinary_pairing
#print axioms Renewal.rejected_repeat
#print axioms Renewal.view_balanced
#print axioms Renewal.synchronized_parts
#print axioms Renewal.all_pairs_not_all_triples
#print axioms Renewal.exact_raw_product
#print axioms Renewal.safe_for_all_iff
#print axioms Renewal.avoid_together_iff
#print axioms Renewal.product_domain
#print axioms Renewal.viable_product_iff
#print axioms Renewal.exchange_iff
#print axioms Renewal.unique_exchange_iff
#print axioms Renewal.forbidden_cross
#print axioms Renewal.minimal_menu
#print axioms Renewal.two_menus
#print axioms Renewal.separate_walk_iff
#print axioms Renewal.split_balanced
#print axioms Renewal.separate_inputs
#print axioms Renewal.paired_balanced
#print axioms Renewal.all_pairs_without_single_marks
#print axioms Renewal.exchange_of_options
#print axioms Renewal.finish_of_options
#print axioms Renewal.no_unlock
#print axioms Renewal.options_iff
#print axioms Renewal.options_of_return
#print axioms Renewal.reversible_options_iff
#print axioms Renewal.one_next_only
#print axioms Renewal.action_renewing
#print axioms Renewal.carry_iff_swap
#print axioms Renewal.exact_iff_orders
#print axioms Renewal.carry_unique_exact
#print axioms Renewal.unique_change_commutes
#print axioms Renewal.count_walk
#print axioms Renewal.steps_unique
#print axioms Renewal.steps_join
#print axioms Renewal.steps_carry
#print axioms Renewal.commute_on_history
#print axioms Renewal.full_square
#print axioms Renewal.carried_marks
#print axioms Renewal.order_recorded
#print axioms Renewal.exact_kind
#print axioms Renewal.class_orders
#print axioms Renewal.forced_order
#print axioms Renewal.involution_exact
#print axioms Renewal.same_five
#print axioms Renewal.double_three
#print axioms Renewal.disagreement_needs_six
#print axioms Renewal.permutation_distinct
#print axioms Renewal.six_example
#print axioms Renewal.gain_and_loss
#print axioms Renewal.moving_context
#print axioms Renewal.fixed_rows_iff
#print axioms Renewal.along_iff_readings
#print axioms Renewal.shared_iff_rows
#print axioms Renewal.classes_advance
#print axioms Renewal.along_rectangle
#print axioms Renewal.contact_not_along
#print axioms Renewal.along_equality_iff
#print axioms Renewal.unique_renames
#print axioms Renewal.all_invariant_iff
#print axioms Renewal.unique_edit_origin
#print axioms Renewal.alternatives_image
#print axioms Renewal.alternatives_iff_single
#print axioms Renewal.merger
#print axioms Renewal.repeat_reverses
#print axioms Renewal.no_loss_exact
#print axioms Renewal.edits_meet
#print axioms Renewal.bit_laws
#print axioms Renewal.same_views_self
#print axioms Renewal.same_views_trans
#print axioms Renewal.same_views_symm
#print axioms Renewal.same_views_family
#print axioms Renewal.retains_on_paths
#print axioms Renewal.views_of_return
#print axioms Renewal.views_single
#print axioms Renewal.third_column_blocks
#print axioms Renewal.shared_yes_row
#print axioms Renewal.shared_yes_column
#print axioms Renewal.component_survives
#print axioms Renewal.gain_same_row
#print axioms Renewal.four_changes
#print axioms Renewal.flip_views
#print axioms Renewal.find_reading
#print axioms Renewal.reading_transfer
#print axioms Renewal.same_change_iff
#print axioms Renewal.through_rows
#print axioms Renewal.through_columns
#print axioms Renewal.forced_formula
#print axioms Renewal.visibility_match
#print axioms Renewal.row_visibility
#print axioms Renewal.through_closed
#print axioms Renewal.through_back
#print axioms Renewal.overlap_iff_change
#print axioms Renewal.visible_hit
#print axioms Renewal.witness_iff_change
#print axioms Renewal.witness_iff_formula
#print axioms Renewal.turn_tests
#print axioms Renewal.reverse_tests
#print axioms Renewal.axis_self
#print axioms Renewal.axis_hit
#print axioms Renewal.axis_swap
#print axioms Renewal.loss_at_yes
#print axioms Renewal.fixed_at_yes
#print axioms Renewal.pin_overlap
#print axioms Renewal.old_yes_found
#print axioms Renewal.new_yes_found
#print axioms Renewal.cover_blank
#print axioms Renewal.cover_both
#print axioms Renewal.axis_from_columns
#print axioms Renewal.pin_back
#print axioms Renewal.views_from_pins
#print axioms Renewal.tests_give_rows
#print axioms Renewal.tests_force_views
#print axioms Renewal.only_turned
#print axioms Renewal.record_gives_tests
#print axioms Renewal.repeat_exists
#print axioms Renewal.repeat_iff_views
#print axioms Renewal.possible_tests_iff
#print axioms Renewal.family_row_tests
#print axioms Renewal.family_tests
#print axioms Renewal.single_at_hit
#print axioms Renewal.blank_kept
#print axioms Renewal.flip_determines
#print axioms Renewal.individual_iff_formula
#print axioms Renewal.third_step_forces
#print axioms Renewal.chain_views
#print axioms Renewal.repeat_forever
#print axioms Renewal.history_step
#print axioms Renewal.reversible_cell
#print axioms Renewal.only_columns
#print axioms Renewal.blank_no_flip
#print axioms Renewal.tests_cover_flips
#print axioms Renewal.cover_gives_tests
#print axioms Renewal.common_tests
#print axioms Renewal.repeat_masks
#print axioms Renewal.distinct_flips
#print axioms Renewal.distinct_repeat
#print axioms Renewal.own_iff
#print axioms Renewal.influence_needs_context
#print axioms Renewal.permission_record
#print axioms Renewal.indispensable
#print axioms Renewal.permission_crossing
#print axioms Renewal.walk_switch
#print axioms Renewal.other_bit
#print axioms Renewal.usable_everywhere
#print axioms Renewal.one_at_of_edit
#print axioms Renewal.conditional_has_cause
#print axioms Renewal.assign_finitely
#print axioms Renewal.missing_forces_context
#print axioms Renewal.loss_is_positive_test
#print axioms Renewal.exclusion_iff
#print axioms Renewal.no_new_exclusions
#print axioms Renewal.reverse_pairs
#print axioms Renewal.turn_pairs
#print axioms Renewal.pairs_share
#print axioms Renewal.pair_inclusion
#print axioms Renewal.pairs_pin
#print axioms Renewal.positive_row_copy
#print axioms Renewal.positive_covers
#print axioms Renewal.positive_gives_views
#print axioms Renewal.views_keep_pairs
#print axioms Renewal.positive_pairs_iff
#print axioms Renewal.losses_from_opportunities
#print axioms Renewal.views_retain_losses
#print axioms Renewal.retain_pair
#print axioms Renewal.retention_overlap
#print axioms Renewal.retention_pairs
#print axioms Renewal.overlap_on_path
#print axioms Renewal.pairs_on_path
#print axioms Renewal.loss_return_iff
#print axioms Renewal.loss_requires_company
#print axioms Renewal.enabling_step
#print axioms Renewal.contextual_iff_crossing
#print axioms Renewal.contextual_iff_influence
#print axioms Renewal.unique_needs_context
#print axioms Renewal.conditional_separates
#print axioms Renewal.first_always
#print axioms Renewal.second_when
#print axioms Renewal.control_renews
#print axioms Renewal.meaningful_unconditional
