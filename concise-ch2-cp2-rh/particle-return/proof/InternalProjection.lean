import InternalTransport

set_option autoImplicit false
set_option genInjectivity false

-- RHNormalizeSquare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- In a solution, any live reference covers all names in two
    shared contacts. Moving the reference needs no extra input. -/
theorem normalize_routes (w : rw_marked Q e o f M D P) (cells : DirectionTests Q e)
    (na : ¬ Origin Q a) (x : X) : ContactPath Q a a x x := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  rcases ag_classify w x with z|⟨t,xt⟩
  · exact .inl ⟨z,z⟩
  have p := repeat_paired.mpr (sc_refl Q)
  rcases self_dichotomy w a x with ax|⟨s,as',xs⟩
  · obtain ⟨_,_,r,h⟩ := rsl_orbit w na (fun z => z t xt) (frame_direction.mp ax)
    obtain ⟨l,nl,_,quiet⟩ := af_partner w na
    have off : ¬ Contact.A Q a l := by
      intro al
      obtain ⟨_,_,rel,g⟩ := rsl_orbit w na nl (frame_direction.mp al)
      have miss := (spin_quiet w.1).mp (oc_quiet w.1 (rb_shift_back rel) g quiet)
      obtain ⟨d,ad⟩ := (ag_classify w a).resolve_left na
      obtain ⟨j,aj,same⟩ := self_project cells a d
      exact miss j aj (w.1 _ _ ((same a (.inl (fun _ => Iff.rfl))).mp (w.1 _ _ ad)))
    have left := (self_dichotomy w a l).resolve_left off
    have right := (self_dichotomy w l x).resolve_left (fun lx =>
      off (local_incidence (((repeat_paired.mpr r).1.2.2 h l).mpr lx)))
    exact .inr ⟨l,l,incidence_share p rfl rfl left,incidence_share p rfl rfl right⟩
  exact .inr ⟨a,a,incidence_share p rfl rfl ⟨s,as',as'⟩,incidence_share p rfl rfl ⟨s,as',xs⟩⟩


/-- Lift a paired change to a repeated path. Only the two-step
    test at e is used, even when x and v lie on another direction. -/
theorem normalize_square (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (routes : ∀ a, ¬ Origin Q a → ∀ t, ContactPath Q a a t t) (nx : ¬ Origin Q x)
    (p : Contact.Paired Q H G) (xv : H x v) :
    ∃ a, Contact.A Q a v ∧ KeepsShared Q a v ∧ ContactPath Q a v x a := by
  obtain ⟨b,eb⟩ := p.1.1 e
  have along := (p.1.2.2 eb e).mp (.inl (fun _ => Iff.rfl))
  have live : ¬ Origin Q b := fun z =>
    (sc_origin (repeat_paired.mp p) eb).mpr z e loop
  obtain ⟨A,B,i,r,ei,ib⟩ := ((incidence_roots axis b).mp along).resolve_left live
  obtain ⟨a,xa⟩ := r.1.1 x
  obtain ⟨u,au⟩ := r.1.1 a
  have cover := incidence_routes loop axis
  have square := repeat_paired.mpr (sc_join (repeat_paired.mp r) (repeat_paired.mp r))
  have uv := incidence_unique sym square (show ∃ j, A e j ∧ A j b from ⟨i,ei,ib⟩)
    (show ∃ j, A x j ∧ A j u from ⟨a,xa,au⟩) (incidence_lift p eb xv (cover x))
  have s := repeat_paired.mp r
  obtain ⟨_,g,sat⟩ := ge_saturate s
  have av := sat _ _ _ au uv
  have xa' := sat _ _ _ xa (fun _ => Iff.rfl)
  have q := repeat_paired.mpr g
  obtain ⟨j,aj⟩ := q.2.1.1 a
  have ca := routes a (fun z => nx ((sc_origin g xa').mpr z))
  have paired := incidence_return.mpr (incidence_pair sym ca q av aj)
  exact ⟨a,(q.1.2.2 av a).mp (.inl (fun _ => Iff.rfl)),shared_forget ⟨paired.1,fun l m n k h j' =>
    (paired.2.2 l m n k h j').mp⟩,incidence_lift q av xa' (ca x)⟩


/-- The normalized solution supplies the rule on every live
    direction. Project a contact of k, then transport x to it. -/
theorem normalize_necessary (s : rax_solution Q e K L) (loop : Q e e) :
    Normalizes Q := by
  have cells := contact_direction_iff.mpr ⟨loop,K,L,s⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  rintro k x kx ⟨t,kt⟩ ⟨u,xu⟩
  have nk : ¬ Origin Q k := fun z => z t kt
  have nx : ¬ Origin Q x := fun z => z u xu
  obtain ⟨v,kv,same⟩ := self_project cells k t
  have hit := (same k (.inl (fun _ => Iff.rfl))).mp (w.1 _ _ kt)
  obtain ⟨H,_,p,xk⟩ := rsl_orbit w nx nk (frame_direction.mp (local_incidence kx))
  obtain ⟨A,_,q,move⟩ := rsl_orbit w nk (fun z => z k hit) (frame_direction.mp kv)
  obtain ⟨a,av,h,xa⟩ := normalize_square w.1 loop (fun i => (incidence_axis s loop i).mp)
    (fun _ => normalize_routes w cells) nx
    (repeat_paired.mpr (sc_join p q)) (show ∃ j, H x j ∧ A j v from ⟨k,xk,move⟩)
  exact ⟨a,v,av,w.1 _ _ hit,h,xa⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHNormalizeCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Obtain the earlier point tests from one unmarked rule, before
    constructing the motion, either table or any coordinates. -/
theorem normalize_inputs (h : (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨sym,ee,p,f,ff,each,forward⟩ := h
  exact ⟨sym,ee,normalize_shared sym p ee,fun k x _ => normalize_point sym p k x,
    f,ff,normalize_visible sym p ee ff,each,forward⟩


theorem normalize_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ x, Contact.A Q e x → SharedReturn Q e x) ∧
    (∀ k x, Q k e → (Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ∃ f, Q f f ∧
    (∀ x, Contact.A Q f x →
      (∀ a i, ContactPath Q e a e a → ContactPath Q e a f i → ¬ Q i x) → ∀ i, ¬ Q x i) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  refine ⟨fun old => ?_,normalize_inputs⟩
  obtain ⟨loop,K,L,s⟩ := shared_solve old
  obtain ⟨sym,_,_,_,f,ff,_,each,forward⟩ := old
  exact ⟨sym,loop,normalize_necessary s loop,f,ff,each,forward⟩


/-- Both global tests and point recognition are outputs. The second
    mark and the local existence and agreement tests remain explicit. -/
theorem normalize_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  shared_criterion.trans normalize_equiv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHEchoTests
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two incidence questions can be answered on an actual solution.
    Only this reverse implication uses the solution. -/
theorem echo_queries (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) := by
  obtain ⟨sym,ee,p,_⟩ := normalize_criterion.mp s
  have project := self_project (contact_direction_iff.mpr s)
  obtain ⟨_,K,L,sol⟩ := s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨?_,fun a b off => (self_dichotomy w a b).resolve_left off⟩
  intro k x
  obtain ⟨a,ka,xa⟩ := project k x
  rcases echo_cases sym p ee a with z|⟨b,ab⟩
  · exact .inr (fun t kt xt => z t ((xa t kt).mp xt))
  obtain ⟨v,av,dirs,_⟩ := normalize_target sym p ab
  have kv := (dirs k).mp ka
  exact .inl ⟨v,kv,(xa v kv).mpr av⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHDiagNeeded
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover the tests from the solution. Commutation is proved from
    the turns on a single direction, before using any scalar field. -/
theorem diag_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f o d c, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    Q d e ∧ Q d f ∧ Q c e ∧ (∀ t, Contact.A Q d t → ¬ Q c t) ∧
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨probe,join⟩ := echo_queries s
  obtain ⟨sym,ee,norm,f,ff,each,send⟩ := normalize_criterion.mp s
  obtain ⟨_,across,_,eq,o,zero,_⟩ := shared_motion (Q:=Q) (e:=e) (f:=f)
    ⟨sym,ee,normalize_shared sym norm ee,fun k x _ => normalize_point sym norm k x,ff,
      normalize_visible sym norm ee ff,each,send⟩
  have r := echo_contact.mp ⟨sym,norm⟩
  have fe := across.1
  have both := lift_two_axes eq
  have total := (lift_equality.mp eq).1
  obtain ⟨_,d,de,df,_⟩ := total o
  obtain ⟨_,c,_,dc⟩ := each d
  have ce := ((incidence_match sym ee (normalize_axis sym norm ee)).mpr
    (dc.2 f e ff ee fe) Eq Eq (repeat_paired.mpr (sc_refl Q)) c f rfl rfl).mpr (sym _ _ df)
  have test := fun k x a u v (ke : Q k e) (_ : k = d ∨ Contact.A Q f x) =>
    send k x a u v ke
  have turn (x : X) (_ : Contact.A Q d x) : ∃ v, PathTurn Q f e x v := by
    obtain ⟨_,v,_,xv⟩ := each x
    exact ⟨v,xv⟩
  have comm := diag_line r zero ee ff fe probe join both de df test turn
  exact ⟨r,ee,probe,join,(diag_products r ee).mp comm.1,f,o,d,c,ff,zero,fe,both,
    de,df,ce,dc.1,diag_laws r zero ee fe both de df total test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHCornerNeeded
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The selected solution forces the failure of universal self-contact.
    It also gives the two reading laws at every representative of the
    joint row, and all projections including blank references. -/
theorem corner_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, Q f f ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ := diag_needed s
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have miss := corner_exclusive r zero ee ff fe probe both de df assoc ce dc
  refine ⟨r,ee,fun loops => miss (loops d e de),corner_project sym norm zero ee probe,
    join,cycle,f,ff,fe,both,?_⟩
  intro l le lf
  exact ⟨fun k a b ke h => corner_change sym norm both de df le lf (unit k a b ke h),
    fun a b z u v h i j => corner_change sym norm both de df le lf (assoc a b z u v
      (corner_change sym norm both le lf de df h) (corner_change sym norm both le lf de df i)
      (corner_change sym norm both le lf de df j))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSilenceNeeded
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The solution supplies all the new conditions at its first unit. -/
theorem silence_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (¬ ∀ x y, Q x y → Q x x) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b)) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨r,ee,miss,tests⟩ := corner_needed s
  obtain ⟨_,_,rest⟩ := silence_recover ⟨r,ee,tests⟩
  exact ⟨r,ee,miss,rest⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactConverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Translate the first input to the blank. All equalizing
    directions are then silent on the same translated difference.
    This uses only the existing marked construction. -/
theorem exact_equalize (w : rw_marked Q e o f M D P) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l := by
  intro x y
  obtain ⟨k,nk,same⟩ := rsl_join w x y
  obtain ⟨t,kt⟩ := (ag_classify w k).resolve_left nk
  refine ⟨k,t,kt,(frame_directional w.1).mpr same,?_⟩
  intro l read
  obtain ⟨_,m,ox⟩ := rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  have zero := ra_origin w
  rcases ag_classify w z with blank|⟨s,zs⟩
  · exact .inl (pmx_row w.1 (pmx_of m) ox zy (fun i =>
      ⟨fun oi => (zero i oi).elim,fun zi => (blank i zi).elim⟩))
  right
  rcases ag_classify w l with blank|⟨u,lu⟩
  · exact .inr (fun ⟨i,_,li⟩ => blank i li)
  have nz : ¬ Origin Q z := fun h => h s zs
  have nl : ¬ Origin Q l := fun h => h u lu
  have kz : sx_quiet Q k z := fun i ki zi =>
    zero i (((m.compare nk ox zy).mpr same i ki).mpr zi)
  have lz : sx_quiet Q l z := fun i li zi =>
    zero i (((m.compare nl ox zy).mpr ((frame_directional w.1).mp read) i li).mpr zi)
  exact frame_direction.mpr (af_shorten w nk nz (af_back w nz kz) (af_back w nz lz))


/-- The comparison does not depend on the scale of the second
    representative. It only has to be live. -/
theorem exact_transfer (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (fg : Contact.A Q f g) (le : Q l e) (lg : Q l g)
    (h : CrossReading Q e f d a b c) : CrossReading Q e g l a b c := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have gf := sym _ _ lg
  have fs := sym _ _ df
  have dir := echo_line sym p fs fg gf
  have quiet (i : X) (gi : Contact.A Q g i) := (perp e).1.mp (.inl am_refl) i ((dir i).mpr gi)
  obtain ⟨v,out⟩ := silence_total sym p zero ee quiet probe join le lg a b h.1 h.2.1
  have old := silence_replace sym p gf (local_incidence fg) fs out
  have vc := diag_unique r both de df (silence_transfer r ee perp probe de df unit le old) h
  exact corner_name out am_refl am_refl vc

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHExactNeeded
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The earlier conditions, before selection, already give the
    same composition law at every joint contact. -/
theorem exact_uniform (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨r,ee,project,join,_,f,perp,laws⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym p ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  have both := silence_rows r zero ee probe perp de df unit assoc
  have rule := exact_reading r zero ee perp probe join both de df unit assoc
  intro g l quiet le lg k a b z u v ke az eu uv
  have fg := (perp g).2.mpr quiet
  have go {i x y w : X} (h : CrossReading Q e g i x y w) :=
    silence_replace sym p (sym _ _ lg) (local_incidence fg) (sym _ _ df) h
  have eu' := silence_transfer r ee perp probe de df unit le (go eu)
  exact exact_transfer r zero ee perp probe join both de df unit fg le lg
    (rule k a b z u v ke (go az) eu' (go uv))


/-- Recover all comparison conditions at the original unit. -/
theorem exact_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v := by
  obtain ⟨r,ee,_,tests⟩ := silence_needed s
  have common := silence_mutual ⟨r,ee,tests⟩
  have uniform := exact_uniform common
  obtain ⟨_,_,project,_,cycle,_⟩ := common
  have cells := (exact_cells ee).mpr ⟨r,(diag_products r ee).mpr cycle,project⟩
  obtain ⟨_,_,_,sol⟩ := s
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨ee,⟨_,e,ra_origin w e⟩,cells,exact_equalize w,uniform⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHProbeRows
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Within a single direction, equality of rows is stable under
    double negation. The live case has an actual positive witness. -/
theorem probe_stable (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (tb : Q t b) (tu : Contact.A Q t u) (tv : Contact.A Q t v)
    (nn : ¬ ¬ Contact.Row Q u v) : Contact.Row Q u v := by
  rcases echo_cases sym p tb u with blank|⟨s,us⟩
  · exact fun a => ⟨fun ua => (blank a ua).elim,
      fun va => (nn (fun row => blank a ((row a).mpr va))).elim⟩
  rcases (echo_line sym p tb tu us v).mp tv with row|no
  · exact am_rev row
  exact (nn (fun row => no ⟨s,us,(row s).mp us⟩)).elim


/-- Agreement on references meeting k suffices on its silent rows.
    For a silent test t, compare both returns along t at a joint
    reference. Only double negation of a joint reference is used. -/
theorem probe_row (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (test : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (qi : ∀ b, Contact.A Q k b → ¬ Q i b) (qj : ∀ b, Contact.A Q k b → ¬ Q j b)
    (first : ∀ r, Q r k → Contact.Agree Q r i j) : Contact.Row Q i j := by
  intro t
  obtain ⟨a,ha⟩ := cells k s t ks
  rcases echo_cases sym p ks a with empty|⟨b,ab⟩
  · have quiet (l : X) (kl : Contact.A Q k l) (tl : Q t l) := empty l ((ha.1 l kl).mp tl)
    rcases echo_cases sym p ks t with blank|⟨b,tb⟩
    · exact ⟨fun it => (blank i (sym _ _ it)).elim,fun jt => (blank j (sym _ _ jt)).elim⟩
    obtain ⟨u,hi⟩ := cells t b i tb
    obtain ⟨v,hj⟩ := cells t b j tb
    have tu := exact_axis sym tb hi
    have tv := exact_axis sym tb hj
    have off := echo_off sym p tb quiet (.inl am_refl) (.inl am_refl) tb ks
    have row : Contact.Row Q u v := by
      apply probe_stable sym p tb tu tv
      intro no
      apply off
      right
      rintro ⟨l,tl,kl⟩
      have kl := sym _ _ kl
      apply no
      apply echo_separate sym p tl tu tv
      intro w lw
      exact (test t i u l quiet qi hi kl w lw).symm.trans
        ((first l kl w lw).trans (test t j v l quiet qj hj kl w lw))
    exact (hi.1 t (.inl am_refl)).trans ((row t).trans (hj.1 t (.inl am_refl)).symm)
  obtain ⟨l,al,dir,_⟩ := normalize_target sym p ab
  have kl := (dir k).mp (exact_axis sym ks ha)
  have tl := (ha.1 l kl).mpr al
  obtain ⟨_,_,pair,move⟩ := echo_move sym p ks kl (sym _ _ tl)
  obtain ⟨r,rt⟩ := pair.2.1.2.1 t
  have rk := ((sc_swap sym pair).2.2 rt move).mpr tl
  exact first r rk t (frame_direction.mpr ((pair.2.1.2.2 rt r).mp am_unit))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHProbeGeometry
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Only existence of one common reading is used to find a blank. -/
theorem probe_blank (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ij : Q i j) (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (miss : ¬ Q x y) : ∃ o, Origin Q o := by
  rcases echo_cases sym p ij x with z|⟨t,xt⟩
  · exact ⟨x,z⟩
  obtain ⟨v,xv,dirs,_⟩ := normalize_target sym p xt
  obtain ⟨a,xa,ya⟩ := project x y
  have va := local_incidence ((dirs a).mp (local_incidence xa))
  have diff (row : Contact.Row Q v a) := miss (sym _ _ ((ya x (.inl am_refl)).mpr
    ((row x).mp (sym _ _ xv))))
  obtain ⟨k,s,ks,same⟩ := equalize v a
  obtain ⟨o,ko,vo⟩ := project k v
  refine ⟨o,?_⟩
  intro b ob
  obtain ⟨l,ol,dir,_⟩ := normalize_target sym p ob
  have kl := (dir k).mp ko
  have vl := (vo l kl).mpr ol
  exact diff (ge_touch (frame_direction.mp va) vl ((same l kl).mp vl))


/-- A silent return along any live silent direction preserves
    the whole row. All silent points lie on that direction. -/
theorem probe_line (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ks : Q k s) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (test : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j)
    (ft : Q f t) (quiet : ∀ b, Contact.A Q k b → ¬ Q f b) :
    ∀ x, Contact.A Q f x ↔ ∀ b, Contact.A Q k b → ¬ Q x b := by
  intro x
  constructor
  · exact fun fx b kb => echo_quiet sym p ft quiet fx kb
  intro miss
  obtain ⟨v,h⟩ := cells f t x ft
  have fv := exact_axis sym ft h
  have row := probe_row sym p ks cells test miss (fun _ kb => echo_quiet sym p ft quiet fv kb)
    (fun r => test f x v r quiet miss h)
  exact frame_direction.mpr (am_along (frame_direction.mp fv) (am_rev row))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHProbeNeeded
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The earlier global agreement condition implies the local test
    even at references which were not selected by the search. -/
theorem probe_local (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (equalize : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)
    (ks : Q k s) : ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j := by
  intro f i j r quiet miss h _ a _
  rcases echo_cases sym p ks f with blank|⟨t,ft⟩
  · exact h.1 a (.inr (fun ⟨b,fb,_⟩ => blank b fb))
  have off := echo_off sym p ft quiet (.inl am_refl) (.inl am_refl) ft ks
  have fj := exact_axis sym ft h
  exact exact_two sym p equalize ft off h.1
    (fun b kb => ⟨fun ib => (miss b kb ib).elim,
      fun jb => (echo_quiet sym p ft quiet fj kb jb).elim⟩) a


/-- Extend the earlier composition rule to an equivalence. The
    initial reading supplies a representative for b, even at k=e. -/
theorem probe_uniform (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have rule := exact_uniform h
  obtain ⟨r,ee,project,join,_,f,perp,laws⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨⟨_,zero⟩,probe⟩ := corner_search sym p ee ((perp e).1.mp (.inl am_refl)) project
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  obtain ⟨unit,assoc⟩ := laws d de df
  have both := silence_rows r zero ee probe perp de df unit assoc
  intro g l quiet le lg k a b z u v ke az eu
  refine ⟨rule g l quiet le lg k a b z u v ke az eu,?_⟩
  intro ev
  have fg := (perp g).2.mpr quiet
  have go {i x y w : X} (h : CrossReading Q e g i x y w) :=
    silence_replace sym p (sym _ _ lg) (local_incidence fg) (sym _ _ df) h
  have eg (s : X) (gs : Contact.A Q g s) (es : Q e s) :=
    echo_quiet sym p (sym _ _ lg) quiet gs (.inl am_refl) (sym _ _ es)
  obtain ⟨t,_,gt,tb,_⟩ := az.2.2.2
  have cross : ∃ x, Contact.Agree Q e u x ∧ Contact.Agree Q g t x :=
    echo_cross sym p zero ee (sym _ _ lg) eg (fun j i next => next (probe j i))
      (fun i j off next => next (join i j off)) u t (fun x => x)
  obtain ⟨x,ux,tx⟩ := cross
  obtain ⟨w,ew,xw⟩ := echo_project sym p zero ke (probe k x)
  have uw : CrossReading Q e g k u b w :=
    ⟨eu.2.2.1,az.2.1,ew,t,x,gt,tb,fun i ei => (ux i ei).symm,fun i gi => (tx i gi).symm,xw⟩
  have zw := rule g l quiet le lg k a b z u w ke az eu uw
  have wv := diag_unique r both de df
    (silence_transfer r ee perp probe de df unit le (go zw))
    (silence_transfer r ee perp probe de df unit le (go ev))
  exact corner_name uw am_refl am_refl wv


/-- All local tests are necessary at the same mark. -/
theorem probe_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨r,ee,_,tests⟩ := silence_needed s
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨_,miss,cells,equalize,_⟩ := exact_needed s
  refine ⟨ee,miss,cells,?_,probe_uniform (silence_mutual ⟨r,ee,tests⟩)⟩
  intro x y
  obtain ⟨k,t,kt,xy,_⟩ := equalize x y
  exact ⟨k,t,kt,xy,probe_local sym p equalize kt⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLivePin
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Set k=e and b equal to the blank. The reverse direction of
    the composition equality forces a unique output row at the unit. -/
theorem live_unique (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (zero : Origin Q o) (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (law : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (a u v : X) (au : CrossReading Q e f d e a u)
    (av : CrossReading Q e f d e a v) : Contact.Row Q u v := by
  have ea := au.2.1
  have blank (k : X) : Contact.A Q k o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
  have ao : CrossReading Q e f e a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (echo_quiet sym p ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨eu,_,ev,_,_,_,_,xu,_,xv⟩ := (law e a o a u v ee ao au).mpr av
  exact echo_separate sym p ee eu ev (fun t et => (xu t et).symm.trans (xv t et))


/-- If x meets e and every contact of e also contacts x, then x
    cannot be off its direction. Otherwise moving x by an arbitrary
    live scale and comparing at a common contact fixes that scale.
    This would force every live row to contact itself. -/
theorem live_pin (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (ee : Q e e)
    (change : ¬ ∀ a b, Q a b → Q a a) (xe : Q x e)
    (keep : ∀ k, Q k e → Q k x) : ¬ ¬ Contact.Row Q x e := by
  intro no
  apply change
  have thin (i j : X) (ei : Contact.A Q e i) (ij : Q i j) : Contact.Row Q i e := by
    obtain ⟨_,_,pair,move⟩ := echo_move sym p ee ei ij
    obtain ⟨u,xu⟩ := pair.1.1 x
    obtain ⟨w,ew⟩ := pair.2.1.1 e
    have ux := (pair.2.2 xu ew).mp xe
    have ax := frame_direction.mpr (pair.1.aligned xu)
    apply probe_stable sym p ee ei (.inl am_refl)
    intro bad
    have au : Contact.A Q e u := by
      right
      rintro ⟨k,ek,uk⟩
      exact bad (am_rev (echo_pin sym p (repeat_paired.mpr pair) xu move
        (sym _ _ (keep k (sym _ _ ek))) uk))
    have ex := (echo_line sym p ee au ux x).mpr (local_incidence ax)
    exact no (ge_touch (frame_direction.mp ex) ee xe |> am_rev)
  exact fun _ _ => corner_loops sym p ee thin


/-- A joint contact d cannot read blank on any live direction
    which is silent at e. The auxiliary joint test is used only
    under negation. -/
theorem live_detect (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (de : Q d e) (df : Q d f) (miss : ¬ Q e f)
    (kt : Q k t) (quiet : ∀ b, Contact.A Q e b → ¬ Q k b)
    (silent : ∀ b, Contact.A Q k b → ¬ Q d b) : False := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have ke (b : X) (kb : Contact.A Q k b) (eb : Q e b) :=
    echo_quiet sym p kt quiet kb (.inl am_refl) (sym _ _ eb)
  apply echo_off sym p ee ke (.inl am_refl) (.inl am_refl) ee kt
  right
  rintro ⟨l,el,kl⟩
  have rule := law k l quiet (sym _ _ el) (sym _ _ kl)
  have unit := exact_unit zero ke (fun _ kb _ eb => echo_quiet sym p kt quiet kb eb)
    (fun u a b z i j ue az ei => (rule u a b z i j ue az ei).mp)
  have only := live_unique sym p zero ee ke rule
  have ed : Contact.Agree Q k e d :=
    fun b kb => ⟨fun h => (ke b kb h).elim,fun h => (silent b kb h).elim⟩
  apply live_pin sym p ee change de _ (fun row => miss ((row f).mp df))
  intro u ue
  exact sym _ _ ((silence_column sym p zero ee kt probe unit only ee de ed ue u
    (.inl am_refl)).mp (sym _ _ ue))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiveOpposite
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Match the joint point with the blank. Its equalizing reference
    must have a positive first reading, so we can normalize it. -/
theorem live_opposite (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f) :
    ∃ n s, Q n s ∧ CrossReading Q e f d e n o := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases probe e k with ⟨i,ei,ki⟩|none
  · obtain ⟨_,_,pair,move⟩ := echo_move sym p ee ei (sym _ _ ki)
    obtain ⟨x,xk⟩ := pair.2.1.2.1 k
    have xe := sym _ _ ((pair.2.2 move xk).mpr (sym _ _ ki))
    have kx := frame_direction.mpr ((pair.2.1.2.2 xk k).mpr am_unit)
    have xo : Contact.Agree Q d x o := by
      intro b db
      exact ⟨fun xb => (echo_quiet sym p de silent db kx (sym _ _ xb)).elim,
        fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := echo_self sym p zero (sym _ _ df) (probe f x)
    obtain ⟨n,en,un⟩ := echo_project sym p zero de (probe d u)
    have h : CrossReading Q e f d e n o :=
      ⟨.inl am_refl,en,.inr (fun ⟨a,_,oa⟩ => zero a oa),u,x,fu,un,
        echo_read sym p ee (.inl am_refl) xe ee,xu,xo⟩
    rcases echo_cases sym p ee n with blank|⟨s,ns⟩
    · have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
        echo_quiet sym p (sym _ _ df) quiet fb (.inl am_refl) (sym _ _ eb)
      have no : Contact.Row Q n o :=
        fun b => ⟨fun nb => (blank b nb).elim,fun ob => (zero b ob).elim⟩
      have eo := live_unique sym p zero ee fe (law f d quiet de df) o e o
        (corner_one zero fe) (corner_name h am_refl no am_refl)
      exact (zero e ((eo e).mp ee)).elim
    exact ⟨n,s,ns,h⟩
  exact (live_detect r zero ee probe change law de df
    (fun ef => quiet e (.inl am_refl) (sym _ _ ef)) kt none silent).elim


/-- With a live opposite n, the two orders with a=n turn a blank
    first input into an ordinary unit reading. The intermediate
    intersection is needed only to contradict distinct output rows. -/
theorem live_zero (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (ke : Q k e) (h : CrossReading Q e f k o b z) : Contact.Row Q b z := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have rule := law f d quiet de df
  have fe (t : X) (ft : Contact.A Q f t) (et : Q e t) :=
    echo_quiet sym p (sym _ _ df) quiet ft (.inl am_refl) (sym _ _ et)
  obtain ⟨n,_,_,neg⟩ := live_opposite r zero ee probe change law eq quiet de df
  have backup := h
  obtain ⟨eo,eb,ez,t,_,ft,tb,_⟩ := backup
  have id : CrossReading Q e f k o b b :=
    ⟨eo,eb,eb,t,t,ft,tb,fun i ei =>
      ⟨fun ti => (echo_quiet sym p (sym _ _ df) quiet ft ei ti).elim,fun oi => (zero i oi).elim⟩,
      fun _ _ => Iff.rfl,tb⟩
  apply probe_stable sym p ee eb ez
  intro no
  apply echo_cross sym p zero ee (sym _ _ df) fe (fun i j next => next (probe i j))
    (fun _ _ off next => off (.inr next)) n t
  rintro ⟨x,nx,tx⟩
  obtain ⟨c,ec,xc⟩ := echo_project sym p zero ke (probe k x)
  have nc : CrossReading Q e f k n b c :=
    ⟨neg.2.1,eb,ec,t,x,ft,tb,fun i ei => (nx i ei).symm,fun i fi => (tx i fi).symm,xc⟩
  exact no (live_unique sym p zero ee fe rule c b z
    ((rule k n b c o b ke nc neg).mp id) ((rule k n b c o z ke nc neg).mp h))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiveSilent
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The local blank test at e is now a theorem. Project both
    measurements to e and use the blank first-input calculation. -/
theorem live_test (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∀ f i j r, (∀ b, Contact.A Q e b → ¬ Q f b) →
        (∀ b, Contact.A Q e b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r e → Contact.Agree Q r i j := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro f i j k quiet miss h ke
  rcases echo_cases sym p ee f with empty|⟨s,fs⟩
  · exact fun b _ => h.1 b (.inr (fun ⟨t,ft,_⟩ => empty t ft))
  obtain ⟨b,eb,jb⟩ := echo_project sym p zero ke (probe k j)
  obtain ⟨z,ez,iz⟩ := echo_project sym p zero ke (probe k i)
  have read : CrossReading Q e f k o b z :=
    ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),eb,ez,j,i,exact_axis sym fs h,jb,
      fun a ea => ⟨fun ia => (miss a ea ia).elim,fun oa => (zero a oa).elim⟩,h.1,iz⟩
  have bz : Contact.Row Q b z := by
    apply probe_stable sym p ee eb ez
    intro no
    apply echo_off sym p fs quiet (.inl am_refl) (.inl am_refl) fs ee
    right
    rintro ⟨d,fd,ed⟩
    exact no (live_zero r zero ee probe change law eq quiet (sym _ _ ed) (sym _ _ fd) ke read)
  exact fun a ka => (iz a ka).trans ((bz a).symm.trans (jb a ka).symm)


/-- The common reading of e and a live silent f must be positive.
    This constructs the joint point needed to separate rows. -/
theorem live_joint (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) (fs : Q f s)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) :
    ∃ d, Q d e ∧ Q d f := by
  obtain ⟨k,t,kt,same⟩ := eq e f
  rcases probe k e with ⟨d,kd,ed⟩|none
  · exact ⟨d,sym _ _ ed,sym _ _ ((same d kd).mp ed)⟩
  have fk := (orth k).mpr (fun b eb kb => echo_quiet sym p ee none eb (.inl am_refl) (sym _ _ kb))
  obtain ⟨a,fa,dir,_⟩ := normalize_target sym p fs
  have ka := (echo_line sym p fs fk kt a).mp ((dir f).mp (.inl am_refl))
  exact (none a ka ((same a ka).mpr fa)).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiveCancel
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- At any k meeting e, the equation with first input e and
    blank output has at most one second input row. A single
    comparison moving e to its opposite works for every k. -/
theorem live_cancel (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (ke : Q k e) (a b : X) (ha : CrossReading Q e f k e a o)
    (hb : CrossReading Q e f k e b o) : Contact.Row Q a b := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨n,s,ns,neg⟩ := live_opposite r zero ee probe change law eq quiet de df
  obtain ⟨H,_,pair,en⟩ := echo_move sym p ee neg.2.1 ns
  obtain ⟨u,au⟩ := pair.1.1 a
  obtain ⟨v,bv⟩ := pair.1.1 b
  obtain ⟨w,ow⟩ := pair.1.1 o
  have zw := (sc_origin pair ow).mp zero
  have wo : Contact.Row Q w o := fun i => ⟨fun h => (zw i h).elim,fun h => (zero i h).elim⟩
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) :=
    echo_quiet sym p (sym _ _ df) quiet fi (.inl am_refl) (sym _ _ ei)
  have pin {x y} (xy : H x y) (h : CrossReading Q e f k e x o) : Contact.Row Q y e := by
    have ny := corner_name (corner_pair sym pair en xy ow h) am_refl am_refl wo
    have oy := (law f d quiet de df k n y o o e ke ny neg).mpr (corner_one zero fe)
    exact live_zero r zero ee probe change law eq quiet de df ke oy
  have ue := pin au ha
  have ve := pin bv hb
  have back := rb_shift_back pair
  exact rw_pair_congr back au bv (fun i => (ue i).trans (ve i).symm)


/-- A live direction k meeting e has at most one silent row
    normalized at e. The comparison at f can be read through k
    unless k was e itself. -/
theorem live_normal (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (ke : Q k e) (xe : Q x e) (ye : Q y e)
    (kx : ∀ i, Contact.A Q k i → ¬ Q x i)
    (ky : ∀ i, Contact.A Q k i → ¬ Q y i) : Contact.Row Q x y := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have silent {a} (ka : ∀ i, Contact.A Q k i → ¬ Q a i) : Contact.Agree Q k a o :=
    fun i ki => ⟨fun ai => (ka i ki ai).elim,fun oi => (zero i oi).elim⟩
  rcases probe f k with ⟨t,ft,kt⟩|empty
  · obtain ⟨u,fu,xu⟩ := echo_self sym p zero (sym _ _ df) (probe f x)
    obtain ⟨v,fv,yv⟩ := echo_self sym p zero (sym _ _ df) (probe f y)
    obtain ⟨a,ea,ua⟩ := echo_project sym p zero ke (probe k u)
    obtain ⟨b,eb,vb⟩ := echo_project sym p zero ke (probe k v)
    have eo : Contact.A Q e o := .inr (fun h => Exists.elim h (fun i g => zero i g.2))
    have ab := live_cancel r zero ee probe change law eq quiet de df ke a b
      ⟨.inl am_refl,ea,eo,u,x,fu,ua,echo_read sym p ee (.inl am_refl) xe ee,xu,silent kx⟩
      ⟨.inl am_refl,eb,eo,v,y,fv,vb,echo_read sym p ee (.inl am_refl) ye ee,yv,silent ky⟩
    have uv := echo_separate sym p (sym _ _ kt)
      ((echo_line sym p (sym _ _ df) ft (sym _ _ kt) u).mp fu)
      ((echo_line sym p (sym _ _ df) ft (sym _ _ kt) v).mp fv)
      (fun i ki => (ua i ki).trans ((ab i).trans (vb i ki).symm))
    exact both x y (echo_read sym p ee (.inl am_refl) xe ye)
      (fun i fi => (xu i fi).trans ((uv i).trans (yv i fi).symm))
  have ek := both e k (echo_read sym p ee (.inl am_refl) ee ke)
    (fun i fi => ⟨fun ei => (echo_quiet sym p (sym _ _ df) quiet fi
      (.inl am_refl) (sym _ _ ei)).elim, fun ki => (empty i fi ki).elim⟩)
  exact (kx e (.inl ek) xe).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiveDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If a live point is silent at both e and k, then k lies
    on e. This covers the case where normalization at e fails. -/
theorem live_common (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q) (ee : Q e e) (fs : Q f s)
    (perp : ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t))
    (kt : Q k t) (ix : Q i x)
    (fi : Contact.A Q f i)
    (ki : ∀ a, Contact.A Q k a → ¬ Q i a)
    (kj : ∀ a, Contact.A Q k a → ¬ Q j a) : Contact.A Q i j := by
  have dir := echo_line sym p fs fi ix
  have ek := (perp k).1.mpr (fun a fa ka =>
    echo_quiet sym p ix ki ((dir a).mp fa) (.inl am_refl) (sym _ _ ka))
  exact (dir j).mp ((perp j).2.mpr
    (fun a ea => kj a ((echo_line sym p ee ek kt a).mp ea)))


/-- All live points silent at a given k are on one direction.
    The two normalizations use actual contact witnesses. -/
theorem live_direction (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (kt : Q k t)
    (ki : ∀ a, Contact.A Q k a → ¬ Q i a)
    (kj : ∀ a, Contact.A Q k a → ¬ Q j a) : Contact.A Q i j := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have fs := sym _ _ df
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    echo_quiet sym p fs quiet fb (.inl am_refl) (sym _ _ eb)
  have perp := silence_perp r zero ee fs fe probe both
  have cover := silence_cover sym p ee probe (fun x => (perp x).2)
  rcases echo_cases sym p ee i with blank|⟨a,ia⟩
  · exact .inr (fun h => Exists.elim h (fun b g => blank b g.1))
  rcases echo_cases sym p ee j with blank|⟨b,jb⟩
  · exact .inr (fun h => Exists.elim h (fun c g => blank c g.2))
  rcases cover k with fk|⟨l,le,lk⟩
  · have dir := echo_line sym p fs fk kt
    have ei := (perp i).1.mpr (fun u fu => ki u ((dir u).mp fu))
    have ej := (perp j).1.mpr (fun u fu => kj u ((dir u).mp fu))
    exact (echo_line sym p ee ei ia j).mp ej
  rcases cover i with fi|⟨x,xe,xi⟩
  · exact live_common sym p ee fs perp kt ia fi ki kj
  rcases cover j with fj|⟨y,ye,yj⟩
  · exact local_incidence (live_common sym p ee fs perp kt jb fj kj ki)
  have dir := echo_line sym p le lk kt
  have xy := live_normal r zero ee probe change law eq quiet de df both le xe ye
    (fun u lu => echo_quiet sym p ia ki (local_incidence xi) ((dir u).mp lu))
    (fun u lu => echo_quiet sym p jb kj (local_incidence yj) ((dir u).mp lu))
  have xj := (echo_line sym p xe (show Contact.A Q x y from .inl (am_rev xy)) ye j).mpr yj
  exact (echo_line sym p xe xi ia j).mp xj


/-- For off-direction inputs a shared reading cannot be blank,
    so the common reading supplies a common contact. -/
theorem live_contacts (r : ∀ k x, Q k x ↔ EchoContact Q k x) (zero : Origin Q o) (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (change : ¬ ∀ x y, Q x y → Q x x)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b)
    (de : Q d e) (df : Q d f)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (a b : X) (off : ¬ Contact.A Q a b) : ∃ t, Q a t ∧ Q b t := by
  obtain ⟨k,t,kt,same⟩ := eq a b
  rcases probe k a with ⟨l,kl,al⟩|miss
  · exact ⟨l,al,(same l kl).mp al⟩
  exact (off (live_direction r zero ee probe change law eq quiet de df both kt miss
    (fun i ki bi => miss i ki ((same i ki).mpr bi)))).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHLiveInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Obtain the blank and one live silent reference before using
    composition. The reference is not required to be a unit. -/
theorem live_start (ee : Q e e) (miss : ¬ Q x y)
    (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    ∃ o f s, Origin Q o ∧ Q f s ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
      (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) := by
  obtain ⟨r,comm,project⟩ := (exact_cells ee).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨o,zero⟩ := probe_blank sym p ee project eq miss
  obtain ⟨f,s,fs,same⟩ := eq e o
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) := zero b ((same b fb).mp eb)
  exact ⟨r,comm,project,o,f,s,zero,fs,fe,(corner_search sym p ee fe project).2⟩


/-- The two-way law supplies the second direction, both required
    reading identities and constructive common contacts. -/
theorem live_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v) := by
  obtain ⟨ee,⟨x,y,xy,miss⟩,cells,eq,law⟩ := h
  have change (all : ∀ a b, Q a b → Q a a) := miss (all x y xy)
  obtain ⟨r,comm,project,o,f,s,zero,fs,fe,probe⟩ := live_start ee miss cells eq
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have quiet (b : X) (eb : Contact.A Q e b) (fb : Q f b) :=
    echo_quiet sym p ee fe eb (.inl am_refl) (sym _ _ fb)
  have test := live_test r zero ee probe change law eq
  have orth := probe_line sym p ee cells test fs quiet
  obtain ⟨d,de,df⟩ := live_joint sym p ee eq probe fs orth
  have unit (l : X) (le : Q l e) (lf : Q l f) := exact_unit zero fe (fun i => (orth i).mp)
    (fun k a b z u v ke az eu => (law f l quiet le lf k a b z u v ke az eu).mp)
  have both := silence_separate r zero ee probe orth df (unit d de df)
    (live_unique sym p zero ee fe (law f d quiet de df))
  exact ⟨r,ee,project,live_contacts r zero ee probe change law eq quiet de df both,(diag_products r ee).mp comm,
    f,silence_perp r zero ee fs fe probe both,
    fun l le lf => ⟨unit l le lf,fun a b z u v az eu =>
      (law f l quiet le lf l a b z u v le az eu).mpr⟩⟩


/-- Both motion outputs and preservation precede kernel selection. -/
theorem live_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,tests⟩ := silence_supply (live_supply h)
  obtain ⟨x,y,xy,miss⟩ := h.2.1
  exact corner_inputs ⟨r,ee,fun all => miss (all x y xy),tests⟩


/-- Obtain all three tests back from a normalized solution. -/
theorem live_needed (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have hit := (exact_supply (exact_needed s)).1
  obtain ⟨ee,_,cells,same,law⟩ := probe_needed s
  refine ⟨ee,hit,cells,?_,law⟩
  intro x y
  obtain ⟨k,t,kt,xy,_⟩ := same x y
  exact ⟨k,t,kt,xy⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSampleMove
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If an input and its image share a contact, their rows coincide.
    Follow the two shared tests backwards to fix the base row too. -/
theorem sample_moves (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q a v)
    (av : ContactPath Q a v a v) (neq : ¬ Contact.Row Q a v)
    (kt : Q k t) (ky : ContactPath Q a v k y) : ¬ Q y t := by
  intro yt
  have same := ge_touch (frame_direction.mp ((ky.1 k).mp (.inl am_refl))) kt yt
  have m := shared_send sym h
  rcases ky.2 with ⟨blank,_⟩|⟨z,_,⟨_,i,_,ai,zi,_⟩,_,j,_,zj,kj,_⟩
  · exact blank t kt
  obtain ⟨c,zc⟩ := h.1 z
  have fix := inward_across sym m ky same zc kj zj
  exact neq (inward_across sym m zc fix av zi ai)


/-- A single change moving its base gives a live reference in
    the same direction that misses any specified positive entry. -/
theorem sample_move (sym : ∀ x y, Q x y → Q y x) (h : KeepsShared Q a v)
    (av : ContactPath Q a v a v) (neq : ¬ Contact.Row Q a v)
    (kt : Q k t) : ∃ y s, Contact.A Q k y ∧ Q y s ∧ ¬ Q y t := by
  have m := shared_send sym h
  obtain ⟨y,ky⟩ := h.1 k
  obtain ⟨s,ts⟩ := m.2.1 t
  exact ⟨y,s,(ky.1 k).mp (.inl am_refl),m.2.2.2.2 ky ts kt,sample_moves sym h av neq kt ky⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSampleGap
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Read each contact backwards through its reported value. -/
theorem sample_symmetric (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨v,_,same,back⟩ := read x y y xy
  exact (same x (.inl am_refl)).mpr (back xy)


/-- The report at a contact supplies an internal contact. -/
theorem sample_target (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) (kt : Q k t) :
    ∃ v, Contact.A Q k v ∧ Q k v := by
  obtain ⟨v,kv,_,back⟩ := read k t t kt
  exact ⟨v,kv,sample_symmetric read _ _ (back kt)⟩


/-- Only ask for the first step, on two live rows with no common
    contact. The very same comparison takes the next step. -/
theorem sample_twice (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (kt : Q k t) (ys : Q y s) (off : ¬ ∃ i, Q k i ∧ Q y i) :
    ∃ a, ContactPath Q a k y a ∧ ContactPath Q a k a k ∧ KeepsShared Q a k := by
  obtain ⟨a,ya,h⟩ := gap k y t s kt ys off
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  exact ⟨a,ya,normalize_second sym h ya ak ys,h⟩


/-- One missing diagonal gives a comparison moving every live
    row. Hence every live reference has a disjoint live partner. -/
theorem sample_partner (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) : ∃ y s, Q y s ∧ ¬ ∃ j, Q k j ∧ Q y j := by
  have sym := sample_symmetric read
  obtain ⟨v,xv,hit⟩ := sample_target read xi
  rcases xv with same|off
  · exact (miss ((same x).mp (sym _ _ hit))).elim
  obtain ⟨a,va,ax,h⟩ := sample_twice sym gap xi (sym _ _ hit) off
  have neq : ¬ Contact.Row Q a x := by
    intro same
    have fixed := inward_fixed sym h.1 (shared_send sym h) ax same va
    exact miss ((same x).mp ((fixed x).mp (sym _ _ hit)))
  obtain ⟨y,s,ky,ys,no⟩ := sample_move sym h ax neq kt
  refine ⟨y,s,ys,?_⟩
  rintro ⟨j,kj,yj⟩
  exact no ((ge_touch (frame_direction.mp ky) kj yj t).mp kt)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSampleCycle
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A path in each direction closes a four-step circuit at a.
    The last step reaches every row, giving routes from k even
    though no comparison at equal rows was requested. -/
theorem sample_cycle (sym : ∀ x y, Q x y → Q y x)
    (h : KeepsShared Q a k) (ya : ContactPath Q a k y a) (ak : ContactPath Q a k a k)
    (g : KeepsShared Q b y) (kb : ContactPath Q b y k b) (by' : ContactPath Q b y b y)
    (x : X) : ContactPath Q k k x x := by
  have l := shared_send sym h
  have r := shared_send sym g
  have m := inward_chain (inward_chain l (inward_chain r r)) l
  obtain ⟨u,xu⟩ := h.1 x
  obtain ⟨i,ui⟩ := g.1 u
  obtain ⟨j,ij⟩ := g.1 i
  obtain ⟨v,jv⟩ := h.1 j
  have same := inward_fixed sym h.1 m (a:=a) ⟨y,⟨k,ak,b,kb,by'⟩,ya⟩ am_refl
    (x:=x) (u:=v) ⟨j,⟨u,xu,i,ui,ij⟩,jv⟩
  exact normalize_route (inward_name jv (am_rev same)) am_refl


/-- Construct coverage at each live reference from disjoint pairs. -/
theorem sample_cover (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) : ∀ z, ContactPath Q k k z z := by
  have sym := sample_symmetric read
  obtain ⟨y,s,ys,off⟩ := sample_partner read gap xi miss kt
  obtain ⟨a,ya,ak,h⟩ := sample_twice sym gap kt ys off
  obtain ⟨b,kb,by',g⟩ := sample_twice sym gap ys kt
    (fun ⟨j,yj,kj⟩ => off ⟨j,kj,yj⟩)
  exact sample_cycle sym h ya ak g kb by'


/-- A path based at an unchanged reference is the identity on rows. -/
theorem sample_identity (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ z, ContactPath Q k k z z) : KeepsShared Q k k := by
  refine ⟨fun z => ⟨z,cover z⟩,?_⟩
  intro x y t u v xt yt xu yv
  have id := repeat_paired.mpr (sc_refl Q)
  exact ⟨t,fun _ kt => kt,(incidence_unique sym id rfl rfl xu t).mp xt,
    (incidence_unique sym id rfl rfl yv t).mp yt⟩


/-- Complete the comparison on all live aligned pairs, including
    repeated names. The endpoint belongs to its initial direction. -/
theorem sample_complete (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x)
    (kt : Q k t) (ys : Q y s) (ky : Contact.A Q k y) :
    ∃ a, ContactPath Q a k y a ∧ ContactPath Q a k a k ∧ KeepsShared Q a k := by
  have sym := sample_symmetric read
  rcases ky with same|off
  · have cover := sample_cover read gap xi miss kt
    exact ⟨k,inward_name (cover y) same,cover k,sample_identity sym cover⟩
  exact sample_twice sym gap kt ys off


/-- Transfer a live pair to the internal contact and normalize. -/
theorem sample_normal (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x) : Normalizes Q := by
  rintro k y ky ⟨t,kt⟩ ⟨s,ys⟩
  obtain ⟨v,kv,hit⟩ := sample_target read kt
  have vk := sample_symmetric read _ _ hit
  obtain ⟨a,va,ak,_⟩ := sample_complete read gap xi miss kt vk kv
  have vy := local_incidence ((va.1 y).mpr ((ak.1 y).mpr (local_incidence ky)))
  obtain ⟨b,yb,bv,g⟩ := sample_complete read gap xi miss vk ys vy
  exact ⟨b,v,(bv.1 b).mp (.inl am_refl),hit,g,yb⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSampleUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- One positive test suffices for exchange. When one order ends
    at e, require only that the other contacts e. Lift preimages
    of e and propagate that single contact through the table. -/
theorem sample_order (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (ee : Q e e) :
    hs_pair_order Q ↔ ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  have axis := normalize_axis sym p ee
  constructor
  · intro comm a b x u w z ea eb xu ue xw wz
    obtain ⟨_,g⟩ := incidence_extend sym ee axis ea
    obtain ⟨_,h⟩ := incidence_extend sym ee axis eb
    have same := comm (repeat_paired.mp (incidence_return.mp g))
      (repeat_paired.mp (incidence_return.mp h)) xu ue xw wz
    exact (same e).mp ee
  intro check H G A B y i j l m pair other yi ij yl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,ue⟩ := other.1.2.1 e
  obtain ⟨x,xu⟩ := pair.1.2.1 u
  obtain ⟨w,xw⟩ := other.1.1 x
  obtain ⟨z,wz⟩ := pair.1.1 w
  have cover := echo_cover sym p ee
  have left := repeat_paired.mpr pair
  have right := repeat_paired.mpr other
  have ze := check a b x u w z (incidence_lift left ea ea (cover e))
    (incidence_lift right eb eb (cover e)) (incidence_lift left ea xu (cover x))
    (incidence_lift right eb ue (cover u)) (incidence_lift right eb xw (cover x))
    (incidence_lift left ea wz (cover w))
  exact diag_pin sym p (sc_join pair other) (sc_join other pair)
    ⟨u,xu,ue⟩ ⟨w,xw,wz⟩ ee ze ⟨i,yi,ij⟩ ⟨l,yl,lm⟩


/-- Recover all exact changes and returned representatives before
    using a common reading or the law of intersection readings. -/
theorem sample_return (ee : Q e e) (xi : Q x i) (miss : ¬ Q x x)
    (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    ∀ a v j, Q a j → KeepsShared Q a v → ExactChange Q a v := by
  have sym := sample_symmetric read
  have p := sample_normal read gap xi miss
  have comm : hs_pair_order Q := (sample_order sym p ee).mpr check
  refine ⟨?_,fun _ _ _ aj => exact_upgrade sym p comm aj⟩
  intro k t y kt
  obtain ⟨v,kv,same,_⟩ := read k t y kt
  exact ⟨v,exact_restore sym p comm kt kv same⟩


/-- All three tests are necessary. In the disjoint case ask
    for the first step alone and forget the exact column. -/
theorem sample_needed (ee : Q e e) (cells : ∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) :
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) := by
  obtain ⟨r,comm,project⟩ := (exact_cells ee).mp cells
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  refine ⟨?_,?_,(sample_order sym p ee).mp comm⟩
  · intro k t x kt
    obtain ⟨v,kv,same⟩ := project k x
    exact ⟨v,kv,same,fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩
  intro k y t s kt ys off
  obtain ⟨a,h,ya,_⟩ := echo_path sym p kt (.inr off) ys
  exact ⟨a,ya,h⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSampleInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- No use of the solution, frame or motion in the reconstruction
    of the old returned readings. -/
theorem sample_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,⟨x,i,xi,miss⟩,read,gap,check,eq,law⟩ := h
  exact ⟨ee,⟨x,i,xi,miss⟩,(sample_return ee xi miss read gap check).1,eq,law⟩


/-- Construct the step, the perpendicular output and preservation
    of directional agreement at the same marks. -/
theorem sample_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  live_inputs (sample_supply h)


/-- Recover the tests directly from the earlier characterization. -/
theorem sample_back (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,miss,cells,eq,law⟩ := live_needed s
  obtain ⟨read,gap,check⟩ := sample_needed ee cells
  exact ⟨ee,miss,read,gap,check,eq,law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReportDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Disjoint comparison already identifies the live directions.
    Neither representation nor normalization occurs here. -/
theorem report_direction (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k)
    (kt : Q k t) (ks : Contact.A Q k s) (si : Q s i) (j : X) :
    Contact.A Q k j ↔ Contact.A Q s j := by
  rcases ks with same|off
  · exact ⟨fun kj => local_incidence (frame_direction.mpr
        (am_along (frame_direction.mp (local_incidence kj)) (am_rev same))),
      fun sj => local_incidence (frame_direction.mpr
        (am_along (frame_direction.mp (local_incidence sj)) same))⟩
  obtain ⟨a,sa,ak,_⟩ := sample_twice sym gap kt si off
  have h := (sa.1 j).trans (ak.1 j)
  exact ⟨fun kj => local_incidence (h.mpr (local_incidence kj)),
    fun sj => local_incidence (h.mp (local_incidence sj))⟩


/-- Once two rows meet at a test, that test decides their entire
    reading along its direction. -/
theorem report_agree (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (kt : Q k t) (ks : Contact.A Q k s)
    (xs : Q x s) (vs : Q v s) : Contact.Agree Q k x v := by
  have h := (frame_directional sym).mpr (rb_shift_meet sym xs vs)
  exact fun i ki => h i ((report_direction sym gap kt ks (sym _ _ xs) i).mp ki)


/-- The previous reporting rule already implies point recognition.
    No gap or unit assumption is needed in this direction. -/
theorem report_recognize (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have blank (j : X) (kj : Q k j) : False := by
    obtain ⟨v,kv,hit⟩ := sample_target read kj
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨j,kj,_⟩ => blank j kj))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReportSilent
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If the direction has a contact with x, it suffices to
    find one internal contact of that test to report x. -/
theorem report_hit (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (kt : Q k t)
    (ks : Contact.A Q k s) (xs : Q x s) (sv : Contact.A Q s v) (hit : Q s v) :
    Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) := by
  have same := report_agree sym gap kt ks xs (sym _ _ hit)
  exact ⟨(report_direction sym gap kt ks (sym _ _ xs) v).mpr sv,same,
    fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩


/-- Under point recognition, a direction silent on itself is blank.
    No reciprocity or path assumption is needed. -/
theorem report_silent (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (zero : ∀ t, ¬ Q o t) (none : ∀ i, Contact.A Q k i → ¬ Q k i) :
    ∀ t, ¬ Q k t := by
  have eq : Contact.Agree Q k o k :=
    fun i ki => ⟨fun h => (zero i h).elim,fun h => (none i ki h).elim⟩
  have ok := (point k o).mpr ⟨.inr (fun ⟨i,_,oi⟩ => zero i oi),eq⟩
  exact fun t kt => zero t ((ok t).mpr kt)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReportResolve
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Point return being fixed supplies the self-test on each live
    direction. A silent answer supplies the very blank needed to
    interpret fixedness, so no blank is named in advance. -/
theorem report_internal (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (kt : Q k t) :
    ∃ v, Contact.A Q k v ∧ Q k v := by
  rcases resolve k k with hit|⟨o,z,same⟩
  · exact hit
  exact (report_silent ((step_fixed z).mp fixed) z
    (fun i ki h => z i ((same i ki).mp h)) t kt).elim


/-- No unit, nonconstant diagonal or common reading is needed to
    recover a representative from a positive test or a blank. -/
theorem report_build (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k) := by
  intro k t x kt
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,zero,same⟩
  · obtain ⟨v,sv,hit⟩ := report_internal fixed resolve (sym _ _ xs)
    exact ⟨v,report_hit sym gap kt ks xs sv hit⟩
  exact ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),same,
    fun kx => (same k (.inl am_refl)).mp (sym _ _ kx)⟩


/-- Recognition and fixedness coincide without assuming a blank
    when each reading resolves to a hit or an actual blank row. -/
theorem report_fixed (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) := by
  refine ⟨?_,cancel_fixed⟩
  intro fixed k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨row|off,same⟩
  · exact row
  have z (j : X) (kj : Q k j) : False := by
    obtain ⟨v,kv,hit⟩ := report_internal fixed resolve kj
    exact off ⟨v,hit,(same v kv).mpr hit⟩
  exact fun i => same i (.inr (fun ⟨t,kt,_⟩ => z t kt))


/-- The converse needs no common reading and no composition law.
    Point comparisons alone give a decision between hit and blank. -/
theorem report_resolve (read : ∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k))
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (xi : Q x i) (miss : ¬ Q x x) :
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o := by
  have sym := sample_symmetric read
  have p := sample_normal read gap xi miss
  intro k y
  rcases echo_cases sym p xi k with zero|⟨b,kb⟩
  · rcases echo_cases sym p xi y with blank|⟨a,ya⟩
    · exact .inr ⟨y,blank,fun _ _ => Iff.rfl⟩
    exact .inl ⟨a,.inr (fun ⟨t,kt,_⟩ => zero t kt),ya⟩
  obtain ⟨v,kv,yv,_⟩ := read k b y kb
  rcases echo_cases sym p xi v with z|⟨j,vj⟩
  · exact .inr ⟨v,z,yv⟩
  obtain ⟨t,vt,dir,_⟩ := normalize_target sym p vj
  have kt := (dir k).mp kv
  exact .inl ⟨t,kt,(yv t kt).mpr vt⟩


/-- The original reporting requirement is equivalent to the boxed
    point law in this context. The comparison tests are explicit. -/
theorem report_iff (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) :
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ↔
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :=
  ⟨report_recognize,fun h => report_build sym gap (cancel_fixed h) resolve⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReportBoundary
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The only information about a silent reading required by the
    local test is that the state contains an actual blank. -/
theorem report_null (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (xi : Q x i) (miss : ¬ Q x x) :
    ∃ o, ∀ t, ¬ Q o t := by
  obtain ⟨y,xy,hit⟩ := report_internal (cancel_fixed point) resolve xi
  rcases xy with row|off
  · exact (miss ((row x).mp (sym _ _ hit))).elim
  obtain ⟨k,_,_,same⟩ := eq x y
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,z,_⟩
  · exact (off ⟨s,xs,(same s ks).mp xs⟩).elim
  exact ⟨o,z⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReportInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Supply the whole reading at every live direction before
    any motion is built. -/
theorem report_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,miss,sym,point,resolve,gap,check,eq,law⟩ := h
  exact ⟨ee,miss,(report_iff sym gap resolve).mpr point,gap,check,eq,law⟩


/-- All three motion properties follow on the same marks. -/
theorem report_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  sample_inputs (report_supply h)


/-- The solution recovers the conditions, including the actual
    blank answer in the case of silence. -/
theorem report_back (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,⟨x,i,xi,miss⟩,read,gap,check,eq,law⟩ := sample_back s
  exact ⟨ee,⟨x,i,xi,miss⟩,sample_symmetric read,report_recognize read,
    report_resolve read gap xi miss,gap,check,eq,law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachTransport
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Transport a positive test between points already known to have
    identical directions. The only two path outputs used are at
    the seed itself and its endpoint. -/
theorem reach_up (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s) :
    ∃ r, (∀ i, Contact.A Q i t → Contact.A Q i r) ∧ Q y r := by
  rcases (same x).mp (.inl am_refl) with row|off
  · exact ⟨t,fun _ a => a,(row t).mpr xt⟩
  obtain ⟨a,xa,keep⟩ := gap y x s t ys xt (fun ⟨j,yj,xj⟩ => off ⟨j,xj,yj⟩)
  have dir (i : X) := (xa.1 i).symm.trans (same i)
  have ay : ContactPath Q a y a y := by
    rcases xa.2 with ⟨zero,_⟩|⟨z,b,⟨_,u,v,au,_,uv,yv,_⟩,_⟩
    · exact (zero t xt).elim
    have one : SharedContact Q a y a y :=
      ⟨(dir a).mp (.inl am_refl),u,v,au,au,uv,yv,yv⟩
    exact ⟨dir,.inr ⟨a,y,one,one⟩⟩
  obtain ⟨j,tj,aj,_⟩ := keep x x t a a xt xt xa xa
  obtain ⟨r,jr,yr,_⟩ := keep a a j y y aj aj ay ay
  exact ⟨r,fun i it => jr i (tj i it),yr⟩


/-- The return in the other order makes inclusion exact. Both
    tests at the original point agree because they meet there. -/
theorem reach_back (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s) :
    ∃ r, (∀ i, Contact.A Q i t ↔ Contact.A Q i r) ∧ Q y r := by
  obtain ⟨r,tr,yr⟩ := reach_up gap same xt ys
  obtain ⟨v,rv,xv⟩ := reach_up gap (fun i => (same i).symm) yr xt
  have tv := ge_touch (frame_direction.mp (rv t (tr t (.inl am_refl))))
    (sym _ _ xt) (sym _ _ xv)
  exact ⟨r,fun i => ⟨tr i,fun ir =>
    frame_direction.mpr (am_along (frame_direction.mp (rv i ir)) (am_rev tv))⟩,yr⟩


theorem reach_tests (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) : ∀ i, Contact.A Q i t ↔ Contact.A Q i s := by
  obtain ⟨r,tr,yr⟩ := reach_back sym gap same xt ys
  have rs := ge_touch (frame_direction.mp ((tr s).mp (local_incidence ts)))
    (sym _ _ ys) (sym _ _ yr)
  intro i
  exact (tr i).trans ⟨fun ir => frame_direction.mpr
    (am_along (frame_direction.mp ir) (am_rev rs)),fun is' => frame_direction.mpr
    (am_along (frame_direction.mp is') rs)⟩


/-- Read a shared comparison backwards through both of its tests. -/
theorem reach_reverse (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y)
    (share : SharedContact Q e f x y) (ef : Contact.A Q e f) :
    ∀ i, Contact.A Q i e ↔ Contact.A Q i f := by
  obtain ⟨_,t,s,et,xt,ts,fs,ys⟩ := share
  exact reach_tests sym gap (reach_tests sym gap same xt ys ts) (sym _ _ et) (sym _ _ fs) ef


/-- A single specified output across disjoint live rows suffices.
    No second step or coverage on arbitrary inputs is assumed. -/
theorem reach_same (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) (xt : Q x t) (ys : Q y s)
    (xy : Contact.A Q x y) : ∀ i, Contact.A Q i x ↔ Contact.A Q i y := by
  rcases xy with row|off
  · exact fun i => ⟨fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) (am_rev row)),fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) row)⟩
  obtain ⟨a,ya,_⟩ := gap x y t s xt ys off
  have ax := local_incidence ((ya.1 x).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := reach_reverse sym gap ya.1 r l.1
  have endpt := reach_reverse sym gap bc l ax
  exact fun i => ((ya.1 i).trans (endpt i)).symm


theorem reach_flat (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy i
  have p := reach_same sym gap xt ys xy i
  exact ⟨fun a => local_incidence (p.mp (local_incidence a)),
    fun a => local_incidence (p.mpr (local_incidence a))⟩


theorem reach_transfer (sym : ∀ x y, Q x y → Q y x)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  obtain ⟨r,tr,yr⟩ := reach_up gap (reach_same sym gap xt ys xy) xt ys
  exact ⟨r,tr t (.inl am_refl),yr⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Resolving one direction decides the individual contact. -/
theorem reach_contact (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (k x : X) : Q x k ∨ ¬ Q x k := by
  rcases resolve k x with ⟨i,h,xi⟩|⟨o,z,p⟩
  · rcases h with row|off
    · exact .inl ((rw_column sym row).mp xi)
    exact .inr (fun xk => off ⟨x,sym _ _ xk,sym _ _ xi⟩)
  exact .inr (fun xk => z k ((p k (.inl am_refl)).mp xk))


theorem reach_stable (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (nn : ¬ ¬ Contact.Row Q x y) :
    Contact.Row Q x y := by
  have go {a b : X} (h : ¬ ¬ Contact.Row Q a b) (i : X) (ai : Q a i) : Q b i := by
    rcases reach_contact sym resolve i b with bi|miss
    · exact bi
    exact (h (fun row => miss ((row i).mp ai))).elim
  exact fun i => ⟨go nn i,go (fun no => nn (fun row => no (am_rev row))) i⟩


theorem reach_cases (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) : ∀ x, Origin Q x ∨ ∃ t, Q x t := by
  intro x
  rcases resolve x x with ⟨i,_,xi⟩|⟨o,z,h⟩
  · exact .inr ⟨i,xi⟩
  exact .inl (report_silent point z (fun i xi a => z i ((h i xi).mp a)))


theorem reach_read (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (ks : Q k s) (kt : Contact.A Q k t) (xt : Q x t) (yt : Q y t) :
    Contact.Agree Q k x y := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym xt yt)
  exact fun i ki => same i ((flat _ _ _ _ ks (sym _ _ xt) kt i).mp ki)


/-- Reproduce a reading along any direction meeting its reference.
    This uses only the contact transfer between live rows. -/
theorem reach_project (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ki : Q k i) (x : X) :
    ∃ a, Contact.A Q i a ∧ Contact.Agree Q k x a := by
  rcases resolve k x with ⟨t,kt,xt⟩|⟨o,z,h⟩
  · obtain ⟨a,ia,ta⟩ := reg _ _ _ _ ki (sym _ _ xt) kt
    exact ⟨a,ia,reach_read sym flat ki kt xt (sym _ _ ta)⟩
  exact ⟨o,.inr (fun ⟨j,_,oj⟩ => z j oj),h⟩


theorem reach_self (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (ks : Q k s) (x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨v,kv,hit⟩ := target _ _ ks
  obtain ⟨a,va,xa⟩ := reach_project sym flat reg resolve hit x
  exact ⟨a,(flat _ _ _ _ ks (sym _ _ hit) kv a).mpr va,xa⟩


theorem reach_quiet (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (et : Q e t)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) : ¬ Q a b := by
  intro ab
  obtain ⟨i,bi,ei⟩ := reg _ _ _ _ ab et (local_incidence ea)
  have fi := local_incidence ((flat _ _ _ _ (sym _ _ ab) (sym _ _ ei) bi f).mp
    (local_incidence fb))
  exact fe i fi ei


theorem reach_off (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (et : Q e t)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (as' : Q a s) (bu : Q b u) : ¬ Contact.A Q a b := by
  intro ab
  obtain ⟨v,av,hit⟩ := target _ _ as'
  have af := (flat _ _ _ _ as' bu ab f).mpr (local_incidence fb)
  have fv := (flat _ _ _ _ as' (sym _ _ hit) av f).mp af
  exact reach_quiet sym flat reg et fe ea (local_incidence fv) hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachPin
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- If a direction has only one live row, so does each direction
    having a contact with it. -/
theorem reach_thin (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) (ab : Q a b) :
    ∀ c l, Contact.A Q b c → Q c l → Contact.Row Q c b := by
  intro c l bc cl
  obtain ⟨u,au,cu⟩ := reg _ _ _ _ (sym _ _ ab) cl bc
  have ua := thin _ _ au (sym _ _ cu)
  have ca := (rw_column sym ua).mp cu
  exact am_rev (ge_touch (frame_direction.mp bc) (sym _ _ ab) ca)


/-- One live point missing its diagonal excludes any such direction.
    A putative singleton would propagate across a common hit. If
    there were no hit the two directions would already coincide. -/
theorem reach_rich (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) : False := by
  obtain ⟨x,j,xj,no⟩ := bad
  obtain ⟨v,xv,hit⟩ := target _ _ xj
  have nope (only : ∀ b l, Contact.A Q x b → Q b l → Contact.Row Q b x) : False :=
    no ((only v x xv (sym _ _ hit) x).mp (sym _ _ hit))
  have ax : Contact.A Q a x := by
    right
    rintro ⟨t,at',xt⟩
    exact nope (reach_thin sym reg (reach_thin sym reg thin at') (sym _ _ xt))
  have xa := thin _ _ ax xj
  exact nope (fun b l xb bl => am_trans (thin b l
    (local_incidence (frame_direction.mpr (am_along (frame_direction.mp (local_incidence xb)) xa))) bl)
    (am_rev xa))


/-- A live row containing all contacts of a self-contacting mark
    must agree with the mark on the whole table. -/
theorem reach_pin (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ee : Q e e)
    (xe : Q x e) (keep : ∀ k, Q k e → Q k x) : Contact.Row Q x e := by
  apply reach_stable sym resolve
  intro no
  apply reach_rich (a:=x) sym reg target bad
  intro b j xb bj
  rcases xb with same|off
  · exact same
  have eb : Contact.A Q e b := .inr (fun ⟨t,et,bt⟩ =>
    off ⟨t,sym _ _ (keep t (sym _ _ et)),bt⟩)
  have ex := (flat _ _ _ _ ee bj eb x).mpr (local_incidence (.inr off))
  exact (no (am_rev (ge_touch (frame_direction.mp ex) ee xe))).elim


theorem reach_unique (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (zero : Origin Q o) (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (rule : ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (a u v : X) (au : CrossReading Q e f d e a u)
    (av : CrossReading Q e f d e a v) : Contact.Row Q u v := by
  have ea := au.2.1
  have blank (k : X) : Contact.A Q k o := .inr (fun ⟨i,_,oi⟩ => zero i oi)
  have ao : CrossReading Q e f e a o a :=
    ⟨ea,blank e,ea,o,a,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun t ft => ⟨fun hit => (reach_quiet sym flat reg ee fe ea ft hit).elim,fun hit => (zero t hit).elim⟩,
      fun _ _ => Iff.rfl⟩
  obtain ⟨eu,_,ev,_,_,_,_,xu,_,xv⟩ := (rule e a o a u v ee ao au).mpr av
  have go {p q j : X} (ep : Contact.A Q e p) (eq' : Contact.A Q e q)
      (same : Contact.Agree Q e p q) (pj : Q p j) : Contact.Row Q p q := by
    obtain ⟨i,pi',hit⟩ := target _ _ pj
    have line := flat _ _ _ _ ee pj ep
    exact ge_touch (frame_direction.mp ((line q).mp eq')) hit ((same i ((line i).mpr pi')).mp hit)
  have same : Contact.Agree Q e u v := fun t et => (xu t et).symm.trans (xv t et)
  exact fun j => ⟨fun uj => (go eu ev same uj j).mp uj,
    fun vj => (go ev eu (fun t et => (same t et).symm) vj j).mp vj⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A silent reading at f and a contact with e force the entire
    row of e. Use both orders only at the blank input. -/
theorem reach_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply reach_pin sym flat reg target bad resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  obtain ⟨v,ev,xv⟩ := reach_project sym flat reg resolve ke x
  have read : CrossReading Q e f k e o v :=
    ⟨.inl am_refl,blank e,ev,o,x,blank f,fun _ _ => Iff.rfl,
      reach_read sym flat ee (.inl am_refl) xe ee,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,xv⟩
  have ve : Contact.Row Q v e := by
    apply reach_stable sym resolve
    intro no
    apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
    right
    rintro ⟨d,ed,fd⟩
    have rule := law f d quiet (sym _ _ ed) (sym _ _ fd)
    have empty : CrossReading Q e f k o o o :=
      ⟨blank e,blank e,blank e,o,o,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have one : CrossReading Q e f d e o e := corner_one zero fe
    exact no (reach_unique sym flat reg target zero ee fe rule o v e
      ((rule k o o o e v ke empty one).mp read) one)
  exact sym _ _ ((xv k (.inl am_refl)).mpr ((ve k).mpr (sym _ _ ke)))


/-- In a direction silent on the first unit, the points having
    no contact with that direction either miss the first direction
    entirely or belong to it. -/
theorem reach_axis (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (silent : ∀ b, Contact.A Q f b → ¬ Q x b)
    (ea : Contact.A Q e a) (xa : Q x a) : Contact.A Q e x := by
  obtain ⟨y,xy,ey⟩ := reg _ _ _ _ (sym _ _ xa) ee (local_incidence ea)
  have ye := sym _ _ ey
  have row := reach_fix sym flat reg target bad resolve zero ee law quiet fs ye
    (fun _ fb => reach_quiet sym flat reg xa silent xy fb)
  exact local_incidence (frame_direction.mpr (am_along (frame_direction.mp xy) row))


/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem reach_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := reach_fix sym flat reg target bad resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachSilence
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A live point cannot be silent at both e and a live f silent
    there. A hypothetical common hit with e would realize the
    reading (blank, blank, unit). Composing at the inverse makes
    blank and unit the same row. Both auxiliary hits enter only
    inside a proof of False. -/
theorem reach_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := reach_inverse sym flat reg target bad resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  have id : CrossReading Q e f k n o n :=
    ⟨inv.2.1,blank e,inv.2.1,o,n,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun i fi => ⟨fun ni => (reach_quiet sym flat reg ee fe inv.2.1 fi ni).elim,
        fun oi => (zero i oi).elim⟩,fun _ _ => Iff.rfl⟩
  have flip : CrossReading Q e f k o o e :=
    ⟨blank e,blank e,.inl am_refl,o,x,blank f,fun _ _ => Iff.rfl,
      fun i ei => ⟨fun xi => (miss i ei xi).elim,fun oi => (zero i oi).elim⟩,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,
      reach_read sym flat ke (.inl am_refl) xk ek⟩
  have oe := reach_unique sym flat reg target zero ee fe rule n o e inv
    ((rule k n o n o e ke id inv).mp flip)
  exact zero e ((oe e).mpr ee)


/-- The live points silent at a live silent reference f are
    exactly those on the marked direction. -/
theorem reach_polar (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t) :
    Contact.A Q e x ↔ ∀ b, Contact.A Q f b → ¬ Q x b := by
  constructor
  · exact fun ex b fb xb => reach_quiet sym flat reg fs quiet fb ex (sym _ _ xb)
  intro silent
  rcases resolve e x with ⟨a,ea,xa⟩|⟨u,z,xu⟩
  · exact reach_axis sym flat reg target bad resolve zero ee law quiet fs silent ea xa
  exact (reach_double sym flat reg target bad resolve zero ee law eq quiet fs xt silent
    (fun b eb xb => z b ((xu b eb).mp xb))).elim


/-- Resolve a common reading with any live point on the marked
    direction. Silence forces both points onto that direction. -/
theorem reach_fork (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) (ea : Contact.A Q e a) (ai : Q a i) (xt : Q x t) :
    (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x := by
  obtain ⟨f,s,fs,same⟩ := eq a x
  rcases resolve f a with ⟨b,fb,ab⟩|⟨u,z,au⟩
  · exact .inl ⟨b,ab,(same b fb).mp ab⟩
  have quiet (b : X) (fb : Contact.A Q f b) (ab : Q a b) := z b ((au b fb).mp ab)
  have miss (b : X) (eb : Contact.A Q e b) (hit : Q f b) :=
    reach_quiet sym flat reg ai quiet ((flat _ _ _ _ ee ai ea b).mp eb)
      (.inl am_refl) (sym _ _ hit)
  exact .inr ((reach_polar sym flat reg target bad resolve zero ee law eq miss fs xt).mpr
    (fun b fb xb => quiet b fb ((same b fb).mpr xb)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachBridge
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A reference silent at the unit serves as a common middle
    point for any two live members of the unit direction. -/
theorem reach_side (fork : ∀ a i x t, Contact.A Q e a → Q a i → Q x t →
      (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x) (fs : Q f s) (away : ¬ Contact.A Q e f)
    (ai : Q a i) (xt : Q x t) (ea : Contact.A Q e a) :
    ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
  rcases fork _ _ _ _ ea ai xt with ⟨j,aj,xj⟩|ex
  · exact ⟨a,j,j,aj,aj,aj,xj⟩
  obtain ⟨j,aj,fj⟩ := (fork _ _ _ _ ea ai fs).resolve_right away
  obtain ⟨l,xl,fl⟩ := (fork _ _ _ _ ex xt fs).resolve_right away
  exact ⟨f,j,l,aj,fj,fl,xl⟩


/-- Every two live rows are connected through at most two
    shared contacts. No global path has yet been constructed. -/
theorem reach_bridge (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
  have fork : ∀ a i x t, Contact.A Q e a → Q a i → Q x t →
      (∃ j, Q a j ∧ Q x j) ∨ Contact.A Q e x :=
    fun _ _ _ _ => reach_fork sym flat reg target bad resolve zero ee law eq
  obtain ⟨f,s,fs,same⟩ := eq e o
  have miss (b : X) (fb : Contact.A Q f b) (eb : Q e b) := zero b ((same b fb).mp eb)
  have away := reach_off sym flat reg target ee miss (.inl am_refl) (.inl am_refl) ee fs
  intro a i x t ai xt
  rcases fork _ _ _ _ (.inl am_refl) ee ai with ⟨j,ej,aj⟩|ea
  · rcases fork _ _ _ _ (.inl am_refl) ee xt with ⟨l,el,xl⟩|ex
    · exact ⟨e,j,l,aj,ej,el,xl⟩
    obtain ⟨z,l,r,xl,zl,zr,ar'⟩ := reach_side fork fs away xt ai ex
    exact ⟨z,r,l,ar',zr,zl,xl⟩
  exact reach_side fork fs away ai xt ea


/-- Move a single shared contact and its incident row by applying
    test transport to the two ends in order. -/
theorem reach_extend (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (ab : Contact.A Q a b)
    (bj : Q b j) (ai : Q a i) (xi : Q x i) :
    ∃ u s, SharedContact Q a b x u ∧ Q u s := by
  obtain ⟨s,is',bs⟩ := reg _ _ _ _ ai bj ab
  obtain ⟨u,xu,su⟩ := reg _ _ _ _ (sym _ _ xi) (sym _ _ bs) is'
  exact ⟨u,s,⟨xu,i,s,ai,xi,is',bs,sym _ _ su⟩,sym _ _ su⟩


/-- At every pair of live parameters on one direction, the point
    formula has an output for every input, including blanks. -/
theorem reach_total (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l) (ab : Contact.A Q a b)
    (ai : Q a i) (bj : Q b j) (x : X) :
    ∃ u, ContactPath Q a b x u := by
  rcases cases x with blank|⟨t,xt⟩
  · exact ⟨x,fun _ => Iff.rfl,.inl ⟨blank,blank⟩⟩
  obtain ⟨z,r,l,ar',zr,zl,xl⟩ := span _ _ _ _ ai xt
  obtain ⟨c,d,one,cd⟩ := reach_extend sym reg ab bj ar' zr
  obtain ⟨u,s,two,us⟩ := reach_extend sym reg one.1 cd zl xl
  have line := flat _ _ _ _ xt us two.1
  exact ⟨u,fun k => ⟨fun kx => local_incidence ((line k).mp (local_incidence kx)),
    fun ku => local_incidence ((line k).mpr (local_incidence ku))⟩,.inr ⟨z,c,one,two⟩⟩


/-- The shortened gap law implies the former coverage law. The
    exchange test at e is not used. -/
theorem reach_gap (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j)
    (bad : ∃ x y, Q x y ∧ ¬ Q x x) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k := by
  have flat := reach_flat sym gap
  have reg := reach_transfer sym gap
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal (cancel_fixed point) resolve
  have span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l := by
    obtain ⟨x,t,xt,no⟩ := bad
    obtain ⟨o,z⟩ := report_null sym point resolve eq xt no
    exact reach_bridge sym flat reg target ⟨x,t,xt,no⟩ resolve z ee law eq
  intro k y t s kt ys off
  obtain ⟨a,ya,keep⟩ := gap k y t s kt ys off
  refine ⟨a,ya,?_,keep⟩
  have ak := local_incidence ((ya.1 k).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨_,_,_,_,_,i,_,_,_,_,ai⟩
  · exact (blank s ys).elim
  exact reach_total sym flat reg (reach_cases point resolve) span ak ai kt

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHReachInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Dropping coverage is a direct weakening. -/
theorem reach_forget (common : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  intro k y t s kt ys off
  obtain ⟨a,ya,h⟩ := common k y t s kt ys off
  exact ⟨a,ya,h.2⟩


/-- The shortened criterion supplies the previous one before any
    use of the solution. -/
theorem reach_supply (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,bad,sym,point,resolve,gap,check,eq,law⟩ := h
  exact ⟨ee,bad,sym,point,resolve,reach_gap sym point resolve gap bad ee law eq,check,eq,law⟩


/-- All three motion conclusions now follow without a totality
    premise for any change of coordinates. -/
theorem reach_inputs (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  report_inputs (reach_supply h)


theorem reach_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨ee,bad,sym,point,resolve,gap,check,eq,law⟩ := report_back s
  exact ⟨ee,bad,sym,point,resolve,reach_forget gap,check,eq,law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSingleTransport
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single occupied test lets us recover membership of a direction
    from its double negation by deciding contact at that test. -/
theorem single_stable (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (sj : Q s j)
    (nn : ¬ ¬ Contact.A Q l s) : Contact.A Q l s := by
  rcases reach_contact sym resolve j l with lj|no
  · left
    apply reach_stable sym resolve
    intro neq
    exact nn (fun a => a.elim neq (fun off => off ⟨j,lj,sj⟩))
  right
  intro together
  exact nn (fun a => a.elim (fun row => no ((row j).mp sj)) (fun off => off together))


/-- With the two direction labels fixed, silence pulls back twice.
    Neither transfer produces a witness by double-negation elimination. -/
theorem single_pull (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (lt : Contact.A Q l t) (mt : Contact.A Q m t) :
    ¬ ¬ ∃ r, Contact.A Q l r ∧ Contact.A Q m r ∧ Q y r := by
  intro none
  rcases (same x).mp (.inl am_refl) with row|off
  · exact none ⟨t,lt,mt,(row t).mpr xt⟩
  obtain ⟨a,xa,keep⟩ := gap y x s t ys xt (fun ⟨j,yj,xj⟩ => off ⟨j,xj,yj⟩)
  have dir (i : X) := (xa.1 i).symm.trans (same i)
  have ay : ContactPath Q a y a y := by
    rcases xa.2 with ⟨zero,_⟩|⟨z,b,⟨_,u,v,au,_,uv,yv,_⟩,_⟩
    · exact (zero t xt).elim
    have one : SharedContact Q a y a y :=
      ⟨(dir a).mp (.inl am_refl),u,v,au,au,uv,yv,yv⟩
    exact ⟨dir,.inr ⟨a,y,one,one⟩⟩
  apply keep x a a l m xa xa _ ⟨t,lt,mt,xt⟩
  rintro ⟨j,lj,mj,aj,_⟩
  apply keep a y y l m ay ay _ ⟨j,lj,mj,aj⟩
  rintro ⟨r,lr,mr,yr,_⟩
  exact none ⟨r,lr,mr,yr⟩


/-- One fixed label is the test at the destination. Any hit on
    that direction must be that test up to row equality. -/
theorem single_test (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) (lt : Contact.A Q l t) : Contact.A Q l s := by
  apply single_stable sym resolve (sym _ _ ys)
  intro miss
  apply single_pull gap same xt ys lt (local_incidence ts)
  rintro ⟨r,lr,sr,yr⟩
  have rs := ge_touch (frame_direction.mp sr) (sym _ _ ys) (sym _ _ yr)
  exact miss (frame_direction.mpr (am_along (frame_direction.mp lr) (am_rev rs)))


theorem single_tests (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y) (xt : Q x t) (ys : Q y s)
    (ts : Contact.A Q t s) : ∀ i, Contact.A Q i t ↔ Contact.A Q i s :=
  fun _ => ⟨single_test sym resolve gap same xt ys ts,
    single_test sym resolve gap (fun i => (same i).symm) ys xt (local_incidence ts)⟩


/-- Read a shared comparison backwards through both of its tests. -/
theorem single_reverse (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (same : ∀ i, Contact.A Q i x ↔ Contact.A Q i y)
    (share : SharedContact Q e f x y) (ef : Contact.A Q e f) :
    ∀ i, Contact.A Q i e ↔ Contact.A Q i f := by
  obtain ⟨_,t,s,et,xt,ts,fs,ys⟩ := share
  exact single_tests sym resolve gap (single_tests sym resolve gap same xt ys ts) (sym _ _ et) (sym _ _ fs) ef


/-- A single specified output across disjoint live rows suffices.
    No second step or coverage on arbitrary inputs is assumed. -/
theorem single_same (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) (xt : Q x t) (ys : Q y s)
    (xy : Contact.A Q x y) : ∀ i, Contact.A Q i x ↔ Contact.A Q i y := by
  rcases xy with row|off
  · exact fun i => ⟨fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) (am_rev row)),fun p => frame_direction.mpr
      (am_along (frame_direction.mp p) row)⟩
  obtain ⟨a,ya,_⟩ := gap x y t s xt ys off
  have ax := local_incidence ((ya.1 x).mp (.inr off))
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := single_reverse sym resolve gap ya.1 r l.1
  have endpt := single_reverse sym resolve gap bc l ax
  exact fun i => ((ya.1 i).trans (endpt i)).symm


theorem single_flat (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy i
  have p := single_same sym resolve gap xt ys xy i
  exact ⟨fun a => local_incidence (p.mp (local_incidence a)),
    fun a => local_incidence (p.mpr (local_incidence a))⟩


/-- Once intersecting directions agree, resolve one actual reading.
    The negative alternative contradicts the pullback of silence. -/
theorem single_transfer (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  rcases resolve t y with hit|⟨o,z,h⟩
  · exact hit
  exfalso
  apply single_pull gap (single_same sym resolve gap xt ys xy) xt ys
    (l:=t) (m:=t) (.inl am_refl) (.inl am_refl)
  rintro ⟨i,ti,_,yi⟩
  exact z i ((h i ti).mp yi)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSingleShared
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A path out of a live row ends at a live row. -/
theorem single_live (xu : ContactPath Q a k x u) (xi : Q x i) : ∃ t, Q u t := by
  rcases xu.2 with ⟨blank,_⟩|⟨_,_,_,_,_,t,_,_,_,_,ut⟩
  · exact (blank i xi).elim
  exact ⟨t,ut⟩


theorem single_path_dir (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (xi : Q x i) (uj : Q u j) (xu : Contact.A Q x u) :
    ∀ l, Contact.A Q l x ↔ Contact.A Q l u :=
  fun l => ⟨fun p => local_incidence ((flat x u i j xi uj xu l).mp (local_incidence p)),
    fun p => local_incidence ((flat x u i j xi uj xu l).mpr (local_incidence p))⟩


/-- When a single live input has two outputs, they give the same
    row. Use the same label twice. -/
theorem single_unique (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (xi : Q x i) (xu : ContactPath Q a k x u) (xv : ContactPath Q a k x v) :
    Contact.Row Q u v := by
  apply reach_stable sym resolve
  intro no
  have uv := (xv.1 u).mp ((xu.1 u).mpr (.inl am_refl))
  apply keep x u v i i xu xv _ ⟨i,.inl am_refl,.inl am_refl,xi⟩
  rintro ⟨j,_,_,uj,vj⟩
  exact no (ge_touch (frame_direction.mp uv) uj vj)


/-- If the first input meets the base, the second is only two
    contacts away. Both given outputs must agree with this route. -/
theorem single_near (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v)
    (ax : ∃ d, Q a d ∧ Q x d) :
    ∃ j, Contact.A Q i j ∧ Q u j ∧ Q v j := by
  obtain ⟨d,ad,xd⟩ := ax
  obtain ⟨b,db,kb⟩ := reg _ _ _ _ ad kt ak
  obtain ⟨r,ar',br⟩ := reg _ _ _ _ (sym _ _ xd) (sym _ _ kb) db
  have rb := sym _ _ br
  have one : SharedContact Q a k x r := ⟨ar',d,b,ad,xd,db,kb,rb⟩
  have xr : ContactPath Q a k x r :=
    ⟨single_path_dir flat xi rb ar',.inr ⟨a,k,⟨ak,d,b,ad,ad,db,kb,kb⟩,one⟩⟩
  have ru := single_unique sym resolve keep xi xr xu
  obtain ⟨j,ij,rj⟩ := reg _ _ _ _ xi rb ar'
  obtain ⟨w,zw,jw⟩ := reg _ _ _ _ (sym _ _ zi) (sym _ _ rj) ij
  have wj := sym _ _ jw
  have path : ContactPath Q a k z w :=
    ⟨single_path_dir flat zi wj zw,.inr ⟨x,r,one,zw,i,j,xi,zi,ij,rj,wj⟩⟩
  have wv := single_unique sym resolve keep zi path zv
  exact ⟨j,ij,(ru j).mp rj,(wv j).mp wj⟩


/-- The two long routes can only arise for equal input rows.
    This eliminates failure of a common test without deciding
    whether the base has a common contact with either point. -/
theorem single_far (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v) :
    ¬ ¬ ∃ j, Contact.A Q i j ∧ Q u j ∧ Q v j := by
  intro no
  have ax : Contact.A Q a x :=
    .inr (fun p => no (single_near sym resolve flat reg keep ak kt xi zi xu zv p))
  have az : Contact.A Q a z := by
    right
    intro p
    obtain ⟨j,ij,vj,uj⟩ := single_near sym resolve flat reg keep ak kt zi xi zv xu p
    exact no ⟨j,ij,uj,vj⟩
  have live : ∃ s, Q a s := by
    rcases xu.2 with ⟨blank,_⟩|⟨_,_,⟨_,s,_,hit,_⟩,_⟩
    · exact (blank i xi).elim
    exact ⟨s,hit⟩
  obtain ⟨s,as'⟩ := live
  have xz := (flat _ _ _ _ as' xi ax z).mp az
  have row := ge_touch (frame_direction.mp xz) xi zi
  have xv : ContactPath Q a k x v := by
    refine ⟨fun l => (single_path_dir flat xi zi xz l).trans (zv.1 l),?_⟩
    rcases zv.2 with ⟨blank,_⟩|⟨c,d,one,_,p,q,cp,zp,pq,dq,vq⟩
    · exact (blank i zi).elim
    exact .inr ⟨c,d,one,(zv.1 x).mp xz,p,q,cp,(row p).mpr zp,pq,dq,vq⟩
  apply keep x u v i i xu xv _ ⟨i,.inl am_refl,.inl am_refl,xi⟩
  rintro ⟨j,ij,_,uj,vj⟩
  exact no ⟨j,ij,uj,vj⟩


/-- Construct the test at u first. Any joint witness coincides
    with it. Decidability of a single contact finishes the proof. -/
theorem single_shared (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (keep : ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i)
    (ak : Contact.A Q a k) (kt : Q k t) (xi : Q x i) (zi : Q z i)
    (xu : ContactPath Q a k x u) (zv : ContactPath Q a k z v) :
    ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  obtain ⟨m,um⟩ := single_live xu xi
  obtain ⟨j,ij,uj⟩ := reg _ _ _ _ xi um ((xu.1 x).mp (.inl am_refl))
  have rel := single_path_dir flat (sym _ _ xi) (sym _ _ uj) ij
  refine ⟨j,fun l => (rel l).mp,uj,?_⟩
  rcases reach_contact sym resolve j v with vj|no
  · exact vj
  exfalso
  apply single_far sym resolve flat reg keep ak kt xi zi xu zv
  rintro ⟨p,ip,up,vp⟩
  have jp := (flat _ _ _ _ (sym _ _ xi) (sym _ _ uj) ij p).mp ip
  have row := ge_touch (frame_direction.mp jp) (sym _ _ uj) (sym _ _ up)
  exact no ((rw_column sym row).mpr vp)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSingleUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Evaluating the exchange test on identity paths already forces
    contact at the mark. This works even if the mark was blank. -/
theorem single_unit (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) : Q e e := by
  have p : ContactPath Q e e e e := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    rcases reach_cases point resolve e with z|⟨t,et⟩
    · exact .inl ⟨z,z⟩
    have id : SharedContact Q e e e e := ⟨.inl am_refl,t,t,et,et,.inl am_refl,et,et⟩
    exact .inr ⟨e,e,id,id⟩
  exact check e e e e e e p p p p p p


/-- A common reading of two disjoint live rows can only be blank. -/
theorem single_blank (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∃ o, Origin Q o := by
  obtain ⟨x,y,_,_,_,_,off⟩ := split
  obtain ⟨k,_,_,same⟩ := eq x y
  rcases resolve k x with ⟨s,ks,xs⟩|⟨o,z,_⟩
  · exact (off ⟨s,xs,(same s ks).mp xs⟩).elim
  exact ⟨o,z⟩


/-- A single pair of disjoint live rows excludes a singleton
    direction anywhere in the table, by contact transfer. -/
theorem single_rich (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (thin : ∀ b j, Contact.A Q a b → Q b j → Contact.Row Q b a) : False := by
  obtain ⟨x,v,j,l,xj,vl,off⟩ := split
  have nope (only : ∀ b n, Contact.A Q x b → Q b n → Contact.Row Q b x) : False :=
    off ⟨j,xj,(only v l (.inr off) vl j).mpr xj⟩
  have ax : Contact.A Q a x := by
    right
    rintro ⟨t,at',xt⟩
    exact nope (reach_thin sym reg (reach_thin sym reg thin at') (sym _ _ xt))
  have xa := thin _ _ ax xj
  exact nope (fun b l xb bl => am_trans (thin b l
    (local_incidence (frame_direction.mpr (am_along (frame_direction.mp (local_incidence xb)) xa))) bl)
    (am_rev xa))


/-- A strict row extension of the unit would give a singleton direction. -/
theorem single_pin (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ee : Q e e)
    (xe : Q x e) (keep : ∀ k, Q k e → Q k x) : Contact.Row Q x e := by
  apply reach_stable sym resolve
  intro no
  apply single_rich (a:=x) sym reg split
  intro b j xb bj
  rcases xb with same|off
  · exact same
  have eb : Contact.A Q e b := .inr (fun ⟨t,et,bt⟩ =>
    off ⟨t,sym _ _ (keep t (sym _ _ et)),bt⟩)
  have ex := (flat _ _ _ _ ee bj eb x).mpr (local_incidence (.inr off))
  exact (no (am_rev (ge_touch (frame_direction.mp ex) ee xe))).elim


/-- A silent reading at f and a contact with e force the entire
    row of e. Use both orders only at the blank input. -/
theorem single_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply single_pin sym flat reg split resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  obtain ⟨v,ev,xv⟩ := reach_project sym flat reg resolve ke x
  have read : CrossReading Q e f k e o v :=
    ⟨.inl am_refl,blank e,ev,o,x,blank f,fun _ _ => Iff.rfl,
      reach_read sym flat ee (.inl am_refl) xe ee,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,xv⟩
  have ve : Contact.Row Q v e := by
    apply reach_stable sym resolve
    intro no
    apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
    right
    rintro ⟨d,ed,fd⟩
    have rule := law f d quiet (sym _ _ ed) (sym _ _ fd)
    have empty : CrossReading Q e f k o o o :=
      ⟨blank e,blank e,blank e,o,o,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
        fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    have one : CrossReading Q e f d e o e := corner_one zero fe
    exact no (reach_unique sym flat reg target zero ee fe rule o v e
      ((rule k o o o e v ke empty one).mp read) one)
  exact sym _ _ ((xv k (.inl am_refl)).mpr ((ve k).mpr (sym _ _ ke)))


/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem single_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := single_fix sym flat reg target split resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSingleDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A live point cannot be silent at both e and a live f silent
    there. A hypothetical common hit with e would realize the
    reading (blank, blank, unit). Composing at the inverse makes
    blank and unit the same row. Both auxiliary hits enter only
    inside a proof of False. -/
theorem single_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := single_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have blank (i : X) : Contact.A Q i o := .inr (fun ⟨j,_,oj⟩ => zero j oj)
  have id : CrossReading Q e f k n o n :=
    ⟨inv.2.1,blank e,inv.2.1,o,n,blank f,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,
      fun i fi => ⟨fun ni => (reach_quiet sym flat reg ee fe inv.2.1 fi ni).elim,
        fun oi => (zero i oi).elim⟩,fun _ _ => Iff.rfl⟩
  have flip : CrossReading Q e f k o o e :=
    ⟨blank e,blank e,.inl am_refl,o,x,blank f,fun _ _ => Iff.rfl,
      fun i ei => ⟨fun xi => (miss i ei xi).elim,fun oi => (zero i oi).elim⟩,
      fun i fi => ⟨fun xi => (silent i fi xi).elim,fun oi => (zero i oi).elim⟩,
      reach_read sym flat ke (.inl am_refl) xk ek⟩
  have oe := reach_unique sym flat reg target zero ee fe rule n o e inv
    ((rule k n o n o e ke id inv).mp flip)
  exact zero e ((oe e).mpr ee)


/-- If a perpendicular reference contacts itself, no joint contact
    d of the two units can contact itself. Otherwise the unit is
    fixed by adding itself. Composition at its inverse would give
    two distinct outputs at the blank. -/
theorem single_corner (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (ff : Q f f)
    (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg ff quiet fb (.inl am_refl) (sym _ _ eb)
  have rule := law f d quiet de df
  have fixed : CrossReading Q e f d e e e :=
    ⟨.inl am_refl,.inl am_refl,.inl am_refl,f,d,.inl am_refl,
      reach_read sym flat de (.inl am_refl) (sym _ _ df) (sym _ _ de),
      reach_read sym flat ee (.inl am_refl) de ee,
      reach_read sym flat ff (.inl am_refl) df ff,
      reach_read sym flat de (.inl am_refl) dd (sym _ _ de)⟩
  obtain ⟨n,inv⟩ := single_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have collapse := (rule d e n o e o de inv fixed).mp inv
  have oe := reach_unique sym flat reg target zero ee fe rule o o e collapse (corner_one zero fe)
  exact zero e ((oe e).mpr ee)


/-- Produce an actual live point missing its own contact.
    A common reading supplies a joint point or a forbidden double
    silence. No finite search or classical choice is needed. -/
theorem single_missing (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) :
    ∃ x y, Q x y ∧ ¬ Q x x := by
  obtain ⟨f,s,fs,same⟩ := eq e o
  have quiet (b : X) (eb : Contact.A Q e b) (fb : Q f b) : False :=
    reach_quiet sym flat reg ee (fun t ft et => zero t ((same t ft).mp et))
      eb (.inl am_refl) (sym _ _ fb)
  rcases reach_contact sym resolve f f with ff|miss
  · obtain ⟨h,t,ht,agree⟩ := eq e f
    rcases resolve h e with ⟨d,hd,ed⟩|⟨b,z,eb⟩
    · have de := sym _ _ ed
      have df := sym _ _ ((agree d hd).mp ed)
      exact ⟨d,e,de,single_corner sym flat reg target split resolve zero ee law eq quiet ff de df⟩
    have silent (i : X) (hi : Contact.A Q h i) (ei : Q e i) := z i ((eb i hi).mp ei)
    have miss (i : X) (ei : Contact.A Q e i) (hi : Q h i) :=
      reach_quiet sym flat reg ee silent ei (.inl am_refl) (sym _ _ hi)
    have other (i : X) (fi : Contact.A Q f i) (hi : Q h i) :=
      reach_quiet sym flat reg ff (fun l hl fl => silent l hl ((agree l hl).mpr fl))
        fi (.inl am_refl) (sym _ _ hi)
    exact (single_double sym flat reg target split resolve zero ee law eq quiet fs ht other miss).elim
  exact ⟨f,s,fs,miss⟩


/-- The converse requires no composition, marked unit or motion. -/
theorem single_split (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (bad : ∃ x y, Q x y ∧ ¬ Q x x) :
    ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨x,j,xj,no⟩ := bad
  obtain ⟨v,xv,hit⟩ := report_internal (cancel_fixed point) resolve xj
  rcases xv with row|off
  · exact (no ((row x).mp (sym _ _ hit))).elim
  exact ⟨x,v,j,x,xj,sym _ _ hit,off⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHSingleInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Restrict the old comparison to one input. Its old witness
    satisfies the two requested labels simultaneously. -/
theorem single_forget (common : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i := by
  intro k y t s kt ys off
  obtain ⟨a,ya,keep⟩ := common k y t s kt ys off
  refine ⟨a,ya,?_⟩
  rintro x u v l m xu xv silent ⟨i,li,mi,xi⟩
  obtain ⟨j,send,uj,vj⟩ := keep x x i u v xi xi xu xv
  exact silent ⟨j,send l li,send m mi,uj,vj⟩


theorem single_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨_,bad,sym,point,resolve,gap,check,eq,law⟩ := reach_necessary s
  exact ⟨single_split sym point resolve bad,sym,point,resolve,single_forget gap,check,eq,law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPivotColumns
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Retain the directions of just one occupied column. No path or
    motion occurs in this test. Equal rows already have the same hits. -/
theorem pivot_column (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (xt : Q x t) (ys : Q y s) (xy : Contact.A Q x y) :
    ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  rcases xy with row|off
  · exact ⟨t,(row t).mpr xt,fun _ h => h⟩
  exact carry x y t s xt ys off


theorem pivot_transfer (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i := by
  intro x y t s xt ys xy
  obtain ⟨r,yr,send⟩ := pivot_column carry xt ys xy
  exact ⟨r,send t (.inl am_refl),yr⟩


/-- The first transfer gives a column at y. Apply the test to the
    two columns in reverse incidence. The new hit must have y's row. -/
theorem pivot_direction (sym : ∀ x y, Q x y → Q y x)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (xt : Q x t) (ys : Q y s) (xy : Contact.A Q x y)
    (lx : Contact.A Q l x) : Contact.A Q l y := by
  obtain ⟨r,tr,yr⟩ := pivot_transfer carry x y t s xt ys xy
  obtain ⟨v,rv,send⟩ := pivot_column carry (sym _ _ xt) (sym _ _ yr) tr
  have yv := send y (local_incidence xy)
  have row := ge_touch (frame_direction.mp yv) yr (sym _ _ rv)
  exact frame_direction.mpr (am_along (frame_direction.mp (send l lx)) (am_rev row))


theorem pivot_flat (sym : ∀ x y, Q x y → Q y x)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) :
    ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j := by
  intro x y t s xt ys xy j
  exact ⟨fun h => local_incidence (pivot_direction sym carry xt ys xy (local_incidence h)),
    fun h => local_incidence (pivot_direction sym carry ys xt (local_incidence xy) (local_incidence h))⟩


/-- The previous condition already implies the static test. -/
theorem pivot_carry (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) :
    ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  intro x y t s xt ys off
  obtain ⟨r,tr,yr⟩ := single_transfer sym resolve gap _ _ _ _ xt ys (.inr off)
  have d := single_path_dir (single_flat sym resolve gap) (sym _ _ xt) (sym _ _ yr) tr
  exact ⟨r,yr,fun l => (d l).mp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPivotUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The previous rule already rules out different output rows
    for these paths, including for a blank input. -/
theorem pivot_restrict (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) (ee : Q e e) :
    ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v := by
  intro y s ys off
  obtain ⟨a,ya,keep⟩ := gap e y e s ee ys off
  refine ⟨a,ya,?_⟩
  intro x u v xu xv
  rcases reach_cases point resolve x with z|⟨i,xi⟩
  · exact fun t => ⟨fun h => (inward_blank xu z t h).elim,fun h => (inward_blank xv z t h).elim⟩
  exact single_unique sym resolve keep xi xu xv


/-- Recover the one-input test for a path with a unique output row. -/
theorem pivot_keep (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (unique : ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) :
    ∀ x u v l m, ContactPath Q a e x u → ContactPath Q a e x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i := by
  rintro x u v l m xu xv silent ⟨i,li,mi,xi⟩
  obtain ⟨s,us⟩ := single_live xu xi
  obtain ⟨j,uj,send⟩ := pivot_column carry xi us ((xu.1 x).mp (.inl am_refl))
  exact silent ⟨j,send l li,send m mi,uj,(unique x u v xu xv j).mp uj⟩


/-- For every live member of the unit direction one comparison
    repeated twice takes it to the unit up to equality of rows. -/
theorem pivot_unit (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (step : ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e) :
    ∀ y s, Contact.A Q e y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v e := by
  intro y s ey ys
  rcases ey with same|off
  · have id (x : X) : ContactPath Q e e x x := by
      obtain ⟨_,path⟩ := cover _ _ _ _ ee ee (.inl am_refl) x
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path
    exact ⟨e,y,y,sample_identity sym id,id y,id y,same⟩
  obtain ⟨a,ya,unique⟩ := step y s ys off
  obtain ⟨t,at'⟩ := single_live ya ys
  have ae := local_incidence ((ya.1 e).mp (.inr off))
  have keep : KeepsShared Q a e :=
    ⟨cover _ _ _ _ at' ee ae,fun _ _ _ _ _ => single_shared sym resolve
      (pivot_flat sym carry) (pivot_transfer carry) (pivot_keep carry unique) ae ee⟩
  exact ⟨a,a,e,keep,ya,normalize_second sym keep ya ae ys,am_refl⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPivotSpread
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Move a two-step return across a single shared contact. The
    same comparison can be used at the new point. -/
theorem pivot_edge (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (atR : ∀ y s, Contact.A Q r y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v r)
    (ri : Q r i) (ki : Q k i) :
    ∀ y s, Contact.A Q k y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v k := by
  intro y s ky ys
  obtain ⟨p,d,⟨rp,t,j,kt,rt,tj,yj,pj⟩,pd⟩ := reach_extend sym reg ky ys ki ri
  obtain ⟨a,u,v,h,pu,uv,vr⟩ := atR p d rp pd
  obtain ⟨b,yb⟩ := h.1 y
  obtain ⟨w,bw⟩ := h.1 b
  have m := shared_send sym h
  have edge : SharedContact Q p r y k :=
    ⟨local_incidence ky,j,t,pj,yj,local_incidence tj,rt,kt⟩
  exact ⟨a,b,w,h,yb,bw,normalize_pin sym (inward_chain m m) ⟨u,pu,uv⟩ vr ⟨b,yb,bw⟩ edge⟩


/-- The return at e now works at every live reference. -/
theorem pivot_spread (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l)
    (unit : ∀ y s, Contact.A Q e y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v e)
    (ee : Q e e) (kt : Q k t) :
    ∀ y s, Contact.A Q k y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v k := by
  obtain ⟨z,i,j,ei,zi,zj,kj⟩ := span _ _ _ _ ee kt
  exact pivot_edge sym reg (pivot_edge sym reg unit ei zi) zj kj


/-- Use the middle point as the starting reference. The old test
    for two inputs is obtained at every ordered disjoint pair. -/
theorem pivot_gap (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (step : ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v)
    (span : ∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e) :
    ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j := by
  intro k y t s kt ys off
  have unit := pivot_unit sym resolve carry step cover ee
  obtain ⟨a,u,v,h,yu,uv,vk⟩ := pivot_spread sym (pivot_transfer carry) span unit ee kt y s (.inr off) ys
  obtain ⟨i,ui⟩ := single_live yu ys
  have id (x : X) : ContactPath Q u u x x := by
    obtain ⟨_,path⟩ := cover _ _ _ _ ui ui (.inl am_refl) x
    exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path
  have change := normalize_rebase sym id h uv
  refine ⟨u,echo_name vk ((change y u).mpr yu),?_⟩
  intro x z j b c xj zj xb zc
  exact h.2 x z j b c xj zj ((change x b).mp (echo_name (am_rev vk) xb))
    ((change z c).mp (echo_name (am_rev vk) zc))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHPivotInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Coverage and both diagonal facts precede the unit step.
    The path exchange test is still used to obtain Q e e. -/
theorem pivot_recover (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧ (∃ o, Origin Q o) ∧
    (∀ a i x t, Q a i → Q x t → ∃ z j l, Q a j ∧ Q z j ∧ Q z l ∧ Q x l) ∧
    ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u := by
  obtain ⟨split,sym,point,resolve,carry,check,eq,law⟩ := h
  have ee := single_unit point resolve check
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal (cancel_fixed point) resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have bad := single_missing sym flat reg target split resolve zero ee law eq
  have span := reach_bridge sym flat reg target bad resolve zero ee law eq
  exact ⟨ee,bad,cancel_fixed point,⟨o,zero⟩,span,fun _ _ _ _ ai bj ab =>
    reach_total sym flat reg (reach_cases point resolve) span ab ai bj⟩


/-- Reconstruct all the disjoint comparisons before selection. -/
theorem pivot_supply (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x z i u v, Q x i → Q z i → ContactPath Q a k x u → ContactPath Q a k z v →
        ∃ j, (∀ l, Contact.A Q l i → Contact.A Q l j) ∧ Q u j ∧ Q v j) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,carry,step,check,eq,law⟩ := h
  obtain ⟨ee,bad,_,_,span,cover⟩ :=
    pivot_recover (Q:=Q) (e:=e) ⟨split,sym,point,resolve,carry,check,eq,law⟩
  exact ⟨ee,bad,sym,point,resolve,pivot_gap sym resolve carry step span cover ee,check,eq,law⟩


/-- Unit displacement, perpendicular output and preservation of
    directional agreement precede selection. -/
theorem pivot_inputs (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  reach_inputs (pivot_supply h)


theorem pivot_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,gap,check,eq,law⟩ := single_necessary s
  exact ⟨split,sym,point,resolve,pivot_carry sym resolve gap,
    pivot_restrict sym point resolve gap s.1,check,eq,law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveRoutes
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Run a live path from its other end. -/
theorem weave_reverse (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a)
    (xt : Q x t) (path : ContactPath Q e a x u) : ContactPath Q x u e a := by
  rcases path.2 with ⟨blank,_⟩|⟨p,q,l,r⟩
  · exact (blank t xt).elim
  exact ⟨single_path_dir flat ei aj ea,.inr ⟨p,q,normalize_flip r l.1,normalize_flip l ea⟩⟩


/-- Carry a third row through the same pair of occupied columns. -/
theorem weave_edge (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (eb : Contact.A Q e b) (bi : Q b i) (h : SharedContact Q e a x u) :
    ∃ v j, Q v j ∧ SharedContact Q e b x v ∧ SharedContact Q a b u v := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  obtain ⟨j,tj,bj⟩ := reg _ _ _ _ et bi eb
  obtain ⟨v,xv,jv⟩ := reg _ _ _ _ (sym _ _ xt) (sym _ _ bj) tj
  have sj := (flat _ _ _ _ (sym _ _ et) (sym _ _ as') ts j).mp tj
  have uv := (flat _ _ _ _ xt us xu v).mp xv
  have vj := sym _ _ jv
  exact ⟨v,j,vj,⟨xv,t,j,et,xt,tj,bj,vj⟩,⟨uv,s,j,as',us,sj,bj,vj⟩⟩


/-- A prescribed starting image can be carried on the given
    route. This does not require two different routes to agree. -/
theorem weave_route (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (eb : Contact.A Q e b) (bi : Q b i) (xt : Q x t) (path : ContactPath Q e a x u) :
    ∃ v j, Q v j ∧ ContactPath Q e b x v ∧ ContactPath Q a b u v := by
  obtain ⟨s,us⟩ := single_live path xt
  rcases path.2 with ⟨blank,_⟩|⟨p,q,l,r⟩
  · exact (blank t xt).elim
  obtain ⟨w,k,wk,xw,yw⟩ := weave_edge sym flat reg eb bi l
  obtain ⟨v,j,vj,xv,uv⟩ := weave_edge sym flat reg xw.1 wk r
  exact ⟨v,j,vj,⟨single_path_dir flat xt vj xv.1,.inr ⟨p,w,xw,xv⟩⟩,
    ⟨single_path_dir flat us vj uv.1,.inr ⟨q,w,yw,uv⟩⟩⟩


/-- Conversely prescribe the image at the other end. -/
theorem weave_lift (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a)
    (xt : Q x t) (vs : Q v s) (xv : Contact.A Q x v) (path : ContactPath Q e a x u) :
    ∃ b l, Contact.A Q e b ∧ Q b l ∧ ContactPath Q e b x v ∧ ContactPath Q a b u v := by
  obtain ⟨k,uk⟩ := single_live path xt
  have uv := (flat _ _ _ _ xt uk ((path.1 x).mp (.inl am_refl)) v).mp xv
  have rev := weave_reverse flat ei aj ea xt path
  obtain ⟨b,l,bl,eb,ab⟩ := weave_route sym flat reg xv vs ei rev
  exact ⟨b,l,(eb.1 e).mp (.inl am_refl),bl,
    weave_reverse flat xt vs xv ei eb,weave_reverse flat uk vs uv aj ab⟩


/-- The route matching a point to itself is available at any live
    reference. Its image under a changed reference is also forced. -/
theorem weave_id (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ei : Q e i) (x : X) : ContactPath Q e e x x := by
  obtain ⟨_,path⟩ := cover _ _ _ _ ei ei (.inl am_refl) x
  exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path


theorem weave_mark (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ei : Q e i) (aj : Q a j) (ea : Contact.A Q e a) : ContactPath Q e a e a := by
  obtain ⟨r,ir,ar'⟩ := reg _ _ _ _ ei aj ea
  have h : SharedContact Q e a e a := ⟨ea,i,r,ei,ei,ir,ar',ar'⟩
  exact ⟨single_path_dir flat ei aj ea,.inr ⟨e,a,h,h⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveAxis
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem weave_active (xs : Q x s) (path : ContactPath Q e a x u) : ∃ t, Q a t := by
  rcases path.2 with ⟨blank,_⟩|⟨_,_,⟨_,_,t,_,_,_,hit,_⟩,_⟩
  · exact (blank s xs).elim
  exact ⟨t,hit⟩


theorem weave_shorten (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (ee : Q e e) (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  intro a b x u w z ea eb xu ue xw wz
  rcases cases u with blank|⟨j,uj⟩
  · exact (inward_blank ue blank e ee).elim
  obtain ⟨k,bk⟩ := weave_active uj ue
  rcases cases x with blank|⟨i,xi⟩
  · exact (inward_blank xu blank j uj).elim
  obtain ⟨l,al⟩ := weave_active xi xu
  exact check a b x u w z (weave_mark flat reg ee al ea) (weave_mark flat reg ee bk eb)
    xu ue xw wz


/-- For any live x along e there is a parameter returning x to e.
    Read the path with parameters x,e backwards. -/
theorem weave_to_unit (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ b i, Contact.A Q e b ∧ Q b i ∧ ContactPath Q e b x e := by
  obtain ⟨b,h⟩ := cover _ _ _ _ xt ee (local_incidence ex) e
  obtain ⟨i,bi⟩ := single_live h ee
  exact ⟨b,i,(h.1 e).mp (.inl am_refl),bi,weave_reverse flat xt ee (local_incidence ex) ee h⟩


/-- Compare two routes to u. Follow their common output by a
    return to e. In the exchanged order the two results share
    column e. Reading this comparison backwards pins the parameters. -/
theorem weave_parameter (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i) (eb : Contact.A Q e b) (bj : Q b j)
    (ex : Contact.A Q e x) (xt : Q x t)
    (p : ContactPath Q e a x u) (q : ContactPath Q e b x u) : Contact.Row Q a b := by
  obtain ⟨s,us⟩ := single_live p xt
  obtain ⟨c,k,ec,ck,ue⟩ := weave_to_unit flat cover ee ((p.1 e).mp ex) us
  obtain ⟨w,xw⟩ := cover _ _ _ _ ee ck ec x
  obtain ⟨h,wh⟩ := single_live xw xt
  obtain ⟨l,wl⟩ := cover _ _ _ _ ee ai ea w
  obtain ⟨m,d,md,wm,lm⟩ := weave_route sym flat reg eb bj wh wl
  have le := check _ _ _ _ _ _ ea ec p ue xw wl
  have me := check _ _ _ _ _ _ eb ec q ue xw wm
  have same := ge_touch (frame_direction.mp ((lm.1 l).mp (.inl am_refl))) le me
  have ab := (flat _ _ _ _ ee ai ea b).mp eb
  have back := weave_reverse flat ai bj ab le lm
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) back)


/-- Exchange forces output uniqueness on the unit direction.
    No middle point or square root has been assumed. -/
theorem weave_axis (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a i x t u v, Contact.A Q e a → Q a i → Contact.A Q e x → Q x t →
      ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v := by
  intro a i x t u v ea ai ex xt xu xv
  obtain ⟨j,vj⟩ := single_live xv xt
  obtain ⟨b,k,eb,bk,xv',uv⟩ :=
    weave_lift sym flat reg ee ai ea xt vj ((xv.1 x).mp (.inl am_refl)) xu
  have same := weave_parameter sym flat reg cover ee check ea ai eb bk ex xt xv xv'
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) uv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveUnit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Taking the intermediate pair to be the anchor recovers the
    former exchange rule, even before testing whether e is live. -/
theorem weave_old (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e :=
  fun a b x u w z ea eb xu ue xw wz =>
    via a b x u w e a z ((ea.1 e).mp (.inl am_refl)) ((eb.1 e).mp (.inl am_refl))
      xu ue xw ea wz


/-- The specialization of exchange at the unit tests only one
    column after a return through an arbitrary intermediate pair. -/
theorem weave_loop (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i)
    (eb : Contact.A Q e b) (bj : Q b j) (back : ContactPath Q e b a e)
    (xu : ContactPath Q e a x u) (bz : ContactPath Q x u b z) :
    Q z e :=
  via a b e a b x u z ea eb (weave_mark flat reg ee ai ea) back
    (weave_mark flat reg ee bj eb) xu bz


/-- Transport the second proposed output on the first route back
    to the axis. Both endpoints hit e, hence they have the same
    row. Reading the comparison backwards gives equality at x. -/
theorem weave_live (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i) (xt : Q x t)
    (xu : ContactPath Q e a x u) (xv : ContactPath Q e a x v) :
    Contact.Row Q u v := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  obtain ⟨s,us⟩ := single_live xu xt
  obtain ⟨k,vk⟩ := single_live xv xt
  obtain ⟨z,bz⟩ := cover _ _ _ _ xt us ((xu.1 x).mp (.inl am_refl)) b
  obtain ⟨r,_,_,br,zr⟩ := weave_route sym flat reg ((xv.1 x).mp (.inl am_refl)) vk bj bz
  have ze := weave_loop flat reg ee via ea ai eb bj back xu bz
  have re := weave_loop flat reg ee via ea ai eb bj back xv br
  have same := ge_touch (frame_direction.mp ((zr.1 z).mp (.inl am_refl))) ze re
  have uv := (xv.1 u).mp ((xu.1 u).mpr (.inl am_refl))
  have rev := weave_reverse flat us vk uv ze zr
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) rev)


theorem weave_unique (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) :
    ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v := by
  intro a i ea ai x u v xu xv
  rcases cases x with blank|⟨t,xt⟩
  · exact fun j => ⟨fun h => (inward_blank xu blank j h).elim,fun h => (inward_blank xv blank j h).elim⟩
  exact weave_live sym flat reg cover ee via ea ai xt xu xv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveRebase
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A unique image row determines the corresponding shared tests. -/
theorem weave_keep (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (unique : ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) :
    ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a := by
  intro a i ea ai
  exact ⟨cover _ _ _ _ ee ai ea,fun _ _ _ _ _ =>
    single_shared sym resolve (pivot_flat sym carry) (pivot_transfer carry)
      (pivot_keep carry (unique a i ea ai)) ea ai⟩


/-- An arbitrary change of live parameters gives the same paths
    as a change based at e. No repeated step has been used. -/
theorem weave_rebase (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (kt : Q k t) (ai : Q a i) (ka : Contact.A Q k a) :
    ∃ b j, Contact.A Q e b ∧ Q b j ∧
      ∀ x u, ContactPath Q k a x u ↔ ContactPath Q e b x u := by
  obtain ⟨b,eb⟩ := cover _ _ _ _ kt ai ka e
  obtain ⟨j,bj⟩ := single_live eb ee
  have line := (eb.1 e).mp (.inl am_refl)
  have ka' := weave_reverse flat kt ai ka ee eb
  exact ⟨b,j,line,bj,normalize_rebase sym (weave_id cover kt) (keep b j line bj) ka'⟩


theorem weave_all (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (unique : ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v := by
  intro k a t i kt ai ka x u v xu xv
  obtain ⟨b,j,eb,bj,h⟩ := weave_rebase sym (pivot_flat sym carry) cover ee
    (weave_keep sym resolve carry cover ee unique) kt ai ka
  exact unique _ _ eb bj _ _ _ ((h x u).mp xu) ((h x v).mp xv)


/-- With functional paths at e, the final comparison of exchange
    can be read through any intermediate point. -/
theorem weave_insert (sym : ∀ x y, Q x y → Q y x)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e := by
  intro a b x u w y v z ea eb xu ue xw yv wz
  rcases cases u with blank|⟨j,uj⟩
  · exact (inward_blank ue blank e ee).elim
  rcases cases x with blank|⟨i,xi⟩
  · exact (inward_blank xu blank j uj).elim
  obtain ⟨k,ak⟩ := weave_active xi xu
  obtain ⟨s,ws⟩ := single_live xw xi
  have live : ∃ t, Q y t := by
    rcases wz.2 with ⟨blank,_⟩|⟨_,_,⟨_,t,_,yt,_⟩,_⟩
    · exact (blank s ws).elim
    exact ⟨t,yt⟩
  obtain ⟨t,yt⟩ := live
  have actual := normalize_rebase sym (weave_id cover yt) (keep a k ea ak) yv
  exact check _ _ _ _ _ _ ea eb xu ue xw ((actual w z).mp wz)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeavePair
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The return path and its reverse fix the unit in both orders.
    This yields a two-sided comparison, including the inverse law
    for the columns. It requires no square root of the return. -/
theorem weave_pair (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (p : KeepsShared Q e a) (q : KeepsShared Q e b)
    (ea : ContactPath Q e a e a) (back : ContactPath Q e b a e)
    (eb : ContactPath Q e b e b) (forth : ContactPath Q e a b e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  have m := shared_send sym p
  have n := shared_send sym q
  have left := inward_both sym ee p.1 (inward_chain m n) ⟨a,ea,back⟩
  have right := inward_both sym ee p.1 (inward_chain n m) ⟨b,eb,forth⟩
  refine ⟨⟨m.1,?_,fun h => h.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := n.1 x
    obtain ⟨z,yz⟩ := m.1 y
    exact ⟨y,inward_name yz (am_rev (right.1 ⟨y,xy,yz⟩))⟩
  · intro x
    obtain ⟨y,xy⟩ := n.2.1 x
    obtain ⟨z,yz⟩ := m.2.1 y
    exact ⟨y,shared_name sym yz (am_rev (right.2 ⟨y,xy,yz⟩))⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    exact frame_direction.mpr (am_along (frame_direction.mp (yz.1 k ky))
      (am_rev (left.2 ⟨y,xy,yz⟩)))
  intro x y u v xu yv
  refine ⟨m.2.2.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨r,ur⟩ := n.1 u
  obtain ⟨s,vs⟩ := n.2.1 v
  have xs := (left.1 ⟨u,xu,ur⟩ s).mpr (n.2.2.2.2 ur vs uv)
  exact (rw_column sym (left.2 ⟨v,yv,vs⟩)).mpr xs


/-- Exchange at the unit supplies the opposite order of a return. -/
theorem weave_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (ea : Contact.A Q e a) (ai : Q a i) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  have p := keep a i ea ai
  have q := keep b j eb bj
  have first := weave_mark flat reg ee ai ea
  have next := weave_mark flat reg ee bj eb
  obtain ⟨v,bv⟩ := p.1 b
  have ve := check _ _ _ _ _ _ ea eb first back next bv
  have row := ge_touch (frame_direction.mp ((bv.1 e).mp eb)) ee ve
  exact weave_pair sym ee p q first back next (inward_name bv (am_rev row))


/-- Every live aligned pair admits a comparison of the entire
    table. Both slots can be written directly as point paths. -/
theorem weave_pairs (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  intro k a t i kt ai ka
  obtain ⟨b,eb⟩ := cover _ _ _ _ kt ai ka e
  obtain ⟨j,bj⟩ := single_live eb ee
  have ka' := weave_reverse flat kt ai ka ee eb
  have p := weave_inverse sym flat reg cover ee check keep ((eb.1 e).mp (.inl am_refl)) bj
  obtain ⟨v,kv⟩ := p.2.1.1 k
  exact ⟨v,incidence_pair sym (weave_id cover kt) p ka' kv⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveOrder
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single hit on the exchanged route pins the two composite
    actions at every input. No normalizing or root law enters. -/
theorem weave_commute (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e)
    (check : ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) : hs_pair_order Q := by
  intro H G A B y i j l m pair other yi ij yl lm
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,eb⟩ := other.1.1 e
  obtain ⟨u,ue⟩ := other.1.2.1 e
  obtain ⟨x,xu⟩ := pair.1.2.1 u
  obtain ⟨w,xw⟩ := other.1.1 x
  obtain ⟨z,wz⟩ := pair.1.1 w
  have cover := weave_id total ee
  have left := repeat_paired.mpr pair
  have right := repeat_paired.mpr other
  have ze := check a b x u w z (incidence_lift left ea ea (cover e))
    (incidence_lift right eb eb (cover e)) (incidence_lift left ea xu (cover x))
    (incidence_lift right eb ue (cover u)) (incidence_lift right eb xw (cover x))
    (incidence_lift left ea wz (cover w))
  have fwd := repeat_paired.mpr (sc_join pair other)
  have rev := repeat_paired.mpr (sc_join other pair)
  have xe : (∃ v, H x v ∧ A v e) := ⟨u,xu,ue⟩
  have xz : (∃ v, A x v ∧ H v z) := ⟨w,xw,wz⟩
  have ez := (rev.1.2.2 xz e).mp ((fwd.1.2.2 xe e).mpr (.inl am_refl))
  have row := ge_touch (frame_direction.mp ez) ee ze
  obtain ⟨t,te⟩ := fwd.2.1.2.1 e
  have xt := (fwd.2.2 xe te).mpr ee
  have route := incidence_lift rev xz ⟨l,yl,lm⟩ (weave_id total xt y)
  exact incidence_unique sym fwd xe ⟨i,yi,ij⟩ (echo_name (am_rev row) route)


/-- What old exchange alone already supplies. The first statement
    applies only to actual paired comparisons. The second statement
    concerns point paths on the unit direction. -/
theorem weave_prior (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    hs_pair_order Q ∧ (∀ a i x t u v, Contact.A Q e a → Q a i → Contact.A Q e x → Q x t →
      ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) := by
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover h
  obtain ⟨_,sym,point,resolve,carry,check,_⟩ := h
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have short := weave_shorten flat reg (reach_cases point resolve) ee check
  exact ⟨weave_commute sym cover ee check,weave_axis sym flat reg cover ee short⟩


/-- The strengthened exchange has an exact cost. In the other
    tests it is equivalent to old exchange plus row uniqueness for
    unit-based paths. Neither side asks for a square root. -/
theorem weave_difference (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ↔ (∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) := by
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover h
  obtain ⟨_,sym,point,resolve,carry,check,_⟩ := h
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  exact ⟨weave_unique sym flat reg cases cover ee,
    fun unique => weave_insert sym cases cover ee (weave_keep sym resolve carry cover ee unique)
      (weave_shorten flat reg cases ee check)⟩


/-- Recover global pairs and commutation before any middle point,
    selected table, shift or perpendicular output is used. -/
theorem weave_recover (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    Q e e ∧ hs_pair_order Q ∧ (∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v) ∧
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (weave_old via) (And.intro eq law))))))
  obtain ⟨ee,_,_,_,_,cover⟩ := pivot_recover old
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have unique := (weave_difference old).mp via
  have short := weave_shorten flat reg (reach_cases point resolve) ee (weave_old via)
  exact ⟨ee,(weave_prior old).1,weave_all sym resolve carry cover ee unique,
    weave_pairs sym flat reg cover ee short (weave_keep sym resolve carry cover ee unique)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveProduct
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Interchange both slots of a path. -/
theorem weave_swap (h : SharedContact Q e a x u) : SharedContact Q a e u x := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  exact ⟨local_incidence xu,s,t,as',us,local_incidence ts,et,xt⟩


theorem weave_transpose (h : ContactPath Q e a x u) : ContactPath Q a e u x := by
  refine ⟨fun k => (h.1 k).symm,?_⟩
  rcases h.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
  · exact .inl ⟨zu,zx⟩
  exact .inr ⟨b,z,weave_swap l,weave_swap r⟩


/-- Any path naming a multiplier supplies a companion path. -/
theorem weave_partner (ee : Q e e)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b))
    (ea : ContactPath Q e a e a) :
    ∃ b, Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  obtain ⟨i,ai⟩ := single_live ea ee
  exact pairs _ _ _ _ ee ai ((ea.1 e).mp (.inl am_refl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveAlgebra
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The bare middle point is exactly surjectivity of the square map
    on the unit direction. No square-root function is chosen. -/
theorem weave_roots (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ↔ (∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y) := by
  have ee := (weave_recover h).1
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover (Q := Q) (e := e)
    ⟨split,sym,point,resolve,carry,weave_old via,eq,law⟩
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  have id := weave_id cover ee
  constructor
  · intro step y ey
    rcases cases y with z|⟨s,ys⟩
    · exact ⟨y,.inl ⟨z,z⟩⟩
    rcases ey with row|off
    · exact ⟨e,.inr ⟨id e,inward_name (id e) (am_rev row)⟩⟩
    obtain ⟨a,ya⟩ := step y s ys off
    have ea := (ya.1 e).mp (.inr off)
    obtain ⟨i,ai⟩ := single_live ya ys
    exact ⟨a,.inr ⟨weave_mark flat reg ee ai ea,weave_transpose ya⟩⟩
  intro root y s ys off
  obtain ⟨a,p⟩ := root y (.inr off)
  rcases p with ⟨_,zy⟩|⟨_,ay⟩
  · exact (zy s ys).elim
  exact ⟨a,weave_transpose ay⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHWeaveInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover the earlier unit step, including the forgotten output law. -/
theorem weave_supply (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨split,sym,point,resolve,carry,step,via,eq,law⟩ := h
  obtain ⟨ee,_,all,_⟩ := weave_recover (Q:=Q) (e:=e)
    ⟨split,sym,point,resolve,carry,via,eq,law⟩
  refine ⟨split,sym,point,resolve,carry,?_,weave_old via,eq,law⟩
  intro y s ys off
  obtain ⟨a,ya⟩ := step y s ys off
  have ea := (ya.1 e).mp (.inr off)
  obtain ⟨i,ai⟩ := single_live ya ys
  exact ⟨a,ya,all a e i e ai ee (local_incidence ea)⟩


/-- Conversely the full earlier conjunction supplies the exchange
    through an intermediate pair. This direction uses the unit step. -/
theorem weave_back (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨_,ee,p,_⟩ := pivot_inputs h
  obtain ⟨split,sym,point,resolve,carry,step,check,eq,law⟩ := h
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro check (And.intro eq law))))))
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover old
  refine ⟨split,sym,point,resolve,carry,?_,(weave_difference old).mpr ?_,eq,law⟩
  · intro y s ys off
    obtain ⟨a,ya,_⟩ := step y s ys off
    exact ⟨a,ya⟩
  intro a i ea ai x u v xu xv
  rcases incidence_reach (normalize_axis sym p ee) ea with z|⟨_,_,pair,hit⟩
  · exact (z i ai).elim
  obtain ⟨b,eb⟩ := pair.2.1.1 e
  have path := incidence_pair sym (weave_id cover ee) pair hit eb
  exact incidence_unique sym path (weave_mark (pivot_flat sym carry) (pivot_transfer carry)
    ee ai ea) xu xv


theorem weave_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  weave_back (pivot_necessary s)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadCell
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- An image can be renamed by any identical row. -/
theorem reread_names (p : Contact.Paired Q H G) :
    Contact.Paired Q (fun x v => ∃ u, H x u ∧ Contact.Row Q u v) G := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro x
    obtain ⟨u,xu⟩ := p.1.1 x
    exact ⟨u,u,xu,am_refl⟩
  · intro u
    obtain ⟨x,xu⟩ := p.1.2.1 u
    exact ⟨x,u,xu,am_refl⟩
  · rintro x v ⟨u,xu,uv⟩ k
    refine (p.1.2.2 xu k).trans ⟨?_,?_⟩
    · exact fun a => frame_direction.mpr (am_along (frame_direction.mp a) uv)
    exact fun a => frame_direction.mpr (am_along (frame_direction.mp a) (am_rev uv))
  rintro x y w v ⟨u,xu,uw⟩ yv
  exact (p.2.2 xu yv).trans (uw v)


/-- Total readings determine the action on every row from the
    image of the reference alone. -/
theorem reread_pin (total : ∀ x y, ∃ a, RawRead Q e x y a)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ea : H e a) (eb : A e b) (ab : Contact.Row Q a b)
    (xu : H x u) (xv : A x v) : Contact.Row Q u v := by
  intro t
  obtain ⟨c,read⟩ := total x t
  exact (read.2.1 H G p u a xu ea).trans
    ((ab c).trans (read.2.1 A B q v b xv eb).symm)


/-- Comparing two cells amounts to equality of every returned value. -/
theorem reread_equal (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    Contact.Match Q x y u v ↔ ∀ a, RawRead Q e x y a ↔ RawRead Q e u v a := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  constructor
  · intro h a
    exact ⟨fun r => raw_of_match sym ee run r.1 (raw_chain (raw_flip h) r.2.1),
      fun r => raw_of_match sym ee run r.1 (raw_chain h r.2.1)⟩
  intro h
  obtain ⟨a,r⟩ := total x y
  exact raw_chain r.2.1 (raw_flip ((h a).mp r).2.1)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadSquare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem reread_second (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (first : ∀ x u v, H x u → A x v → Contact.Row Q u v)
    (xu : G x u) (xv : B x v) : Contact.Row Q u v := by
  intro t
  obtain ⟨s,st⟩ := p.1.2.1 t
  obtain ⟨j,sj⟩ := q.1.1 s
  have row := first s t j st sj
  have eq := ((p.2.2 st xu).symm.trans (q.2.2 sj xv)).trans (row v).symm
  exact ⟨fun h => sym _ _ (eq.mp (sym _ _ h)),fun h => sym _ _ (eq.mpr (sym _ _ h))⟩


theorem reread_saturate (sym : ∀ x y, Q x y → Q y x) (p : Contact.Paired Q H G) :
    Contact.Paired Q (fun x v => ∃ u, H x u ∧ Contact.Row Q u v)
      (fun x v => ∃ u, G x u ∧ Contact.Row Q u v) :=
  repeat_paired.mpr (sc_swap sym (repeat_paired.mp
    (reread_names (repeat_paired.mpr (sc_swap sym (repeat_paired.mp (reread_names p)))))))


/-- The original return equation supplies a square root for a change
    of the ENTIRE comparison, in both slots at once. Every actual
    image is reached, and every two-step image has the required row. -/
theorem reread_square (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ∀ H G, Contact.Paired Q H G → ∃ A B, Contact.Paired Q A B ∧
      (∀ x u, H x u → ∃ y, A x y ∧ A y u) ∧
      (∀ x u, G x u → ∃ y, B x y ∧ B y u) ∧
      (∀ x y z u, A x y → A y z → H x u → Contact.Row Q z u) ∧
      (∀ x y z u, B x y → B y z → G x u → Contact.Row Q z u) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  intro H G p
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨b,eb⟩ := p.2.1.1 e
  have live := (p.2.2 ea eb).mp ee
  have dir := (p.1.2.2 ea e).mp (.inl am_refl)
  rcases (recovery_axis cells a).mp dir with z|⟨A,B,i,q,ei,ia⟩
  · exact (z b live).elim
  have s := reread_saturate sym q
  have twice := repeat_paired.mpr (sc_join (repeat_paired.mp s) (repeat_paired.mp s))
  have hit : ∃ t, (∃ u, A e u ∧ Contact.Row Q u t) ∧ (∃ v, A t v ∧ Contact.Row Q v a) :=
    ⟨i,⟨i,ei,am_refl⟩,a,ia,am_refl⟩
  have first := fun x u v h g => reread_pin (x:=x) (u:=u) (v:=v) total twice p hit ea am_refl h g
  have second := fun x u v h g => reread_second (x:=x) (u:=u) (v:=v) sym twice p first h g
  refine ⟨_,_,s,?_,?_,fun x y z u xy yz xu => first x z u ⟨y,xy,yz⟩ xu,
    fun x y z u xy yz xu => second x z u ⟨y,xy,yz⟩ xu⟩
  · intro x u xu
    obtain ⟨y,xy⟩ := q.1.1 x
    obtain ⟨z,yz⟩ := q.1.1 y
    exact ⟨y,⟨y,xy,am_refl⟩,z,yz,first x z u
      ⟨y,⟨y,xy,am_refl⟩,z,yz,am_refl⟩ xu⟩
  intro x u xu
  obtain ⟨y,xy⟩ := q.2.1.1 x
  obtain ⟨z,yz⟩ := q.2.1.1 y
  exact ⟨y,⟨y,xy,am_refl⟩,z,yz,second x z u
    ⟨y,⟨y,xy,am_refl⟩,z,yz,am_refl⟩ xu⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadOrbit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A local symmetry of missing contacts, only at columns touching
    the reference. It initially gives only a negative result. -/
theorem reread_missing (sym : ∀ x y, Q x y → Q y x)
    (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (et : Q e t) (kt : Q k t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ (∀ j, Contact.A Q t j → ¬ Q x j) :=
  fun m => quiet t x i et xi m k (local_incidence kx) (sym _ _ kt)


/-- A contact shared with the reference rules out the absence of a
    paired comparison. Two applications of reciprocity suffice. -/
theorem reread_shared (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (run : Contact.Reproduce Q e) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (kt : Q k t) (et : Q e t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ ¬ (∃ H G, Contact.Paired Q H G ∧ H k x) := by
  intro none
  apply reread_missing sym quiet et kt xi kx
  intro j tj xj
  apply reread_missing sym quiet ee (sym _ _ et) (sym _ _ xj) tj
  intro b eb jb
  rcases contact_reach sym ee run (frame_direction.mp eb) with blank|⟨H,G,p,h⟩
  · exact blank j (sym _ _ jb)
  have q := repeat_paired.mpr p
  obtain ⟨u,ku⟩ := q.1.1 k
  have row := incidence_pin sym q h am_refl ku
    (show SharedContact Q e b k x from ⟨kx,t,j,et,kt,tj,sym _ _ jb,xj⟩)
  exact none ⟨_,_,reread_names q,u,ku,row⟩


theorem reread_dense (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (run : Contact.Reproduce Q e) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (kt : Q k t) (xi : Q x i) (kx : Contact.A Q k x) :
    ¬ ¬ (∃ H G, Contact.Paired Q H G ∧ H k x) := by
  intro none
  have ek : Contact.A Q e k := .inr (by
    rintro ⟨j,ej,kj⟩
    exact reread_shared sym ee run quiet kj ej xi kx none)
  rcases contact_reach sym ee run (frame_direction.mp ek) with z|⟨_,_,p,h⟩
  · exact z t kt
  have ex := local_incidence (((repeat_paired.mpr p).1.2.2 h x).mpr (local_incidence kx))
  rcases contact_reach sym ee run (frame_direction.mp ex) with z|⟨_,_,q,g⟩
  · exact z i xi
  exact none ⟨_,_,repeat_paired.mpr (sc_join (rb_shift_back p) q),e,h,g⟩


/-- The report for a single cell gives a constructive case split.
    A blank contradicts density. A detected comparison supplies an
    actual witness. No stability principle for existence is needed. -/
theorem reread_orbit (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  intro k x t s kt xs kx
  obtain ⟨a,r⟩ := total k s
  rcases r.2.2 with blank|⟨H,G,i,p,ki,is'⟩
  · apply False.elim
    apply reread_dense sym ee run quiet kt xs kx
    rintro ⟨H,G,p,kx'⟩
    obtain ⟨j,ej⟩ := p.1.1 e
    exact blank j (sym _ _ ((r.2.1 H G p x j kx' ej).mp xs))
  have dir := (p.1.2.2 ki x).mp (local_incidence kx)
  have row := ge_touch (frame_direction.mp dir) xs is'
  exact ⟨_,_,reread_names p,i,ki,am_rev row⟩


theorem reread_columns (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r := by
  intro x y t s xt ys gap
  obtain ⟨_,_,p,xy⟩ := orbit x y t s xt ys (.inr gap)
  obtain ⟨r,tr⟩ := p.2.1.1 t
  exact ⟨r,(p.2.2 xy tr).mp xt,fun l => (p.2.1.2.2 tr l).mp⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem reread_reciprocal (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) :
    ∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t := by
  intro k x i xi quiet t xt kt
  obtain ⟨s,ks,xs⟩ := reg _ _ _ _ (sym _ _ kt) xi (local_incidence xt)
  exact quiet s ks xs


theorem reread_agree (sym : ∀ x y, Q x y → Q y x)
    (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k t x y, Q k t → (Contact.Match Q k x k y ↔ Contact.Agree Q k x y) := by
  intro k t x y kt
  constructor
  · intro m i ki
    constructor
    · intro xi
      obtain ⟨_,_,q,h⟩ := orbit k i t x kt (sym _ _ xi) ki
      exact sym _ _ ((m _ _ q i i h h).mp (sym _ _ xi))
    intro yi
    obtain ⟨_,_,q,h⟩ := orbit k i t y kt (sym _ _ yi) ki
    exact sym _ _ ((m _ _ q i i h h).mpr (sym _ _ yi))
  intro eq H G p i j ki kj
  have a := (p.1.2.2 ki k).mp (.inl am_refl)
  have row := sc_row (repeat_paired.mp p) ki kj y
  exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
    fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row


theorem reread_blank (sym : ∀ x y, Q x y → Q y x)
    (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i) := by
  intro k t x a kt r
  constructor
  · intro z i ki xi
    obtain ⟨H,G,p,h⟩ := orbit k i t x kt (sym _ _ xi) ki
    obtain ⟨j,ej⟩ := p.1.1 e
    exact z j (sym _ _ ((r.2.1 H G p i j h ej).mp (sym _ _ xi)))
  intro no
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · exact z
  exact (no i ((p.1.2.2 h k).mp (.inl am_refl)) (sym _ _ ix)).elim


/-- The local reciprocity test is equivalent to exact recovery of (5)
    in every live direction, and to coverage by paired comparisons. -/
theorem reread_directions (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a))) ∧
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x)) ∧
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have rev := fun h => reread_reciprocal sym (pivot_transfer (reread_columns h))
  have localize := fun h k x i (_ : Q e k) (xi : Q x i) =>
    (show ∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t from h) k x i xi
  refine ⟨⟨?_,?_⟩,⟨reread_orbit cells,fun h => localize (rev h)⟩,
    ⟨fun q => rev (reread_orbit cells q),localize⟩⟩
  · intro quiet k t x y kt
    exact (reread_agree sym (reread_orbit cells quiet) k t x y kt).symm.trans (reread_equal cells)
  intro rule k x i ek xi no t xt kt
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 k x
  have z : Origin Q a := by
    rcases r.2.2 with z|⟨_,_,j,p,h,jx⟩
    · exact z
    exact (no j ((p.1.2.2 h k).mp (.inl am_refl)) (sym _ _ jx)).elim
  have eq : Contact.Match Q x k x a := by
    intro H G p u v xu _
    refine ⟨?_,fun va => (z v (sym _ _ va)).elim⟩
    intro uk
    obtain ⟨l,lk⟩ := p.2.1.2.1 k
    exact (no l ((p.2.1.2.2 lk k).mpr (.inl am_refl)) ((p.2.2 xu lk).mpr uk)).elim
  exact z t (((rule x i k a xi).mpr ((reread_equal cells).mp eq) t xt).mp kt)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadPoint
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- In the blank case the reported name supplies exactly the blank
    needed to read the point fixed-point equation. -/
theorem reread_cases (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ x, Origin Q x ∨ ∃ i, Q x i := by
  intro x
  obtain ⟨a,r⟩ := total x x
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · exact .inl (fun t xt => report_silent ((step_fixed z).mp fixed) z
      ((blank x t x a xt r).mp z) t xt)
  exact .inr ⟨i,sym _ _ ix⟩


theorem reread_resolve (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (cases : ∀ x, Origin Q x ∨ ∃ i, Q x i) :
    ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o := by
  intro k x
  rcases cases k with zk|⟨t,kt⟩
  · rcases cases x with zx|⟨s,xs⟩
    · exact .inr ⟨x,zx,fun _ _ => Iff.rfl⟩
    exact .inl ⟨s,.inr (fun ⟨j,kj,_⟩ => zk j kj),xs⟩
  obtain ⟨a,r⟩ := total k x
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · have no := (blank k t x a kt r).mp z
    exact .inr ⟨a,z,fun i ki => ⟨fun xi => (no i ki xi).elim,fun ai => (z i ai).elim⟩⟩
  exact .inl ⟨i,(p.1.2.2 h k).mp (.inl am_refl),sym _ _ ix⟩


theorem reread_definite (sym : ∀ x y, Q x y → Q y x)
    (blank : ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i))
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x) := by
  intro x a r
  refine ⟨fun z t xt => report_silent point z ((blank x t x a xt r).mp z) t xt,?_⟩
  intro zx
  rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
  · exact z
  exact (zx i (sym _ _ ix)).elim


/-- The reverse implication needs only total readings and symmetry. -/
theorem reread_recognize (sym : ∀ x y, Q x y → Q y x)
    (total : ∀ x y, ∃ a, RawRead Q e x y a) (diag : ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun i _ => r i⟩,?_⟩
  rintro ⟨kx,eq⟩
  obtain ⟨a,h⟩ := total k k
  rcases h.2.2 with za|⟨_,_,i,p,ki,ik⟩
  · have zk := (diag k a h).mp za
    exact fun i => eq i (.inr (fun ⟨t,kt,_⟩ => zk t kt))
  have ai := (p.1.2.2 ki k).mp (.inl am_refl)
  have hit := sym _ _ ik
  exact am_rev (ge_touch (frame_direction.mp kx) hit ((eq i ai).mpr hit))


/-- Point return, point recognition and anisotropy are equivalent
    under cell return and local reciprocity. -/
theorem reread_point (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ((∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ↔ (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)) ∧
    ((∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ↔ (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x))) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  have blank := reread_blank (e:=e) sym orbit
  refine ⟨⟨?_,cancel_fixed⟩,⟨reread_definite sym blank,reread_recognize sym total⟩⟩
  intro fixed
  have r := reread_resolve sym total blank (reread_cases sym total blank fixed)
  exact (report_fixed r).mp fixed


/-- Square roots at every live reference. No assumption on
    commutativity or on how two directional readings compose. -/
theorem reread_axis (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)
    (fixed : ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) :
    ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  intro k t x kt
  constructor
  · intro kx
    rcases reread_cases sym total (reread_blank sym orbit) fixed x with zx|⟨s,xs⟩
    · exact .inl zx
    obtain ⟨_,_,p,h⟩ := orbit k x t s kt xs kx
    obtain ⟨A,B,q,first,_⟩ := reread_square cells _ _ p
    obtain ⟨u,ku,ux⟩ := first k x h
    exact .inr ⟨A,B,u,q,ku,ux⟩
  rintro (z|⟨_,_,_,q,ku,ux⟩)
  · exact .inr (fun ⟨j,_,xj⟩ => z j xj)
  exact (q.1.2.2 ux k).mp ((q.1.2.2 ku k).mp (.inl am_refl))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadInvariant
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Preserving all comparisons under every paired change is exactly
    commutation on rows. No assumption on Q is needed. -/
theorem reread_invariant :
    hs_pair_order Q ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v, H x u → G y v → Contact.Match Q x y u v) := by
  constructor
  · intro comm H G p x y u v xu yv A B q i j xi uj
    obtain ⟨l,il⟩ := p.1.1 i
    have row := comm (repeat_paired.mp p) (repeat_paired.mp q) xu uj xi il
    exact (p.2.2 il yv).trans (row v).symm
  intro inv H G A B x u j i l p q xu uj xi il t
  obtain ⟨s,st⟩ := p.2.1.2.1 t
  have m := inv H G (repeat_paired.mpr p) x s u t xu st
  exact (m A B (repeat_paired.mpr q) i j xi uj).symm.trans (p.2.2 il st)


/-- Equality in the unit row propagates to the full comparison
    table. Only the original cell-return equation is used. -/
theorem reread_order (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) ↔ hs_pair_order Q) ∧
    (hs_pair_order Q ↔ (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a))) := by
  have full : hs_pair_order Q → (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)) := by
    intro comm H G p x y u v a xu yv
    exact (reread_equal cells).mp (reread_invariant.mp comm H G p x y u v xu yv) a
  have restrict : (∀ H G, Contact.Paired Q H G → ∀ x y u v a, H x u → G y v →
      (RawRead Q e x y a ↔ RawRead Q e u v a)) → (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) :=
    fun h H G p y u v a => h H G p e y u v a
  have base : (∀ H G, Contact.Paired Q H G → ∀ y u v a, H e u → G y v →
      (RawRead Q e e y a ↔ RawRead Q e u v a)) → hs_pair_order Q := by
    intro pin H G A B x a b c d p q xa ab xc cd
    obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
    have total := ((raw_whole sym ee).mp whole).2
    obtain ⟨u,eu⟩ := p.1.1 e
    obtain ⟨v,uv⟩ := q.1.1 u
    obtain ⟨i,ei⟩ := q.1.1 e
    obtain ⟨j,ij⟩ := p.1.1 i
    have same : Contact.Row Q v j := by
      intro t
      obtain ⟨s,st⟩ := p.2.1.2.1 t
      have m := (reread_equal (x:=e) (y:=s) (u:=u) (v:=t) cells).mpr
        (fun a => pin H G (repeat_paired.mpr p) s u t a eu st)
      exact (m A B (repeat_paired.mpr q) i v ei uv).symm.trans (p.2.2 ij st)
    exact reread_pin total (repeat_paired.mpr (sc_join p q)) (repeat_paired.mpr (sc_join q p))
      ⟨u,eu,uv⟩ ⟨i,ei,ij⟩ same ⟨a,xa,ab⟩ ⟨c,xc,cd⟩
  exact ⟨⟨base,fun comm => restrict (full comm)⟩,⟨full,fun h => base (restrict h)⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadPaths
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Separate the consequences of return from the hypotheses on
    incidence, comparison invariance and composition of readings. -/
theorem reread_recover (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x)) ∧
    (∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a)) ∧
    ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x) := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have orbit := reread_orbit cells quiet
  have total := ((raw_whole sym ee).mp whole).2
  have blank := reread_blank (e:=e) sym orbit
  have point := (reread_point cells quiet).1.mp fixed
  exact ⟨sym,ee,point,reread_resolve sym total blank (reread_cases sym total blank fixed),
    reread_columns orbit,reread_definite sym blank point,(reread_directions cells).1.mp quiet,
    reread_axis cells quiet fixed⟩


theorem reread_path_pair (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  intro k a t i kt ai ka
  obtain ⟨_,_,p,h⟩ := orbit k a t i kt ai ka
  obtain ⟨b,kb⟩ := p.2.1.1 k
  exact ⟨b,incidence_pair sym (weave_id cover kt) p h kb⟩


theorem reread_product (id : ∀ x, ContactPath Q e e x x)
    (axis : ∀ k t x, Q k t → (Contact.A Q k x ↔ Origin Q x ∨
      ∃ H G u, Contact.Paired Q H G ∧ H k u ∧ H u x)) (ee : Q e e) :
    ∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y := by
  intro y ey
  rcases (axis e e y ee).mp ey with zy|⟨_,_,a,p,ea,ay⟩
  · exact ⟨y,.inl ⟨zy,zy⟩⟩
  exact ⟨a,.inr ⟨incidence_lift p ea ea (id e),incidence_lift p ea ay (id a)⟩⟩


/-- This step puts the global square on the existing point paths.
    It does not use commutation or preservation of comparison values
    under paired changes. -/
theorem reread_paths (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) ∧
    (∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y) ∧
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  obtain ⟨cells,fixed,quiet,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_,_,axis⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have bad := single_missing sym flat reg target split resolve zero ee law eq
  have span := reach_bridge sym flat reg target bad resolve zero ee law eq
  have cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u :=
    fun _ _ _ _ ai bj ab => reach_total sym flat reg (reach_cases point resolve) span ab ai bj
  exact ⟨cover,reread_product (weave_id cover ee) axis ee,
    reread_path_pair sym cover (reread_orbit cells quiet)⟩


theorem reread_exchange (ee : Q e e) (comm : hs_pair_order Q)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b)) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e := by
  intro a b x u w z ea eb xu ue xw wz
  obtain ⟨_,p⟩ := weave_partner ee pairs ea
  obtain ⟨_,q⟩ := weave_partner ee pairs eb
  exact (comm (repeat_paired.mp p) (repeat_paired.mp q) xu ue xw wz e).mp ee

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadTranspose
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The first row determines a scalar x. Apply the change taking e
    to y to find the reading of the same row at y. -/
theorem reread_value (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (ax : RawRead Q e a e x) (p : Contact.Paired Q H G)
    (ey : H e y) (xz : H x z) : RawRead Q e a y z :=
  raw_of_match sym ee run ((p.1.2.2 xz e).mp ax.1)
    (raw_second ax.2.1 (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ey xz)


theorem reread_rename (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (r : RawRead Q e a y z) (zw : Contact.Row Q z w) : RawRead Q e a y w :=
  raw_of_match sym ee run (frame_direction.mpr (am_along (frame_direction.mp r.1) zw))
    (fun H G p i j ai ej => (r.2.1 H G p i j ai ej).trans (rw_column sym zw))


theorem reread_null (sym : ∀ x y, Q x y → Q y x)
    (zy : Origin Q y) (zz : Origin Q z) : RawRead Q e a y z :=
  ⟨.inr (fun ⟨t,_,zt⟩ => zz t zt),fun _ _ _ i j _ _ =>
    ⟨fun h => (zy i (sym _ _ h)).elim,fun h => (zz j (sym _ _ h)).elim⟩,.inl zz⟩


theorem reread_switch (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (run : Contact.Reproduce Q e)
    (comm : hs_pair_order Q)
    (ax : RawRead Q e a e x) (by' : RawRead Q e b e y)
    (r : RawRead Q e a y z) : RawRead Q e b x z := by
  rcases contact_reach sym ee run (frame_direction.mp by'.1) with zy|⟨H,G,p,ey⟩
  · have zz : Origin Q z := by
      rcases r.2.2 with zero|⟨_,_,i,_,_,iy⟩
      · exact zero
      exact (zy i (sym _ _ iy)).elim
    rcases contact_reach sym ee run (frame_direction.mp ax.1) with zx|⟨_,_,q,ex⟩
    · exact reread_null sym zx zz
    obtain ⟨v,yv⟩ := q.1.1 y
    have zv := (sc_origin q yv).mp zy
    exact reread_rename sym ee run (reread_value sym ee run by' (repeat_paired.mpr q) ex yv)
      (fun t => ⟨fun vt => (zv t vt).elim,fun zt => (zz t zt).elim⟩)
  obtain ⟨v,xv⟩ := p.1.1 x
  have vz := raw_unique sym ee run (reread_value sym ee run ax (repeat_paired.mpr p) ey xv) r
  rcases contact_reach sym ee run (frame_direction.mp ax.1) with zx|⟨_,_,q,ex⟩
  · have zv := (sc_origin p xv).mp zx
    exact reread_null sym zx (fun t zt => zv t ((vz t).mpr zt))
  obtain ⟨u,yu⟩ := q.1.1 y
  have uv := comm p q ey yu ex xv
  exact reread_rename sym ee run (reread_value sym ee run by' (repeat_paired.mpr q) ex yu)
    (fun t => (uv t).trans (vz t))


/-- A comparison of four readings at one unit tests all paired
    actions simultaneously. No transformation is selected. -/
theorem reread_transpose (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ↔ hs_pair_order Q := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  constructor
  · intro cross H G A B x a b c d p q xa ab xc cd
    obtain ⟨u,eu⟩ := p.1.1 e
    obtain ⟨i,ei⟩ := q.1.1 e
    obtain ⟨v,uv⟩ := q.1.1 u
    obtain ⟨j,ij⟩ := p.1.1 i
    obtain ⟨s,_,su,_⟩ := raw_involution sym ee run
      (((repeat_paired.mpr p).1.2.2 eu e).mp (.inl am_refl))
    obtain ⟨t,_,ti,_⟩ := raw_involution sym ee run
      (((repeat_paired.mpr q).1.2.2 ei e).mp (.inl am_refl))
    have read := reread_value sym ee run su (repeat_paired.mpr q) ei uv
    have vj := raw_unique sym ee run ((cross s t u i v su ti).mp read)
      (reread_value sym ee run ti (repeat_paired.mpr p) eu ij)
    exact reread_pin total (repeat_paired.mpr (sc_join p q)) (repeat_paired.mpr (sc_join q p))
      ⟨u,eu,uv⟩ ⟨i,ei,ij⟩ vj ⟨a,xa,ab⟩ ⟨c,xc,cd⟩
  intro comm a b x y z ax by'
  exact ⟨reread_switch sym ee run comm ax by',reread_switch sym ee run comm by' ax⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRereadInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- All nine point tests of the previous criterion follow. -/
theorem reread_supply (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨cells,fixed,quiet,pin,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨cover,roots,pairs⟩ := reread_paths (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,law⟩
  have comm : hs_pair_order Q := (reread_transpose cells).mp pin
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (reread_exchange ee comm pairs) (And.intro eq law))))))
  have via := (weave_difference old).mpr (by
    intro a i ea ai x u v xu xv
    obtain ⟨_,p⟩ := pairs e a e i ee ai ea
    exact incidence_unique sym p (weave_mark (pivot_flat sym carry) (pivot_transfer carry)
      ee ai ea) xu xv)
  have step := (weave_roots (Q:=Q) (e:=e) ⟨split,sym,point,resolve,carry,via,eq,law⟩).mpr roots
  exact ⟨split,sym,point,resolve,carry,step,via,eq,law⟩


/-- Recover the hypotheses on the same table from a normalized solution. -/
theorem reread_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  have cells := (recovery_tests.mp s).1
  obtain ⟨split,sym,point,resolve,carry,_,via,eq,law⟩ := weave_necessary s
  have quiet := reread_reciprocal sym (pivot_transfer carry)
  have old := And.intro split (And.intro sym (And.intro point (And.intro resolve
    (And.intro carry (And.intro (weave_old via) (And.intro eq law))))))
  have comm : hs_pair_order Q := (weave_prior old).1
  exact ⟨cells,cancel_fixed point,fun k x i _ => quiet k x i,(reread_transpose cells).mpr comm,
    split,eq,law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishSilent
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Only compare two completed evaluations. Specializing at the
    blank forces a point over the unit with silent second reading
    to represent the unit. -/
theorem finish_fix (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xe : Q x e)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) : Contact.Row Q x e := by
  apply single_pin sym flat reg split resolve ee xe
  intro k ke
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply (reach_contact sym resolve x k).resolve_right
  intro no
  apply reach_off sym flat reg target ee fe (.inl am_refl) (.inl am_refl) ee fs
  right
  rintro ⟨d,ed,fd⟩
  exact no ((law f d quiet (sym _ _ ed) (sym _ _ fd) k o e x ke (corner_one zero fe)
    (reach_read sym flat ee (.inl am_refl) xe ee) silent).mpr ee)


/-- Equalize d with the blank. Its silent reference must see the
    unit, otherwise d is the unit but also meets a silent point.
    The resulting witness is the only inverse needed here. -/
theorem finish_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (de : Q d e) (df : Q d f) :
    ∃ n, CrossReading Q e f d e n o := by
  obtain ⟨k,t,kt,same⟩ := eq d o
  have silent (b : X) (kb : Contact.A Q k b) (db : Q d b) := zero b ((same b kb).mp db)
  rcases resolve e k with ⟨i,ei,ki⟩|⟨a,z,ka⟩
  · obtain ⟨x,kx,ex⟩ := reg _ _ _ _ (sym _ _ ki) ee (local_incidence ei)
    have xo : Contact.Agree Q d x o := fun b db =>
      ⟨fun xb => (reach_quiet sym flat reg de silent db kx (sym _ _ xb)).elim,fun ob => (zero b ob).elim⟩
    obtain ⟨u,fu,xu⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
    obtain ⟨n,en,un⟩ := reach_project sym flat reg resolve de u
    exact ⟨n,.inl am_refl,en,.inr (fun ⟨j,_,oj⟩ => zero j oj),u,x,fu,un,
        reach_read sym flat ee (.inl am_refl) (sym _ _ ex) ee,xu,xo⟩
  have row := finish_fix sym flat reg target split resolve zero ee law
    (fun b eb kb => z b ((ka b eb).mp kb)) kt de silent
  exact (quiet e (.inl am_refl) (sym _ _ ((row f).mp df))).elim


/-- A live row cannot be invisible from both axes. The two final
    answers on the same contact would be positive and negative. -/
theorem finish_double (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (fs : Q f s) (xt : Q x t)
    (silent : ∀ b, Contact.A Q f b → ¬ Q x b) (miss : ∀ b, Contact.A Q e b → ¬ Q x b) : False := by
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    reach_quiet sym flat reg fs quiet fb (.inl am_refl) (sym _ _ eb)
  apply reach_off sym flat reg target fs quiet (.inl am_refl) (.inl am_refl) fs ee
  right
  rintro ⟨d,fd,ed⟩
  have de := sym _ _ ed
  have df := sym _ _ fd
  obtain ⟨n,inv⟩ := finish_inverse sym flat reg target split resolve zero ee law eq quiet de df
  have rule := law f d quiet de df
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have ke := sym _ _ ek
  have xo : Contact.Agree Q e x o :=
    fun i ei => ⟨fun hit => (miss i ei hit).elim,fun hit => (zero i hit).elim⟩
  exact zero e (sym _ _ ((rule k n o x ke inv xo silent).mp (sym _ _ xk)))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishCross
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A common reading of two live axis points must be positive.
    Otherwise its reference would be invisible to both axes. -/
theorem finish_joint (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (ee : Q e e) (fs : Q f s)
    (visible : ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) (ai : Q a i) (bj : Q b j) :
    ∃ l, Q a l ∧ Q b l := by
  obtain ⟨k,t,kt,same⟩ := eq a b
  rcases resolve k a with ⟨l,kl,al⟩|⟨o,z,h⟩
  · exact ⟨l,al,(same l kl).mp al⟩
  have ak (u : X) (ku : Contact.A Q k u) (au : Q a u) := z u ((h u ku).mp au)
  have bk (u : X) (ku : Contact.A Q k u) (bu : Q b u) := ak u ku ((same u ku).mpr bu)
  exact (visible k t kt
    (fun u fu ku => reach_quiet sym flat reg bj bk ((flat _ _ _ _ fs bj fb u).mp fu)
      (.inl am_refl) (sym _ _ ku))
    (fun u eu ku => reach_quiet sym flat reg ai ak ((flat _ _ _ _ ee ai ea u).mp eu)
      (.inl am_refl) (sym _ _ ku))).elim


/-- Realize two specified readings without assuming the existence
    of a step. Blank inputs are handled on their own axes. -/
theorem finish_cross (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (ee : Q e e) (fs : Q f s)
    (visible : ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) :
    ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b := by
  rcases cases a with za|⟨i,ai⟩
  · exact ⟨b,fun u eu => ⟨fun bu => (reach_quiet sym flat reg fs quiet fb eu bu).elim,
      fun au => (za u au).elim⟩,fun _ _ => Iff.rfl⟩
  rcases cases b with zb|⟨j,bj⟩
  · exact ⟨a,fun _ _ => Iff.rfl,fun u fu =>
      ⟨fun au => (reach_quiet sym flat reg fs quiet fu ea (sym _ _ au)).elim,
       fun bu => (zb u bu).elim⟩⟩
  obtain ⟨u,au,hit⟩ := target a i ai
  obtain ⟨v,bv,seen⟩ := target b j bj
  have eu := (flat _ _ _ _ ee ai ea u).mpr au
  have fv := (flat _ _ _ _ fs bj fb v).mpr bv
  obtain ⟨x,ux,vx⟩ := finish_joint sym flat reg resolve eq ee fs visible eu fv
    (sym _ _ hit) (sym _ _ seen)
  exact ⟨x,reach_read sym flat ee eu (sym _ _ ux) hit,
    reach_read sym flat fs fv (sym _ _ vx) seen⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishOutput
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Construct the final reading on the left using the original
    second coordinate. There is no need to find another one. -/
theorem finish_left (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (ke : Q k e) (eu : Contact.A Q e u) (read : CrossReading Q e f k a b z) :
    ∃ v, CrossReading Q e f k u b v := by
  obtain ⟨_,eb,_,t,_,ft,tb,_⟩ := read
  obtain ⟨y,yu,yt⟩ := cross u t eu ft
  obtain ⟨v,ev,yv⟩ := reach_project sym flat reg resolve ke y
  exact ⟨v,eu,eb,ev,t,y,ft,tb,yu,yt,yv⟩


/-- The right side always evaluates at a joint contact. -/
theorem finish_right (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (de : Q d e) (df : Q d f) (ea : Contact.A Q e a) :
    ∃ w, CrossReading Q e f d e a w := by
  obtain ⟨t,ft,at'⟩ := reach_project sym flat reg resolve df a
  obtain ⟨q,qe,qt⟩ := cross e t (.inl am_refl) ft
  obtain ⟨w,ew,qw⟩ := reach_project sym flat reg resolve de q
  exact ⟨w,.inl am_refl,ea,ew,t,q,ft,fun i di => (at' i di).symm,qe,qt,qw⟩


/-- Direct construction of the displacement at every joint contact.
    Neither evaluation order nor a selected solution is used here. -/
theorem finish_anchor (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (ee : Q e e) (de : Q d e) (df : Q d f) (x : X) :
    ∃ y, LocalAnchor Q e f d x y := by
  obtain ⟨a,ea,xa⟩ := reach_project sym flat reg resolve ee x
  obtain ⟨b,fb,xb⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
  obtain ⟨u,_,_,eu,t,c,ft,ta,ce,ct,cu⟩ := finish_right sym flat reg resolve cross de df ea
  obtain ⟨y,yu,yb⟩ := cross u b eu fb
  exact ⟨y,fun i fi => (xb i fi).trans (yb i fi).symm,a,t,c,u,ea,xa,ft,
    fun i di => (ta i di).symm,(ce e (.inl am_refl)).mpr ee,fun i fi => (ct i fi).symm,
    eu,fun i di => (cu i di).symm,yu⟩


/-- Completed agreement now implies equality of the two sets
    of possible answers, including all names of every answer. -/
theorem finish_complete (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cross : ∀ a b, Contact.A Q e a → Contact.A Q f b →
      ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b)
    (de : Q d e) (df : Q d f)
    (rule : ∀ k a b z u v w, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v →
      CrossReading Q e f d e z w → Contact.Row Q v w) :
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  intro k a b z u v ke az au
  obtain ⟨i,hi⟩ := finish_left sym flat reg resolve cross ke au.2.2.1 az
  obtain ⟨j,hj⟩ := finish_right sym flat reg resolve cross de df az.2.2.1
  exact ⟨fun hv => corner_name hj am_refl am_refl (am_rev (rule k a b z u v j ke az au hv hj)),
    fun hv => corner_name hi am_refl am_refl (rule k a b z u i v ke az au hi hv)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishMatch
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Every first-axis value reports itself at a reference meeting e. -/
theorem finish_name (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (ke : Q k e) (ea : Contact.A Q e a) : RawRead Q e k a a := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym ee).mp whole).1
  rcases contact_reach sym ee run (frame_direction.mp ea) with z|⟨_,_,p,h⟩
  · exact reread_null sym z z
  exact reread_value sym ee run ((raw_contact sym ee whole k e).mp ke) (repeat_paired.mpr p) h h


/-- Geometric and cell descriptions of the very same report. -/
theorem finish_tag (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (quiet : ∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) :
    ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have run := ((raw_whole sym ee).mp whole).1
  intro k x a ke
  have same := reread_agree sym (reread_orbit cells quiet) k e x a ke
  exact ⟨fun h => ⟨h.1,same.mp (raw_chain h.2.1 (raw_flip (finish_name cells ke h.1).2.1))⟩,
    fun h => raw_of_match sym ee run h.1 (raw_chain (same.mpr h.2) (finish_name cells ke h.1).2.1)⟩


/-- Put the same first-axis input on both sides. Only the
    identity comparison on the outputs is needed for visibility. -/
theorem finish_weak (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u) := by
  obtain ⟨_,ee,whole⟩ := self_return_iff.mp cells
  rintro f d quiet de df k a u y ke ⟨_,ea,eu,t,p,ft,ta,pe,pt,pu⟩ yu silent
  have af : Contact.Agree Q f a y := fun i fi =>
    ⟨fun ai => (reach_quiet sym flat reg (sym _ _ df) quiet fi ea (sym _ _ ai)).elim,
      fun yi => (silent i fi yi).elim⟩
  have hit := (pe e (.inl am_refl)).mpr ee
  have dt := ((tag d t a de).mpr ⟨ea,ta⟩).2.1
  have dp := (tag d p u de).mpr ⟨eu,pu⟩
  have dy := raw_chain dp.2.1 (raw_flip ((tag e y u ee).mpr ⟨eu,yu⟩).2.1)
  have ds := raw_chain dt (raw_flip (finish_name cells ke ea).2.1)
  have out := law f d quiet de df k a y p p t t ke hit hit ft ft af pt pt dt dy ds
  exact raw_chain out dp.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) k e rfl rfl

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishCompare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Equal readings of aligned inputs give equal rows if the
    reference contacts a member of their direction. -/
theorem finish_separate (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ik : Q i k) (ia : Contact.A Q i a) (ib : Contact.A Q i b)
    (ab : Contact.Agree Q k a b) : Contact.Row Q a b := by
  have go {u v : X} (iu : Contact.A Q i u) (iv : Contact.A Q i v)
      (same : Contact.Agree Q k u v) (j : X) (uj : Q u j) : Q v j := by
    obtain ⟨t,kt,ut⟩ := reg i u k j ik uj iu
    have uv := (flat i u k j ik uj iu v).mp iv
    exact (ge_touch (frame_direction.mp uv) ut ((same t kt).mp ut) j).mp uj
  exact fun j => ⟨go ia ib ab j,go ib ia (fun t kt => (ab t kt).symm) j⟩


/-- Even if the two evaluations originally used different
    representatives of the second reading, they agree. If k cannot
    see f, k itself represents e and the second input is irrelevant. -/
theorem finish_compare (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (test : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q)
    (run : Contact.Reproduce Q e) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v w, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v →
      CrossReading Q e f d e z w → Contact.Row Q v w := by
  rintro f d quiet de df k a b z u v w ke
    ⟨ea,_,ez,r,x,fr,rb,xa,xr,xz⟩ ⟨_,_,eu,t,p,ft,ta,pe,pt,pu⟩
    ⟨_,_,ev,l,y,fl,lb,yu,yl,yv⟩ ⟨_,_,ew,s,q,fs,sz,qe,qs,qw⟩
  have ka := (tag k x z ke).mpr ⟨ez,xz⟩
  have kv := (tag k y v ke).mpr ⟨ev,yv⟩
  have dw := (tag d q w de).mpr ⟨ew,qw⟩
  have dp := (tag d p u de).mpr ⟨eu,pu⟩
  have dt := ((tag d t a de).mpr ⟨ea,ta⟩).2.1
  have ds := ((tag d s z de).mpr ⟨ez,sz⟩).2.1
  have ex := (tag e x a ee).mpr ⟨ea,xa⟩
  have ey := (tag e y u ee).mpr ⟨eu,yu⟩
  have same : Contact.Match Q k y d q := by
    rcases resolve f k with ⟨i,fi,ki⟩|⟨j,empty,kj⟩
    · have il := flat f i d k (sym _ _ df) (sym _ _ ki) fi
      have rl := finish_separate flat reg (sym _ _ ki) ((il r).mp fr) ((il l).mp fl)
        (fun j kj => (rb j kj).trans (lb j kj).symm)
      have xy : Contact.Agree Q f x y :=
        fun j fj => (xr j fj).trans ((rl j).trans (yl j fj).symm)
      exact test f d quiet de df k x y p q t s ke ((pe e (.inl am_refl)).mpr ee)
        ((qe e (.inl am_refl)).mpr ee) ft fs xy pt qs (raw_chain dt (raw_flip ex.2.1))
        (raw_chain dp.2.1 (raw_flip ey.2.1)) (raw_chain ds (raw_flip ka.2.1))
    have row := finish_fix sym flat reg target split resolve zero ee law quiet (sym _ _ df)
      ke (fun j fj h => empty j ((kj j fj).mp h))
    have fe (j : X) (fj : Contact.A Q f j) (ej : Q e j) :=
      reach_quiet sym flat reg (sym _ _ df) quiet fj (.inl am_refl) (sym _ _ ej)
    have left {m n : X} (en : Contact.A Q e n) (mn : Contact.Agree Q e m n) :
        Contact.Match Q k m e n :=
      ((tag k m n ke).mpr ⟨en,fun j kj => mn j ((flat k e e e ke ee (.inl (am_rev row)) j).mp kj)⟩).2.1
    have au : Contact.Agree Q f a u :=
      fun j fj => ⟨fun h => (reach_quiet sym flat reg ee fe ea fj h).elim,
        fun h => (reach_quiet sym flat reg ee fe eu fj h).elim⟩
    have ko := left ea (show Contact.Agree Q e a a from fun _ _ => Iff.rfl)
    have ku := left eu (show Contact.Agree Q e u u from fun _ _ => Iff.rfl)
    have oa := raw_chain (raw_flip (left ea xa)) ka.2.1
    have out := test f d quiet de df k a u p q t s ke
      ((pe e (.inl am_refl)).mpr ee) ((qe e (.inl am_refl)).mpr ee)
      ft fs au pt qs dt dp.2.1 (raw_chain ds (raw_flip (raw_chain ko oa)))
    exact raw_chain (left eu yu) (raw_chain (raw_flip ku) out)
  exact raw_unique sym ee run kv (raw_of_match sym ee run ew (raw_chain same dw.2.1))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishBack
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Recover the cell comparison directly from the old set equality.
    No witnesses for the missing sides are assumed here. -/
theorem finish_back (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (zero : Origin Q o) (ee : Q e e) (whole : WholeReading Q e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  intro f d quiet de df k x y p q t s ke pe qe ft fs xy pt qs dt dp ds
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,xa⟩ := total e x
  obtain ⟨l,fl,xl⟩ := reach_self sym flat reg resolve target (sym _ _ df) x
  obtain ⟨b,rb⟩ := total k l
  obtain ⟨z,xz⟩ := total k x
  obtain ⟨u,yu⟩ := total e y
  obtain ⟨v,yv⟩ := total k y
  obtain ⟨w,qw⟩ := total d q
  have r := law f d quiet de df
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) :=
    reach_quiet sym flat reg (sym _ _ df) quiet fi (.inl am_refl) (sym _ _ ei)
  have az : CrossReading Q e f k a b z :=
    ⟨xa.1,rb.1,xz.1,l,x,fl,((tag k l b ke).mp rb).2,((tag e x a ee).mp xa).2,xl,
      ((tag k x z ke).mp xz).2⟩
  have au : CrossReading Q e f d e a u :=
    ⟨.inl am_refl,xa.1,yu.1,t,p,ft,
      ((tag d t a de).mp (raw_of_match sym ee run xa.1 (raw_chain dt xa.2.1))).2,
      reach_read sym flat ee (.inl am_refl) pe ee,pt,
      ((tag d p u de).mp (raw_of_match sym ee run yu.1 (raw_chain dp yu.2.1))).2⟩
  have uv : CrossReading Q e f k u b v :=
    ⟨yu.1,rb.1,yv.1,l,y,fl,((tag k l b ke).mp rb).2,((tag e y u ee).mp yu).2,
      fun i fi => (xy i fi).symm.trans (xl i fi),((tag k y v ke).mp yv).2⟩
  have zw : CrossReading Q e f d e z w :=
    ⟨.inl am_refl,xz.1,qw.1,s,q,fs,
      ((tag d s z de).mp (raw_of_match sym ee run xz.1 (raw_chain ds xz.2.1))).2,
      reach_read sym flat ee (.inl am_refl) qe ee,qs,((tag d q w de).mp qw).2⟩
  have vw := reach_unique sym flat reg target zero ee fe r z v w ((r k a b z u v ke az au).mp uv) zw
  exact raw_chain (reread_rename sym ee run yv vw).2.1 (raw_flip qw.2.1)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishStep
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single contact at the final evaluation, restricted to a
    blank second reading, already supplies all the displacements.
    The second direction can be any live perpendicular direction. -/
theorem finish_small (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u)) :
    (∃ o, Origin Q o) ∧
    (∃ f s, (∀ t, Contact.A Q e t → ¬ Q f t) ∧ Q f s) ∧
    ∀ f s, (∀ t, Contact.A Q e t → ¬ Q f t) → Q f s →
      (∃ d, Q d e ∧ Q d f) ∧
      (∀ a b, Contact.A Q e a → Contact.A Q f b →
        ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b) ∧
      (∀ d, Q d e → Q d f → ∀ x, ∃ y, LocalAnchor Q e f d x y) ∧
      ∀ x, ∃ y, LocalStep Q e f x y := by
  obtain ⟨cells,fixed,quiet,split,eq,law⟩ := h
  obtain ⟨sym,ee,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  obtain ⟨i,j,ij,same⟩ := eq e o
  have perp (t : X) (et : Contact.A Q e t) (it : Q i t) :=
    reach_quiet sym flat reg ee (fun b ib eb => zero b ((same b ib).mp eb))
      et (.inl am_refl) (sym _ _ it)
  refine ⟨⟨o,zero⟩,⟨i,j,perp,ij⟩,?_⟩
  intro f s silent fs
  have vis := fun x t (xt : Q x t) =>
    finish_double sym flat reg target split resolve zero ee law eq silent fs xt
  have cross := fun a b (ea : Contact.A Q e a) (fb : Contact.A Q f b) =>
    finish_cross sym flat reg target resolve (reach_cases point resolve) eq silent ee fs vis ea fb
  obtain ⟨d,ed,fd⟩ := finish_joint sym flat reg resolve eq ee fs vis
    (.inl am_refl) (.inl am_refl) ee fs
  have de := sym _ _ ed
  have df := sym _ _ fd
  have anchor := fun d (de : Q d e) (df : Q d f) =>
    finish_anchor sym flat reg target resolve cross ee de df
  refine ⟨⟨d,de,df⟩,cross,anchor,?_⟩
  intro x
  obtain ⟨y,hy⟩ := anchor d de df x
  exact ⟨y,d,de,df,hy⟩


/-- The step uses neither the order of the two unit readings
    nor the full two-way composition condition. -/
theorem finish_step (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∃ o, Origin Q o) ∧
    (∃ f s, (∀ t, Contact.A Q e t → ¬ Q f t) ∧ Q f s) ∧
    ∀ f s, (∀ t, Contact.A Q e t → ¬ Q f t) → Q f s →
      (∃ d, Q d e ∧ Q d f) ∧
      (∀ a b, Contact.A Q e a → Contact.A Q f b →
        ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b) ∧
      (∀ d, Q d e → Q d f → ∀ x, ∃ y, LocalAnchor Q e f d x y) ∧
      ∀ x, ∃ y, LocalStep Q e f x y := by
  obtain ⟨cells,fixed,quiet,split,eq,test⟩ := h
  obtain ⟨sym,_,_,_,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  exact finish_small (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,
    finish_weak cells (finish_tag cells quiet) sym (pivot_flat sym carry) (pivot_transfer carry) test⟩


/-- The comparison test and equality of sets of outputs are
    equivalent before invoking the order at the unit. -/
theorem finish_translation (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)) :
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) ↔
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) := by
  obtain ⟨cells,fixed,quiet,split,eq⟩ := h
  obtain ⟨sym,ee,_,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  obtain ⟨o,zero⟩ := single_blank split resolve eq
  have target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v :=
    fun _ _ => report_internal fixed resolve
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have whole := (self_return_iff.mp cells).2.2
  have tag := finish_tag cells quiet
  refine ⟨?_,finish_back sym flat reg resolve target zero ee whole tag⟩
  intro test
  have weak := finish_weak cells tag sym flat reg test
  have compare := finish_compare sym flat reg target split resolve zero ee tag weak test
    ((raw_whole sym ee).mp whole).1
  have all := (finish_step (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,test⟩).2.2
  intro f d perp de df
  have cross := (all f d perp (sym _ _ df)).2.1
  exact finish_complete sym flat reg resolve cross de df (compare f d perp de df)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHFinishInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Normalize live directions before testing order at the unit.
    The square sends x to a, then a to the contact v of k. -/
theorem finish_normal (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    Normalizes Q := by
  obtain ⟨cells,fixed,quiet,split,eq,test⟩ := h
  have law := (finish_translation (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq⟩).mp test
  obtain ⟨cover,_⟩ := reread_paths (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq,law⟩
  obtain ⟨sym,_,_,resolve,carry,_,_,axis⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  rintro k x kx ⟨t,kt⟩ ⟨s,xs⟩
  obtain ⟨v,kv,hit⟩ := report_internal fixed resolve kt
  have xv := (pivot_flat sym carry k x t s kt xs kx v).mp kv
  obtain ⟨H,G,a,p,xa,av⟩ := ((axis x s v xs).mp xv).resolve_left (fun z => z k (sym _ _ hit))
  obtain ⟨j,sj⟩ := p.2.1.1 s
  have id := weave_id cover ((p.2.2 xa sj).mp xs)
  obtain ⟨b,ab⟩ := p.2.1.1 a
  have pair := incidence_pair sym id p av ab
  refine ⟨a,v,(p.1.2.2 av a).mp (.inl am_refl),hit,⟨pair.1.1,?_⟩,
    incidence_lift p av xa (id x)⟩
  intro u w l y z ul wl uy wz
  obtain ⟨m,lm⟩ := pair.2.1.1 l
  exact ⟨m,fun i => (pair.2.1.2.2 lm i).mp,(pair.2.2 uy lm).mp ul,(pair.2.2 wz lm).mp wl⟩


/-- Supply all seven tests to the previous theorem. -/
theorem finish_supply (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) := by
  obtain ⟨cells,fixed,quiet,pin,split,eq,test⟩ := h
  exact ⟨cells,fixed,quiet,pin,split,eq,
    (finish_translation (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq⟩).mp test⟩


/-- Use the order at the unit to construct the normalized second
    reference, the perpendicular outputs and the agreement law. -/
theorem finish_frame (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    ∃ f, Q f f ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
    (∀ x, ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  have live := sample_supply (report_supply (reach_supply
    (pivot_supply (weave_supply (reread_supply (finish_supply h))))))
  obtain ⟨x,y,xy,miss⟩ := live.2.1
  obtain ⟨r,ee,probe,join,cycle,f,o,d,c,ff,zero,fe,both,de,df,ce,dc,unit,assoc⟩ :=
    (corner_cases (silence_supply (live_supply live))).resolve_left (fun bad => miss (bad.1 x y xy))
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have quiet (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    echo_quiet sym norm ee fe et (.inl am_refl) (sym _ _ ft)
  have test := diag_tests r zero ee ff fe probe join both de df unit assoc
  have eq := diag_reflect r zero ee ff fe probe join both de df test ce dc
  obtain ⟨n,en,no⟩ := diag_predecessor r zero ee ff fe probe de df ce dc
  have slide := diag_slide r zero ee fe eq en no
  have order : hs_pair_order Q := (diag_products r ee).mpr cycle
  exact ⟨f,ff,quiet,diag_turn r zero ee ff fe probe join eq slide order de df ce dc,
    diag_agreement r zero ee ff fe probe join both de df test⟩


/-- The independent construction of displacements applies to
    the very reference used for the turn and agreement. -/
theorem finish_inputs (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨f,ff,perp,turn,keep⟩ := finish_frame h
  obtain ⟨cells,fixed,quiet,_,split,eq,test⟩ := h
  have first := And.intro cells (And.intro fixed (And.intro quiet (And.intro split (And.intro eq test))))
  have step := ((finish_step first).2.2 f f perp ff).2.2.2
  obtain ⟨sym,ee,_⟩ := self_return_iff.mp cells
  refine ⟨sym,ee,finish_normal first,f,ff,?_,keep⟩
  intro x
  obtain ⟨u,xu⟩ := step x
  obtain ⟨v,xv⟩ := turn x
  exact ⟨u,v,xu,xv⟩


theorem finish_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  obtain ⟨cells,fixed,quiet,pin,split,eq,law⟩ := reread_necessary s
  exact ⟨cells,fixed,quiet,pin,split,eq,
    (finish_translation (Q:=Q) (e:=e) ⟨cells,fixed,quiet,split,eq⟩).mpr law⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTableOwn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The old cell equation is the identity change at the mark. -/
theorem table_cells (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a := by
  intro x y
  obtain ⟨u,v,l,r,xy,all⟩ := h e x y (.inl rfl)
  exact ⟨e,u,u,v,l,r,xy,fun a => all Eq Eq (repeat_paired.mpr (sc_refl Q)) x y a rfl rfl⟩


/-- Detection transfers through cell equality, even at a reference
    without a diagonal contact. -/
theorem table_transfer (read : RawRead Q k x y a) (m : Contact.Match Q i j k a) :
    RawRead Q k i j a := by
  refine ⟨read.1,m,?_⟩
  rcases read.2.2 with z|⟨H,G,b,p,xb,by'⟩
  · exact .inl z
  obtain ⟨c,ic⟩ := p.1.1 i
  exact .inr ⟨H,G,c,p,ic,(raw_chain m (raw_flip read.2.1) H G p c b ic xb).mpr by'⟩


/-- The aligned points return their own names in their own direction
    after any paired change. -/
theorem table_own (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (p : Contact.Paired Q H G) (kt : Q k t) (ki : H k i) (xj : G x j) :
    Contact.A Q k x ↔ RawRead Q k i j x := by
  refine ⟨?_,fun r => r.1⟩
  intro kx
  obtain ⟨_,_,_,_,_,all⟩ := h k k x (.inr ⟨t,kt⟩)
  have r := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x x rfl rfl).mp ⟨kx,raw_self⟩
  exact table_transfer r ((all H G p i j x ki xj).mpr r).2


theorem table_detect (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (kt : Q k t) (xs : Q x s) (kx : Contact.A Q k x) :
    ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x :=
  ((table_own h (repeat_paired.mpr (sc_refl Q)) kt rfl rfl).mp kx).2.2.resolve_left
    (fun z => z s xs)


/-- Two detections put every live aligned point in the orbit. -/
theorem table_orbit (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  intro k x t s kt xs kx
  obtain ⟨_,_,i,p,ki,ix⟩ := table_detect h kt xs kx
  obtain ⟨_,_,j,q,kj,ji⟩ := table_detect h kt ix ((p.1.2.2 ki k).mp (.inl am_refl))
  have xj := (q.1.2.2 kj x).mp (local_incidence kx)
  have sym := (self_return_iff.mp (table_cells h)).1
  have row := ge_touch (frame_direction.mp xj) (sym _ _ ix) ji
  exact ⟨_,_,reread_names q,j,kj,am_rev row⟩


/-- A common reconstructed output under all paired changes implies
    invariance of the entire comparison table. -/
theorem table_commute (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    hs_pair_order Q := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp (table_cells h)
  apply reread_invariant.mpr
  intro H G p x y i j xi yj
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 x y
  obtain ⟨_,_,_,_,_,all⟩ := h e x y (.inl rfl)
  have out := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) x y a rfl rfl).mp ⟨r.1,r.2.1⟩
  exact raw_chain r.2.1 (raw_flip ((all H G p i j a xi yj).mpr out).2)


/-- Point recognition, reciprocal perpendicularity and order
    at the unit follow from universal return. -/
theorem table_recover (h : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) := by
  have cells := table_cells h
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have quiet := (reread_directions cells).2.1.mpr (table_orbit h)
  have diag : ∀ x a, RawRead Q e x x a → (Origin Q a ↔ Origin Q x) := by
    intro x a r
    constructor
    · intro za j xj
      obtain ⟨H,G,i,p,xi,ix⟩ := table_detect h xj xj (.inl am_refl)
      obtain ⟨s,es⟩ := p.1.1 e
      exact za s (sym _ _ ((r.2.1 H G p i s xi es).mp ix))
    intro zx
    rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
    · exact z
    exact (zx i (sym _ _ ix)).elim
  have point := reread_recognize sym ((raw_whole sym ee).mp whole).2 diag
  exact ⟨cells,cancel_fixed point,quiet,(reread_transpose cells).mpr (table_commute h)⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTableReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A detected comparison at the mark has a name at every live
    reference. Pull back two positive entries under the same test. -/
theorem table_read (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (x y : X) :
    ∃ a, RawRead Q k x y a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 x y
  rcases r.2.2 with z|⟨H,G,i,p,xi,iy⟩
  · exact ⟨a,(reread_null (e:=k) (a:=k) sym z z).1,
      raw_chain r.2.1 (reread_null (e:=k) (a:=e) sym z z).2.1,.inl z⟩
  obtain ⟨j,kj⟩ := p.1.1 k
  obtain ⟨b,tb⟩ := p.2.1.1 t
  obtain ⟨u,ju,hit⟩ := report_internal fixed resolve ((p.2.2 kj tb).mp kt)
  have ku := local_incidence ((p.1.2.2 kj u).mpr (local_incidence ju))
  have m := raw_chain ((raw_contact sym ee whole i y).mp iy).2.1
    (raw_flip ((raw_contact sym ee whole j u).mp hit).2.1)
  exact ⟨u,ku,raw_transpose sym (raw_second (raw_transpose sym m)
    (sc_swap sym (repeat_paired.mp p)) xi kj),.inr ⟨H,G,i,p,xi,iy⟩⟩


/-- An aligned name is reported by the cell carrying that name. -/
theorem table_named (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (ka : Contact.A Q k a) :
    RawRead Q k k a a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  obtain ⟨sym,_,point,resolve,carry,_⟩ := reread_recover (Q:=Q) (e:=e) ⟨cells,fixed,quiet⟩
  refine ⟨ka,raw_self,?_⟩
  rcases reach_cases point resolve a with za|⟨i,ai⟩
  · exact .inl za
  obtain ⟨j,aj,hit⟩ := report_internal fixed resolve ai
  have kj := (pivot_flat sym carry k a t i kt ai ka j).mpr aj
  obtain ⟨_,_,p,r⟩ := reread_orbit cells quiet k j t a kt (sym _ _ hit) kj
  exact .inr ⟨_,_,j,p,r,sym _ _ hit⟩


/-- The two opposite readings can always begin at the chosen
    reference, even if it does not contact itself. -/
theorem table_opposite (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) (kt : Q k t) (ka : Contact.A Q k a) :
    ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧ Contact.Match Q v u k a := by
  obtain ⟨cells,fixed,quiet⟩ := h
  have sym := (self_return_iff.mp cells).1
  rcases (reread_axis cells quiet fixed k t a kt).mp ka with za|⟨H,G,u,p,ku,ua⟩
  · have r : RawRead Q k k a a := reread_null sym za za
    have m := raw_transpose sym (reread_null (e:=a) (a:=k) sym za za).2.1
    have n := (reread_null (e:=k) (a:=a) sym za za).2.1
    exact ⟨a,a,r,⟨ka,raw_chain m n,.inl za⟩,n⟩
  have old := And.intro cells (And.intro fixed quiet)
  obtain ⟨v,r⟩ := table_read old kt u k
  have m := raw_flip (raw_transpose sym r.2.1)
  exact ⟨u,v,table_named old kt ((p.1.2.2 ku k).mp (.inl am_refl)),r,
    raw_second m (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ku ua⟩


theorem table_return :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) := by
  refine ⟨table_recover,?_⟩
  rintro ⟨cells,fixed,quiet,order⟩ k x y live
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  obtain ⟨t,kt⟩ := live.elim (fun h => h.symm ▸ (show ∃ t, Q e t from ⟨e,ee⟩)) (fun h => h)
  have old := And.intro cells (And.intro fixed quiet)
  obtain ⟨a,r⟩ := table_read old kt x y
  obtain ⟨u,v,ku,uv,vu⟩ := table_opposite old kt r.1
  have m := raw_chain r.2.1 (raw_flip vu)
  have unit := m Eq Eq (repeat_paired.mpr (sc_refl Q)) x v rfl rfl
  refine ⟨u,v,ku,uv,(Iff.intro (sym y x) (sym x y)).trans
    (unit.trans (raw_contact sym ee whole v u)),?_⟩
  intro H G p i j b xi yj
  have inv := reread_invariant.mp ((reread_transpose cells).mp order) H G p x y i j xi yj
  have back := raw_chain (raw_flip m) inv
  exact ⟨fun h => table_transfer (table_named old kt h.1) (raw_chain back h.2),
    fun h => ⟨h.1,raw_chain (raw_flip back) h.2.1⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTableVisible
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem table_common (eq : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) :
    ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y := by
  intro x y
  obtain ⟨k,i,_,ki,_,same⟩ := eq x y
  exact ⟨k,i,ki,same⟩


/-- One negative entry yields a blank. A live nonunit report
    first gives disjoint rows, whose common reading is blank. -/
theorem table_blank (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t))
    (eq : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) : ∃ o, Origin Q o := by
  obtain ⟨_,ee,point,resolve,_⟩ := reread_recover h
  obtain ⟨k,_,j,_,miss,_⟩ := eq e e
  obtain ⟨sym,_,whole⟩ := self_return_iff.mp h.1
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 k j
  rcases reach_cases point resolve a with z|⟨i,ai⟩
  · exact ⟨a,z⟩
  rcases r.1 with ae|off
  · exact (miss ((raw_contact sym ee whole k j).mpr
      (reread_rename sym ee ((raw_whole sym ee).mp whole).1 r ae))).elim
  exact single_blank ⟨e,a,e,i,ee,ai,off⟩ resolve (table_common eq)


/-- Equalities on a degenerate rectangle rule out a live point
    invisible to both axes. No disjoint pair is assumed. -/
theorem table_visible (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (ee : Q e e) (zero : Origin Q o) (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y))
    (fs : Q f s) (quiet : ∀ t, Contact.A Q e t → ¬ Q f t) :
    ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False := by
  intro x t xt no miss
  apply reach_off sym flat reg target xt miss (.inl am_refl) (.inl am_refl) xt ee
  right
  rintro ⟨k,xk,ek⟩
  have xf : Contact.Agree Q f o x := fun b fb =>
    ⟨fun ob => (zero b ob).elim,fun xb => (no b fb xb).elim⟩
  have xe : Contact.Match Q e o e x := by
    intro H G p u v eu ev
    exact ⟨fun uo => (zero u (sym _ _ uo)).elim,fun vx =>
      (miss v ((p.1.2.2 ev e).mp (.inl am_refl)) (sym _ _ vx)).elim⟩
  have m : Contact.Match Q e o k o := (reread_null sym zero zero (a:=e) (e:=k)).2.1
  have same := (rect f s fs quiet e k o o o o o x ee (sym _ _ ek)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) xf (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) raw_self m).mp xe
  exact zero e (sym _ _ ((same Eq Eq (repeat_paired.mpr (sc_refl Q)) e k rfl rfl).mpr
    (sym _ _ xk)))


/-- A self-contact at the joint point would identify a positive
    reading with the blank on the opposite edge of the rectangle. -/
theorem table_diagonal (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y))
    (quiet : ∀ t, Contact.A Q e t → ¬ Q f t)
    (fe : ∀ t, Contact.A Q f t → ¬ Q e t)
    (ff : Q f f) (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  have eo : Contact.Agree Q f e o := fun b fb =>
    ⟨fun eb => (fe b fb eb).elim,fun ob => (zero b ob).elim⟩
  have of' : Contact.Agree Q e o f := fun b eb =>
    ⟨fun ob => (zero b ob).elim,fun fb => (quiet b eb fb).elim⟩
  have ed := (frame_directional sym).mpr (rb_shift_meet sym ee de)
  have fd := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  have one := ((raw_contact sym ee whole d e).mp de).2.1
  have two := raw_chain ((raw_contact sym ee whole d d).mp dd).2.1 (raw_flip one)
  have blank : Contact.Match Q d o e o := (reread_null sym zero zero).2.1
  have impossible := (rect f f ff quiet d d e o d f e o de de eo fd eo ed of' one two).mp blank
  exact zero d (sym _ _ ((impossible Eq Eq (repeat_paired.mpr (sc_refl Q)) d d rfl rfl).mp df))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTableSplit
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Construct the missing live diagonal. Either the perpendicular
    reference itself misses, or a joint point with e does. -/
theorem table_missing (h : ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∃ x y, Q x y ∧ ¬ Q x x := by
  obtain ⟨first,common,rect⟩ := h
  obtain ⟨sym,ee,_,resolve,carry,_⟩ := reread_recover first
  obtain ⟨o,zero⟩ := table_blank first common
  have eq := table_common common
  obtain ⟨f,s,fs,same⟩ := eq e o
  rcases reach_contact sym resolve f f with ff|miss
  · have flat := pivot_flat sym carry
    have reg := pivot_transfer carry
    have fe (t : X) (ft : Contact.A Q f t) (et : Q e t) := zero t ((same t ft).mp et)
    have quiet (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
      reach_quiet sym flat reg ee fe et (.inl am_refl) (sym _ _ ft)
    have visible := table_visible sym flat reg (fun _ _ => report_internal first.2.1 resolve)
      ee zero rect fs quiet
    obtain ⟨d,ed,fd⟩ := finish_joint sym flat reg resolve eq ee fs visible
      (.inl am_refl) (.inl am_refl) ee fs
    have de := sym _ _ ed
    have df := sym _ _ fd
    exact ⟨d,e,de,table_diagonal sym ee (self_return_iff.mp first.1).2.2 zero rect quiet fe ff de df⟩
  exact ⟨f,s,fs,miss⟩


theorem table_split (h : ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t := by
  obtain ⟨sym,_,point,resolve,_⟩ := reread_recover h.1
  exact single_split sym point resolve (table_missing h)


/-- The old comparison is the rectangle with one edge silent on e
    and the opposite edge contacting e. -/
theorem table_composition (first : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t))
    (rect : ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  obtain ⟨sym,ee,_,_,carry,_⟩ := reread_recover first
  intro f d quiet de df k x y p q t s ke pe qe ft fs xy pt qs dt dp ds
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have ts : Contact.Agree Q e t s := fun j ej =>
    ⟨fun tj => (reach_quiet sym flat reg (sym _ _ df) quiet ft ej tj).elim,
     fun sj => (reach_quiet sym flat reg (sym _ _ df) quiet fs ej sj).elim⟩
  have pq := reach_read sym flat ee (.inl am_refl) pe qe
  exact raw_flip ((rect f d (sym _ _ df) quiet d k t p s q x y de ke
    (fun j fj => (pt j fj).symm) (fun j fj => (qs j fj).symm) xy ts pq dt ds).mp dp)


/-- Construct the seven earlier tests, including nontriviality,
    before introducing any displacement or frame. -/
theorem table_supply (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ∧
    (∀ a b x y z, RawRead Q e a e x → RawRead Q e b e y →
      (RawRead Q e a y z ↔ RawRead Q e b x z)) ∧
    (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q := by
  obtain ⟨back,common,rect⟩ := h
  obtain ⟨cells,fixed,quiet,pin⟩ := table_recover back
  have first := And.intro cells (And.intro fixed quiet)
  exact ⟨cells,fixed,quiet,pin,table_split ⟨first,common,rect⟩,
    table_common common,table_composition first rect⟩


theorem table_inputs (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  finish_inputs (table_supply h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTableShift
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem table_agree (sym : ∀ x y, Q x y → Q y x)
    (m : Slide Q f M) (ke : Q k e) (xu : M x u) (yv : M y v)
    (same : Contact.Agree Q k x y) : Contact.Agree Q k u v :=
  (frame_directional sym).mpr
    ((m.toParallel.compare (fun z => z e ke) xu yv).mp ((frame_directional sym).mp same))


/-- Any two points with a common transverse reading are connected by
    one of the slides recovered from the marked solution. -/
theorem table_move (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o) (slide : Slide Q f T)
    (oe : T o e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (tp : Contact.Agree Q f t p) : ∃ M, Slide Q f M ∧ M t p := by
  have run := ((raw_whole sym ee).mp whole).1
  obtain ⟨a,ea,ta⟩ := raw_projection sym ee whole t
  obtain ⟨b,eb,pb⟩ := raw_projection sym ee whole p
  obtain ⟨_,A,ma,oa,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) o
  obtain ⟨_,B,mb,ob,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp eb) o
  have n := axis_slide_chain (axis_slide_back ma) mb
  obtain ⟨w,h⟩ := n.toParallel.total t
  have same := table_agree sym n ee h (show ∃ y, A y a ∧ B y b from ⟨o,oa,ob⟩) ta
  have keep := (frame_directional sym).mpr (n.along h)
  have row := both w p (fun i ei => (same i ei).trans (pb i ei).symm)
    (fun i fi => (keep i fi).symm.trans (tp i fi))
  exact ⟨_,axis_slide_sat n,w,h,row⟩


/-- Transfer a matching comparison through one slide, using its value on
    the marked axis as the shared witness. -/
theorem table_carry (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (de : Q d e) (ke : Q k e) (tp : M t p) (xy : M x y)
    (dt : Contact.Match Q d t k x) : Contact.Match Q d p k y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,h⟩ := total d t
  have kx := raw_of_match sym ee run h.1 (raw_chain (raw_flip dt) h.2.1)
  obtain ⟨b,ab⟩ := m.toParallel.total a
  have keep := (frame_directional sym).mpr (m.along ab)
  have eb := (axis b).mp (fun i fi => (keep i fi).symm.trans ((axis a).mpr h.1 i fi))
  have dp := (tag d p b de).mpr ⟨eb,table_agree sym m de tp ab ((tag d t a de).mp h).2⟩
  have ky := (tag k y b ke).mpr ⟨eb,table_agree sym m ke xy ab ((tag k x a ke).mp kx).2⟩
  exact raw_chain dp.2.1 (raw_flip ky.2.1)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTableRectangle
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Necessity only. In a solution the two opposite edges are realized by
    the same slide. At either end the two readings determine the output row. -/
theorem table_rectangle (sol : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  have norm := (normalize_criterion.mp sol).2.2.1
  obtain ⟨_,_,_,s⟩ := sol
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,_,m,fy,ye⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fy ye
  have ff := (rot.1.edge fe fe).mpr ee
  have probe (k x : X) : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
    rcases resolve k x with h|⟨_,z,h⟩
    · exact .inl h
    exact .inr (fun i ki xi => z i ((h i ki).mp xi))
  have unlit (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    off f e fe b (local_incidence fb) (sym _ _ eb)
  have perp := silence_perp (echo_contact.mp ⟨sym,norm⟩) zero ee ff unlit probe both
  intro l i li miss d k t p a q x y de ke tp aq xy ta pq dt da
  have line := echo_line sym norm ff ((perp l).2.mpr miss) li
  have convertLine {u v : X} (h : Contact.Agree Q l u v) : Contact.Agree Q f u v :=
    fun b fb => h b ((line b).mp fb)
  obtain ⟨M,n,h⟩ := table_move sym ee whole zero slide oe both (convertLine tp)
  obtain ⟨w,aw⟩ := n.toParallel.total a
  have pw := table_agree sym n ee h aw ta
  have af := (frame_directional sym).mpr (n.along aw)
  have wq := both w q (fun b eb => (pw b eb).symm.trans (pq b eb))
    (fun b fb => (af b fb).symm.trans (convertLine aq b fb))
  obtain ⟨z,xz⟩ := n.toParallel.total x
  have tag := finish_tag cells quiet
  have axis := local_polar sym ee whole rot fe both
  have left := table_carry sym ee whole tag axis n de ee h xz dt
  have right := table_carry sym ee whole tag axis (axis_slide_sat n) de ke
    (show ∃ j, M a j ∧ SameRow Q j q from ⟨w,aw,wq⟩)
    (show ∃ j, M x j ∧ SameRow Q j z from ⟨z,xz,am_refl⟩) da
  have xf := (frame_directional sym).mpr (n.along xz)
  have zf : Contact.Agree Q f z y :=
    fun b fb => (xf b fb).symm.trans (convertLine xy b fb)
  have update {u b : X} (be : Q b e) (old : Contact.Match Q d u b z)
      (new : Contact.Match Q d u b y) : Contact.Row Q z y := by
    have eq := (reread_agree sym (reread_orbit cells quiet) b e z y be).mp
      (raw_chain (raw_flip old) new)
    exact early_separate_f sym ee zero rot fe run cover slide oe be
      ((frame_directional sym).mp zf) ((frame_directional sym).mp eq)
  have rename {u b : X} (old : Contact.Match Q d u b z) (row : Contact.Row Q z y) :
      Contact.Match Q d u b y :=
    fun H G pair i j di bj => (old H G pair i j di bj).trans
      ⟨fun jz => sym _ _ ((row j).mp (sym _ _ jz)),fun jy => sym _ _ ((row j).mpr (sym _ _ jy))⟩
  exact ⟨fun h => rename right (update ee left h),fun h => rename left (update ke right h)⟩


theorem table_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  obtain ⟨cells,fixed,quiet,order,split,eq,_⟩ := finish_necessary s
  obtain ⟨sym,_,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  obtain ⟨o,z⟩ := single_blank split resolve eq
  refine ⟨table_return.mpr ⟨cells,fixed,quiet,order⟩,?_,table_rectangle s⟩
  intro x y
  obtain ⟨k,i,ki,g⟩ := eq x y
  exact ⟨k,i,o,ki,fun ko => z k (sym _ _ ko),g⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTransitLink
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two ordered pairs pass the same tests invariant under projection.
    Each projection uses (4) and (5) on the original table. Nothing is
    required to move, and no choice of an output is made. -/
def ProjectionLink (Q : X → X → Prop) (e x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, Q k e → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)


theorem transit_rev (h : ProjectionLink Q e x y u v) : ProjectionLink Q e u v x y :=
  fun B ok => (h B ok).symm


theorem transit_join (h : ProjectionLink Q e x y u v) (g : ProjectionLink Q e u v i j) :
    ProjectionLink Q e x y i j :=
  fun B ok => (h B ok).trans (g B ok)


theorem transit_edge (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ke : Q k e) (xy : Contact.Agree Q f x y) (ea : Contact.A Q e a)
    (eb : Contact.A Q e b) (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    ProjectionLink Q e x y a b :=
  fun _ ok => ok f i fi off k x y a b ke xy ea eb xa yb


/-- At a common first name, the unit test transports the original
    contact answer in both directions. -/
theorem transit_contact (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b))
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c)
    (h : ProjectionLink Q e a b a c) : Q e b ↔ Q e c :=
  ⟨fun b => (unit _ _ ea ec).mpr (transit_join ((unit _ _ ea eb).mp b) h),
   fun c => (unit _ _ ea eb).mpr (transit_join ((unit _ _ ea ec).mp c) (transit_rev h))⟩


/-- A paired comparison can be pulled back on the second side. -/
theorem transit_pull (sym : ∀ x y, Q x y → Q y x)
    (pair : Contact.Paired Q H G) (ux : G u x) (vy : G v y)
    (xy : Contact.Agree Q k x y) : Contact.Agree Q k u v := by
  intro i ki
  obtain ⟨j,ij⟩ := pair.1.1 i
  have kj := (pair.1.2.2 ij k).mp ki
  have flip (a b : X) : Q a b ↔ Q b a := ⟨sym a b,sym b a⟩
  exact (flip u i).trans ((pair.2.2 ij ux).trans ((flip j x).trans
    ((xy j kj).trans ((flip y j).trans ((pair.2.2 ij vy).symm.trans (flip i v))))))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTransitCompare
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Matching both readings projects the two pairs to the very same pair. -/
theorem transit_meet (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (de : Q d e) (ke : Q k e) (tp : Contact.Agree Q f t p) (xy : Contact.Agree Q f x y)
    (dt : Contact.Match Q d t k x) (dp : Contact.Match Q d p k y) :
    ProjectionLink Q e t p x y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,ta⟩ := total d t
  obtain ⟨b,pb⟩ := total d p
  have xa := raw_of_match sym ee run ta.1 (raw_chain (raw_flip dt) ta.2.1)
  have yb := raw_of_match sym ee run pb.1 (raw_chain (raw_flip dp) pb.2.1)
  exact transit_join (transit_edge fi off de tp ta.1 pb.1
    ((tag d t a de).mp ta).2 ((tag d p b de).mp pb).2)
    (transit_rev (transit_edge fi off ke xy ta.1 pb.1
      ((tag k x a ke).mp xa).2 ((tag k y b ke).mp yb).2))


/-- Two linked pairs whose first readings match give the same answer
    to the contact test on their second readings. -/
theorem transit_answer (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b))
    (fi : Q f i) (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (de : Q d e) (ke : Q k e) (sq : Contact.Agree Q f s q) (xy : Contact.Agree Q f x y)
    (ds : Contact.Match Q d s k x) (link : ProjectionLink Q e s q x y) :
    Q d q ↔ Q k y := by
  obtain ⟨run,total⟩ := (raw_whole sym ee).mp whole
  obtain ⟨a,sa⟩ := total d s
  obtain ⟨b,qb⟩ := total d q
  obtain ⟨c,yc⟩ := total k y
  have xa := raw_of_match sym ee run sa.1 (raw_chain (raw_flip ds) sa.2.1)
  have left := transit_edge fi off de sq sa.1 qb.1
    ((tag d s a de).mp sa).2 ((tag d q b de).mp qb).2
  have right := transit_edge fi off ke xy sa.1 yc.1
    ((tag k x a ke).mp xa).2 ((tag k y c ke).mp yc).2
  have ans := transit_contact unit sa.1 qb.1 yc.1
    (transit_join (transit_rev left) (transit_join link right))
  have id := repeat_paired.mpr (sc_refl Q)
  exact (qb.2.1 Eq Eq id d e rfl rfl).trans (ans.trans (yc.2.1 Eq Eq id k e rfl rfl).symm)


/-- The three pairs can be linked in either order. Only one contact
    on the fourth corner is requested in this intermediate result. -/
theorem transit_bit (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d l k t p s q x y, Q d e → Q l e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t l x → Contact.Match Q d s k x →
      Contact.Match Q d p l y → (Q d q ↔ Q k y) := by
  obtain ⟨cells,_,quiet,_⟩ := table_recover back
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have tag := finish_tag cells quiet
  intro f i fi off d l k t p s q x y de le ke tp sq xy ts pq dt ds dp
  have across := transit_meet sym ee whole tag fi off ee ee tp sq
    ((reread_agree sym (table_orbit back) e e t s ee).mpr ts)
    ((reread_agree sym (table_orbit back) e e p q ee).mpr pq)
  have side := transit_meet sym ee whole tag fi off de le tp xy dt dp
  exact transit_answer sym ee whole tag unit fi off de ke sq xy ds
    (transit_join (transit_rev across) side)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTransitRectangle
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Apply the single contact test to preimages of all six inputs.
    No commutation or slide law is needed for this step. -/
theorem transit_all (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d l k t p s q x y, Q d e → Q l e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t l x → Contact.Match Q d s k x →
      Contact.Match Q d p l y → Contact.Match Q d q k y := by
  have sym := (self_return_iff.mp (table_cells back)).1
  intro f i fi off d l k t p s q x y de le ke tp sq xy ts pq dt ds dp H G pair j m dj km
  obtain ⟨t',rt⟩ := pair.2.1.2.1 t
  obtain ⟨p',rp⟩ := pair.2.1.2.1 p
  obtain ⟨s',rs⟩ := pair.2.1.2.1 s
  obtain ⟨q',rq⟩ := pair.2.1.2.1 q
  obtain ⟨x',rx⟩ := pair.2.1.2.1 x
  obtain ⟨y',ry⟩ := pair.2.1.2.1 y
  have a := repeat_paired.mp pair
  have bit := transit_bit back unit f i fi off d l k t' p' s' q' x' y' de le ke
    (transit_pull sym pair rt rp tp) (transit_pull sym pair rs rq sq)
    (transit_pull sym pair rx ry xy) (transit_pull sym pair rt rs ts)
    (transit_pull sym pair rp rq pq) (raw_second dt a rt rx)
    (raw_second ds a rs rx) (raw_second dp a rp ry)
  exact (pair.2.2 dj rq).symm.trans (bit.trans (pair.2.2 km ry))


theorem transit_rectangle (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (unit : ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  have ee := (self_return_iff.mp (table_cells back)).2.1
  intro f i fi off d k t p s q x y de ke tp sq xy ts pq dt ds
  have both := transit_all back unit f i fi off d
  exact ⟨both e k t p s q x y de ee ke tp sq xy ts pq dt ds,
    both k e s q t p x y de ke ee sq tp xy (fun _ h => (ts _ h).symm)
      (fun _ h => (pq _ h).symm) ds dt⟩


theorem transit_supply (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) :=
  ⟨h.1,h.2.1,transit_rectangle h.1 h.2.2⟩


/-- Both outputs are obtained at the same reference. -/
theorem transit_inputs (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  table_inputs (transit_supply h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTransitSlide
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- In the reverse direction only, a slide provides a test of linkage.
    The two separations needed here use the same transverse direction. -/
theorem transit_keep (sym : ∀ x y, Q x y → Q y x)
    (sep : ∀ k, Q k e → Generation.Separates Q f k)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ke : Q k e) (xy : Contact.Agree Q f x y)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b)
    (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    (∃ z, M x z ∧ SameRow Q z y) ↔ (∃ z, M a z ∧ SameRow Q z b) := by
  have ab : Contact.Agree Q f a b :=
    fun i fi => ((axis a).mpr ea i fi).trans ((axis b).mpr eb i fi).symm
  constructor
  · rintro ⟨w,xw,wy⟩
    obtain ⟨z,az⟩ := m.toParallel.total a
    have wz := table_agree sym m ke xw az xa
    have af := (frame_directional sym).mpr (m.along az)
    exact ⟨z,az,sep k ke
      ((frame_directional sym).mp (fun i fi => (af i fi).symm.trans (ab i fi)))
      ((frame_directional sym).mp (fun i ki =>
        (wz i ki).symm.trans ((wy i).trans (yb i ki))))⟩
  rintro ⟨z,az,zb⟩
  obtain ⟨w,xw⟩ := m.toParallel.total x
  have wz := table_agree sym m ke xw az xa
  have xf := (frame_directional sym).mpr (m.along xw)
  exact ⟨w,xw,sep k ke
    ((frame_directional sym).mp (fun i fi => (xf i fi).symm.trans (xy i fi)))
    ((frame_directional sym).mp (fun i ki =>
      (wz i ki).trans ((zb i).trans (yb i ki).symm)))⟩


/-- Three projections suffice. Read x at e as a. At a joint contact d,
    the second-axis b reads as a, while at e it reads as the blank.
    The same slide transports all three readings. -/
theorem transit_three (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (whole : WholeReading Q e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (de : Q d e) (df : Q d f)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (m : Slide Q f M) (ou : M o u) (xy : M x y) : ProjectionLink Q e o u x y := by
  have run := ((raw_whole sym ee).mp whole).1
  have ff := (rot.1.edge fe fe).mpr ee
  have off (i : X) (ei : Contact.A Q e i) : ¬ Q f i :=
    hs_perp_line rot fe (frame_direction.mp ei)
  obtain ⟨a,ea,xa⟩ := raw_projection sym ee whole x
  obtain ⟨b,_,ab,silent⟩ := local_balance sym ee rot fe run de df ea
  obtain ⟨z,az⟩ := m.toParallel.total a
  obtain ⟨v,bv⟩ := m.toParallel.total b
  have stays {p q : X} (ep : Contact.A Q e p) (pq : M p q) : Contact.A Q e q :=
    (axis q).mp (fun i fi => (((frame_directional sym).mpr (m.along pq)) i fi).symm.trans
      ((axis p).mpr ep i fi))
  have eo : Contact.A Q e o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
  have bo : Contact.Agree Q e b o := (frame_directional sym).mpr (fun i ei =>
    ⟨fun h => (silent i ei h).elim,fun h => (zero i h).elim⟩)
  have ba : Contact.Agree Q d b a := fun i di => ((frame_directional sym).mpr ab i di).symm
  have side := (frame_directional sym).mpr (m.along bv)
  have base := transit_edge ff off ee side eo (stays eo ou) bo (table_agree sym m ee bv ou bo)
  have across := transit_edge ff off de side ea (stays ea az) ba (table_agree sym m de bv az ba)
  have last := transit_edge ff off ee ((frame_directional sym).mpr (m.along xy))
    ea (stays ea az) xa (table_agree sym m ee xy az xa)
  exact transit_join (transit_rev base) (transit_join across (transit_rev last))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHTransitValue
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The invariant predicates include the saturated graph of each
    recovered slide. The reference f is internal to this proof. -/
theorem transit_follow (sym : ∀ x y, Q x y → Q y x)
    (sep : ∀ k, Q k e → Generation.Separates Q f k)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (same : ∀ l i, Q l i → (∀ t, Contact.A Q e t → ¬ Q l t) →
      ∀ j, Contact.A Q f j ↔ Contact.A Q l j)
    (m : Slide Q f M) (xy : M x y) (link : ProjectionLink Q e x y u v) :
    ∃ w, M u w ∧ SameRow Q w v := by
  apply (link (fun p q => ∃ w, M p w ∧ SameRow Q w q) ?_).mp ⟨y,xy,am_refl⟩
  intro l i li miss k r s a b ke rs
  exact transit_keep sym sep axis m ke (fun j fj => rs j ((same l i li miss j).mp fj))


/-- The unit comparison and the full addition graph on arbitrary
    inputs are recovered together. The blank can have several names. -/
theorem transit_value (sol : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) ∧
    ∀ o a x y, Origin Q o → Contact.A Q e a →
      (ProjectionLink Q e o a x y ↔ IntrinsicSum Q a x y) := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  have norm := (normalize_criterion.mp sol).2.2.1
  obtain ⟨_,_,_,s⟩ := sol
  have dirs := contact_directions s ee
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,d,m,fd,de⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fd de
  have ff := (rot.1.edge fe fe).mpr ee
  have df := (m.2.2 fd f (.inl rfl)).mp ff
  have probe (k x : X) : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
    rcases resolve k x with h|⟨_,z,h⟩
    · exact .inl h
    exact .inr (fun i ki xi => z i ((h i ki).mp xi))
  have unlit (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    off f e fe b (local_incidence fb) (sym _ _ eb)
  have perp := silence_perp (echo_contact.mp ⟨sym,norm⟩) zero ee ff unlit probe both
  have line (l i : X) (li : Q l i) (miss : ∀ t, Contact.A Q e t → ¬ Q l t) :=
    echo_line sym norm ff ((perp l).2.mpr miss) li
  have sep (k : X) (ke : Q k e) : Generation.Separates Q f k :=
    early_separate_f sym ee zero rot fe run cover slide oe ke
  have axis := local_polar sym ee whole rot fe both
  constructor
  · intro a b ea eb
    have ae := (axis a).mpr ea
    constructor
    · intro hit
      have eq := ge_touch (frame_direction.mp eb) ee (sym _ _ hit)
      exact transit_edge ff (fun i ei => hs_perp_line rot fe (frame_direction.mp ei))
        ee ae ea eb (fun _ _ => Iff.rfl) (fun i _ => eq i)
    intro link
    obtain ⟨M,n,move⟩ := table_move sym ee whole zero slide oe both ae
    obtain ⟨v,av,vb⟩ := transit_follow sym sep axis line n move link
    have row := am_trans (pmx_row sym (pmx_of n.toParallel) move av am_refl) vb
    exact sym _ _ ((row e).mp ee)
  intro z a x y blank ea
  constructor
  · intro link
    obtain ⟨_,M,n,za,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) o
    have row : SameRow Q o z := fun i => ⟨fun h => (zero i h).elim,fun h => (blank i h).elim⟩
    obtain ⟨b,zb⟩ := n.toParallel.total z
    have ba := pmx_row sym (pmx_of n.toParallel) zb za (am_rev row)
    have sat := axis_slide_sat n
    have start : ∃ i, M z i ∧ SameRow Q i a := ⟨b,zb,ba⟩
    obtain ⟨w,zw,wy⟩ := transit_follow sym sep axis line sat start link
    exact ((axis_sum_iff dirs blank rot fe).mp
      (show AxisSum Q f z a x y from
        ⟨_,axis_slide_sat sat,⟨a,start,am_refl⟩,w,zw,wy⟩)).2
  intro add
  obtain ⟨_,n,za,xy⟩ := (axis_sum_iff dirs blank rot fe).mpr ⟨frame_direction.mp ea,add⟩
  exact transit_three sym ee whole blank rot fe de df axis n za xy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecenterLink
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Test ordered pairs by all predicates invariant under joint
    projection at every self-contacting mark. No mark is an argument. -/
def PairLink (Q : X → X → Prop) (x y u v : X) : Prop :=
  ∀ B : X → X → Prop,
    (∀ e, Q e e → ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
      ∀ k r s a b, Q k e → Contact.Agree Q f r s →
        Contact.A Q e a → Contact.A Q e b →
        Contact.Agree Q k r a → Contact.Agree Q k s b → (B r s ↔ B a b)) →
    (B x y ↔ B u v)


theorem recenter_rev (h : PairLink Q x y u v) : PairLink Q u v x y :=
  fun B good => (h B good).symm


theorem recenter_join (h : PairLink Q x y u v) (g : PairLink Q u v i j) :
    PairLink Q x y i j :=
  fun B good => (h B good).trans (g B good)


theorem recenter_local (ee : Q e e) (h : ProjectionLink Q e x y u v) :
    PairLink Q x y u v :=
  fun B good => h B (good e ee)


/-- Return of contacts entails row cancellation at any common start.
    This needs neither cell return nor geometry. -/
theorem recenter_cancel (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (h : PairLink Q x y x z) : Contact.Row Q y z := by
  intro t
  constructor
  · intro yt
    obtain ⟨o,a,u,zero,left,right,ut⟩ := (ret x y t).mp yt
    exact (ret x z t).mpr ⟨o,a,u,zero,recenter_join (recenter_rev h) left,right,ut⟩
  intro zt
  obtain ⟨o,a,u,zero,left,right,ut⟩ := (ret x z t).mp zt
  exact (ret x y t).mpr ⟨o,a,u,zero,recenter_join h left,right,ut⟩


/-- Conversely one link to a blank endpoint per positive entry
    and row cancellation reconstruct the table. -/
theorem recenter_split :
    (∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ x y t, Q y t → ∃ o a, Origin Q o ∧ PairLink Q x y a o) ∧
    ∀ x y z, PairLink Q x y x z → Contact.Row Q y z := by
  constructor
  · intro ret
    refine ⟨?_,fun x y z => recenter_cancel ret⟩
    intro x y t yt
    obtain ⟨o,a,_,zero,left,_⟩ := (ret x y t).mp yt
    exact ⟨o,a,zero,left⟩
  rintro ⟨all,one⟩ x y t
  constructor
  · intro yt
    obtain ⟨o,a,zero,left⟩ := all x y t yt
    exact ⟨o,a,y,zero,left,recenter_rev left,yt⟩
  rintro ⟨_,_,_,_,l,r,hit⟩
  exact (one _ _ _ (recenter_join l r) t).mpr hit

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecenterDirection
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Silence on a direction makes all its points agree transversely.
    Only the first reading rule is used. -/
theorem recenter_silent (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) :
    ∀ k f i, Q f i → (∀ t, Contact.A Q k t → ¬ Q f t) →
      ∀ a b, Contact.A Q k a → Contact.A Q k b → Contact.Agree Q f a b := by
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  obtain ⟨sym,_,_,_,carry,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  intro k f i fi off a b ka kb j fj
  have neg {r : X} (kr : Contact.A Q k r) :=
    reach_quiet sym (pivot_flat sym carry) (pivot_transfer carry) fi off fj kr
  exact ⟨fun h => (neg ka (sym _ _ h)).elim,fun h => (neg kb (sym _ _ h)).elim⟩


/-- A pair ending in a blank can return to a pair ending in a live
    row only if that pair has a nonconstant common reading direction. -/
theorem recenter_live (silent : ∀ k f i, Q f i → (∀ t, Contact.A Q k t → ¬ Q f t) →
      ∀ a b, Contact.A Q k a → Contact.A Q k b → Contact.Agree Q f a b)
    (yt : Q y t) (zero : Origin Q o) (h : PairLink Q x y a o) :
    ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y := by
  let B := fun r s => Origin Q s ∨ ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k r s
  have good : B x y ↔ B a o := by
    apply h
    intro e _ f i fi off k r s p q _ rs ep eq _ _
    have miss := off e (.inl am_refl)
    exact ⟨fun _ => .inr ⟨f,i,e,fi,miss,silent e f i fi off p q ep eq⟩,
      fun _ => .inr ⟨f,i,e,fi,miss,rs⟩⟩
  exact (good.mpr (.inl zero)).resolve_left (fun z => z t yt)


theorem recenter_common (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y := by
  obtain ⟨back,ret⟩ := h
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  obtain ⟨sym,ee,point,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have live (u v t : X) (vt : Q v t) : ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k u v := by
    obtain ⟨_,_,zero,link⟩ := (recenter_split.mp ret).1 u v t vt
    exact recenter_live (recenter_silent back) vt zero link
  intro x y
  rcases reach_cases point resolve y with zy|⟨t,yt⟩
  · rcases reach_cases point resolve x with zx|⟨s,xs⟩
    · exact ⟨e,e,x,ee,fun ex => zx e (sym _ _ ex),fun i _ =>
        ⟨fun h => (zx i h).elim,fun h => (zy i h).elim⟩⟩
    obtain ⟨k,i,j,ki,miss,same⟩ := live y x s xs
    exact ⟨k,i,j,ki,miss,fun t kt => (same t kt).symm⟩
  exact live x y t yt


/-- The positive half of unit return needs no consistency test
    beyond the first reading rule and a common direction. -/
theorem recenter_positive (back : ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a))
    (common : ∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (hit : Q e b) :
    ProjectionLink Q e a e a b := by
  obtain ⟨cells,fixed,quiet,_⟩ := table_recover back
  have first := And.intro cells (And.intro fixed quiet)
  obtain ⟨sym,ee,_,_,carry,_⟩ := reread_recover first
  obtain ⟨o,zero⟩ := table_blank first common
  obtain ⟨f,s,fs,same⟩ := table_common common e o
  have fe (i : X) (fi : Contact.A Q f i) (ei : Q e i) := zero i ((same i fi).mp ei)
  have off (t : X) (et : Contact.A Q e t) (ft : Q f t) :=
    reach_quiet sym (pivot_flat sym carry) (pivot_transfer carry) ee fe et
      (.inl am_refl) (sym _ _ ft)
  have row := ge_touch (frame_direction.mp eb) ee (sym _ _ hit)
  exact transit_edge fs off ee (recenter_silent back e f s fs off a e ea (.inl am_refl))
    ea eb (fun _ _ => Iff.rfl) (fun i _ => row i)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecenterInputs
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem recenter_negative (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      ProjectionLink Q e a e a b → Q e b := by
  intro a b _ _ link
  have eq := recenter_cancel ret (recenter_local ee link)
  exact sym _ _ ((eq e).mp ee)


theorem recenter_unit :
    ((∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      ProjectionLink Q e a e a b → Q e b :=
  ⟨fun h => ⟨h.1,h.2.1,fun a b ea eb => (h.2.2 a b ea eb).mpr⟩,
   fun h => ⟨h.1,h.2.1,fun a b ea eb =>
    ⟨recenter_positive h.1 h.2.1 ea eb,h.2.2 a b ea eb⟩⟩⟩


theorem recenter_supply (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b) := by
  obtain ⟨sym,ee,_⟩ := self_return_iff.mp (table_cells h.1)
  exact recenter_unit.mpr ⟨h.1,recenter_common h,recenter_negative sym ee h.2⟩


/-- Neither an arithmetic operation nor an assumed frame occurs
    on the path to these outputs. -/
theorem recenter_inputs (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  transit_inputs (recenter_supply h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecenterDifference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single joint projection keeps the additive increment. Its
    projected pair lies on one axis, so subtraction there suffices. -/
theorem recenter_project (s : rax_solution Q e K L) (ee : Q e e)
    (kk : Q k k) (ka : Contact.A Q k a) (kb : Contact.A Q k b)
    (link : ProjectionLink Q k x y a b) (c : X) :
    IntrinsicSum Q c x y ↔ IntrinsicSum Q c a b := by
  obtain ⟨U,V,other⟩ := (act_loop s ee).mpr kk
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp other)
  have g := an_group w
  obtain ⟨d,ad⟩ := g.reversible.onto a b
  have kd := frame_direction.mpr (az_diff_axis w (frame_direction.mp ka) (frame_direction.mp kb) ad)
  have add := (transit_value (Q:=Q) (e:=k) ⟨kk,U,V,other⟩).2
  have start := (add o d a b g.origin kd).mpr (an_swap w ad)
  have dx := (add o d x y g.origin kd).mp (transit_join start (transit_rev link))
  constructor
  · intro cx
    have dc := g.cancel (an_swap w dx) (an_swap w cx) am_refl
    exact (ag_rows w dc am_refl am_refl).mp (an_swap w ad)
  intro ca
  have dc := g.cancel ad (an_swap w ca) am_refl
  exact (ag_rows w dc am_refl am_refl).mp dx


theorem recenter_measure (s : rax_solution Q e K L) (ee : Q e e)
    (link : PairLink Q x y u v) (c : X) :
    IntrinsicSum Q c x y ↔ IntrinsicSum Q c u v := by
  apply link (IntrinsicSum Q c)
  intro k kk f i fi off d r t a b dk rt ka kb ra tb
  exact recenter_project s ee kk ka kb (transit_edge fi off dk rt ka kb ra tb) c


/-- Every increment lies on some normalized axis. The witness
    disappears on passing to the relation on pairs. -/
theorem recenter_axis (s : rax_solution Q e K L) (ee : Q e e) (a : X) :
    ∃ k, Q k k ∧ Contact.A Q k a := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨b,V,d,ab,eb⟩ := rs_turns w (ra_origin w) a
  obtain ⟨k,ke⟩ := d.right e
  exact ⟨k,(d.edge ke ke).mpr ee,frame_direction.mpr ((ir_aligned d ke ab).mpr eb)⟩


/-- The graph of addition on the whole space. Both summands
    may be off the originally marked direction. -/
theorem recenter_sum (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ o a x y, Origin Q o → (PairLink Q o a x y ↔ IntrinsicSum Q a x y) := by
  intro o a x y zero
  constructor
  · intro link
    obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (recenter_measure s ee link a).mp ((an_group w).reversible.toProbeSum.zero zero a).2
  intro add
  obtain ⟨k,kk,ka⟩ := recenter_axis s ee a
  have read := (transit_value (Q:=Q) (e:=k) ⟨kk,(act_loop s ee).mpr kk⟩).2
  exact recenter_local kk ((read o a x y zero ka).mpr add)


/-- Being linked through arbitrary changes of reference has
    exactly the force of having the same difference. -/
theorem recenter_difference (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y u v, PairLink Q x y u v ↔ ∃ a, IntrinsicSum Q a x y ∧ IntrinsicSum Q a u v := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  intro x y u v
  constructor
  · intro link
    obtain ⟨a,xa⟩ := g.reversible.onto x y
    exact ⟨a,an_swap w xa,(recenter_measure s ee link a).mp (an_swap w xa)⟩
  rintro ⟨a,ax,au⟩
  exact recenter_join (recenter_rev ((recenter_sum s ee o a x y g.origin).mpr ax))
    ((recenter_sum s ee o a u v g.origin).mpr au)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecenterReturn
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem recenter_row (s : rax_solution Q e K L) (ee : Q e e) :
    PairLink Q t x t k ↔ Contact.Row Q x k := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  constructor
  · intro h
    obtain ⟨_,tx,tk⟩ := (recenter_difference s ee _ _ _ _).mp h
    exact (an_group w).single tx tk
  intro row
  obtain ⟨a,ax⟩ := (an_group w).reversible.onto t x
  exact (recenter_difference s ee _ _ _ _).mpr
    ⟨a,an_swap w ax,an_swap w ((ag_rows w am_refl am_refl row).mp ax)⟩


/-- Replay can also prescribe an arbitrary endpoint, even a blank. -/
theorem recenter_end (s : rax_solution Q e K L) (ee : Q e e)
    (o x y : X) : ∃ a, PairLink Q x y a o := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  obtain ⟨d,xd⟩ := g.reversible.onto x y
  obtain ⟨a,da⟩ := g.reversible.onto d o
  exact ⟨a,(recenter_difference s ee x y a o).mpr ⟨d,an_swap w xd,da⟩⟩


theorem recenter_return (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  apply recenter_split.mpr
  refine ⟨?_,fun _ _ _ => (recenter_row s ee).mp⟩
  intro x y _ _
  obtain ⟨a,link⟩ := recenter_end s ee o x y
  exact ⟨o,a,ra_origin w,link⟩


theorem recenter_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,fun h => normalize_criterion.mpr (recenter_inputs h)⟩
  rintro ⟨ee,K,L,s⟩
  exact ⟨(table_necessary ⟨ee,K,L,s⟩).1,recenter_return s ee⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHRecenterUnmarked
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A single contact and the contact return law force the existence
    of a diagonal contact. No preferred mark is supplied. -/
theorem recenter_mark (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (hit : Q x y) : ∃ e, Q e e := by
  obtain ⟨o,a,blank,link⟩ := (recenter_split.mp ret).1 x x y hit
  have h := (link (fun _ s => Origin Q s ∨ ∃ e, Q e e)
    (fun e ee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ => .inr ⟨e,ee⟩,fun _ => .inr ⟨e,ee⟩⟩)).mpr (.inl blank)
  exact h.elim (fun zero => (zero y hit).elim) id


theorem recenter_at (h : (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,h.2⟩
  intro k x y live
  have kt : ∃ t, Q k t := live.elim (fun ke => ke.symm ▸ (show ∃ t, Q e t from ⟨e,ee⟩)) id
  obtain ⟨u,v,p,q,all,rest⟩ := h.1 k x y kt
  exact ⟨u,v,p,q,all e ee,rest⟩


/-- The same two witnesses read back the contact at every unit. -/
theorem recenter_all (s : rax_solution Q e K L) (ee : Q e e) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have first := (table_necessary ⟨ee,K,L,s⟩).1
  obtain ⟨sym,_,whole⟩ := self_return_iff.mp (table_cells first)
  refine ⟨?_,recenter_return s ee⟩
  intro k x y live
  obtain ⟨u,v,p,q,contact,rest⟩ := first k x y (.inr live)
  refine ⟨u,v,p,q,?_,rest⟩
  intro i ii
  obtain ⟨U,V,t⟩ := (act_loop s ee).mpr ii
  have wh := (self_return_iff.mp (table_cells (table_necessary ⟨ii,U,V,t⟩).1)).2.2
  exact (contact.trans (raw_contact sym ee whole v u).symm).trans (raw_contact sym ii wh v u)


theorem recenter_unmarked :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨e,K,L,ee,s⟩
    exact ⟨⟨e,e,ee⟩,recenter_all s ee⟩
  rintro ⟨⟨x,y,xy⟩,h⟩
  obtain ⟨e,ee⟩ := recenter_mark h.2 xy
  obtain ⟨_,K,L,s⟩ := recenter_criterion.mpr (recenter_at h ee)
  exact ⟨e,K,L,ee,s⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowCover
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- With a blank first endpoint the original pair projects with the
    very same first endpoint. Cancellation therefore identifies the
    second endpoint with a name on the projecting direction. -/
theorem unitrow_cover (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (hit : Q y t) : ∃ e f i, Q e e ∧ Contact.A Q e y ∧ Q f i ∧
      ∀ t, Contact.A Q e t → ¬ Q f t := by
  obtain ⟨o,_,zero,_⟩ := (recenter_split.mp ret).1 y y t hit
  obtain ⟨w,a,blank,link⟩ := (recenter_split.mp ret).1 o y t hit
  let B := fun r s => Origin Q s ∨ (Origin Q r →
    ∃ e f i, Q e e ∧ Contact.A Q e s ∧ Q f i ∧ ∀ u, Contact.A Q e u → ¬ Q f u)
  have same : B o y ↔ B a w := by
    apply link
    intro e ee f i fi off k r s p q ke rs _ eq _ sq
    refine ⟨fun _ => .inr (fun _ => ⟨e,f,i,ee,eq,fi,off⟩),fun _ => .inr ?_⟩
    intro zr
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have step := recenter_local ee (transit_edge fi off ke rs er eq (fun _ _ => Iff.rfl) sq)
    have row := recenter_cancel ret step
    exact ⟨e,f,i,ee,frame_direction.mpr (am_along (frame_direction.mp eq) (am_rev row)),fi,off⟩
  exact ((same.mpr (.inl blank)).resolve_left (fun zy => zy t hit)) zero


/-- Two silent directions suffice once they are transverse and
    the first is a unit. This uses only contact return. -/
theorem unitrow_zero (ret : ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t)
    (ee : Q e e) (fi : Q f i) (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (left : ∀ a, Contact.A Q e a → ¬ Q x a)
    (right : ∀ a, Contact.A Q f a → ¬ Q x a) : Origin Q x := by
  obtain ⟨o,_,z,_⟩ := (recenter_split.mp ret).1 x e e ee
  have eo : Contact.A Q e o := .inr (fun ⟨a,_,oa⟩ => z a oa)
  have eq {k : X} (no : ∀ a, Contact.A Q k a → ¬ Q x a) : Contact.Agree Q k x o :=
    fun a ka => ⟨fun xa => (no a ka xa).elim,fun oa => (z a oa).elim⟩
  have same : Contact.Agree Q f o x := fun a fa => (eq right a fa).symm
  have step := recenter_local ee (transit_edge fi off ee same eo eo (fun _ _ => Iff.rfl) (eq left))
  exact fun a xa => z a ((recenter_cancel ret step a).mp xa)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowSymmetry
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem unitrow_detect (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (xt : Q x t) (ex : Contact.A Q e x) :
    ∃ H G i, Contact.Paired Q H G ∧ H e i ∧ Q i x := by
  obtain ⟨_,_,_,_,all⟩ := back e x ee
  have read := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 x).mp ⟨ex,raw_self⟩
  exact (table_transfer read raw_self).2.2.resolve_left (fun z => z t xt)


/-- First recover symmetry on images of a diagonal name. -/
theorem unitrow_image (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (p : Contact.Paired Q H G) (ei : H e i) (ix : Q i x) : Q x i := by
  obtain ⟨y,yx⟩ := p.2.1.2.1 x
  obtain ⟨_,_,_,_,all⟩ := back e y ee
  exact (all H G p i x ei yx).1.mpr ((p.2.2 ei yx).mpr ix)


/-- Two detections suffice without symmetry of the input table. -/
theorem unitrow_reach (back : ∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)
    (ee : Q e e) (xt : Q x t) (ex : Contact.A Q e x) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨_,_,i,p,ei,ix⟩ := unitrow_detect back ee xt ex
  obtain ⟨_,_,j,q,ej,ji⟩ := unitrow_detect back ee ix ((p.1.2.2 ei e).mp (.inl am_refl))
  have xj := (q.1.2.2 ej x).mp (local_incidence ex)
  have row := ge_touch (frame_direction.mp xj) (unitrow_image back ee p ei ix) ji
  exact ⟨_,_,reread_names q,j,ej,am_rev row⟩


theorem unitrow_symmetry (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨e,_,_,ee,ex,_⟩ := unitrow_cover h.2 xy
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee xy ex
  exact unitrow_image h.1 ee p hit xy


theorem unitrow_orbit (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x := by
  intro k x t s kt xs kx
  obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover h.2 kt
  obtain ⟨_,_,p,u⟩ := unitrow_reach h.1 ee kt ek
  have ex := local_incidence ((p.1.2.2 u x).mpr (local_incidence kx))
  obtain ⟨_,_,q,v⟩ := unitrow_reach h.1 ee xs ex
  exact ⟨_,_,repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p))
    (repeat_paired.mp q)),e,u,v⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Reproduce an entire direction using only its own row. -/
theorem unitrow_run (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) : Contact.Reproduce Q e := by
  apply (raw_reproduce (unitrow_symmetry h) ee).mpr
  intro a
  refine ⟨?_,fun ⟨_,_,_,_,_,_,r⟩ => r.1⟩
  intro ea
  obtain ⟨u,v,l,r,all⟩ := h.1 e a ee
  exact ⟨e,u,u,v,l,r,((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e a rfl rfl).2 a).mp
    ⟨ea,raw_self⟩⟩


theorem unitrow_read (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (x : X) :
    ∃ a, RawRead Q e e x a := by
  have sym := unitrow_symmetry h
  have run := unitrow_run h ee
  obtain ⟨u,v,l,r,all⟩ := h.1 e x ee
  obtain ⟨a,w⟩ := raw_axis_total sym ee run r.1 l.1
  have read := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 a).mpr w
  exact ⟨a,raw_of_match sym ee run read.1 read.2⟩


/-- Every paired image of a unit row has the same comparison. -/
theorem unitrow_invariant (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (p : Contact.Paired Q H G) (ei : H e i) (xj : G x j) :
    Contact.Match Q e x i j := by
  obtain ⟨a,r⟩ := unitrow_read h ee x
  obtain ⟨_,_,_,_,all⟩ := h.1 e x ee
  have w := ((all Eq Eq (repeat_paired.mpr (sc_refl Q)) e x rfl rfl).2 a).mp ⟨r.1,r.2.1⟩
  exact raw_chain r.2.1 (raw_flip (((all H G p i j ei xj).2 a).mpr w).2)


/-- A positive cell with its first entry along a given unit
    has the comparison of that unit against itself. -/
theorem unitrow_positive (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (ex : Contact.A Q e x) (xy : Q x y) : Contact.Match Q x y e e := by
  have sym := unitrow_symmetry h
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee xy ex
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨a,r⟩ := unitrow_read h ee z
  have ez := (p.2.2 hit zy).mpr xy
  have ea := (r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) e e rfl rfl).mp ez
  have ae := ge_touch (frame_direction.mp r.1) ee (sym _ _ ea)
  have w := reread_rename sym ee (unitrow_run h ee) r (am_rev ae)
  exact raw_chain (raw_flip (unitrow_invariant h ee p hit zy)) w.2.1


theorem unitrow_decide (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (x : X) : Q e x ∨ ¬ Q e x := by
  have sym := unitrow_symmetry h
  obtain ⟨a,r⟩ := unitrow_read h ee x
  have eq := r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) e e rfl rfl
  rcases r.1 with ae|off
  · exact .inl (eq.mpr (sym _ _ ((ae e).mpr ee)))
  exact .inr (fun ex => off ⟨e,ee,sym _ _ (eq.mp ex)⟩)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowDiagonal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Two positive cells in the same column agree. A test preserves
    the direction of its input, so a positive output forces the
    whole original row. -/
theorem unitrow_column (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (et : Q e t) (kt : Q k t) :
    Contact.Match Q e t k t := by
  have sym := unitrow_symmetry h
  apply raw_transpose sym
  apply (reread_agree sym (unitrow_orbit h) t e e k (sym _ _ et)).mpr
  intro z tz
  exact ⟨fun ez => sym _ _ ((ge_touch (frame_direction.mp tz) (sym _ _ et)
    (sym _ _ ez) k).mp (sym _ _ kt)), fun kz => sym _ _ ((ge_touch
    (frame_direction.mp tz) (sym _ _ kt) (sym _ _ kz) e).mp (sym _ _ et))⟩


theorem unitrow_shared (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k)
    (et : Q e t) (kt : Q k t) : Contact.Match Q e e k k :=
  raw_chain (raw_flip (unitrow_positive h ee (.inl am_refl) et))
    (raw_chain (unitrow_column h et kt) (unitrow_positive h kk (.inl am_refl) kt))


/-- A failed test of the second unit would exclude every shared
    contact. That puts the second unit on the first direction,
    where agreement already follows from the row test. -/
theorem unitrow_pin (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k)
    (p : Contact.Paired Q H G) (ei : H e i) (kj : H k j) (ie : Q i e) : Q j k := by
  have sym := unitrow_symmetry h
  rcases unitrow_decide h kk j with kj'|miss
  · exact sym _ _ kj'
  have ek : Contact.A Q e k :=
    .inr (fun ⟨t,et,kt⟩ => miss (sym _ _
      ((unitrow_shared h ee kk et kt H G p i j ei kj).mp ie)))
  exact (unitrow_positive h ee ek kk H G p j i kj ei).mpr ie


theorem unitrow_diagonal (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (kk : Q k k) :
    Contact.Match Q e e k k :=
  fun _ _ p _ _ ei kj => ⟨unitrow_pin h ee kk p ei kj,unitrow_pin h kk ee p kj ei⟩


/-- One comparison for every original positive entry. -/
theorem unitrow_contact (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) (xy : Q x y) :
    Contact.Match Q x y e e := by
  obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xy
  exact raw_chain (unitrow_positive h kk kx xy) (unitrow_diagonal h kk ee)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowTotal
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Read a point on a unit direction containing the live reference.
    A blank value gives silence along the entire reference direction. -/
theorem unitrow_visible (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (kt : Q k t) (x : X) :
    (∃ i, Q x i) ∨ ∀ i, Contact.A Q k i → ¬ Q x i := by
  have sym := unitrow_symmetry h
  obtain ⟨e,_,_,ee,ek,_⟩ := unitrow_cover h.2 kt
  obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 ee kt ek
  obtain ⟨a,r⟩ := unitrow_read h ee x
  rcases r.2.2 with z|⟨_,_,i,_,_,ix⟩
  · have silent := (reread_blank sym (unitrow_orbit h) e e x a ee r).mp z
    exact .inr (fun i ki => silent i
      (local_incidence ((p.1.2.2 hit i).mpr (local_incidence ki))))
  exact .inl ⟨i,sym _ _ ix⟩


theorem unitrow_cases (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (hit : Q y t) (x : X) :
    Origin Q x ∨ ∃ i, Q x i := by
  obtain ⟨_,_,_,ee,_,fi,off⟩ := unitrow_cover h.2 hit
  rcases unitrow_visible h ee x with live|left
  · exact .inr live
  rcases unitrow_visible h fi x with live|right
  · exact .inr live
  exact .inl (unitrow_zero h.2 ee fi off left right)


/-- Move a single detected cell to any unit. -/
theorem unitrow_move (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e)
    (p : Contact.Paired Q H G) (xi : H x i) (iy : Q i y) :
    ∃ a, RawRead Q e x y a := by
  have sym := unitrow_symmetry h
  obtain ⟨j,ej⟩ := p.1.1 e
  obtain ⟨d,ed⟩ := p.2.1.1 e
  have comp := raw_chain (unitrow_contact h ee iy)
    (raw_flip (unitrow_contact h ee ((p.2.2 ej ed).mp ee)))
  have m := raw_transpose sym (raw_second (raw_transpose sym comp)
    (sc_swap sym (repeat_paired.mp p)) xi ej)
  exact ⟨d,(p.2.1.2.2 ed e).mp (.inl am_refl),m,.inr ⟨_,_,i,p,xi,iy⟩⟩


/-- Totality at every cell follows from the unit rows. -/
theorem unitrow_total (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ x y, ∃ a, RawRead Q e x y a := by
  have sym := unitrow_symmetry h
  intro x y
  rcases unitrow_cases h ee x with z|⟨t,xt⟩
  · have m := (reread_null (a:=y) (e:=x) sym z z).2.1
    exact ⟨x,.inr (fun ⟨i,_,xi⟩ => z i xi),raw_chain (raw_transpose sym m)
      (reread_null (a:=x) (e:=e) sym z z).2.1,.inl z⟩
  obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xt
  obtain ⟨_,_,p,kx'⟩ := unitrow_reach h.1 kk xt kx
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨a,r⟩ := unitrow_read h kk z
  have read := table_transfer r (raw_chain (raw_flip (unitrow_invariant h kk p kx' zy)) r.2.1)
  rcases read.2.2 with blank|⟨_,_,_,q,xi,iy⟩
  · exact ⟨a,(reread_null (e:=e) (a:=e) sym blank blank).1,
      raw_chain read.2.1 (reread_null (a:=k) (e:=e) sym blank blank).2.1,.inl blank⟩
  exact unitrow_move h ee q xi iy

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowSupply
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem unitrow_cells (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a :=
  self_return_iff.mpr ⟨unitrow_symmetry h,ee,(raw_whole (unitrow_symmetry h) ee).mpr
    ⟨unitrow_run h ee,unitrow_total h ee⟩⟩


theorem unitrow_point (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have sym := unitrow_symmetry h
  apply reread_recognize sym (unitrow_total h ee)
  intro x a r
  constructor
  · intro za t xt
    obtain ⟨k,_,_,kk,kx,_⟩ := unitrow_cover h.2 xt
    obtain ⟨_,_,p,hit⟩ := unitrow_reach h.1 kk xt kx
    obtain ⟨i,ki⟩ := p.2.1.1 k
    have q := repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p))
      (sc_swap sym (repeat_paired.mp p)))
    obtain ⟨j,ej⟩ := q.1.1 e
    have ix := sym _ _ ((p.2.2 hit ki).mp kk)
    exact za j (sym _ _ ((r.2.1 _ _ q i j ⟨k,hit,ki⟩ ej).mp ix))
  intro zx
  rcases r.2.2 with zero|⟨_,_,i,_,_,ix⟩
  · exact zero
  exact (zx i (sym _ _ ix)).elim


/-- All paired changes commute on rows. The input compared only
    the images of one row at each unit. -/
theorem unitrow_order (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) : hs_pair_order Q := by
  have cells := unitrow_cells h ee
  apply (reread_order cells).1.mp
  intro H G p y u v a eu yv
  exact (reread_equal cells).mp (unitrow_invariant h ee p eu yv) a


/-- The auxiliary unit and a completely arbitrary live reference
    can now be used together. No motion or solution is supplied. -/
theorem unitrow_first (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) (ee : Q e e) :
    ∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) := by
  have cells := unitrow_cells h ee
  exact table_return.mpr ⟨cells,cancel_fixed (unitrow_point h ee),
    (reread_directions cells).2.1.mpr (unitrow_orbit h),
    (reread_transpose cells).mpr (unitrow_order h ee)⟩


/-- The same witnesses work simultaneously for all units. -/
theorem unitrow_supply (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,h.2⟩
  intro k x y live
  obtain ⟨t,kt⟩ := live
  obtain ⟨e,ee⟩ := recenter_mark h.2 kt
  obtain ⟨u,v,p,q,contact,rest⟩ := unitrow_first h ee k x y (.inr ⟨t,kt⟩)
  refine ⟨u,v,p,q,?_,rest⟩
  intro i ii
  have sym := unitrow_symmetry h
  have wh {j : X} (jj : Q j j) := (self_return_iff.mp (unitrow_cells h jj)).2.2
  exact (contact.trans (raw_contact sym ee (wh ee) v u).symm).trans (raw_contact sym ii (wh ii) v u)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A reported entry has a preimage in the opposite order.
    Applying this observation twice ensures a blank-ended link
    at the original first endpoint. Returning on its reverse
    proves symmetry. No unit or reading law is used. -/
theorem unitrow_reverse (ret : ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨_,_,z,_,_,_,zx⟩ := (ret x y x).mp xy
  obtain ⟨o,a,_,zero,left,_⟩ := (ret x x z).mp zx
  exact (ret x x y).mpr ⟨o,a,x,zero,left,recenter_rev left,xy⟩


theorem unitrow_reverse_iff :
    (∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ x y, Q x y → Q y x) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · intro ret
    have sym := unitrow_reverse ret
    exact ⟨sym,fun x y t => (Iff.intro (sym y t) (sym t y)).trans (ret x y t)⟩
  rintro ⟨sym,ret⟩ x y t
  exact (Iff.intro (sym t y) (sym y t)).trans (ret x y t)


/-- The reading comparison needs no extra check of the
    transposed contact at any transported pair. -/
theorem unitrow_joint :
    ((∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j →
        (Q j i ↔ Q k x) ∧
        ∀ a, (Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  constructor
  · rintro ⟨back,ret⟩
    obtain ⟨sym,plain⟩ := unitrow_reverse_iff.mp ret
    refine ⟨?_,plain⟩
    intro k x kk
    obtain ⟨u,v,l,r,all⟩ := back k x kk
    refine ⟨u,v,l,r,?_⟩
    intro H G p i j ki xj
    exact ⟨(Iff.intro (sym j i) (sym i j)).trans (p.2.2 ki xj).symm,
      fun a => all H G p i j a ki xj⟩
  intro h
  refine ⟨?_,unitrow_reverse_iff.mpr ⟨unitrow_symmetry h,h.2⟩⟩
  intro k x kk
  obtain ⟨u,v,l,r,all⟩ := h.1 k x kk
  exact ⟨u,v,l,r,fun H G p i j a ki xj => (all H G p i j ki xj).2 a⟩


theorem unitrow_expand (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  unitrow_supply (unitrow_joint.mp h)


/-- Reversing the contact and restricting readings to unit rows
    changes none of the admissible relations, including the empty one. -/
theorem unitrow_equiv :
    ((∀ k x y, (∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (∀ i, Q i i → (Q y x ↔ RawRead Q i v u i)) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q y t ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine ⟨?_,unitrow_expand⟩
  rintro ⟨back,ret⟩
  have sym : ∀ x y, Q x y → Q y x := by
    intro x y xy
    obtain ⟨e,ee⟩ := recenter_mark ret xy
    exact (self_return_iff.mp (table_cells (recenter_at ⟨back,ret⟩ ee).1)).1 x y xy
  refine ⟨?_,unitrow_reverse_iff.mpr ⟨sym,ret⟩⟩
  intro k x kk
  obtain ⟨u,v,l,r,_,all⟩ := back k k x ⟨k,kk⟩
  exact ⟨u,v,l,r,all⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowCriterion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- This forward route constructs the two outputs and agreement
    before using any theorem about a solution or the sum graph. -/
theorem unitrow_inputs (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨⟨x,y,xy⟩,back⟩ := h
  have full := unitrow_expand back
  exact ⟨recenter_mark full.2 xy,fun _ ee => recenter_inputs (recenter_at full ee)⟩


theorem unitrow_unmarked :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  recenter_unmarked.trans (and_congr Iff.rfl unitrow_equiv)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowCubic
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Both graphs are written directly in terms of contact and the
    projections. The second graph includes the pole convention. -/
theorem unitrow_formula (s : rax_solution Q e K L) (ee : Q e e) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b) := by
  intro add mul S C B
  have h := unitrow_equiv.mp (recenter_all s ee)
  have joint := unitrow_joint.mp h
  have run := unitrow_run joint ee
  have sym := unitrow_symmetry joint
  have val (x y z : X) : RawRead Q e y x z ↔ Contact.A Q e z ∧ Contact.Match Q y x e z :=
    ⟨fun r => ⟨r.1,r.2.1⟩,fun t => raw_of_match sym ee run t.1 t.2⟩
  obtain ⟨o,_,_,zo,_⟩ := hs_exact_equations s
  have plus (a x y : X) : IntrinsicSum Q a x y ↔ add a x y :=
    ⟨fun r => ⟨o,zo,(recenter_sum s ee o a x y zo).mpr r⟩,
      fun ⟨p,zp,r⟩ => (recenter_sum s ee p a x y zp).mp r⟩
  have cube (z b a : X) :
      (∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a) ↔ S z b a :=
    exists_congr (fun c => exists_congr (fun _ => exists_congr
      (fun _ => and_congr (plus e z c) Iff.rfl)))
  obtain ⟨first,second⟩ := cancel_equation s ee
  constructor
  · intro x y a
    apply (first x y a).trans
    apply exists_congr
    intro z
    exact ⟨fun r => ⟨((val x y z).mp r.1).1,((val x y z).mp r.1).2,(cube z e a).mp r.2⟩,
      fun r => ⟨(val x y z).mpr ⟨r.1,r.2.1⟩,(cube z e a).mpr r.2.2⟩⟩
  intro x y b
  apply (second x y b).trans
  refine exists_congr (fun z => exists_congr (fun t => exists_congr (fun p => ?_)))
  have eq := and_congr (plus z t p) (or_congr (cube t b e)
    (and_congr (cube t e p) (Iff.rfl (a:=Origin Q b))))
  exact ⟨fun r => ⟨((val x y z).mp r.1).1,((val x y z).mp r.1).2,r.2.1,eq.mp r.2.2⟩,
    fun r => ⟨(val x y z).mpr ⟨r.1,r.2.1⟩,r.2.2.1,eq.mpr r.2.2.2⟩⟩


/-- Literal contact observations and full solutions give the same
    ordered graphs. No naming convention is used here. -/
theorem unitrow_graphs (s : rax_solution Q e K L) (ee : Q e e) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z) := by
  intro add mul S C B
  obtain ⟨first,second⟩ := unitrow_formula s ee
  have sol : rax_solution Q e C B :=
    cancel_graph s (fun x y a => (first x y a).symm) (fun x y b => (second x y b).symm)
  obtain ⟨_,_,_,_,_,_,_,unique,_⟩ := hs_exact_equations sol
  exact ⟨sol,fun _ _ => ⟨fun t => rax_same_mark t sol,fun g => cancel_graph sol g.1 g.2⟩,
    unique,hs_group_duality sol⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHUnitRowClosure
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

theorem unitrow_readback (s : rax_solution Q e K L) (ee : Q e e) :
    ∀ x y, Q x y ↔ Links L x y :=
  ((hs_input_faces s).mp s).resolve_left (fun eq => (hs_face_order s).1 ((eq e e).mp ee))


theorem unitrow_fold (s : rax_solution Q e K L) (ee : Q e e) :
    hs_member K L (((∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
      (∀ x y, Q x y ↔ Links L x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links K) ∨ Equivalent R (Links L)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ K x y a) ∧ (∀ x y b, V x y b ↔ L x y b)) ∧
      (∀ Z, Z ↔ hs_member K L Z)) := by
  have input := unitrow_unmarked.mp ⟨e,K,L,ee,s⟩
  exact (hs_member_rule s _).mp ⟨input,unitrow_readback s ee,hs_exact_repeat s,hs_member_rule s⟩


/-- Selection at all units from the two equalities and a single
    contact. The rules are independent of literal name uniqueness. -/
theorem unitrow_select (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) ∧
      (∀ x y, Q x y ↔ Links B x y) ∧
      (∀ R : X → X → Prop, (Equivalent R (Links C) ∨ Equivalent R (Links B)) →
        ∀ U V, Concise.ContactInput.observe R e U V ↔
          (∀ x y a, U x y a ↔ C x y a) ∧ (∀ x y b, V x y b ↔ B x y b)) ∧
      (∀ Z, Z ↔ hs_member C B Z)) := by
  obtain ⟨mark,atUnit⟩ := unitrow_inputs h
  refine ⟨mark,?_⟩
  intro e ee add mul S C B
  obtain ⟨_,K,L,s⟩ := normalize_criterion.mpr (atUnit e ee)
  have graphs := unitrow_graphs s ee
  have sol : rax_solution Q e C B := graphs.1
  obtain ⟨o,b,c,z,eb,bc,_,_,powers,_⟩ := hs_exact_equations sol
  have sum := recenter_sum sol ee
  exact ⟨graphs,unitrow_readback sol ee,⟨o,b,c,z,
    ⟨o,z,(sum o e e b z).mpr eb⟩,⟨o,z,(sum o b e c z).mpr bc⟩,powers⟩,
    unitrow_fold sol ee⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactLawReference
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The images of two equal rows agree on every column by
    surjectivity of the second component. -/
theorem contactlaw_image (p : Contact.Paired Q H G) (kz : Contact.Row Q k z)
    (ki : H k i) (zj : H z j) : Contact.Row Q i j := by
  intro t
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  exact (p.2.2 ki bt).symm.trans ((kz b).trans (p.2.2 zj bt))


theorem contactlaw_first (kz : Contact.Row Q k z) : Contact.Match Q k a z a :=
  fun _ _ p _ _ ki zj => contactlaw_image p kz ki zj a

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHContactLawReading
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Move a comparison from the unit to any of its images.
    At a blank image both contact tests are empty. -/
theorem contactlaw_transport (sym : ∀ x y, Q x y → Q y x)
    (hit : Origin Q v ∨ ∃ H G, Contact.Paired Q H G ∧ H e v)
    (m : Contact.Match Q e u e c) : Contact.Match Q v u v c := by
  rcases hit with zero|⟨_,_,p,ev⟩
  · intro H G p i j vi vj
    have zi := (sc_origin (repeat_paired.mp p) vi).mp zero
    have zj := (sc_origin (repeat_paired.mp p) vj).mp zero
    exact ⟨fun q => (zi u q).elim,fun q => (zj c q).elim⟩
  exact raw_transpose sym (raw_second (raw_transpose sym m)
    (rb_shift_back (sc_swap sym (repeat_paired.mp p))) ev ev)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAxisReadReverse
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The entering row can be replaced along any link with fixed
    first component, for an arbitrary test at the far endpoint. -/
theorem axisread_row (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x)
    (link : PairLink Q x k x y) : Contact.Row Q k y := by
  have go {a b t : X} (l : PairLink Q x a x b) (at' : Q a t) : Q b t := by
    obtain ⟨o,d,z,blank,left,rest⟩ := (h x a t).mp at'
    exact (h x b t).mpr ⟨o,d,z,blank,recenter_join (recenter_rev l) left,rest⟩
  exact fun _ => ⟨go link,go (recenter_rev link)⟩


/-- The endpoint has the input row. Symmetry follows before
    interpreting the extra test. -/
theorem axisread_reverse (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x) :
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  refine unitrow_reverse_iff.mpr ⟨?_,recenter_split.mpr ⟨?_,fun _ _ _ => axisread_row h⟩⟩
  · intro k t kt
    obtain ⟨_,_,z,_,l,r,tz,_⟩ := (h k k t).mp kt
    have kz := axisread_row h (recenter_join l r)
    obtain ⟨o,d,b,blank,left,right,zb,rest⟩ := (h t t z).mp tz
    exact (h t t k).mpr ⟨o,d,b,blank,left,right,(kz b).mpr zb,rest⟩
  intro x y t yt
  obtain ⟨o,d,_,blank,left,_⟩ := (h x y t).mp yt
  exact ⟨o,d,blank,left⟩


/-- Self-contact survives the change of name. -/
theorem axisread_probe (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x)
    (kk : Q k k) (x : X) : ∃ z, Contact.Row Q k z ∧ Q z z ∧ R z x := by
  obtain ⟨_,_,z,_,l,r,kz,test⟩ := (h x k k).mp kk
  have row := axisread_row h (recenter_join l r)
  exact ⟨z,row,(row z).mp kz,test⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAxisReadRead
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Read just the aligned inputs. Two equivalent names give
    equivalent images in every pair of tests. -/
theorem axisread_own (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x := by
  intro k x kk kx
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h kk x
  have zx := local_incidence (frame_direction.mpr
    (am_along (frame_direction.mp (local_incidence kx)) kz))
  refine ⟨kx,raw_self,?_⟩
  rcases (test zz).1 zx with zero|⟨_,_,i,p,zi,ix⟩
  · exact .inl zero
  obtain ⟨j,kj⟩ := p.1.1 k
  exact .inr ⟨_,_,j,p,kj,(contactlaw_image p kz kj zi x).mpr ix⟩


/-- The second point v is unconstrained in direction. The same x
    is the first component of the link and the column tested here. -/
theorem axisread_cycle (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u := by
  intro k x kk
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h kk x
  obtain ⟨u,v,zu,uv,all⟩ := (test zz).2
  have ku := local_incidence (frame_direction.mpr
    (am_along (frame_direction.mp (local_incidence zu)) (am_rev kz)))
  have sym := unitrow_reverse (axisread_reverse (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h)
  refine ⟨u,v,ku,raw_chain (raw_transpose sym (contactlaw_first kz))
    (raw_chain uv (contactlaw_first (am_rev kz))),?_⟩
  intro H G p i j ki xj
  obtain ⟨a,za⟩ := p.1.1 z
  exact raw_chain (contactlaw_first (contactlaw_image p kz ki za)) (all H G p a j za xj)


/-- Reproducing a cell and all its images through the same pair
    makes the full comparison invariant. -/
theorem axisread_preserve (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u)
    (kk : Q k k) (p : Contact.Paired Q H G) (ki : H k i) (xj : G x j) :
    Contact.Match Q k x i j := by
  obtain ⟨_,_,_,_,all⟩ := cyc k x kk
  exact raw_chain (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x rfl rfl)
    (raw_flip (all H G p i j ki xj))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAxisReadOpposite
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- A test carrying k to i and detecting u there gives an actual
    image of k at u. Its partner carries k to a row with the same
    contact as u. -/
theorem axisread_image (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (read : RawRead Q k k u u) :
    Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u := by
  rcases read.2.2 with zero|⟨_,_,i,p,ki,iu⟩
  · exact .inl zero
  obtain ⟨a,ka⟩ := p.2.1.1 k
  have au := (p.2.1.2.2 ka u).mp (local_incidence read.1)
  have row := ge_touch (frame_direction.mp au) (sym _ _ iu) (sym _ _ ((p.2.2 ki ka).mp kk))
  exact .inr ⟨_,_,reread_names (repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))),a,ka,am_rev row⟩


/-- Pull back k along the partner. This produces an aligned opposite
    for every aligned name. -/
theorem axisread_opposite (sym : ∀ x y, Q x y → Q y x)
    (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u)
    (kk : Q k k) (hit : Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u) :
    ∃ b, Contact.A Q k b ∧ Contact.Match Q u k k b := by
  rcases hit with zero|⟨_,_,p,ku⟩
  · exact ⟨u,.inr (fun ⟨t,_,ut⟩ => zero t ut),
      raw_chain (raw_transpose sym (reread_null (a:=k) (e:=u) sym zero zero).2.1)
        (reread_null (a:=u) (e:=k) sym zero zero).2.1⟩
  obtain ⟨b,bk⟩ := p.2.1.2.1 k
  exact ⟨b,(p.2.1.2.2 bk k).mpr (.inl am_refl),raw_flip (axisread_preserve cyc kk p ku bk)⟩


/-- An arbitrary opposite v can now be replaced by the aligned b
    simultaneously in all paired tests. This is equality of readings.
    There is no claim that v itself must lie on the axis. -/
theorem axisread_replace (sym : ∀ x y, Q x y → Q y x)
    (own : ∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x)
    (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u) (kk : Q k k) (x : X) :
    ∃ u b, RawRead Q k k u u ∧ RawRead Q k u k b ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j b u := by
  obtain ⟨u,v,ku,uv,all⟩ := cyc k x kk
  have read := own k u kk ku
  have hit := axisread_image sym kk read
  obtain ⟨b,kb,ub⟩ := axisread_opposite sym cyc kk hit
  have change := raw_transpose sym (contactlaw_transport sym hit (raw_chain (raw_flip uv) ub))
  exact ⟨u,b,read,table_transfer (own k b kk kb) ub,
    fun H G p i j ki xj => raw_chain (all H G p i j ki xj) change⟩


theorem axisread_extract (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have ret := axisread_reverse (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h
  have own := axisread_own h
  refine ⟨?_,ret⟩
  intro k x kk
  obtain ⟨u,b,left,right,all⟩ :=
    axisread_replace (unitrow_reverse ret) own (axisread_cycle h) kk x
  refine ⟨u,b,left,right,?_⟩
  intro H G p i j a ki xj
  have m := all H G p i j ki xj
  exact ⟨fun ans => table_transfer (own k a kk ans.1) (raw_chain (raw_flip m) ans.2),
    fun ans => ⟨ans.1,raw_chain m ans.2.1⟩⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAxisReadBack
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The two simpler tests are also necessary. This step works
    before the construction of any solution or marked frame. -/
theorem axisread_necessary (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    (∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x) ∧
    ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u := by
  have joint := unitrow_joint.mp h
  have own (k x : X) (kk : Q k k) (kx : Contact.A Q k x) : RawRead Q k k x x := by
    obtain ⟨_,_,_,_,all⟩ := h.1 k x kk
    have read := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x x rfl rfl).mp ⟨kx,raw_self⟩
    exact table_transfer read raw_self
  refine ⟨own,?_⟩
  intro k x kk
  obtain ⟨u,v,l,r,all⟩ := h.1 k x kk
  obtain ⟨a,read⟩ := unitrow_read joint kk x
  have vu := (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x a rfl rfl).mp ⟨read.1,read.2.1⟩
  exact ⟨u,v,l.1,r.2.1,fun H G p i j ki xj =>
    raw_chain ((all H G p i j a ki xj).mpr vu).2 (raw_flip vu.2.1)⟩


theorem axisread_back (h : (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) := by
  obtain ⟨own,cyc⟩ := axisread_necessary h
  obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp h.2
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := (recenter_split.mp ret).1 x k t kt
    exact ⟨o,d,k,zero,l,recenter_rev l,sym _ _ kt,
      fun kk => ⟨fun kx => (own k x kk kx).2.2,cyc k x kk⟩⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (ret x k t).mpr ⟨o,d,z,zero,l,r,sym _ _ tz⟩


theorem axisread_iff :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  ⟨axisread_extract,axisread_back⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

-- RHAxisReadMotion
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The three original claims, before using any solution. -/
theorem axisread_inputs (h : (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ e, Q e e) ∧
    ∀ e, Q e e →
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :=
  unitrow_inputs ⟨h.1,axisread_extract h.2⟩


theorem axisread_criterion :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) :=
  unitrow_unmarked.trans (and_congr Iff.rfl axisread_iff.symm)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
