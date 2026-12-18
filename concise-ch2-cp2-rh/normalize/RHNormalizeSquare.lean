import RHNormalizeAxis
import RHNormalizeDirection

set_option autoImplicit false
set_option genInjectivity false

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

#print axioms normalize_routes
#print axioms normalize_square
#print axioms normalize_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
