import RHIncidencePin
import RHRepeatSupply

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

/-- Every nonblank point can be reached through at most two shared
    tests. The auxiliary transverse point is obtained from the solution. -/
theorem incidence_cover (w : rw_marked Q e o f M D P) (x : X) :
    Origin Q x ∨ ∃ z, (∃ t, Q e t ∧ Q z t) ∧ ∃ t, Q z t ∧ Q x t := by
  have ne : ¬ Origin Q e := fun z => am_one_live w ((am_is_zero w).mp z)
  rcases self_dichotomy w e x with along|⟨t,et,xt⟩
  · rcases ag_classify w x with z|⟨t,xt⟩
    · exact .inl z
    obtain ⟨_,_,p,ex⟩ := rsl_orbit w ne (fun z => z t xt) (frame_direction.mp along)
    have off : ¬ Contact.A Q e f := by
      intro ef
      have miss := (spin_quiet w.1).mp
        ((rsl_reverse_line w e).mpr (total_aligned_flip (frame_direction.mp ef)))
      obtain ⟨n,en,_⟩ := (an_group w).inverse e
      rcases an_contact w en with h|h
      · exact miss e (.inl (fun _ => Iff.rfl)) h
      exact miss n (frame_direction.mpr (an_axis w en).1) (w.1 _ _ h)
    have ef := (self_dichotomy w e f).resolve_left off
    have fx := (self_dichotomy w f x).resolve_left
      (fun a => off (local_incidence (((repeat_paired.mpr p).1.2.2 ex f).mpr a)))
    exact .inr ⟨f,ef,fx⟩
  exact .inr ⟨e,⟨t,et,et⟩,t,et,xt⟩

/-- The identity needs no choices of representatives. -/
theorem incidence_identity (w : rw_marked Q e o f M D P) (x : X) :
    ContactPath Q e e x x := by
  refine ⟨fun _ => Iff.rfl,?_⟩
  rcases incidence_cover w x with z|⟨b,l,r⟩
  · exact .inl ⟨z,z⟩
  have p := repeat_paired.mpr (sc_refl Q)
  exact .inr ⟨b,b,incidence_share p rfl rfl l,incidence_share p rfl rfl r⟩

/-- Realize the full path comparison from a pair already carrying
    the reference to a and b. This step only uses the route at each
    point and symmetry, with no geometric premise. -/
theorem incidence_pair (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ContactPath Q e e x x)
    (p : Contact.Paired Q H G) (ea : H e a) (eb : G e b) :
    Contact.Paired Q (ContactPath Q e a) (ContactPath Q e b) := by
  have move {A B : X → X → Prop} {c : X} (r : Contact.Paired Q A B) (ec : A e c) :
      Contact.Motion Q (ContactPath Q e c) := by
    refine ⟨?_,?_,fun h => h.1⟩
    · intro x
      obtain ⟨u,xu⟩ := r.1.1 x
      exact ⟨u,incidence_lift r ec xu (cover x)⟩
    intro u
    obtain ⟨x,xu⟩ := r.1.2.1 u
    exact ⟨x,incidence_lift r ec xu (cover x)⟩
  have q := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  refine ⟨move p ea,move q eb,?_⟩
  intro x y u v xu yv
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,yj⟩ := p.2.1.1 y
  have iu := incidence_unique sym p ea xi xu
  have jv := incidence_unique sym q eb yj yv
  exact (p.2.2 xi yj).trans ((iu j).trans (rw_column sym jv))

#print axioms incidence_cover
#print axioms incidence_identity
#print axioms incidence_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
