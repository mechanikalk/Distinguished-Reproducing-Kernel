import RHIncidencePath
import RHRecoveryTests
import RHSelfCrossing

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

/-- If two inputs share a test, a prescribed output for the first
    fixes the second output up to equality of rows. -/
theorem incidence_pin (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (ek : H e k) (ka : Contact.Row Q k a)
    (xi : H x i) (h : SharedContact Q e a x u) : Contact.Row Q i u := by
  obtain ⟨xu,t,s,et,xt,ts,as',us⟩ := h
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have sv := (p.2.1.2.2 tv s).mp (local_incidence ts)
  have vs := ge_touch (frame_direction.mp (local_incidence sv))
    (sym _ _ ((p.2.2 ek tv).mp et)) (sym _ _ ((ka s).mpr as'))
  have iu := local_incidence ((p.1.2.2 xi u).mp (local_incidence xu))
  exact ge_touch (frame_direction.mp iu)
    (sym _ _ ((vs i).mp (sym _ _ ((p.2.2 xi tv).mp xt)))) us

/-- A path cannot change the output of a paired comparison, even
    when the intermediate point has multiple names. -/
theorem incidence_unique (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (ea : H e a) (xi : H x i)
    (path : ContactPath Q e a x u) : Contact.Row Q i u := by
  rcases path.2 with ⟨zx,zu⟩|⟨z,b,l,r⟩
  · have zi := (sc_origin (repeat_paired.mp p) xi).mp zx
    exact fun t => ⟨fun it => (zi t it).elim,fun ut => (zu t ut).elim⟩
  obtain ⟨c,zc⟩ := p.1.1 z
  exact incidence_pin sym p zc (incidence_pin sym p ea (fun _ => Iff.rfl) zc l) xi r

/-- A change carries any shared test to a test in its direction. -/
theorem incidence_share (p : Contact.Paired Q H G) (ea : H e a) (xu : H x u)
    (together : ∃ t, Q e t ∧ Q x t) : SharedContact Q e a x u := by
  obtain ⟨t,et,xt⟩ := together
  obtain ⟨s,ts⟩ := p.2.1.1 t
  exact ⟨(p.1.2.2 xu x).mp (.inl (fun _ => Iff.rfl)),t,s,et,xt,
    (p.2.1.2.2 ts t).mp (.inl (fun _ => Iff.rfl)),(p.2.2 ea ts).mp et,(p.2.2 xu ts).mp xt⟩

/-- The existence of paths for one change suffices for every change. -/
theorem incidence_lift (p : Contact.Paired Q H G) (ea : H e a) (xu : H x u)
    (route : ContactPath Q e b x v) : ContactPath Q e a x u := by
  refine ⟨p.1.2.2 xu,?_⟩
  rcases route.2 with ⟨zx,_⟩|⟨z,_,⟨_,t,_,et,zt,_⟩,⟨_,s,_,zs,xs,_⟩⟩
  · exact .inl ⟨zx,(sc_origin (repeat_paired.mp p) xu).mp zx⟩
  obtain ⟨c,zc⟩ := p.1.1 z
  exact .inr ⟨z,c,incidence_share p ea zc ⟨t,et,zt⟩,incidence_share p zc xu ⟨s,zs,xs⟩⟩

#print axioms incidence_pin
#print axioms incidence_unique
#print axioms incidence_share
#print axioms incidence_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
