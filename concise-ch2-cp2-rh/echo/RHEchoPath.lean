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
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Change only the name of the reference image. -/
theorem echo_name (r : Contact.Row Q v w) :
    ContactPath Q a v x u → ContactPath Q a w x u := by
  rintro ⟨dirs,zero|⟨z,b,⟨zb,t,s,at',zt,ts,vs,bs⟩,next⟩⟩
  · exact ⟨dirs,.inl zero⟩
  exact ⟨dirs,.inr ⟨z,b,⟨zb,t,s,at',zt,ts,(r s).mp vs,bs⟩,next⟩⟩

theorem echo_change (r : Contact.Row Q v w) (p : KeepsShared Q a v) : KeepsShared Q a w := by
  have back : Contact.Row Q w v := fun i => (r i).symm
  exact ⟨fun x => (p.1 x).imp (fun _ h => echo_name r h),
    fun x y t u j xt yt xu yj => p.2 x y t u j xt yt (echo_name back xu) (echo_name back yj)⟩

/-- Return to any live reference. Use its intrinsic contact as
    the old reference so that the new target is the original row.
    This does not require a self-contact at either point. -/
theorem echo_path (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (et : Q e t) (ex : Contact.A Q e x) (xs : Q x s) :
    ∃ a, KeepsShared Q a e ∧ ContactPath Q a e x a ∧ ContactPath Q a e a e := by
  obtain ⟨k,ek,dirs,_⟩ := normalize_target sym p et
  have kx := local_incidence ((dirs x).mp (local_incidence ex))
  have ke := sym _ _ ek
  obtain ⟨a,v,av,kv,h,xa⟩ := p k x kx ⟨e,ke⟩ ⟨s,xs⟩
  have step := normalize_second sym h xa av xs
  have ev := (step.1 e).mp ((xa.1 e).mp ex)
  have ve : Contact.Row Q v e := ge_touch (frame_direction.mp (local_incidence ev)) (sym _ _ kv) ek
  exact ⟨a,echo_change ve h,echo_name ve xa,echo_name ve (inward_name step ve)⟩

#print axioms echo_name
#print axioms echo_change
#print axioms echo_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
