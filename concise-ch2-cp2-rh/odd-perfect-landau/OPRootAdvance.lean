import OPRootTrace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Replace the weight by the common reading. This advances both
    offsets by one power of the corresponding multiplier. -/
theorem op_root_advance (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hz : rc_count Q e o z) (hv : rc_count Q e o v)
    (line : OPRootLine Q e o a z b v u) (zb : am_mul Q e o z b k)
    (av : am_mul Q e o a v m) :
    ∃ d h, am_mul Q e o z u d ∧ IntrinsicSum Q d v h ∧ OPRootLine Q e o a z k m h := by
  obtain ⟨hu,c,d,h,au,zu,cb,dv⟩ := line
  have hh := count_add w (count_mul w hz hu zu) hv dv
  obtain ⟨p,hp,za⟩ := cd_mul w hz ha
  obtain ⟨i,_,pu⟩ := cd_mul w hp hu
  obtain ⟨x,_,ax⟩ := cd_mul w ha hh
  obtain ⟨y,_,zy⟩ := cd_mul w hz hh
  have ix := ag_distrib w dv (op_reassociate w (aq_comm w za (cd_axis w ha)) zu pu) av ax
  have iy := ag_distrib w cb (op_reassociate w za au pu) zb zy
  obtain ⟨t,xt⟩ := (an_group w).reversible.toProbeSum.total x k
  exact ⟨d,h,zu,dv,hh,x,y,t,ax,zy,xt,an_swap w (az_rotate w (an_swap w ix) iy xt)⟩

#print axioms op_root_advance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
