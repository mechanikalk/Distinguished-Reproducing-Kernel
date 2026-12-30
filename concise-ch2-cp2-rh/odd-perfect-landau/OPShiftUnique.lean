import OPShiftParent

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

/-- The first earlier input depends only on the row of the later
    input. Either strict ordering would contradict one of the two
    coprimality tests at an earlier input. -/
theorem op_shift_unique (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (edge1 : OPShiftEdge Q e o d y x)
    (edge2 : OPShiftEdge Q e o d j z) (eq : SameRow Q x z) : SameRow Q y j := by
  have left := (op_shift_edge w two edge1).1
  have right := (op_shift_edge w two edge2).1
  obtain ⟨_,_,_,_,a,b,c,n,p,yy,ae,xx,ce,hp,pb,pn,first⟩ := edge1
  obtain ⟨_,_,_,_,u,v,t,m,q,jj,ue,zz,te,hq,qv,qm,other⟩ := edge2
  have nm := (an_group w).single ((ag_rows w (am_congr w xx zz eq eq)
    am_refl am_refl).mp ce) te
  refine count_bound_antisymm w ((op_bound w left.1 right.1).resolve_right ?_)
    ((op_bound w right.1 left.1).resolve_right ?_)
  · intro jy
    exact hq.2.2.1 (first j u v right.1 right.2.1 jy jj ue q hq.1
      (cd_move w qm am_refl (am_rev nm)) qv)
  intro yj
  exact hp.2.2.1 (other y a b left.1 left.2.1 yj yy ae p hp.1 (cd_move w pn am_refl nm) pb)

#print axioms op_shift_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
