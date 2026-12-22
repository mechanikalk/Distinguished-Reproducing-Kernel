import OPGridJoin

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

/-- Read a point in both orders at the same root r. -/
def OPGridLabels (Q : X → X → Prop) (e o m p r i x y : X) : Prop :=
  ∃ a b u v g h s t, OPGridPoint Q e o m i a b ∧
    am_mul Q e o r b u ∧ am_mul Q e o r a v ∧
    IntrinsicSum Q a u g ∧ IntrinsicSum Q b v h ∧
    CountDivision Q e o p g s x ∧ CountDivision Q e o p h t y

theorem op_grid_labels (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hp : CountPrime Q e o p)
    (hr : rc_count Q e o r) (hi : rc_count Q e o i) :
    ∃ x y, OPGridLabels Q e o m p r i x y ∧ rc_count Q e o x ∧ Smaller Q e o x p ∧
      rc_count Q e o y ∧ Smaller Q e o y p := by
  obtain ⟨a,b,pt⟩ := op_grid_point_exists w hm nm hi
  obtain ⟨u,hu,rb⟩ := cd_mul w hr pt.2.1
  obtain ⟨v,hv,ra⟩ := cd_mul w hr pt.1
  obtain ⟨g,au⟩ := (an_group w).reversible.toProbeSum.total a u
  obtain ⟨h,bv⟩ := (an_group w).reversible.toProbeSum.total b v
  obtain ⟨s,x,sx⟩ := residue_exists w (count_add w pt.1 hu au) hp.1 hp.2.1
  obtain ⟨t,y,ty⟩ := residue_exists w (count_add w pt.2.1 hv bv) hp.1 hp.2.1
  exact ⟨x,y,⟨a,b,u,v,g,h,s,t,pt,rb,ra,au,bv,sx,ty⟩,sx.2.1,sx.2.2.1,ty.2.1,ty.2.2.1⟩

theorem op_grid_collide {x' y' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p d) (pp : am_mul Q e o p p q)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r g)
    (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (first : OPGridLabels Q e o m p r i x y) (last : OPGridLabels Q e o m p r j x' y')
    (dist : OPGridDist Q e o m i j v) :
    rc_count Q e o v ∧
    (SameRow Q x' x ∨ SameRow Q y' y → CountDvd Q e o p v) ∧
    (SameRow Q x' x → SameRow Q y' y → CountDvd Q e o q v) := by
  obtain ⟨a,b,u,l,A,C,s,t,left,rb,ra,au,bl,sx,ty⟩ := first
  obtain ⟨c,h,u',l',B,E,s',t',right,rh,rc,cu,hl,sx',ty'⟩ := last
  obtain ⟨k,z,j',i',hk,hz,ac,bh,kk,zz,tot⟩ := op_grid_dist_digits w hm am_refl am_refl dist left right
  have ab : SameRow Q x' x → CongruentCount Q e o p A B :=
    fun eq => ⟨s,s',x,sx,residue_move w sx' eq⟩
  have ce : SameRow Q y' y → CongruentCount Q e o p C E :=
    fun eq => ⟨t,t',y,ty,residue_move w ty' eq⟩
  refine ⟨count_add w (count_mul w hk hk kk) (count_mul w hz hz zz) tot,?_,
    fun a b => op_grid_face_square w two hp odd pp hr rr ge root hk hz ac bh kk zz tot
      rb rh au cu ra rc bl hl (ab a) (ce b)⟩
  intro eq
  apply op_grid_face w hp hr rr ge root hk hz ac bh kk zz tot rb rh au cu ra rc bl hl
  exact eq.elim (fun a => .inl (ab a)) (fun b => .inr (ce b))

#print axioms OPGridLabels
#print axioms op_grid_labels
#print axioms op_grid_collide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
