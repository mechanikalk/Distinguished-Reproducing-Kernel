import RHSphereDimension
import RHFrameAdjoint
import RHPlaneTrace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The action selected by two marked images has the actual pair formula
    R x = ⟨x,v⟩u − ⟨x,u⟩v, at every point. -/
theorem sphere_pair (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : CarriedFrame Q e o f d u v) {R : X → X → Prop}
    (act : FrameTurn Q o K u v R) (x y : X) :
    R x y ↔ ∃ a b c, ap_value Q e o x u a ∧ ap_value Q e o x v b ∧
      IntrinsicSum Q a c o ∧ FrameSum Q e o u v b c y := by
  have read {z a b : X} (xz : R x z) (xu : ap_value Q e o x u a)
      (xv : ap_value Q e o x v b) :
      ap_value Q e o z u b ∧ ∃ c, IntrinsicSum Q a c o ∧ ap_value Q e o z v c := by
    obtain ⟨c,zv,_⟩ := ap_total w z v
    exact ⟨(hs_action_linear w kval lval act.1).1 xz act.2.1 xv,
      c,an_swap w (frame_skew w kval lval basis act xz act.2.1 zv xu),zv⟩
  constructor
  · intro xy
    obtain ⟨a,xu,_⟩ := ap_total w x u
    obtain ⟨b,xv,_⟩ := ap_total w x v
    obtain ⟨yu,c,ac,yv⟩ := read xy xu xv
    obtain ⟨z,sum⟩ := frame_sum_total w yu.1 yv.1 u v
    obtain ⟨zu,zv⟩ := frame_sum_read w basis.1 sum (am_one_right w yu.1) (am_one_right w yv.1)
    obtain ⟨p,q,bp,cq,pq⟩ := sum
    have zy := frame_separates w basis.1 zu yu zv yv
    exact ⟨a,b,c,xu,xv,ac,p,q,bp,cq,(ag_rows w am_refl am_refl zy).mp pq⟩
  rintro ⟨a,b,c,xu,xv,ac,sum⟩
  obtain ⟨z,xz⟩ := act.1.total x
  obtain ⟨zu,t,at',zv⟩ := read xz xu xv
  obtain ⟨_,_,bu,cv,_⟩ := id sum
  obtain ⟨yu,yv⟩ := frame_sum_read w basis.1 sum
    (am_one_right w (ad_axis w bu)) (am_one_right w (ad_axis w cv))
  have zy := frame_separates w basis.1 zu yu
    (ap_compat w zv am_refl am_refl (an_unique w at' ac)) yv
  exact act.1.respects am_refl ((hs_point_rows w kval lval z y).2.mp zy) xz

/-- Both diagonal components of the marked turn vanish. -/
theorem sphere_trace (w : rw_marked Q e o f M D P)
    (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : CarriedFrame Q e o f e e f) {R : X → X → Prop}
    (act : FrameTurn Q o K e f R) (t : X) :
    PlaneTrace Q e o f R t ↔ SameRow Q t o := by
  have ef := basis.1.2.2.2
  obtain ⟨r,fe,x,ex,_⟩ := act
  obtain ⟨keep,only,_⟩ := hs_action_linear w kval lval r
  have xe := keep ex fe ef
  constructor
  · rintro ⟨y,z,a,b,ey,fz,ye,zf,ab⟩
    have ao := ap_unique w ye (ap_compat w xe (only ex ey) am_refl am_refl)
    have bo := ap_unique w zf (ap_compat w ef (only fe fz) am_refl am_refl)
    exact am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao
  intro eq
  exact ⟨x,e,o,o,ex,fe,xe,ef,(rc_add_zero w am_refl).mpr (am_rev eq)⟩

#print axioms sphere_pair
#print axioms sphere_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
