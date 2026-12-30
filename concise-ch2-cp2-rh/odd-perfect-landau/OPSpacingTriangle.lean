import OPSpacingTriple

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


/-- Three inputs of the same family, with consecutive positive half-gaps
    h and k. Only distances enter the product r. -/
def OPSpacingTriangle (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (h k r s : X) : Prop :=
  rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ rc_count Q e o k ∧ (¬ SameRow Q k o) ∧
    ∃ x a y c z u v j l, OPSpacingAt Q e o d b S x a ∧ OPSpacingAt Q e o d b S y c ∧
      OPSpacingAt Q e o d b S z s ∧ IntrinsicSum Q x h u ∧ IntrinsicSum Q u h y ∧
      IntrinsicSum Q y k v ∧ IntrinsicSum Q v k z ∧ IntrinsicSum Q h k l ∧
      am_mul Q e o h k j ∧ am_mul Q e o j l r

variable {S : X → Prop}

/-- A family of more than two marks supplies a triangle. -/
theorem op_spacing_triangle_exists (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S t g)
    (dt : Smaller Q e o d t) (all : ∀ p, S p → OPNestRead Q e o d b p q) :
    ∃ h k r s, OPSpacingTriangle Q e o d b S h k r s := by
  obtain ⟨x,a,y,c,z,s,left,mid,right,xy,yz⟩ := op_spacing_three_exists w two prod dt all
  obtain ⟨h,u,hh,nh,xu,uy⟩ := op_spacing_half w two left mid xy
  obtain ⟨k,v,hk,nk,yv,vz⟩ := op_spacing_half w two mid right yz
  obtain ⟨l,sum⟩ := (an_group w).reversible.toProbeSum.total h k
  obtain ⟨j,hj,prod'⟩ := cd_mul w hh hk
  obtain ⟨r,_,total⟩ := cd_mul w hj (count_add w hh hk sum)
  exact ⟨h,k,r,s,hh,nh,hk,nk,x,a,y,c,z,u,v,j,l,left,mid,right,xu,uy,yv,vz,sum,prod',total⟩

/-- The product of the three half-gaps gives an exact reading with
    the upper norm, independently of the two-input norm test. -/
theorem op_spacing_triangle_read (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : rc_count Q e o q)
    (all : ∀ p, S p → OPNestRead Q e o d b p q)
    (triangle : OPSpacingTriangle Q e o d b S h k r s) :
    CountGCD Q e o r s q ∧ (CountCoprime Q e o r s ↔ SameRow Q q e) := by
  obtain ⟨hh,nh,hk,nk,x,a,y,c,z,u,v,j,l,left,mid,right,xu,uy,yv,vz,sum,prod,total⟩ := triangle
  obtain ⟨A,P',xx,ae,hp,_,pq⟩ := op_spacing_at w two all left
  obtain ⟨C,R,yy,ce,hr,_,rq⟩ := op_spacing_at w two all mid
  obtain ⟨Z,L,zz,ze,hl,zl,lq⟩ := op_spacing_at w two all right
  have hu := count_add w left.1 hh xu
  have hv := count_add w mid.1 hk yv
  have qa : CountDvd Q e o q a := ⟨P',hp.1,aq_comm w pq (cd_axis w hq)⟩
  have qc : CountDvd Q e o q c := ⟨R,hr.1,aq_comm w rq (cd_axis w hq)⟩
  have qs : CountDvd Q e o q s := ⟨L,hl.1,aq_comm w lq (cd_axis w hq)⟩
  obtain ⟨i,_,hi⟩ := cd_mul w hh hu
  obtain ⟨n,_,kn⟩ := cd_mul w hk hv
  have qi := (op_gap_product w two left.1 left.2.2.1 xx ae hh xu uy hi yy ce hq qa).mp qc
  have qn := (op_gap_product w two mid.1 mid.2.2.1 yy ce hk yv vz kn zz ze hq qc).mp qs
  have qr := op_spacing_triple w hh hk hq hu hv uy yv hi kn qi qn sum prod total
  have lz := within_trans w (show Within Q e o l v from ⟨u,hu,an_swap w (az_rotate w uy sum yv)⟩)
    (show Within Q e o v z from ⟨k,hk,vz⟩)
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w right.1 right.1 zz) ze ((am_zero w lq).mpr (.inr qo))
  have gcd := op_spacing_last w hh nh hk nk sum prod total hl
    (op_limit_strict w (count_add w hh hk sum) hl.1 lz zl) hq nq lq qr
  refine ⟨gcd,fun cop => cop q hq gcd.2.1 gcd.2.2.1,?_⟩
  intro qe i hi ir is'
  obtain ⟨j,hj,ij⟩ := cd_move w (count_greatest w gcd hi ir is') am_refl qe
  exact (factor_one w hi hj ij).1

#print axioms OPSpacingTriangle
#print axioms op_spacing_triangle_exists
#print axioms op_spacing_triangle_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
