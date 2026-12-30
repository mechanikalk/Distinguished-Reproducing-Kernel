import OPTriTake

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

/-- Two copies of three in the reading require two distinct
    full squares. The remaining square still contains nine and
    its reading divides the original power of r. -/
theorem op_tri_split {N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (tt : am_mul Q e o t t N)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r) (ne : ¬ SameRow Q r t)
    (rk : rpow_at Q e o r k a) (na : am_mul Q e o N a u)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (nm : CountDvd Q e o N m) :
    ∃ q x i z h b y Y I Z H B v R n c s,
      CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧ (¬ SameRow Q q t) ∧
      CongruentCount Q e o t q e ∧ CountMultiplicity Q e o q m d ∧
      rpow_at Q e o q d x ∧ am_mul Q e o q q x ∧ DivisorRead Q e o x i z ∧
      rpow_at Q e o r h b ∧ am_mul Q e o t b z ∧ CountDvd Q e o r z ∧
      CountPrime Q e o y ∧ (¬ CountDvd Q e o d y) ∧ (¬ SameRow Q y t) ∧
      CongruentCount Q e o t y e ∧ CountMultiplicity Q e o y m d ∧
      rpow_at Q e o y d Y ∧ am_mul Q e o y y Y ∧ DivisorRead Q e o Y I Z ∧
      rpow_at Q e o r H B ∧ am_mul Q e o t B Z ∧ CountDvd Q e o r Z ∧
      (¬ SameRow Q q y) ∧ am_mul Q e o x v m ∧ am_mul Q e o Y R v ∧
      (¬ CountDvd Q e o q v) ∧ (¬ CountDvd Q e o y R) ∧ CountDvd Q e o N R ∧
      rc_count Q e o n ∧ am_mul Q e o n n R ∧
      DivisorRead Q e o R c s ∧ CountDvd Q e o s a := by
  have ht := count_prime_three w two three
  have one := rpow_one w (cd_axis w ht.1)
  have sq := rpow_succ one two tt
  obtain ⟨q,x,i,z,h,b,v,c',s',K,A,_,hq,oq,qt,qe,tq,qd,qq,left,rh,tb,rz,
    xv,free,nv,ov,rest,rK,_,Aa,tA,_,_⟩ :=
    op_tri_take w two three hr odd ne one tt rk na base om sq nm
  obtain ⟨y,Y,I,Z,H,B,R,c,s,J,C,n,hy,oy,yt,ye,ty,yd,yy,right,rH,tB,rZ,
    yr,miss,nr,_,scan,_,_,CA,ec,hn,nn⟩ :=
    op_tri_take w two three hr odd ne (rpow_zero (cd_axis w ht.1))
      (am_one_right w (cd_axis w ht.1)) rK tA rest ov sq nv
  have yv := (multiplicity_support w hy ty).mpr (roc_live w (count_one w) two)
  have qy : ¬ SameRow Q q y := fun eq => free (cd_move w yv (am_rev eq) am_refl)
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1
  have full := tally_product w ((multiplicity_power w hq qd y).2 qy) ty xv zero
  have sc := am_congr w ec am_one_left am_refl am_refl
  have sa := cd_trans w (cd_move w CA (am_rev sc) am_refl) Aa
  exact ⟨q,x,i,z,h,b,y,Y,I,Z,H,B,v,R,n,c,s,hq,oq,qt,qe,tq,qd,qq,left,rh,tb,rz,
    hy,oy,yt,ye,full,yd,yy,right,rH,tB,rZ,qy,xv,yr,free,miss,nr,hn,nn,scan,sa⟩

#print axioms op_tri_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
