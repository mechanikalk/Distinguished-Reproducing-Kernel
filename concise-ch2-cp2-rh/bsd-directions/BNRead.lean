import BNExclude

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
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}


/-- Neither distance nor their product agrees with the anchor
    classes. Both distances are measured in the actual units. -/
def BNDistinct (Q : X → X → Prop) (e o q r t : X) : Prop :=
  ¬ SameRow Q r o ∧ ¬ SameRow Q t o ∧ ¬ BNBase Q e o q r ∧ ¬ BNBase Q e o q t ∧
    ∃ v, am_mul Q e o r t v ∧ ¬ BNBase Q e o q v

/-- Recover a proposed distance from the normalized area measurement. -/
def BNRead (Q : X → X → Prop) (e o n k u : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s a b R : X) : Prop :=
  ∃ x r m, ZRational Q e o x ∧ IntrinsicSum Q x n r ∧ am_mul Q e o u r R ∧
    BRScan Q e o n k u C s a b x r m

def BNAreas (Q : X → X → Prop) (e o n q k u : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (s a b : X) : Prop :=
  ∃ R T, BNDistinct Q e o q R T ∧ BNRead Q e o n k u C s a b R ∧ BNRead Q e o n k u C s a b T

def BNPoints (Q : X → X → Prop) (e o q d c : X) : Prop :=
  ∃ x U y V R T, BJPoint Q e o c x U ∧ BJPoint Q e o c y V ∧
    IntrinsicSum Q x d R ∧ IntrinsicSum Q y d T ∧ BNDistinct Q e o q R T

theorem bn_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (prime : CountPrime Q e o n) (hd : rc_count Q e o d)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (seq : HVSequence Q e o i p C) (rs : Aligned Q e s)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o)
    (nR : ¬ SameRow Q R o) :
    BNRead Q e o n k u C s a b R ↔ BSDOrderOne Q o C s ∧
      ∃ x U, BJPoint Q e o c x U ∧ IntrinsicSum Q x d R := by
  constructor
  · rintro ⟨x,r,m,hx,xr,ur,read⟩
    have nr := fun ro => nR ((am_zero w ur).mpr (.inr ro))
    obtain ⟨order,_,U,_,_,_,A,_,ux,pt,_⟩ :=
      (br_scan (m:=m) w kc lc hi hp pn two en nn qj qq cube hu nu un hx xr nr seq rs ra na rb nb).mp read
    exact ⟨order,A,U,pt,ag_distrib w xr ux un ur⟩
  rintro ⟨order,x,U,pt,xd⟩
  obtain ⟨A,r,hA,_,Ar,ur,_,test⟩ :=
    br_move w kc lc hi hp pn two en nn qj qq prime hd cube hu nu un pt.1 xd nR
  obtain ⟨m,read⟩ := (test C seq s a b rs ra na rb nb).2.mpr ⟨order,U,pt⟩
  exact ⟨A,r,m,hA,Ar,ur,read⟩

theorem bn_areas (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (prime : CountPrime Q e o n) (hd : rc_count Q e o d)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (seq : HVSequence Q e o i p C) (rs : Aligned Q e s)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    BNAreas Q e o n q k u C s a b ↔ BSDOrderOne Q o C s ∧ BNPoints Q e o q d c := by
  have read := fun R => bn_read (R:=R) w kc lc hi hp pn two en nn qj qq prime hd cube hu nu un seq rs ra na rb nb
  constructor
  · rintro ⟨R,T,test,left,right⟩
    obtain ⟨order,x,U,pt,xd⟩ := (read R test.1).mp left
    obtain ⟨_,y,V,other,yd⟩ := (read T test.2.1).mp right
    exact ⟨order,x,U,y,V,R,T,pt,other,xd,yd,test⟩
  rintro ⟨order,x,U,y,V,R,T,pt,other,xd,yd,test⟩
  exact ⟨R,T,test,(read R test.1).mpr ⟨order,x,U,pt,xd⟩,
    (read T test.2.1).mpr ⟨order,y,V,other,yd⟩⟩

#print axioms BNDistinct
#print axioms BNRead
#print axioms BNAreas
#print axioms BNPoints
#print axioms bn_read
#print axioms bn_areas
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
