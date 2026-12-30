import AbcOddPowerDivides
import AbcRaisedRepeat
import AbcRaisedHeight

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

variable {A B V : X}

/-- Observe the same odd degree at both inputs and the old sum.
    The two repeat factors are recovered independently from the sums. -/
def AbcRaisedData (Q : X → X → Prop) (e o a b c r t d x y z m s q h u g A B v V : X) : Prop :=
  rpow_at Q e o a d x ∧ rpow_at Q e o b d y ∧ AbcPoint Q e o x y z m s ∧
  rc_count Q e o q ∧ (¬ SameRow Q q o) ∧ am_mul Q e o c q z ∧ am_mul Q e o r q h ∧
  rc_count Q e o u ∧ am_mul Q e o r u s ∧ rc_count Q e o g ∧
  am_mul Q e o u g q ∧ am_mul Q e o s g h ∧
  AbcRepeatLeg Q e o c A ∧ AbcRepeatLeg Q e o z B ∧ am_mul Q e o A g B ∧
  rpow_at Q e o c t v ∧ rpow_at Q e o c d V ∧
  Within Q e o c z ∧ Within Q e o z V ∧ Within Q e o q v

theorem abc_raised_data (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d) :
    ∃ x y z m s q h u g A B v V, AbcRaisedData Q e o a b c r t d x y z m s q h u g A B v V := by
  have ht := count_add w hi hi ii
  have hd := rc_succ ht td
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨x,ad,_⟩ := abc_power w point.1 point.2.2.1 hd
  obtain ⟨y,bd,_⟩ := abc_power w point.2.1 point.2.2.2.1 hd
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨q,hq,cq⟩ :=
    abc_odd_power_divides w point.1 point.2.1 point.2.2.2.2.2.1 hi ii td ad bd xy
  obtain ⟨m,s,h,u,g,newPoint,rq,hu,ru,hg,ug,sg⟩ :=
    abc_raised_exact w point ht td ad bd xy hq cq
  have nq : ¬ SameRow Q q o := fun qo => (abc_positive w newPoint).2.1 ((am_zero w cq).mpr (.inr qo))
  obtain ⟨_,_,A,_,_,cA⟩ := abc_repeat_legs w point
  obtain ⟨_,_,B,_,_,zB⟩ := abc_repeat_legs w newPoint
  have Ag := abc_raised_repeat w point newPoint ht td ad bd cq hq rq hg sg cA zB
  obtain ⟨v,ct,_⟩ := abc_power w hc nc ht
  obtain ⟨V,cd',_⟩ := abc_power w hc nc hd
  exact ⟨x,y,z,m,s,q,h,u,g,A,B,v,V,ad,bd,newPoint,hq,nq,cq,rq,hu,ru,hg,ug,sg,
    cA,zB,Ag,ct,cd',abc_raised_height w point.1 point.2.1 nc point.2.2.2.2.2.1
      ht td ad bd xy ct cd' hq cq⟩

theorem abc_raised_unique (w : rw_marked Q e o f M D P)
    {X' Y Z N S Q' H U G C E T R : X}
    (point : AbcPoint Q e o a b c n r)
    (left : AbcRaisedData Q e o a b c r t d x y z m s q h u g A B v V)
    (right : AbcRaisedData Q e o a b c r t d X' Y Z N S Q' H U G C E T R) :
    SameRow Q x X' ∧ SameRow Q y Y ∧ SameRow Q z Z ∧ SameRow Q m N ∧
    SameRow Q s S ∧ SameRow Q q Q' ∧ SameRow Q h H ∧ SameRow Q u U ∧
    SameRow Q g G ∧ SameRow Q A C ∧ SameRow Q B E ∧ SameRow Q v T ∧ SameRow Q V R := by
  obtain ⟨ax,by',first,_,_,cq,rq,_,ru,_,_,sg,cA,zB,_,ct,cd',_⟩ := left
  obtain ⟨aX,bY,second,_,_,cQ,rQ,_,rU,_,_,SG,cC,ZE,_,cT,cR,_⟩ := right
  obtain ⟨_,nc,_,_,_,nr,_⟩ := abc_positive w point
  obtain ⟨_,nz,_,_,_,ns,_⟩ := abc_positive w first
  have xX := rpow_unique w ax aX
  have yY := rpow_unique w by' bY
  obtain ⟨zZ,mN,sS⟩ := abc_point_unique w first second xX yY
  have qQ := (am_cancel w nc cq cQ).mpr zZ
  have hH := am_congr w rq rQ am_refl qQ
  have sG := am_move w SG (am_rev sS) am_refl am_refl
  exact ⟨xX,yY,zZ,mN,sS,qQ,hH,(am_cancel w nr ru rU).mpr sS,(am_cancel w ns sg sG).mpr hH,
    abc_repeat_leg_unique w nc cA cC am_refl,abc_repeat_leg_unique w nz zB ZE zZ,
    rpow_unique w ct cT,rpow_unique w cd' cR⟩

#print axioms AbcRaisedData
#print axioms abc_raised_data
#print axioms abc_raised_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
