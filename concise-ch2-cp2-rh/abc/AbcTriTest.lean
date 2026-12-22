import AbcReturnLaws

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

variable {K R : X}

/-- Keep the actual output of the square construction. -/
def AbcTriHeight (Q : X → X → Prop) (e o K s : X) : Prop :=
  ∃ a b c n r d i l m, AbcPoint Q e o a b c n r ∧ IntrinsicSum Q e e d ∧
    (¬ CountDvd Q e o d b) ∧ AbcRightLift Q e o d a b c n r i l K m s

theorem abc_tri_data (w : rw_marked Q e o f M D P) (ht : AbcTriHeight Q e o K s) :
    rc_count Q e o K ∧ (¬ SameRow Q K o) ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
    TurnRoot Q e o K := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lift⟩ := ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,legs,out,_⟩ := lift
  obtain ⟨hK,nK,_,_,hs,ns,_⟩ := abc_positive w out
  exact ⟨hK,nK,hs,ns,abc_norm_root w out legs⟩

/-- Test the comparison on the same output that exhibits the lift. -/
def AbcTriPick (Q : X → X → Prop) (e o k K : X) : Prop :=
  ∃ s l x y, AbcTriHeight Q e o K s ∧ IntrinsicSum Q k e l ∧
    rpow_at Q e o K k x ∧ rpow_at Q e o s l y ∧ Smaller Q e o y x

/-- Retain a given support R and allow a positive label j on each
    of the three factors. The remaining product is paid for by q. -/
def AbcTriHit (Q : X → X → Prop) (e o R k K j : X) : Prop :=
  ∃ s q m x y v l u t, AbcTriHeight Q e o K s ∧
    rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
    am_mul Q e o R q m ∧ CountDvd Q e o s m ∧ am_mul Q e o j j x ∧
    am_mul Q e o x j y ∧ am_mul Q e o y q v ∧ IntrinsicSum Q k e l ∧
    rpow_at Q e o K k t ∧ rpow_at Q e o v l u ∧ Smaller Q e o u t

theorem abc_tri_label (w : rw_marked Q e o f M D P) (pick : AbcTriPick Q e o k K) :
    AbcTriHit Q e o e k K e := by
  obtain ⟨s,l,x,y,ht,kl,Kx,sy,yx⟩ := pick
  obtain ⟨_,_,hs,ns,_⟩ := abc_tri_data w ht
  exact ⟨s,s,s,e,e,s,l,y,x,ht,count_one w,am_one_live w,hs,ns,am_one_left,cd_self w hs,
    am_one_left,am_one_left,am_one_left,kl,Kx,sy,yx⟩

#print axioms AbcTriHeight
#print axioms abc_tri_data
#print axioms AbcTriPick
#print axioms AbcTriHit
#print axioms abc_tri_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
