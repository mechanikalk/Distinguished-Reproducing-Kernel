import OPResidueParts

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


/-- u and n refer to the very same residual divisor scan.
    The positive gap is at the odd part of r−1. -/
def OPResidueBound (Q : X → X → Prop) (e o d r u n : X) : Prop :=
  ∃ l t Z h y i f' z A B g, IntrinsicSum Q l e r ∧ rpow_at Q e o d t Z ∧
    am_mul Q e o Z h l ∧ rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
    (¬ CountDvd Q e o d h) ∧ CountDvd Q e o y n ∧ DivisorRead Q e o y i f' ∧
    CountDvd Q e o f' u ∧ rc_count Q e o z ∧ am_mul Q e o z z y ∧ Smaller Q e o y u ∧
    rpow_at Q e o y h A ∧ rpow_at Q e o u h B ∧ CongruentCount Q e o r A B ∧
    rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q A g B ∧ CountDvd Q e o r g ∧
    Smaller Q e o r B

/-- Select all the twos at r−1 and the non-supplying part of n
    independently. The two readings meet in r | u^h − y^h. -/
theorem op_residue_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o n c s)
    (odd : ¬ CountDvd Q e o d n) (os : ¬ CountDvd Q e o d s)
    (hu : rc_count Q e o u) (ne : ¬ SameRow Q u e) (au : am_mul Q e o a u s)
    (hx : rc_count Q e o x) (xe : CongruentCount Q e o r x e)
    (ux : am_mul Q e o u x n) : OPResidueBound Q e o d r u n := by
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have pd : CountPrime Q e o d :=
    ⟨rc_succ (count_one w) two,roc_live w (count_one w) two,fun de =>
      am_one_live w (rc_injective w two
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  obtain ⟨t,Z,h,_,dt,hh,nh,zh,dh⟩ := op_strip w pd hl nl
  obtain ⟨y,b,i,f',j,v,yb,first,last,fv,_,_,fu,yu,all⟩ :=
    op_residue_parts w two hr pow read odd os hu ne au hx xe ux
  have yn : CountDvd Q e o y n := ⟨b,(count_read_counts w last.2).1,yb⟩
  have oy := fun dy => odd (cd_trans w dy yn)
  have of' := fun df => os (cd_trans w df ⟨v,(count_read_counts w last.2).2.2,fv⟩)
  obtain ⟨z,hz,zz⟩ := (op_square_read w two first oy).mp of'
  obtain ⟨A,B,_,g,ya,ub,_,_,ab,hg,ng,ag,rg,rb⟩ := all l t Z h le dt zh hh
  exact ⟨l,t,Z,h,y,i,f',z,A,B,g,le,dt,zh,hh,nh,dh,yn,first,fu,hz,zz,yu,ya,ub,
    ab,hg,ng,ag,rg,rb⟩

#print axioms OPResidueBound
#print axioms op_residue_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
