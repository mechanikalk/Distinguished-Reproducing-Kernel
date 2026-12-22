import AbcFirstPolynomial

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

variable {E F H : X}

/-- The threshold really must be allowed to depend on the index.
    Begin with the selected row nine. A small even summand forces
    the next height beyond H, before applying the interval test. -/
theorem abc_first_example (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (hF : rc_count Q e o F) (hH : rc_count Q e o H) :
    ∃ j u, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ rc_count Q e o u ∧
      Smaller Q e o H u ∧ AbcEarlyHeight Q e o j u ∧ ¬ AbcFirstTrial Q e o E F j u := by
  obtain ⟨d,t,h,k,c,two,_,four,five,_,nine⟩ := abc_column_seed w
  have hd := rc_succ (count_one w) two
  have hh := count_mul w hd hd four
  obtain ⟨l,Hl⟩ := (an_group w).reversible.toProbeSum.total H e
  have hl := rc_succ hH Hl
  have nl := roc_live w hH Hl
  obtain ⟨i,hi,ni,run⟩ := abc_first_small w two hl nl (rc_succ hh five) (roc_live w hh five)
  obtain ⟨a,b,z,r,_,hit,la,rz⟩ := run c nine
  obtain ⟨j,hj,nj,send⟩ := abc_first_obstruction w hE hF hi ni
  obtain ⟨u,hu,zu,sel,no⟩ := send z (abc_first_pick w hi hit)
  obtain ⟨_,_,_,pt,_⟩ := hit
  have lr := divisor_within w hl (aq_live w la nl pt.2.2.1) ⟨a,pt.1,la⟩
  have lu := within_trans w lr (within_trans w rz zu)
  have Hu := (abc_order w hu hH).resolve_left (fun uH =>
    read_no_back w ⟨e,count_one w,am_one_live w,Hl⟩ (within_trans w lu uH))
  exact ⟨j,u,hj,nj,hu,Hu,sel,no⟩

#print axioms abc_first_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
