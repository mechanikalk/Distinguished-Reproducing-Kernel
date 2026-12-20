import AbcParcelReturn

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

variable {F H J I : X}

/-- A fixed choice of constant and support leaves no freedom in the
    radical, length, width, quotient, remainder or next label by row. -/
def AbcParcelRead (Q : X → X → Prop) (e o F s r t H J v i : X) : Prop :=
  AbcRadical Q e o s r ∧ CountLength Q e o r t ∧ rpow_at Q e o F t H ∧
    CountDivision Q e o H s J v ∧ IntrinsicSum Q J e i

theorem abc_parcel_read (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
    ∃ r t H J v i, AbcParcelRead Q e o F s r t H J v i := by
  obtain ⟨r,rad⟩ := abc_radical_exists w hs ns
  obtain ⟨t,len⟩ := tally_exists w (length_weight w) rad.1
    ((abc_radical_iff w hs ns).mp rad).2.1
  obtain ⟨H,Ft,hH,nH,_⟩ := abc_power w hF nF (tally_output w (length_weight w) len)
  obtain ⟨J,v,div⟩ := residue_exists w hs hH nH
  obtain ⟨i,Ji⟩ := (an_group w).reversible.toProbeSum.total J e
  exact ⟨r,t,H,J,v,i,rad,len,Ft,div,Ji⟩

theorem abc_parcel_unique_read (w : rw_marked Q e o f M D P)
    {G S R T L U V : X} (hF : rc_count Q e o F)
    (left : AbcParcelRead Q e o F s r t H J v i)
    (right : AbcParcelRead Q e o G S R T L U V I)
    (FG : SameRow Q F G) (sS : SameRow Q s S) :
    SameRow Q r R ∧ SameRow Q t T ∧ SameRow Q H L ∧ SameRow Q J U ∧
      SameRow Q v V ∧ SameRow Q i I := by
  obtain ⟨rad,len,Ft,div,Ji⟩ := left
  obtain ⟨rad',len',GT,⟨hU,hV,⟨a,ha,na,Va⟩,b,LU,bV⟩,UI⟩ := right
  have rR := abc_radical_unique w rad rad' sS
  have tT := tally_unique w (length_weight w) (tally_move w len rR am_refl) len'
  have HL := rpow_congr w Ft GT FG tT
  have eq := residue_unique w (abc_power_count w hF Ft) div
    (show CountDivision Q e o H s U V from
      ⟨hU,hV,⟨a,ha,na,(ag_rows w am_refl am_refl (am_rev HL)).mp Va⟩,b,
        am_move w LU (am_rev HL) am_refl am_refl,
        (ag_rows w am_refl am_refl (am_rev sS)).mp bV⟩)
  exact ⟨rR,tT,HL,eq.1,eq.2,(an_group w).single ((ag_rows w eq.1 am_refl am_refl).mp Ji) UI⟩

#print axioms AbcParcelRead
#print axioms abc_parcel_read
#print axioms abc_parcel_unique_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
