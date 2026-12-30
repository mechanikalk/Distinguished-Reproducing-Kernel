import AbcSlopeLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b d m q F H K L V : X}

/-- Apply the ceiling comparison at Y^V. The same base covers Y
    at index q and leaves L times the mth power of B^K below Y^V. -/
theorem abc_output_ceiling (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e b) (hd : rc_count Q e o d)
    (hK : rc_count Q e o K) (hm : rc_count Q e o m) (hq : rc_count Q e o q)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o)
    (Km : am_mul Q e o K m F) (qV : am_mul Q e o q V H)
    (FH : Smaller Q e o F H) (hL : rc_count Q e o L) :
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o Z Y →
        ∃ B C W U T P, rc_count Q e o B ∧ Smaller Q e o e B ∧ Smaller Q e o d B ∧
          rpow_at Q e o B q C ∧ Within Q e o Y C ∧ rpow_at Q e o B K W ∧
          rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ rpow_at Q e o W m U ∧
          am_mul Q e o L U T ∧ rpow_at Q e o Y V P ∧ Smaller Q e o T P := by
  have hF := count_mul w hK hm Km
  have hH := count_mul w hq hV qV
  obtain ⟨Z,hZ,nZ,room⟩ := abc_ceiling_room w two hd hH hF FH L hL
  refine ⟨Z,hZ,nZ,?_⟩
  intro Y hY ZY
  have nY : ¬ SameRow Q Y o := fun Yo =>
    read_no_back w ZY ⟨Z,hZ,an_swap w ((rc_add_zero w Yo).mpr am_refl)⟩
  obtain ⟨P',YP,hP,_⟩ := abc_power w hY nY hV
  have low := abc_radix_bound w nV hY nY YP
  have ZP := (abc_order w hP hZ).resolve_left
    (fun PZ => read_no_back w ZY (within_trans w low PZ))
  obtain ⟨B,A,U,T,hB,bB,dB,BA,PA,BU,_,_,LU,TP⟩ := room P' hP ZP
  have eB := (abc_slot_split w hB (count_one w) (count_one w) two bB).1
  have nB := abc_digits_base_live w eB
  obtain ⟨C,BC,hC,nC,_⟩ := abc_power w hB nB hq
  obtain ⟨G,CG,_⟩ := abc_power w hC nC hV
  have CA := rpow_move w CG am_refl am_refl
    (rpow_unique w (abc_power_iterate w BC CG qV) BA)
  have YC := (abc_order w hY hC).resolve_right
    (fun CY => read_no_back w (abc_power_strict w hC nC hY nY CY nV CA YP) PA)
  obtain ⟨W,BW,hW,nW,_⟩ := abc_power w hB nB hK
  obtain ⟨J,WJ,_⟩ := abc_power w hW nW hm
  have WU := rpow_move w WJ am_refl am_refl
    (rpow_unique w (abc_power_iterate w BW WJ Km) BU)
  exact ⟨B,C,W,U,T,P',hB,eB,dB,BC,YC,BW,hW,nW,WU,LU,YP,TP⟩

#print axioms abc_output_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
