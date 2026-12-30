import ThermalBlankStage
import ThermalContactFit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A unique blank is a test for either fitting ratio. Read the
    doubled candidate as quadrance for one and spread for the other. -/
theorem thermal_blank_ratios (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    {V' : X → Prop} (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : am_mul Q e o m p e) (first : RadialCell Q e o x t p)
    (one : ∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) :
    ∃ a T S v, rc_count Q e o a ∧ am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
      PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
      ro_positive Q e o T ∧ ro_positive Q e o S ∧
      IntrinsicSum Q T T v ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q v t e ∧
      (SameRow Q S T ↔ SameRow Q m e) ∧ (ro_less Q e o S T ↔ ro_less Q e o e m) ∧
      ∀ Y q, IntrinsicSum Q Y Y q →
        (SingleBlank Q e o L V' q ↔ SameRow Q Y S) ∧
        ∀ j, IntrinsicSum Q q j e → (SingleBlank Q e o L V' j ↔ SameRow Q Y T) := by
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  obtain ⟨_,a,T,S,v,b,_,_,_,_,_,_,_,_,_,_,_,_,ca,atm,ase,top,near,pt,ps,tt,ss,vb,
    eq,lt,geo,ip,_⟩ := thermal_contact_fit w k' l' two three five cm nm mp
  obtain ⟨_,_,i,_,si,_,_,_,cell⟩ := thermal_outer_mode w two three geo ps
  have it := (thermal_cell_order w cell first).2.mp ip
  have bt := am_trans ((an_group w).single ss si) it
  have st := (ag_rows w am_refl am_refl bt).mp ss
  have vt := (ag_rows w am_refl bt am_refl).mp vb
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  refine ⟨a,T,S,v,ca,atm,ase,top,near,pt,ps,tt,st,vt,eq,lt,?_⟩
  intro Y q yy
  have ry := thermal_twice w two yy
  refine ⟨(one q).trans (am_cancel w pr.2 ry (thermal_twice w two st)).symm,?_⟩
  intro j qj
  have both : SameRow Q j t ↔ SameRow Q q v :=
    ⟨fun jt => (an_group w).cancel
      ((ag_rows w jt am_refl am_refl).mp (an_swap w qj)) (an_swap w vt) am_refl,
     fun qv => (an_group w).cancel ((ag_rows w qv am_refl am_refl).mp qj) vt am_refl⟩
  exact ((one j).trans both).trans (am_cancel w pr.2 ry (thermal_twice w two tt)).symm

#print axioms thermal_blank_ratios
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
