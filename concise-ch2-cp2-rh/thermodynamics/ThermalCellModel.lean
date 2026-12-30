import ThermalCellReturn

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

/-- One unit input. The first paired readings reproduce the unit,
    the first contact supplies the missing blank, and a new test
    distinguishes the two observations even though the old tests
    are all still present. -/
theorem thermal_cell_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
      (r s k : X), Q e e ∧ Origin Q o ∧ rax_solution Q e K L ∧
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      let U' := SameRow Q e
      let V' := CellOutputs Q e o K L U'
      (∃ d u v m, K e e d ∧ L u u d ∧ L v v d ∧
        MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧
        ro_positive Q e o m ∧ ap_value Q e o u u m ∧ ap_value Q e o v v m ∧
        ap_value Q e o u v o ∧ ¬ SameRow Q u v ∧ L u v e) ∧
      PairedOutputs Q e o K L U' e ∧ ¬ PairedOutputs Q e o K L U' o ∧ V' o ∧
      LabelMate K L e o o ∧ (¬ ∃ t, Q o t) ∧
      OutputAfter Q e o K L o U' ∧
      (∀ z, U' z → V' z) ∧
      (∃ a t, V' a ∧ TableLabels K L t ∧ LabelMate K L e a t ∧ ¬ ∃ b, U' b ∧ LabelMate K L e b t) ∧
      ∃ i j E' H' x z m p T S A N U V l h y v b q T' S' A' N' U₁ U₂ l' h' a g B t,
        IntrinsicSum Q o e i ∧ IntrinsicSum Q i e j ∧
        (∀ z, E' z ↔ U' z ∨ SameRow Q o z) ∧ (∀ z, H' z ↔ V' z) ∧
        RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
        RetainedObservation Q e o K L r s k j H' y v b q T' S' A' N' U₁ U₂ l' h' ∧
        IntrinsicSum Q S S a ∧ IntrinsicSum Q S' S' t ∧
        SingleBlank Q e o L U' a ∧ SingleBlank Q e o L V' t ∧
        SingleBlank Q e o L (PairedOutputs Q e o K L U') t ∧
        hs_cube Q e o a g ∧ am_mul Q e o g g B ∧ am_mul Q e o B T' S' ∧
        EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧ ro_less Q e o h l' ∧
        ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U₁ ∧ ro_less Q e o V U₂ := by
  obtain ⟨X,Q,e,_,_,ee,sol,_⟩ := polar_closed
  obtain ⟨o,K,L,origin,solution,part,_⟩ := (thermal_cell_return (polar_recover sol ee)).2 e ee
  obtain ⟨r,s,k,two,three,five,read,_,_,_,_,frame,blank,miss,_,_,all⟩ := part
  have base : OutputAfter Q e o K L o (SameRow Q e) := fun _ start _ => start o am_refl
  obtain ⟨_,⟨keep,_,_,_,d,_,_,t,_,_,_,_,_,_,high,_,_,label,hit,none⟩,observed⟩ := all _ _ base
  have unit : PairedOutputs Q e o K L (SameRow Q e) e := by
    obtain ⟨_,u,v,_,_,_,_,mu,mv,_,_,_,_,_,uv⟩ := frame
    exact .inr ⟨u,v,mu,mv,uv⟩
  exact ⟨X,Q,e,o,K,L,r,s,k,ee,origin,solution,two,three,five,frame,unit,miss,blank o am_refl,
    (read o o).mpr (.inr ⟨origin,origin⟩),fun ⟨t,h⟩ => origin t h,base,keep,
    ⟨d,t,high.1,label,hit,none⟩,observed⟩

#print axioms thermal_cell_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
