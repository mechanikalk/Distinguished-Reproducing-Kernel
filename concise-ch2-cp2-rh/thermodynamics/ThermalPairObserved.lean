import ThermalPairHistory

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

/-- Even before blank recovery the two readings, the single
    blank locations and both energy changes occur on the paired
    sequence, with the same thermal history. -/
theorem thermal_pair_observed (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {U' : X → Prop} (run : PairedAfter Q e o K L n U') :
    ∃ i j E' H' x z m p T S A N U V l h y v b q T' S' A' N' U₁ U₂ l' h' a g B t,
      IntrinsicSum Q n e i ∧ IntrinsicSum Q i e j ∧
      (∀ z, E' z ↔ U' z ∨ SameRow Q o z) ∧ (∀ z, H' z ↔ PairedOutputs Q e o K L U' z ∨ SameRow Q o z) ∧
      RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
      RetainedObservation Q e o K L r s k j H' y v b q T' S' A' N' U₁ U₂ l' h' ∧
      IntrinsicSum Q S S a ∧ IntrinsicSum Q S' S' t ∧
      SingleBlank Q e o L U' a ∧ SingleBlank Q e o L (PairedOutputs Q e o K L U') t ∧
      hs_cube Q e o a g ∧ am_mul Q e o g g B ∧ am_mul Q e o B T' S' ∧
      EntropyBand Q e o A N l h ∧ EntropyBand Q e o A' N' l' h' ∧ ro_less Q e o h l' ∧
      ro_less Q e o T T' ∧ ro_less Q e o S' S ∧ ro_less Q e o U U₁ ∧ ro_less Q e o V U₂ := by
  obtain ⟨V',past,agree,pair⟩ := thermal_pair_history w ee kc lp run
  obtain ⟨i,j,E',H',x,z,m,p,T,S,A,N,U,V,l,h,y,v,b,q,T',S',A',N',U₁,U₂,l',h',a,g,B,t,
    ni,ij,old,last,one,other,ss,tt,prev,shifted,_,more⟩ :=
    thermal_output_observed w ee kc lp two three five four nine past
  have earlier := fun z => (old z).trans (agree z)
  have unit := (thermal_output_keep w ee kc lp past).1 e am_refl
  have later : ∀ z, H' z ↔ PairedOutputs Q e o K L U' z ∨ SameRow Q o z := by
    intro z
    exact ((last z).trans (thermal_output_contact w ee kc lp unit z)).trans
      ⟨Or.imp (pair z).mp (fun h => h),Or.imp (pair z).mpr (fun h => h)⟩
  have start := (thermal_single_without_empty w ee kc lp old a).mpr prev
  exact ⟨i,j,E',H',x,z,m,p,T,S,A,N,U,V,l,h,y,v,b,q,T',S',A',N',U₁,U₂,l',h',a,g,B,t,ni,ij,
    earlier,later,one,other,ss,tt,(thermal_single_without_empty w ee kc lp earlier a).mp start,
    (thermal_single_without_empty w ee kc lp later t).mp (thermal_single_move last shifted),more⟩

#print axioms thermal_pair_observed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
