import ThermalContactCell
import RHShellLimit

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

/-- Read the compact table, the partner on its matched open rows,
    and the partner on actual contacts of the inputs. Every member
    must be a cell output. No old member is included by fiat. -/
def CellOutputs (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (z : X) : Prop :=
  (∃ x y, U' x ∧ U' y ∧ K x y z) ∨
  (∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z) ∨
  ∃ x y, U' x ∧ U' y ∧ Q x y ∧ L x y z

/-- Iterate starting with one unit row. No inclusion of a collection
    in its next observation is specified here. -/
def OutputAfter (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n : X) (V' : X → Prop) : Prop :=
  ∀ F : X → (X → Prop) → Prop,
    (∀ i, SameRow Q i o → F i (SameRow Q e)) →
    (∀ i j W', F i W' → IntrinsicSum Q i e j →
      F j (CellOutputs Q e o K L W')) → F n V'

theorem thermal_output_after (K L : X → X → X → Prop) (cn : rc_count Q e o n) :
    ∃ V', OutputAfter Q e o K L n V' := by
  refine rc_induct cn (fun i => ∃ V', OutputAfter Q e o K L i V') ?_ ?_
  · exact fun i iz => ⟨SameRow Q e,fun _ start _ => start i iz⟩
  rintro i j _ ⟨V',run⟩ ij
  exact ⟨CellOutputs Q e o K L V',fun F start next => next i j V' (run F start next) ij⟩

theorem thermal_output_map (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    {U' V' : X → Prop} (sub : ∀ z, U' z → V' z) :
    ∀ z, CellOutputs Q e o K L U' z → CellOutputs Q e o K L V' z := by
  have send : ∀ z, MatchedRows Q e o K L U' z → MatchedRows Q e o K L V' z := by
    rintro z ⟨ball,x,i,ux,xi,zi⟩
    exact ⟨ball,x,i,sub x ux,xi,zi⟩
  rintro z (⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,hit⟩|⟨x,y,ux,uy,xy,hit⟩)
  · exact .inl ⟨x,y,sub x ux,sub y uy,hit⟩
  · exact .inr (.inl ⟨x,y,send x ux,send y uy,hit⟩)
  exact .inr (.inr ⟨x,y,sub x ux,sub y uy,xy,hit⟩)

#print axioms CellOutputs
#print axioms OutputAfter
#print axioms thermal_output_after
#print axioms thermal_output_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
