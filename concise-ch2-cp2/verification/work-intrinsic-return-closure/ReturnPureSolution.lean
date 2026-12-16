import ReturnPureLaw
import ReturnPureLift
import ReturnPurePartner
import ReturnPureRecords

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Pull back the readings on a single chart. Once the chart and unit
    are fixed, every exact action gives both of these same readings. -/
theorem pure_marked (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    ∃ (K L : X → X → X → Prop) (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      rf_solution Q e K L ∧ Start R E F O ∧ cor_roots R E F ∧
      G e E ∧ G o O ∧ (∀ {x a b}, G x a → G x b → a=b) ∧
      (Bridge Q R G ∨ Bridge Q (po_flip R O) G) ∧ rf_exact R (Deflect R E) ∧
      ∀ A, rf_exact R A → ir_carry G K (rf_value R A E) ∧ ir_carry G L (rf_partner R A E) := by
  obtain ⟨Y,R,G,E,F,O,s,r,dist,de,dz,single,side⟩ :=
    pure_lift_chart (sgl_exact.mp fr) (sgl_iff.mp (sgl_literal.mp h))
  obtain ⟨K,k⟩ := pure_lift_table (G := G) single (rf_value R (Deflect R E) E)
  obtain ⟨L,l⟩ := pure_lift_table (G := G) single (rf_partner R (Deflect R E) E)
  have a := pure_exact s
  have sol : rf_solution Q e K L := by
    refine ⟨dist,Y,R,G,E,O,_,side.imp id ?_,de,pure_law s r,a,k,l⟩
    exact fun d => ⟨d.left,d.right,fun b c =>
      (d.edge b c).trans (pure_lift_cycle s a _ _)⟩
  refine ⟨K,L,Y,R,G,E,F,O,sol,s,r,de,dz,@single,side,a,?_⟩
  intro A exactA
  have u := pure_act_agrees s exactA
  exact ⟨fun i j m => (k i j m).trans (u.1 _ _ _).symm,
         fun i j m => (l i j m).trans (u.2 _ _ _).symm⟩

theorem pure_solution (h : Concise.ContactInput.datum Q) : ∃ e K L, rf_solution Q e K L := by
  obtain ⟨e,_,_,fr,_⟩ := sgl_literal.mp h
  obtain ⟨K,L,_,_,_,_,_,_,sol,_⟩ := pure_marked h fr
  exact ⟨e,K,L,sol⟩

/-- The same two tables work for every proposition. Every endpoint is
    equivalent to the original proposition and admits both next steps. -/
theorem pure_internal (h : Concise.ContactInput.datum Q) :
    ∃ e K L, rf_solution Q e K L ∧
      ∀ P R, pure_chain K L P R → (R ↔ P) ∧
        pure_chain K L P (pure_record K R) ∧ pure_chain K L P (pure_record L R) := by
  obtain ⟨e,K,L,sol⟩ := pure_solution h
  exact ⟨e,K,L,sol,fun _ _ c => ⟨pure_chain_iff sol c,pure_chain_next c⟩⟩

/-- Reproduce the literal input through either face, with the input as
    the sole premise. A recording is reversible, including for this input. -/
theorem pure_self (h : Concise.ContactInput.datum Q) :
    ∃ e K L, rf_solution Q e K L ∧
      ∀ R, pure_chain K L (Concise.ContactInput.datum Q) R → R := by
  obtain ⟨e,K,L,sol⟩ := pure_solution h
  exact ⟨e,K,L,sol,pure_register _ h X Q e K L sol⟩

#print axioms pure_marked
#print axioms pure_solution
#print axioms pure_internal
#print axioms pure_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
