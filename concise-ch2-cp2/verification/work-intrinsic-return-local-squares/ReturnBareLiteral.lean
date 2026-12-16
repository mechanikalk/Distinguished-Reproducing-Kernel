import ReturnBareInput
import ReturnBareMarked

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The only unpacking beyond definitional equality is the Bridge
    record for the transverse turn and for individual displacements. -/
theorem ls_literal :
    Concise.ContactInput.squares Q ↔ ∃ e o M f D, ls_marked Q e o f M D := by
  constructor
  · rintro ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,split,g⟩
    refine ⟨e,o,M,f,D,sym,m,oe,q,⟨l,n,d⟩,fe,?_,g⟩
    intro x u xu
    rcases split _ _ xu with hit|⟨xe,rx|⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
    · exact .inl hit
    · exact .inr ⟨xe,.inl rx⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨i,j,p⟩,v,w⟩⟩
  rintro ⟨e,o,M,f,D,sym,m,oe,q,d,fe,split,g⟩
  refine ⟨e,o,M,f,D,sym,m,oe,q,⟨d.left,d.right,fun a b => d.edge a b⟩,fe,?_,g⟩
  intro x u xu
  rcases split _ _ xu with hit|⟨xe,rx|⟨t,a,V,r,s,b,v,w⟩⟩
  · exact .inl hit
  · exact .inr ⟨xe,.inl rx⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,r,s,⟨b.left,b.right,fun i j => b.edge i j⟩,v,w⟩⟩

theorem ls_equivalent :
    Concise.ContactInput.squares Q ↔ Concise.ContactInput.datum Q :=
  ls_literal.trans ls_input

theorem ls_solution :
    Concise.ContactInput.squares Q ↔ ∃ e K L, rf_solution Q e K L :=
  ls_literal.trans (exists_congr fun _ => ls_pointed)

theorem ls_strength {Z : Prop} :
    (∃ e K L, rf_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
    Concise.ContactInput.squares Q ∧ Z :=
  pure_strength.trans (and_congr ls_equivalent.symm Iff.rfl)

theorem ls_register :
    Concise.ContactInput.squares Q ↔
    ∃ e K L, rf_solution Q e K L ∧
      pure_record K (pure_record L (Concise.ContactInput.squares Q)) :=
  (show Concise.ContactInput.squares Q ↔
      Concise.ContactInput.squares Q ∧ Concise.ContactInput.squares Q from
    ⟨fun h => ⟨h,h⟩,And.left⟩).trans ls_strength.symm

theorem ls_duality (h : Concise.ContactInput.squares Q) :
    Concise.ContactInput.squares (mg_other Q) ∧
    ¬ Equivalent Q (mg_other Q) ∧ Equivalent (mg_other (mg_other Q)) Q ∧
    (∀ D, Bridge (mg_other Q) (mg_other Q) D ↔ Bridge Q Q D) ∧
    (∀ e K L, rf_solution Q e K L ↔ rf_solution (mg_other Q) e K L) ∧
    ∃ e K L, rf_solution Q e K L ∧
      (∀ R, rf_solution R e K L ↔ Equivalent R Q ∨ Equivalent R (mg_other Q)) := by
  obtain ⟨h',ne,inv,turn,sol,e,K,L,s,ex,_⟩ := mg_dual_return (ls_equivalent.mp h)
  exact ⟨ls_equivalent.mpr h',ne,inv,turn,sol,e,K,L,s,ex⟩

#print axioms ls_literal
#print axioms ls_equivalent
#print axioms ls_solution
#print axioms ls_strength
#print axioms ls_register
#print axioms ls_duality
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
