import ReturnSingleInput
import ReturnSingleReduced

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
/-- Unpack the two uses of a comparison-preserving total relation.
All other phrases in the standalone statement agree by reduction. -/
theorem sgl_literal : Concise.ContactInput.datum Q ↔ sgl_datum Q := by
  constructor
  · rintro ⟨e,o,M,⟨sym,m,oe,r,f,D,q,⟨l,n,d⟩,fe,row,test⟩,all⟩
    refine ⟨e,o,M,⟨sym,m,oe,r,f,D,q,⟨l,n,d⟩,fe,row,?_⟩,all⟩
    intro x u xu
    rcases test x u xu with t|⟨xe,c|⟨t,a,V,rt,ut,⟨i,j,p⟩,xa,ra⟩⟩
    · exact .inl t
    · exact .inr ⟨xe,.inl c⟩
    exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,⟨i,j,p⟩,xa,ra⟩⟩
  rintro ⟨e,o,M,⟨sym,m,oe,r,f,D,q,d,fe,row,test⟩,all⟩
  refine ⟨e,o,M,⟨sym,m,oe,r,f,D,q,⟨d.left,d.right,fun a b => d.edge a b⟩,fe,row,?_⟩,all⟩
  intro x u xu
  rcases test x u xu with t|⟨xe,c|⟨t,a,V,rt,ut,v,xa,ra⟩⟩
  · exact .inl t
  · exact .inr ⟨xe,.inl c⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,rt,ut,⟨v.left,v.right,fun a b => v.edge a b⟩,xa,ra⟩⟩

theorem sgl_previous :
    Concise.ContactInput.datum Q ↔ Concise.ReturnInput.datum Q :=
  sgl_literal.trans (sgl_iff.trans ent_literal.symm)

theorem sgl_solution : Concise.ContactInput.datum Q ↔
    ∃ e K, rf_solution Q e K (cs_face_other K) :=
  sgl_literal.trans (sgl_iff.trans ent_solution)

theorem sgl_exists : ∃ (X : Type) (Q : X → X → Prop), Concise.ContactInput.datum Q := by
  obtain ⟨X,Q,h⟩ := ent_exists
  exact ⟨X,Q,sgl_previous.mpr h⟩

#print axioms sgl_literal
#print axioms sgl_previous
#print axioms sgl_solution
#print axioms sgl_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
