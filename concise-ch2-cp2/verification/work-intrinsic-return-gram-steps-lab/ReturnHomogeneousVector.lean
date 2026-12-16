import ReturnHomogeneousSlots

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

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


theorem hg_eq (ha : A.1=B.1) (hb : A.2.1=B.2.1) (hc : A.2.2=B.2.2) : A=B := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨u,v,w⟩ := B
  change a=u at ha
  change b=v at hb
  change c=w at hc
  subst u
  subst v
  subst w
  rfl

theorem hg_scale_exists (p : Spine Q e f o) (rk : Radial Q e k) (ha : hg_vector Q e A) :
    ∃ B, hg_scale Q e f k A B ∧ hg_vector Q e B := by
  obtain ⟨x,kx⟩ := p.product rk ha.1
  obtain ⟨y,ky⟩ := p.product rk ha.2.1
  obtain ⟨z,kz⟩ := p.product rk ha.2.2
  exact ⟨(x,y,z),⟨kx,ky,kz⟩,product_axis kx,product_axis ky,product_axis kz⟩

theorem hg_scale_unique (p : Spine Q e f o) (l : hg_scale Q e f k A B)
    (r : hg_scale Q e f k A C) : B=C := by
  exact hg_eq (p.incidence.rays.single l.1 r.1) (p.incidence.rays.single l.2.1 r.2.1)
    (p.incidence.rays.single l.2.2 r.2.2)

theorem hg_solve (p : Spine Q e f o) (ha : hg_vector Q e A) (hc : hg_vector Q e C) :
    ∃ B, hg_plus Q e f A B C ∧ hg_vector Q e B := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨x,ax⟩ := ops.solve p.origin ha.1 hc.1
  obtain ⟨y,ay⟩ := ops.solve p.origin ha.2.1 hc.2.1
  obtain ⟨z,az⟩ := ops.solve p.origin ha.2.2 hc.2.2
  have read := p.incidence.projective_plus p.moves
  exact ⟨(x,y,z),⟨ax,ay,az⟩,((read _ _ _).mpr ax).2.1,
    ((read _ _ _).mpr ay).2.1,((read _ _ _).mpr az).2.1⟩

theorem hg_cancel (p : Spine Q e f o) (l : hg_plus Q e f A B U)
    (r : hg_plus Q e f A C U) : B=C := by
  have ops := Seed.moves p.incidence p.moves
  exact hg_eq (ops.cancel p.origin l.1 r.1) (ops.cancel p.origin l.2.1 r.2.1)
    (ops.cancel p.origin l.2.2 r.2.2)

#print axioms hg_eq
#print axioms hg_scale_exists
#print axioms hg_scale_unique
#print axioms hg_solve
#print axioms hg_cancel

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
