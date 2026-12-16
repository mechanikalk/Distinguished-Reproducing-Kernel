import ReturnCalEscape
import ReturnCalCount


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

/-- A single first-order sentence on the compact comparison table.
    The two points to avoid may coincide. No integer, field, phase,
    motion, iteration, metric formula or second table is supplied. -/
def ca_sentence (K : X → X → X → Prop) :=
  ∃ o e, (∀ x, K o x e) ∧
    ∀ x d a b, K x x d → x≠o →
      ∃ y t u, y≠a ∧ y≠b ∧ K y x t ∧ K y y t ∧ K t t u ∧ K d e u

/-- The unit and origin are determined by the constant row. -/
theorem ca_test (r : ReturnsAt K e f o) :
    ca_sentence K ↔ ∀ x a b, x≠o → ∃ y t, ca_leg K o x y t ∧ y≠a ∧ y≠b := by
  constructor
  · rintro ⟨z,c,row,all⟩
    obtain ⟨rfl,rfl⟩ := (datum_sound r.datum).constant c (x:=z) row
    intro x a b nx
    obtain ⟨d,_,xx,_⟩ := rises r x
    obtain ⟨y,t,u,ya,yb,yx,yy,tt,de⟩ := all x d a b xx nx
    exact ⟨_,_,(ca_cells r xx).mpr ⟨yx,yy,u,tt,de⟩,ya,yb⟩
  intro h
  refine ⟨o,e,r.1.1,?_⟩
  intro x d a b xx nx
  obtain ⟨y,t,leg,ya,yb⟩ := h x a b nx
  obtain ⟨yx,yy,u,tt,de⟩ := (ca_cells r xx).mp leg
  exact ⟨y,t,u,ya,yb,yx,yy,tt,de⟩

theorem ca_origin (r : ReturnsAt K e f o) (x : X) : x=o ∨ x≠o := by
  obtain ⟨u,D,g,xu,dir⟩ := r.rawOrient x
  have b := Transport.links ((r.coupled_iff D).mp g)
  rcases r.spine.split ((r.spine.aligned_axis u).mp dir) with h|h
  · exact .inl (r.spine.pin ((b.origin xu).mpr h))
  exact .inr fun hx => h ((b.origin xu).mp (hx.symm ▸ r.spine.origin))

/-- Avoiding a pair is enough. Existence supplies the pointwise response
    and the three witnesses at the unit supply the nontrivial phase. -/
theorem ca_force (r : ReturnsAt K e f o) (h : ca_sentence K) : cl_full K := by
  have ext := (ca_test r).mp h
  apply (ca_law r).mpr
  constructor
  · intro x _
    apply (ca_point r x).mp
    rcases ca_origin r x with rfl|nx
    · have s := ((dg_read r).1 x e).mpr rfl
      exact ⟨x,e,r.1.1 x,r.1.1 x,e,s,s⟩
    obtain ⟨y,t,leg,_⟩ := ext x o o nx
    exact ⟨y,t,leg⟩
  have ne : e≠o := fun he => r.spine.unit (he.symm ▸ r.spine.origin)
  obtain ⟨x,t,hx,_⟩ := ext e o o ne
  obtain ⟨y,u,hy,yx,_⟩ := ext e x x ne
  obtain ⟨z,v,hz,zx,zy⟩ := ext e x y ne
  obtain rfl := ca_unique r hx hy
  obtain rfl := ca_unique r hx hz
  exact ca_three r hx.1 hx.2.1 hy.1 hy.2.1 hz.1 hz.2.1 (Ne.symm yx) (Ne.symm zy) zx

#print axioms ca_sentence
#print axioms ca_test
#print axioms ca_origin
#print axioms ca_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
