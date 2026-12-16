import ReturnFibreCount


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

variable {s : X}

/-- Three distinct points satisfying only the spread equations at
    the unit already force an asymmetric comparison. -/
theorem fr_three (r : ReturnsAt K e f o) (ot : ReadS K o e t)
    (h1 : ∃ s, ReadS K o x s ∧ ReadS K x e s ∧ Times (Links K) e f s s t)
    (h2 : ∃ s, ReadS K o y s ∧ ReadS K y e s ∧ Times (Links K) e f s s t)
    (h3 : ∃ s, ReadS K o z s ∧ ReadS K z e s ∧ Times (Links K) e f s s t)
    (xy : x≠y) (yz : y≠z) (zx : z≠x) :
    ∃ u v a b, K u v a ∧ K v u b ∧ a≠b := by
  obtain ⟨_,ox,xe,xx⟩ := h1
  obtain ⟨_,oy,ye,yy⟩ := h2
  obtain ⟨_,oz,ze,zz⟩ := h3
  rcases fr_at_unit r ox xe xx ot with hit|⟨_,a⟩
  · exact hit
  rcases fr_at_unit r oy ye yy ot with hit|⟨_,b⟩
  · exact hit
  rcases fr_at_unit r oz ze zz ot with hit|⟨_,c⟩
  · exact hit
  obtain rfl := ca_unique r b a
  obtain rfl := ca_unique r c a
  exact ca_three r a.1 a.2.1 b.1 b.2.1 c.1 c.2.1 xy yz zx

/-- Escaping finite batches supplies the three witnesses using only
    one origin spread as the prescribed product of the two legs. -/
theorem fr_many (r : ReturnsAt K e f o)
    (h : ∀ S : X → Prop, Batch S → ∃ y s, ReadS K o y s ∧ ReadS K y e s ∧
      (∀ z, S z → ¬ SameRow (Links K) y z) ∧ Times (Links K) e f s s t)
    (ot : ReadS K o e t) : ∃ u v a b, K u v a ∧ K v u b ∧ a≠b := by
  obtain ⟨x,_,ox,xe,_,xx⟩ := h _ (Release.single e)
  obtain ⟨y,_,oy,ye,fresh,yy⟩ := h _ (Release.single x)
  obtain ⟨z,_,oz,ze,other,zz⟩ := h _ (Release.insert y (Release.single x))
  have apart {a b : X} (ne : ¬ SameRow (Links K) a b) : a≠b := by
    rintro rfl
    exact ne (fun _ => Iff.rfl)
  exact fr_three r ot ⟨_,ox,xe,xx⟩ ⟨_,oy,ye,yy⟩ ⟨_,oz,ze,zz⟩
    (Ne.symm (apart (fresh x rfl))) (Ne.symm (apart (other y (.inr rfl))))
    (apart (other x (.inl rfl)))

#print axioms fr_three
#print axioms fr_many
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
