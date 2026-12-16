import ReturnUnitExteriorVolume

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

namespace UnitExterior
variable {s : mg_side Q e f} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


theorem slot_zero (p : Spine Q e f o) (h : Adjoint Q e f a b) :
    hg_slot Q e f o a o := ⟨_,h,p.times_zero_left h.1⟩

theorem slot_unit (p : Spine Q e f o) (h : Adjoint Q e f a b) :
    hg_slot Q e f e a b := ⟨_,h,p.unit_left h.1⟩

theorem coordinate_forms (p : Spine Q e f o) (s : mg_side Q e f) (h : hg_star Q e f U W) :
    mg_form Q e f s (e,o,o) U W.1 ∧
    ∃ y z, mg_sign Q e f s o W.2.1 y ∧ mg_sign Q e f s o W.2.2 z ∧
      mg_form Q e f s (o,e,o) U y ∧ mg_form Q e f s (o,o,e) U z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,_,y⟩ := mg_sign_value p s (zero_axis p.origin) h.2.1.1
  obtain ⟨_,_,z⟩ := mg_sign_value p s (zero_axis p.origin) h.2.2.1
  have id' : mg_sign Q e f s W.1 o W.1 := by
    exact ⟨_,p.times_zero_right (product_axes s.property).1,ops.plus_zero h.1.1 p.origin⟩
  exact ⟨⟨_,_,_,_,slot_unit p h.1,slot_zero p h.2.1,slot_zero p h.2.2,
      ops.plus_zero (zero_axis p.origin) p.origin,id'⟩,
    _,_,y,z,⟨_,_,_,_,slot_zero p h.1,slot_unit p h.2.1,slot_zero p h.2.2,
      ops.plus_zero h.2.1.1 p.origin,y⟩,
    ⟨_,_,_,_,slot_zero p h.1,slot_zero p h.2.1,slot_unit p h.2.2,
      ops.commute p.origin (ops.plus_zero h.2.2.1 p.origin),z⟩⟩

theorem sign_cancel (p : Spine Q e f o) (h : mg_sign Q e f s o a u)
    (g : mg_sign Q e f s o b v) (eq : u=v) : a=b := by
  subst v
  have ops := Seed.moves p.incidence p.moves
  rcases mg_cases p s with pos|neg
  · exact ops.cancel p.origin ((mg_pos p pos).mp h) ((mg_pos p pos).mp g)
  exact ops.cancel p.origin (ops.commute p.origin ((mg_neg p neg).mp h))
    (ops.commute p.origin ((mg_neg p neg).mp g))

theorem right_nondegenerate (p : Spine Q e f o) (hu : hg_vector Q e U) (hv : hg_vector Q e V)
    (agree : ∀ C u, hg_vector Q e C → mg_form Q e f s C U u → mg_form Q e f s C V u) : U=V := by
  obtain ⟨_,h,j,_⟩ := hg_star_exists p hu
  obtain ⟨_,g,k',_⟩ := hg_star_exists p hv
  obtain ⟨a',_,_,x',y',b',c'⟩ := coordinate_forms p s h
  obtain ⟨d',_,_,u',v',i',l'⟩ := coordinate_forms p s g
  have live : Radial Q e e := .inl rfl
  have rz := zero_axis (e:=e) p.origin
  have first := mg_unique p (agree (e,o,o) _ ⟨live,rz,rz⟩ a') d'
  have second := sign_cancel p x' u' (mg_unique p (agree (o,e,o) _ ⟨rz,live,rz⟩ b') i')
  have third := sign_cancel p y' v' (mg_unique p (agree (o,o,e) _ ⟨rz,rz,live⟩ c') l')
  obtain rfl := hg_eq first second third
  exact hg_eq (adjoint_unique p j.1 k'.1) (adjoint_unique p j.2.1 k'.2.1)
    (adjoint_unique p j.2.2 k'.2.2)

/-- The coordinate construction is equivalent to the volume equation.
In particular a candidate satisfying that equation is forced to be the pole. -/
theorem riesz_iff_pole (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hu : hg_vector Q e U) :
    (∀ C u, hg_vector Q e C → volume Q e f A B C u → mg_form Q e f s C U u) ↔
      pole Q e f s A B U := by
  refine ⟨?_,fun h _ _ _ => volume_riesz p comm h⟩
  intro g
  obtain ⟨V,l,_⟩ := pole_value p s ha hb
  have eq := right_nondegenerate p (s:=s) (pole_vector l) hu
    (fun _ _ hc form => g _ _ hc ((corrected_riesz p comm ha hb hc l).mp form))
  exact eq ▸ l

#print axioms slot_zero
#print axioms slot_unit
#print axioms coordinate_forms
#print axioms sign_cancel
#print axioms right_nondegenerate
#print axioms riesz_iff_pole

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
