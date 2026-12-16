import ReturnFibreOptimum
import ReturnFibreCountMany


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

/-- Three distinct minima at the unit supply the missing direction.
    One attained minimum at each live endpoint supplies the response. -/
theorem fr_joint (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔
      (∀ x, x≠o → ∃ y, fr_min K e f o x y) ∧
      ∃ x y z, fr_min K e f o e x ∧ fr_min K e f o e y ∧
        fr_min K e f o e z ∧ x≠y ∧ y≠z ∧ z≠x := by
  have ne : e≠o := fun he => r.spine.unit (he.symm ▸ r.spine.origin)
  apply (ca_datum r).trans
  constructor
  · intro h
    have ext := (ca_test r).mp h
    constructor
    · intro x nx
      obtain ⟨y,_,leg,_⟩ := ext x o o nx
      exact ⟨y,fr_from_leg r nx leg⟩
    obtain ⟨x,_,hx,_⟩ := ext e o o ne
    obtain ⟨y,_,hy,yx,_⟩ := ext e x x ne
    obtain ⟨z,_,hz,zx,zy⟩ := ext e x y ne
    exact ⟨x,y,z,fr_from_leg r ne hx,fr_from_leg r ne hy,fr_from_leg r ne hz,
      Ne.symm yx,Ne.symm zy,zx⟩
  rintro ⟨all,x,y,z,hx,hy,hz,xy,yz,zx⟩
  apply (ca_iff r).mpr
  apply (ca_law r).mpr
  constructor
  · intro u _
    rcases ca_origin r u with eq|nu
    · subst u
      have s := ((dg_read r).1 o e).mpr rfl
      exact (ca_point r o).mp ⟨o,e,r.1.1 o,r.1.1 o,e,s,s⟩
    exact (fr_thermal r nu).mp (all u nu)
  obtain ⟨_,ot,_⟩ := fr_read r o e
  exact fr_three r ot ((fr_optimum r ne ot).mp hx) ((fr_optimum r ne ot).mp hy)
    ((fr_optimum r ne ot).mp hz) xy yz zx

/-- The finite extension condition is equivalent to the old sentence.
    The endpoint itself may belong to the history. -/
theorem fr_grow (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ ∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y, fr_min K e f o x y ∧ ∀ z, S z → ¬ SameRow (Links K) y z := by
  constructor
  · intro h x nx S fs
    obtain ⟨y,_,leg,fresh⟩ := (ca_extend r).mp ((ca_datum r).mp h) x nx S fs
    exact ⟨y,fr_from_leg r nx leg,fresh⟩
  intro grow
  apply (fr_joint r).mpr
  constructor
  · intro x nx
    obtain ⟨y,h,_⟩ := grow x nx _ (Release.single x)
    exact ⟨y,h⟩
  have ne : e≠o := fun he => r.spine.unit (he.symm ▸ r.spine.origin)
  obtain ⟨x,hx,_⟩ := grow e ne _ (Release.single e)
  obtain ⟨y,hy,fy⟩ := grow e ne _ (Release.single x)
  obtain ⟨z,hz,fz⟩ := grow e ne _ (Release.insert y (Release.single x))
  exact ⟨x,y,z,hx,hy,hz,fun eq => fy y eq.symm (fun _ => Iff.rfl),
    fun eq => fz z (.inr eq.symm) (fun _ => Iff.rfl),fun eq => fz z (.inl eq) (fun _ => Iff.rfl)⟩

#print axioms fr_joint
#print axioms fr_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
