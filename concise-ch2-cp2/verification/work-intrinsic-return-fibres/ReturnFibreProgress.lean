import ReturnFibreSustain
import ReturnFibreSeed
import ReturnFibreAxis
import ReturnFibreJoint
import ReturnFibreQuad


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

/-- Every returning chart has at least one live axial endpoint with
    a minimum. Progress there already detects the scalar involution. -/
theorem fr_progress_iff (r : ReturnsAt K e f o) :
    fr_progress K e f o ↔ ∃ x y a b, K x y a ∧ K y x b ∧ a≠b := by
  refine ⟨?_,fr_sustain r⟩
  intro grow
  obtain ⟨x,rx,nx,heat⟩ := fr_seed r
  have live : x≠o := fun eq => nx (eq.symm ▸ r.spine.origin)
  obtain ⟨y,h⟩ := (fr_thermal r live).mpr heat
  obtain ⟨d,path,best⟩ := h
  obtain ⟨t,ot,_⟩ := fr_read r o x
  apply fr_axis_many r rx nx ot
  intro S fs
  obtain ⟨z,j,g,le,fresh⟩ := grow x live y d path S fs
  have min := fr_keep r ⟨d,path,best⟩ path g le
  obtain ⟨s,oz,zx,ss⟩ := (fr_optimum r live ot).mp min
  exact ⟨z,s,oz,zx,fresh,ss⟩

/-- The same progress test can be stated by increasing or maintaining
    the sum of quadrances while exactly preserving the net comparison. -/
theorem fr_nonloss (r : ReturnsAt K e f o) :
    fr_progress K e f o ↔
      ∀ x, x≠o → ∀ y j, fr_split K e f o x y j → ∀ S : X → Prop, Batch S →
        ∃ z k, fr_split K e f o x z k ∧ NormBelow (Links K) e f j k ∧
          ∀ u, S u → ¬ SameRow (Links K) z u := by
  have p := r.spine
  obtain ⟨_,ee⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) (.inl rfl)
  constructor
  · intro g x nx y j s S fs
    obtain ⟨d,path,dj⟩ := fr_split_path r ee s
    obtain ⟨z,l,next,le,fresh⟩ := g x nx y d path S fs
    obtain ⟨k,part,lk⟩ := fr_path_split r ee next
    exact ⟨z,k,part,(fr_reverse p dj lk).mpr le,fresh⟩
  intro g x nx y d path S fs
  obtain ⟨j,s,dj⟩ := fr_path_split r ee path
  obtain ⟨z,k,part,le,fresh⟩ := g x nx y j s S fs
  obtain ⟨l,next,lk⟩ := fr_split_path r ee part
  exact ⟨z,l,next,(fr_reverse p dj lk).mp le,fresh⟩

/-- The exact additional content beyond progress is attainment of
    the bound at each live point. -/
theorem fr_decompose (r : ReturnsAt K e f o) :
    ir_datum (Links K) ↔ fr_progress K e f o ∧ ∀ x, x≠o → ∃ y, fr_peak K e f o x y := by
  constructor
  · intro h
    have asym := ((ca_law r).mp (ca_force r ((ca_datum r).mp h))).2
    refine ⟨fr_sustain r asym,?_⟩
    intro x nx
    obtain ⟨y,g⟩ := ((fr_joint r).mp h).1 x nx
    exact ⟨y,(fr_peak_iff r).mpr g⟩
  rintro ⟨grow,all⟩
  apply (fr_grow r).mpr
  intro x nx S fs
  obtain ⟨y,g⟩ := all x nx
  obtain ⟨d,path,best⟩ := (fr_peak_iff r).mp g
  obtain ⟨z,_,h,le,fresh⟩ := grow x nx y d path S fs
  exact ⟨z,fr_keep r ⟨_,path,best⟩ path h le,fresh⟩

#print axioms fr_progress_iff
#print axioms fr_nonloss
#print axioms fr_decompose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
