import OrderedGrowth
import OrderedCycle
import OrderedSplitRoots
import OrderedHeatSigns

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

/-- The fresh row requirement excludes an origin automatically. -/
theorem ordered_grows_live (r : ReturnsAt K e f o) (grow : ordered_grows K x) :
    ¬ Origin (Links K) x := by
  intro null
  obtain ⟨_,z,y,g,xz,_,_,fresh⟩ := grow _ (Release.single x) ⟨x,rfl⟩
    (fun a ha => ⟨_,central_identity K,show x=a from ha.symm⟩)
  have zo := (Transport.links g.1).origin xz
  have eq := (r.spine.pin (zo.mp null)).trans (r.spine.pin null).symm
  exact fresh x rfl (eq ▸ (show SameRow (Links K) z z from fun _ => Iff.rfl))

theorem ordered_expansion (r : ReturnsAt K e f o) :
    (∃ x, ordered_grows K x) ↔ FixedRoots (Links K) e f ∧ CentreRoots K := by
  constructor
  · rintro ⟨x,g⟩
    exact (ordered_central_iff r).mp (ordered_grows_steps r (ordered_grows_live r g) g)
  intro h
  exact ⟨e,(ordered_grows_iff r r.spine.unit).mpr ((ordered_central_iff r).mpr h)⟩

theorem ordered_expand_all (r : ReturnsAt K e f o) (h : ∃ x, ordered_grows K x)
    (ny : ¬ Origin (Links K) y) : ordered_grows K y :=
  (ordered_grows_iff r ny).mpr ((ordered_central_iff r).mpr ((ordered_expansion r).mp h))

/-- An unmarked growth rule selects the phase together with closure
    of its fixed scalars under the Pythagorean operation. -/
theorem ordered_complex_iff (r : ReturnsAt K e f o) :
    let p := r.spine
    let add := polar_code_add p
    let mul := polar_code_mul p
    let star := polar_code_star p
    (∃ x, ordered_grows K x) ↔
    ∃ i, ordered_phase p i ∧
      ∀ a b : Rc, eqc (star a) a → eqc (star b) b →
        ∃ c, eqc (star c) c ∧ eqc (mul c c) (add (mul a a) (mul b b)) := by
  intro p add mul star
  refine (ordered_expansion r).trans ?_
  constructor
  · rintro ⟨roots,centre⟩
    obtain ⟨i,phase⟩ := (ordered_phase_iff r).mp centre
    exact ⟨i,phase,(ordered_split_roots r phase).mp roots⟩
  rintro ⟨i,phase,pyth⟩
  exact ⟨(ordered_split_roots r phase).mpr pyth,(ordered_phase_iff r).mpr ⟨i,phase⟩⟩

/-- This is the precise extra order information in the thermal test.
    It is enough to have responses along just one axis. -/
theorem ordered_thermal_iff (r : ReturnsAt K e f o) :
    ((∀ x, Radial (Links K) e x → ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ x y a b, K x y a ∧ K y x b ∧ a≠b) ↔
    (∃ x, ordered_grows K x) ∧
      ∀ a, Adjoint (Links K) e f a a → SquareValue (Links K) e f a ∨
        ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b := by
  have mid := (ordered_heat_axis r).trans (ordered_heat_signs r)
  constructor
  · rintro ⟨heat,asym⟩
    obtain ⟨roots,sign⟩ := mid.mp heat
    exact ⟨(ordered_expansion r).mpr ⟨roots,PolarThermal.polar_thermal_phase r heat asym⟩,sign⟩
  rintro ⟨grow,sign⟩
  obtain ⟨roots,centre⟩ := (ordered_expansion r).mp grow
  obtain ⟨i,j,outputs⟩ := (Cycle.roots r).mpr centre
  obtain ⟨x,y,xy,yx⟩ := outputs.1
  exact ⟨mid.mpr ⟨roots,sign⟩,x,y,i,j,xy,yx,(Cycle.orientations r outputs).1⟩

#print axioms ordered_grows_live
#print axioms ordered_expansion
#print axioms ordered_expand_all
#print axioms ordered_complex_iff
#print axioms ordered_thermal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
