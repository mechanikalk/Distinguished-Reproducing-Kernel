import OrderedComplex
import OrderedModels
import OrderedGeometryReturn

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

/-- For *any* admissible frame on the table, the unmarked cycle
    selects a single scalar action working simultaneously for both
    signs of the geometry, every comparison and every ordered word. -/
theorem ordered_reproduction (r : ReturnsAt K e f o) :
    let p := r.spine
    let Q := Links K
    let E := polar_code_one Q e
    ordered_cycle K ↔
    ∃ a, ordered_phase p a ∧
      let T := ordered_geometry_action p a
      let d := ordered_scale p a
      ordered_products p d ∧ CentralMotion K T ∧ SquaresTo K T (HalfTurn Q) ∧
      (∀ sign, Transport (Dual Q e sign) T ∧ Transport (Projective.quadrance Q e sign) T ∧
        Transport (Projective.spread Q e sign) T) ∧
      ∀ (vs : List (Rc × Rc)) (x : Rc × Rc × Rc),
        ordered_eq3 (vs.foldr (fun v => ordered_compact p (d v)) x)
          (ordered_act p (vs.foldr (fun _ => polar_code_mul p a) E)
            (vs.foldr (ordered_boost p) x)) := by
  intro p Q E
  refine ((ordered_cycle_iff r).trans (ordered_phase_iff r)).trans ?_
  constructor
  · rintro ⟨a,ph⟩
    obtain ⟨_,_,eu,ut,hit⟩ := (ordered_geometry_double_pole r a).mp ph
    obtain ⟨_,good,central,sq,measure,_⟩ := ordered_geometry_from_zero r eu ut hit
    exact ⟨a,ph,good,central,sq,measure,
      ordered_all_words r ph (fun v => (ordered_pair Q e).refl (ordered_scale p a v))⟩
  rintro ⟨a,ph,_⟩
  exact ⟨a,ph⟩

/-- A closed witness. Existence of the stronger growth law and
    the phase for every admissible marking of this same table. -/
theorem ordered_exists :
    ∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
      ordered_cycle K ∧ (∃ x, ordered_grows K x) ∧
      (∃ e f o, ReturnsAt K e f o ∧ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∀ e f o, ∀ r : ReturnsAt K e f o,
        let p := r.spine
        let star := polar_code_star p
        let mul := polar_code_mul p
        let add := polar_code_add p
        ∃ i, ordered_phase p i ∧ ordered_products p (ordered_scale p i) ∧
          ∀ a b, eqc (star a) a → eqc (star b) b →
            ∃ c, eqc (star c) c ∧ eqc (mul c c) (add (mul a a) (mul b b)) := by
  obtain ⟨X,K,e,f,o,law,grow,cycle,heat⟩ := FieldModel.OrderedExamples.ordered_model_total
  refine ⟨X,K,datum_full law.datum,cycle,⟨e,grow⟩,⟨e,f,o,law,heat⟩,?_⟩
  intro b c t r p star mul add
  obtain ⟨i,ph,pyth⟩ := (ordered_complex_iff r).mp ⟨e,grow⟩
  exact ⟨i,ph,ordered_words r ph (fun _ => (ordered_pair (Links K) b).refl _),pyth⟩

#print axioms ordered_reproduction
#print axioms ordered_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
