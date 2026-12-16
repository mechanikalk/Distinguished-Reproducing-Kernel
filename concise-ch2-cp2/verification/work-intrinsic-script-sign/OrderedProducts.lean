import OrderedWords
import OrderedProbe
import OrderedPhaseRatio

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

/-- Evaluate each mixed word at the same marked input. This determines
    the direction function everywhere, even without assuming that it
    preserves scalar-code equality. -/
theorem ordered_read (r : ReturnsAt K e f o) (d : Rc × Rc → Rc × Rc) :
    let p := r.spine
    let U := (polar_code_one (Links K) e,polar_code_zero p)
    ordered_products p d ↔ ordered_phase p (d U).1 ∧
      ∀ v, ordered_eq2 (d v) (ordered_scale p (d U).1 v) := by
  intro p U
  constructor
  · intro h
    let z := (polar_code_zero p,U)
    have test : ordered_probe p (d U) := ⟨(h.1 U U z).2,(h.2 U U z).2.1⟩
    obtain ⟨phase,_⟩ := ordered_pin r test
    refine ⟨phase,?_⟩
    intro v
    have P := ordered_pair (Links K) e
    have R := polar_code_equivalence (Links K) e
    obtain ⟨unit,first⟩ := ordered_mark r
    have a := R.trans (polar_code_opposite p (R.trans (first (d U)) phase.1))
      (polar_code_neg_neg r _)
    exact P.trans (P.symm (ordered_one r unit (d v)))
      (P.trans (h.1 v U z).2 (ordered_scale_congr p a (P.refl v)))
  rintro ⟨ph,scaled⟩
  exact ordered_words r ph scaled

theorem ordered_products_iff (r : ReturnsAt K e f o) (d : Rc × Rc → Rc × Rc) :
    ordered_products r.spine d ↔ ∃ a, ordered_phase r.spine a ∧
      ∀ v, ordered_eq2 (d v) (ordered_scale r.spine a v) := by
  constructor
  · intro good
    exact ⟨_,(ordered_read r d).mp good⟩
  rintro ⟨_,ph,all⟩
  exact ordered_words r ph all

theorem ordered_full (r : ReturnsAt K e f o) :
    CentreRoots K ↔ ∃ d, ordered_products r.spine d := by
  refine (ordered_phase_iff r).trans ?_
  constructor
  · rintro ⟨a,ph⟩
    exact ⟨ordered_scale r.spine a,ordered_words r ph (fun _ => (ordered_pair (Links K) e).refl _)⟩
  rintro ⟨d,good⟩
  exact ⟨_,((ordered_read r d).mp good).1⟩

theorem ordered_local (r : ReturnsAt K e f o) :
    (∃ u, ordered_probe r.spine u) ↔ ∃ d, ordered_products r.spine d := by
  constructor
  · rintro ⟨u,test⟩
    exact ⟨ordered_scale r.spine u.1,ordered_words r (ordered_pin r test).1
      (fun _ => (ordered_pair (Links K) e).refl _)⟩
  rintro ⟨d,h⟩
  let U := (polar_code_one (Links K) e,polar_code_zero r.spine)
  let z := (polar_code_zero r.spine,U)
  exact ⟨d U,(h.1 U U z).2,(h.2 U U z).2.1⟩

#print axioms ordered_read
#print axioms ordered_products_iff
#print axioms ordered_full
#print axioms ordered_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
