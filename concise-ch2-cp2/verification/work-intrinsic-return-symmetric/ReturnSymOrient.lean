import ReturnSymMixed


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg


/-- Among maps satisfying both product laws, one scalar reading on
    any nonzero direction determines the map on every direction. -/
theorem sy_orient (r : ReturnsAt K e f o) {F G : Vec → Vec}
    (law : ordered_products r.spine F) (other : ordered_products r.spine G)
    {v : Vec} (live : ¬ ordered_eq2 v (Zc r.spine,Zc r.spine)) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    let z := ordered_boost p v base
    let C := ordered_compact p
    eqc (C (F v) z).1 (C (G v) z).1 ↔ ∀ u, ordered_eq2 (F u) (G u) := by
  intro p base z C
  have R := polar_code_equivalence (Links K) e
  have P := ordered_pair (Links K) e
  constructor
  · intro eq
    obtain ⟨I,phi,fi⟩ := (ordered_products_iff r F).mp law
    obtain ⟨J,phj,gj⟩ := (ordered_products_iff r G).mp other
    have i := (sy_ratio_phase r phi live (fi v)).2.2
    have j := (sy_ratio_phase r phj live (gj v)).2.2
    have ji := (i J).mp (R.trans eq ((j J).mpr (R.refl J)))
    intro u
    exact P.trans (fi u) (P.trans (ordered_scale_congr p (R.symm ji) (P.refl u)) (P.symm (gj u)))
  intro same
  exact (ordered_C_congr p (same v) ((ordered_triple _ _).refl z)).1

/-- Each orientation written by a valid extension selects a global
    action. Its normalized mixed reading equals that label in every
    nonzero direction. -/
theorem sy_chosen (r : ReturnsAt K e f o) (edge : Cycle.OrthogonalOutputs K i j) :
    let p := r.spine
    let base := (Ec,Zc p,Zc p)
    ∃ I : Rc, I.val i ∧ (ng p I).val j ∧ ordered_phase p I ∧
      ordered_products p (ordered_scale p I) ∧
      ∀ v, ¬ ordered_eq2 v (Zc p,Zc p) →
        let B := ordered_boost p v
        let C := ordered_compact p (ordered_scale p I v)
        let s := (B (B base)).1
        let a := (C (B base)).1
        ¬ eqc s (Zc p) ∧ ¬ eqc a (Zc p) ∧
          ∀ J, eqc a (polar_code_mul p J s) ↔ J.val i := by
  intro p base
  obtain ⟨ij,unit,neg⟩ := (Cycle.output_iff r).mp edge
  obtain ⟨I,ph,ii⟩ := nr_phase_code r (show AxialPhase (Links K) e f o i from ⟨j,ij,unit,neg⟩)
  have scaled := fun v => (ordered_pair (Links K) e).refl (ordered_scale p I v)
  refine ⟨I,ii,(polar_code_neg_read p ii).mpr neg,ph,ordered_words r ph scaled,?_⟩
  intro v live
  obtain ⟨nz,na,read⟩ := sy_ratio_phase r ph live (scaled v)
  exact ⟨nz,na,fun J => (read J).trans ⟨fun eq => (polar_code_ext.mp eq i).mpr ii,
    fun ji => ⟨i,ji,ii⟩⟩⟩

#print axioms sy_orient
#print axioms sy_chosen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
