import ReturnFibreMatch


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

/-- A chart can keep making progress and match a skew scalar to a
    diagonal height, yet fail to normalize any such match. -/
theorem fr_twist :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let Q := Links K
      (∀ a, dg_uniform K a ↔ a=e) ∧ History.Continues K e f o ∧
      fr_progress K e f o ∧ (¬ ∃ d, ordered_products r.spine d) ∧
      (∃ x, x≠o ∧ ∃ y, fr_peak K e f o x y) ∧
      (∃ i j c x, Adjoint Q e f i j ∧ Plus Q e f i j o ∧ Times Q e f i j c ∧
        Projective.form Q e true x x c ∧ x≠o ∧ ¬ ∃ y, fr_peak K e f o x y) ∧
      ¬ ir_datum Q := by
  obtain ⟨X,K,e,f,o,r,_,_,hist,_,test,no,_,_⟩ :=
    Concise.FieldModel.PositiveExamples.positive_example_twist
  have grow := fr_sustain r (positive_asymmetric r test)
  have miss := fun h => no ((ordered_cycle_products r).mpr h)
  obtain ⟨i,j,c,x,ad,sign,ij,hx,live⟩ := (fr_match r).mp grow
  have bad : ¬ ∃ y, fr_peak K e f o x y := by
    rintro ⟨y,opt⟩
    exact miss ((fr_normal r).mpr ⟨i,j,c,x,y,ad,sign,ij,hx,live,opt⟩)
  obtain ⟨a,_,na,heat⟩ := fr_seed r
  have nz : a≠o := fun eq => na (eq.symm ▸ r.spine.origin)
  obtain ⟨b,min⟩ := (fr_thermal r nz).mpr heat
  exact ⟨X,K,e,f,o,r,dg_uniform_iff r,hist,grow,miss,⟨a,nz,b,(fr_peak_iff r).mpr min⟩,
    ⟨i,j,c,x,ad,sign,ij,hx,live,bad⟩,fun h => bad (((fr_decompose r).mp h).2 x live)⟩

#print axioms fr_twist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
