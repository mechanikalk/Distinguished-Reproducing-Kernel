import PairReflectCross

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


theorem px_contact (r : ReturnsAt K e f o) : ∃ x, Links K e x ∧ Links K f x := by
  obtain ⟨t,_,et,_⟩ := (contacts r e (pair_self K e).aligned).resolve_left
    (fun bad => bad.2 (pair_self K e))
  obtain ⟨D,c,ef,_⟩ := r.rawSwap
  obtain ⟨w,tw⟩ := c.1 t
  have fw := (c.bridge.edge ef tw).mp et
  obtain ⟨x,tx,xw⟩ := r.spine.crossing t w
  exact ⟨x,links_swap ((tx e (.inl rfl)).mp (links_swap et)),
    links_swap ((xw f (.inl rfl)).mpr (links_swap fw))⟩

theorem px_cross_of_return (r : ReturnsAt K e f o) : px_cross K e f := by
  obtain ⟨x,ex,fx⟩ := px_contact r
  obtain ⟨D,c,ef,fe⟩ := r.rawSwap
  obtain ⟨z,xz⟩ := c.1 x
  exact ⟨x,z,D,f,ex,fx,(c.bridge.edge fe xz).mp fx,(c.bridge.edge ef xz).mp ex,c,xz,ef,
    fun a pa fa => r.spine.origin a ((total_on_line r.spine.high pa.aligned).mpr fa)⟩

/-- The contact gives occupancy and the missed comparison gives
    two distinct points. No separate column or size test is needed. -/
theorem px_return (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (test : px_cross K e f) :
    ReturnsAt K e f o ∧ script_sign_history K := by
  have cov := lg_cover rep
  have many := px_many test
  obtain ⟨x,ex⟩ : ∃ x, Links K e x := by
    obtain ⟨x,_,_,_,ex,_⟩ := test
    exact ⟨x,ex⟩
  have pop : Seed.Populated K :=
    ex.elim (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩) (fun ⟨_,_,k,_⟩ => ⟨_,_,_,k⟩)
  have nc := g.varies (g.productive.mp pop) many
  obtain ⟨_,pt,et⟩ := lg_probe g cov near nc ex
  have ho := lg_silent g cov et pt nc near
  have edges := px_edges ho cov g et pt near test
  exact lg_start g rep near (fun u v _ => edges u v) nc ex

theorem px_exact :
    (OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧ px_cross K e f) ↔
      ReturnsAt K e f o ∧ script_sign_history K := by
  constructor
  · rintro ⟨g,rep,near,test⟩
    exact px_return g rep near test
  rintro ⟨r,h⟩
  exact ⟨r.2,(lg_history r).mpr h,fun x _ => r.rawOrient x,px_cross_of_return r⟩

theorem px_first (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (test : px_cross K e f) : lr_first K e f :=
  (lg_exact.mpr (px_return g rep near test)).2.2.2

theorem px_expansion (ex : Expands K (SaturatedRead K e f (JointRead K e f o)))
    (rep : lg_repeat K e o) (near : lg_near K e) :
    lr_first K e f ↔ px_cross K e f := by
  refine ⟨fun loc => px_cross_of_return (lg_exact.mp ⟨ex,rep,near,loc⟩).1,?_⟩
  exact px_first (Release.recover ex).1 rep near

theorem px_iff :
    (OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧ px_cross K e f) ↔
      lg_input K e f o :=
  px_exact.trans lg_exact.symm

#print axioms px_contact
#print axioms px_cross_of_return
#print axioms px_return
#print axioms px_exact
#print axioms px_first
#print axioms px_expansion
#print axioms px_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
