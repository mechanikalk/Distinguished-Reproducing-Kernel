import ReturnShiftRead
import ReturnShiftTest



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


/-- Wherever a reciprocal answer has a contact, both inputs can move
    and the two old labels can actually be made equal. -/
theorem sh_both (r : ReturnsAt K e f o) (h : Dual (Links K) e false x y t)
    (nt : ¬ Origin (Links K) t) :
    ∃ a b, RowChart (Links K) e f o a y x ∧ RowChart (Links K) e f o b x y ∧
      K a y t ∧ K x b t := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨v,_,rev,_⟩ := dual_value p anc ab false y x
  have adj := sh_pre_flip r h rev
  rcases (sh_pre r x y t).mpr h with ⟨_,eq⟩|⟨a,ay,at'⟩
  · exact (nt (eq.symm ▸ p.origin)).elim
  rcases (sh_pre r y x v).mpr rev with ⟨_,eq⟩|⟨b,bx,bv⟩
  · exact (adj.live p nt (eq.symm ▸ p.origin)).elim
  obtain ⟨z,xz⟩ := Escape.table_value r x b
  have eq := adjoint_unique p (Cycle.flip r bv xz) (adj.reverse p)
  exact ⟨a,b,ay,bx,at',eq ▸ xz⟩

theorem sh_probe_of (r : ReturnsAt K e f o) (h : Dual (Links K) e false x y t)
    (tw : Links K t w) : sh_probe K x y w := by
  obtain ⟨a,b,ay,bx,at',bt⟩ := sh_both r h (fun z => z w tw)
  exact ⟨⟨a,t,sh_shift r.spine ay,at',tw⟩,b,t,sh_shift r.spine bx,bt,tw⟩

/-- If the first point is the origin, the second test fixes the label.
    This handles the only case in which preserving old hits is vacuous. -/
theorem sh_empty (r : ReturnsAt K e f o) (y : X) :
    Dual (Links K) e false o y e := by
  have p := r.spine
  have step : RowChart (Links K) e f o o y o := by
    apply (row_test p).mpr
    exact fun a b _ => ⟨fun h => (p.origin b h).elim,fun h => (p.origin a h).elim⟩
  exact (sh_pre r o y e).mp (.inr ⟨o,step,r.1.1 y⟩)

#print axioms sh_both
#print axioms sh_probe_of
#print axioms sh_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
