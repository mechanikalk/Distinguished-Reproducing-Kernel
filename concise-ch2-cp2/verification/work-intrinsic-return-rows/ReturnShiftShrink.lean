import ReturnShiftBinary
import ReturnShiftLive
import ReturnShiftTiny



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


variable {L A B : X → X → X → Prop}


theorem sh_bin_miss : ¬ WholeComparison (sh_bin K e o) :=
  sh_not_tiny (o:=o) (e:=e) (fun _ _ _ h =>
    h.elim (fun a => .inl a.2) (fun a => .inr a.2))

/-- On the binary table the test of an output probe factors into
    a test of a nonzero target cell and one contact with the unit. -/
theorem sh_shrink (g : Equivalent (Links (sh_bin K e o)) (Links K))
    (ee : ∃ a b, sh_bin K e o a b e) (oo : ∃ a b, sh_bin K e o a b o)
    (zero : Origin (Links K) o) (unit : ¬ Origin (Links K) e)
    (split : ∀ x y, L x y o ∨ ¬ L x y o)
    (live : ∀ x y, ¬ L x y o ↔
      (∃ a, sh_keep (Links K) x y a ∧ ¬ K a y o) ∧
      (∃ b, sh_keep (Links K) y x b ∧ ¬ K x b o)) :
    Agree (sh_table (sh_bin K e o)) (sh_bin L e o) := by
  intro x y z
  let T := sh_bin K e o
  have origin : Origin (Links T) o := (g.origin o).mpr zero
  have un : ¬ Origin (Links T) e := fun no => unit ((g.origin e).mp no)
  have test (w : X) : sh_probe T x y w ↔ ¬ L x y o ∧ Links T e w := by
    constructor
    · rintro ⟨⟨a,d,ha,ad,dw⟩,b,u,hb,bu,uw⟩
      have l := ad.resolve_left (fun h => origin w (h.2 ▸ dw))
      have r := bu.resolve_left (fun h => origin w (h.2 ▸ uw))
      exact ⟨(live x y).mpr ⟨⟨a,(sh_keep_iff g).mp ha,l.1⟩,b,(sh_keep_iff g).mp hb,r.1⟩,
        l.2 ▸ dw⟩
    rintro ⟨ok,ew⟩
    obtain ⟨⟨a,ha,ad⟩,b,hb,bu⟩ := (live x y).mp ok
    exact ⟨⟨a,e,(sh_keep_iff g).mpr ha,.inr ⟨ad,rfl⟩,ew⟩,
      b,e,(sh_keep_iff g).mpr hb,.inr ⟨bu,rfl⟩,ew⟩
  constructor
  · rintro ⟨⟨a,b,cell⟩,row⟩
    rcases cell with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl ⟨(split x y).resolve_right (fun ok => un (fun w ew =>
        origin w ((row w).mpr ((test w).mpr ⟨ok,ew⟩)))),rfl⟩
    exact .inr ⟨fun h => un (fun w ew => ((test w).mp ((row w).mp ew)).1 h),rfl⟩
  rintro (⟨h,rfl⟩ | ⟨ok,rfl⟩)
  · exact ⟨oo,fun w => ⟨fun hit => (origin w hit).elim,
      fun t => (((test w).mp t).1 h).elim⟩⟩
  exact ⟨ee,fun w => ⟨fun ew => (test w).mpr ⟨ok,ew⟩,fun t => ((test w).mp t).2⟩⟩

#print axioms sh_bin_miss
#print axioms sh_shrink
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
