import ReturnBallSkew
import ReturnBallTotal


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- A strict interior comparison which changes on swapping the inputs.
    This formulation does not require decidable equality on labels. -/
theorem bs_reversal (h : rf_solution Q e K L) :
    ∃ x y d, Radial (Links K) e x ∧ Radial (Links K) e y ∧
      UnitInterior (Links K) x ∧ UnitInterior (Links K) y ∧ L x y d ∧ ¬ L y x d := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨G,g,unit,_,l,_⟩ := gp_frame h u
  have s := u.2.1
  have p := s.1.spine
  have obs : rf_observe R E (Dual R E true) (Dual R E false) :=
    (rf_seen (rf_forward u.1).1).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  obtain ⟨a,b,c,d,ra,rb,ia,ib,abc,bad,ne,_⟩ := bs_skew u.1 s obs
  obtain ⟨x,xa⟩ := g.right a
  obtain ⟨y,yb⟩ := g.right b
  obtain ⟨z,zc⟩ := g.right c
  have axis : DistinctAxis (Links K) e := (rf_again h).1.1
  refine ⟨x,y,z,ir_carry_push_radial axis g.flip unit xa ra,
    ir_carry_push_radial axis g.flip unit yb rb,
    (dc_interior_map g (fun _ _ => links_swap) xa).mpr ia,
    (dc_interior_map g (fun _ _ => links_swap) yb).mpr ib,(l xa yb zc).mpr abc,?_⟩
  intro yxz
  obtain ⟨_,_,_,only⟩ := dual_value p s.from_contact (cx_ab s) false b a
  exact ne ((only _ ((l yb xa zc).mp yxz)).trans (only _ bad).symm)

theorem bs_solution_no_pole (h : rf_solution Q e K L) (hit : bs_open (Links K) L x) :
    ¬ Origin (Links K) x := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨G,g,_,_,l,_⟩ := gp_frame h u
  obtain ⟨a,xa⟩ := g.left x
  have cell := (bs_move_open g l xa).mp hit
  exact fun zero => bs_no_zero u.2.1 (fun _ _ _ => Iff.rfl) cell ((g.origin xa).mp zero)

#print axioms bs_reversal
#print axioms bs_solution_no_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
