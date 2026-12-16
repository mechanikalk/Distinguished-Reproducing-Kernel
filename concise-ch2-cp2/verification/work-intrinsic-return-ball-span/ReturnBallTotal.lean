import ReturnBallSpan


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

/-- All quantities here use the original labels of the solution. -/
theorem bs_total (h : rf_solution Q e K L) (x : X) :
    (bs_open (Links K) L x ↔ bs_axis (Links K) e L x) ∧
    (Radial (Links K) e x ↔ bs_six (Links K) e (bs_axis (Links K) e L) x) := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨G,g,unit,_,l,op,_⟩ := gp_frame h u
  have law := u.1
  have s := u.2.1
  have obs : rf_observe R E (Dual R E true) (Dual R E false) :=
    (rf_seen (rf_forward law).1).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  have ax : ∀ a b, G a b → (Radial (Links K) e a ↔ Radial R E b) :=
    fun _ _ j => ⟨ir_carry_push_radial s.1.axis g unit j,
      ir_carry_push_radial (rf_again h).1.1 g.flip unit j⟩
  have move : ∀ a b, G a b → (bs_axis (Links K) e L a ↔ bs_axis R E (Dual R E false) b) :=
    fun _ _ j => bs_move_axis g l ax j
  obtain ⟨y,j⟩ := g.left x
  exact ⟨(bs_move_open g l j).trans (((bs_range law s obs y).1).trans (move x y j).symm),
    (ax x y j).trans ((bs_axis_test law s obs y).trans (bs_move_six g op.1 move j).symm)⟩

theorem bs_minimal (h : rf_solution Q e K L)
    (sub : ∀ i j k, U i → U k → Projective.plus (Links K) e i j k → U j)
    (cover : ∀ b, bs_axis (Links K) e L b → U b) : ∀ x, Radial (Links K) e x → U x :=
  fun x rx => bs_six_sub sub cover ((bs_total h x).2.mp rx)

theorem bs_solution_span (h : rf_solution Q e K L) (x : X) :
    Radial (Links K) e x ↔
    ∀ U : X → Prop, (∀ i j k, U i → U k → Projective.plus (Links K) e i j k → U j) →
      (∀ b, bs_open (Links K) L b → U b) → U x := by
  refine ⟨fun rx _ sub cover => bs_minimal h sub (fun b a => cover b (bs_weaken a)) x rx,?_⟩
  intro all
  apply all (Radial (Links K) e) (fun _ _ _ _ _ add => add.2.1)
  intro b hit
  obtain ⟨y,z,_,_,cell⟩ := hit
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨G,g,unit,_,l,_⟩ := gp_frame h u
  obtain ⟨Y',iy⟩ := g.left y
  obtain ⟨Z',iz⟩ := g.left z
  obtain ⟨B',ib⟩ := g.left b
  obtain ⟨_,rad,_,only⟩ := dual_value u.2.1.1.spine u.2.1.from_contact (cx_ab u.2.1) false Y' Z'
  exact ir_carry_push_radial (rf_again h).1.1 g.flip unit ib
    ((only _ ((l iy iz ib).mp cell)).symm ▸ rad)

#print axioms bs_total
#print axioms bs_minimal
#print axioms bs_solution_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
