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

theorem bs_grid (h : rf_law Q e o) (s : Start Q e f o) (obs : rf_observe Q e K L)
    (hit : ∀ d, bs_axis Q e L d → U d)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (grid : ∀ i j z, U i → U j → Grid Q e f i j z → U z) :
    ∀ x, U x := by
  have all := bs_axis_span h s obs sub hit
  intro x
  obtain ⟨a,b,g⟩ := s.1.spine.cover x
  exact grid a b x (all _ g.1) (all _ g.2.1) g

theorem bs_subtract (s : Start Q e f o) (c : gp_closed Q e f o U)
    (i j k : X) (ui : U i) (uk : U k) (ij : Plus Q e f i j k) : U j := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨a,ia⟩ := g.solve p.origin ((p.incidence.projective_plus p.moves _ _ _).mpr ij).1
    (adjoint_zero p).1
  exact c.2.1 uk (c.2.2.1 ui ia) (undo_sum p (g.commute p.origin ij) ia)

/-- For the grid map of a scalar embedding, having every interior
    comparison label in its image is equivalent to covering the plane. -/
theorem bs_onto (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (obs : rf_observe R E C D')
    (m : gp_axis Q e f R E F T) :
    (∀ d, bs_axis R E D' d → ∃ x, T x d) ↔
    ∀ y, ∃ x, gp_grid Q e f R E F T x y := by
  have l := ((rf_seen (rf_forward k).1).mp obs).2
  constructor
  · intro cover
    have c := gp_grid_closed h s t m
    refine bs_grid k t obs ?_ (bs_subtract t c) (fun _ _ _ => c.2.2.2.2.2.2)
    intro d cell
    obtain ⟨x,xd⟩ := cover d cell
    exact ⟨x,gp_grid_axis s t m xd⟩
  rintro onto d ⟨x,y,_,_,_,_,hit⟩
  obtain ⟨z,j⟩ := onto d
  exact ⟨z,gp_grid_right s t m j (gp_dual_axis t ((l x y d).mp hit))⟩

theorem bs_onto_inputs (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    (∀ d, Radial R E d → UnitInterior R d → ∃ x, T x d) ↔
    ∀ y, ∃ x, gp_grid Q e f R E F T x y := by
  have obs : rf_observe R E (Dual R E true) (Dual R E false) :=
    (rf_seen (rf_forward k).1).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  constructor
  · intro cover
    apply (bs_onto h s k t obs m).mp
    rintro d ⟨a,b,ra,rb,ia,ib,cell⟩
    obtain ⟨x,xa⟩ := cover a ra ia
    obtain ⟨y,yb⟩ := cover b rb ib
    obtain ⟨z,rz,orig,_⟩ := dual_value s.1.spine s.from_contact (cx_ab s) false x y
    obtain ⟨c,zc⟩ := gp_total m rz
    have eq := (gp_dual s t m false (gp_grid_axis s t m xa) (gp_grid_axis s t m yb) zc).mp orig
    obtain ⟨_,_,_,only⟩ := dual_value t.1.spine t.from_contact (cx_ab t) false a b
    exact ⟨z,((only _ eq).trans (only _ cell).symm) ▸ zc⟩
  intro all d rd _
  obtain ⟨x,j⟩ := all d
  exact ⟨x,gp_grid_right s t m j rd⟩

#print axioms bs_grid
#print axioms bs_subtract
#print axioms bs_onto
#print axioms bs_onto_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
