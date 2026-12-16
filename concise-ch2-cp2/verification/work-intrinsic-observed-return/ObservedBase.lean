import StateEntry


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

local notation "L" => Links K

/-- Every actual incidence can be read on the distinguished line,
    using the pairing inside its own occupied cell. -/
theorem ob_incidence (g : OrbitEquation K e f o) (edge : Links K x y) :
    ∃ a, Links K e a ∧ Radial L e a := by
  have work {u v z : X} (cell : K u v z) (hit : Links K u v) : ∃ a, Links K e a ∧ Radial L e a := by
    obtain ⟨_,_,_,_,_,_,_,⟨a,_,pair,_⟩,_⟩ := (g.read _ _ _).mp cell
    have idm : LinkedPair K Eq Eq :=
      ⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩,
       ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩,
       by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩
    exact ⟨a,links_swap ((pair.2 Eq Eq e v idm rfl rfl).mp hit),pair.1⟩
  rcases id edge with ⟨_,_,h,_⟩|⟨_,_,h,_⟩
  · exact work h edge
  exact work h (links_swap edge)

/-- Facts already available before an incidence has been exhibited.
    A positive incidence, wherever obtained, unlocks a returned frame. -/
def ob_frame (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ AxisCover K e o ∧ Origin (Links K) o ∧ (¬ Origin (Links K) e) ∧
    ∀ x y, Links K x y → ∃ i, Partner K f i ∧ ReturnsAt K e i o

theorem ob_start (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) : ob_frame K e f o := by
  have go (x y : X) (xy : Links K x y) : ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
    obtain ⟨_,ea,_⟩ := ob_incidence g xy
    exact se_return g ax near many ea
  exact ⟨g,pp_cover ax,fun y h => by
    obtain ⟨_,_,r⟩ := go _ _ h
    exact r.spine.origin y h,se_active g ax many,go⟩

theorem ob_weak (q : ob_frame K e f o) :
    ¬¬ ∃ i, Partner K f i ∧ ReturnsAt K e i o :=
  fun no => q.2.2.2.1 (fun t h => no (q.2.2.2.2 e t h))

theorem ob_zero (q : ob_frame K e f o) (z : Origin L x) : x=o :=
  (q.2.1 x ⟨_,zero_axis z,fun _ => Iff.rfl⟩).resolve_right (fun px => px.live q.2.2.2.1 z)

/-- A row comparison is an implication out of an incidence in each
    direction. Thus it can be proved in the available returned frames. -/
theorem ob_rows (q : ob_frame K e f o)
    (pin : ∀ i, Partner K f i → ReturnsAt K e i o → SameRow L x y) : SameRow L x y := by
  intro z
  constructor
  · intro h
    obtain ⟨i,fi,r⟩ := q.2.2.2.2 _ _ h
    exact (pin i fi r z).mp h
  intro h
  obtain ⟨i,fi,r⟩ := q.2.2.2.2 _ _ h
  exact (pin i fi r z).mpr h

theorem ob_slide (pi : Partner K f i) (m : Slide L f M) : Slide L i M :=
  ⟨m.toParallel,fun h => (cm_partner_same pi _ _).mpr (m.along h)⟩

#print axioms ob_incidence
#print axioms ob_frame
#print axioms ob_start
#print axioms ob_weak
#print axioms ob_zero
#print axioms ob_rows
#print axioms ob_slide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
