import ReturnComplexRead
import ReturnComplexOrient
import ReturnComplexFaceRecord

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem cs_grid_onto (s : Start Q e f o) :
    (∀ α β, cs_state Q e f α → cs_state Q e f β → ∃ x, cs_grid Q e f i x α β) ↔
    ∀ α, cs_state Q e f α → ∃ a, cs_eval Q e f i a α := by
  have p := s.1.spine
  constructor
  · intro full α u
    obtain ⟨_,a,_,_,xa,_⟩ := full _ _ u (cs_zero_state s)
    exact ⟨a,xa⟩
  intro full α β u v
  obtain ⟨a,xa⟩ := full _ u
  obtain ⟨b,xb⟩ := full _ v
  obtain ⟨x,g⟩ := p.incidence.make p.moves (cs_eval_radial s xa) (cs_eval_radial s xb)
  exact ⟨x,a,b,g,xa,xb⟩

/-- The same closure test controls representation of both scalars
    and points. The phase is recovered before applying that test. -/
theorem cs_frame_onto (p : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (ph : AxialPhase R E F O I) :
    (∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔
    rv_closed K :=
  (cs_grid_onto m.2.1).trans (cs_eval_closed p m ph)

/-- Choose only one full face. Both readings on the original labels
    are transported through a single incidence bridge into a single
    complex coordinate system. -/
theorem cs_frame_read (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    ∃ G I, Bridge (Links K) R G ∧ G e E ∧ AxialPhase R E F O I ∧
      (∀ x, ∃ α β, cs_grid R E F I x α β) ∧
      ((∀ α β, cs_state R E F α → cs_state R E F β → ∃ x, cs_grid R E F I x α β) ↔ rv_closed K) ∧
      (hr_unbounded R E F →
        ∀ x y d u v w α β γ δ ζ, G x u → G y v → G d w →
          cs_grid R E F I u α β → cs_grid R E F I v γ δ → cs_eval R E F I w ζ →
          (K x y d ↔ cs_step R E F O (cs_pair R E F O α β γ δ) (cs_one R E F O) ζ) ∧
          (UnitInterior R u → UnitInterior R v →
            (cs_face_other K x y d ↔
              cs_step R E F O (cs_neg R E F O (cs_pair R E F O α β γ δ)) ζ (cs_one R E F O)))) := by
  have h := m.1
  have s := m.2.1
  obtain ⟨G,b,g,k,l,_⟩ := gp_frame p m
  obtain ⟨i,ph⟩ := cx_phase h s
  refine ⟨G,i,b,g,ph,cs_grid_total s ph,cs_frame_onto p m ph,?_⟩
  intro nh x y d u v w α β γ δ ζ xu yv dw tx ty dv
  obtain ⟨z,_,pair,_⟩ := pair_value s.1.spine u v
  have val := cs_grid_pair h s nh ph tx ty pair
  exact ⟨(k xu yv dw).trans (cs_scale_forward h s nh ph pair val dv),
    fun ix iy => ((cs_face_independent p).1 x y d).trans ((l xu yv dw).trans
      (cs_scale_reverse h s nh ph pair val dv (bs_cauchy_inner s ix iy pair)))⟩

#print axioms cs_grid_onto
#print axioms cs_frame_onto
#print axioms cs_frame_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
