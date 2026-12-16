import ReturnPureBack
import ReturnPurePair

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

/-- The adjoint preserves scalar operations and is its own inverse. -/
theorem mg_mirror_axis (s : Start Q e f o) :
    gp_axis Q e f Q e f (Adjoint Q e f) := by
  have p := s.1.spine
  have add {x y z u v w : X} (a : Adjoint Q e f x u) (b : Adjoint Q e f y v)
      (c : Adjoint Q e f z w) (h : Plus Q e f x y z) : Plus Q e f u v w := by
    obtain ⟨_,t⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin a.1 b.1
    exact adjoint_unique p (a.add p b h t) c ▸ t
  have mul {x y z u v w : X} (a : Adjoint Q e f x u) (b : Adjoint Q e f y v)
      (c : Adjoint Q e f z w) (h : Times Q e f x y z) : Times Q e f u v w := by
    obtain ⟨_,t⟩ := p.product a.1 b.1
    exact adjoint_unique p (a.product p b h (cx_ab s t)) c ▸ t
  refine ⟨⟨fun h => ⟨h.radial,_,h⟩,fun _ => adjoint_exists p,fun _ h => h,
    fun a b c => ⟨add a b c,add (a.reverse p) (b.reverse p) (c.reverse p)⟩,
    fun a b c => ⟨mul a b c,mul (a.reverse p) (b.reverse p) (c.reverse p)⟩⟩,
    fun h => h.1,?_,adjoint_unit p,fun a b => adjoint_unique p a b,
    fun a b => adjoint_unique p (a.reverse p) (b.reverse p)⟩
  intro x y a b xa yb
  exact ⟨fun xy => adjoint_unique p xy xa ▸ yb,
    fun ab => adjoint_unique p (ab.reverse p) (yb.reverse p) ▸ xa⟩

/-- Apply the adjoint on both grid coordinates. This defines a symmetric
    relation even when multiple labels describe the same point. -/
theorem mg_mirror_grid (s : Start Q e f o) :
    Bridge Q Q (gp_grid Q e f Q e f (Adjoint Q e f)) := by
  have p := s.1.spine
  have m := mg_mirror_axis s
  refine ⟨gp_grid_total s s m,?_,fun a b => gp_grid_edge s s m a b⟩
  intro y
  obtain ⟨x,a,b,c,d,i,j,ac,bd⟩ := gp_grid_total s s m y
  exact ⟨x,c,d,a,b,j,i,ac.reverse p,bd.reverse p⟩

theorem mg_mirror (s : Start Q e f o) :
    ∃ D, Bridge Q Q D ∧ D e e ∧ ∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y := by
  have m := mg_mirror_axis s
  exact ⟨_,mg_mirror_grid s,gp_grid_axis s s m (gp_one m),
    fun r g => gp_grid_left s s m g r⟩

/-- On every skew unit the mirror exchanges the two opposite phases. -/
theorem mg_mirror_skew (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    ∃ j, AxialPhase Q e f o j ∧ i ≠ j ∧ Plus Q e f i j o ∧
      gp_grid Q e f Q e f (Adjoint Q e f) i j ∧
      gp_grid Q e f Q e f (Adjoint Q e f) j i := by
  have p := s.1.spine
  have m := mg_mirror_axis s
  obtain ⟨j,a,u,h⟩ := ph
  exact ⟨j,phase_reverse p a u h,pure_distinct p a u h,h,
    gp_grid_axis s s m a,gp_grid_axis s s m (a.reverse p)⟩

/-- The return law supplies the skew unit on which the mirror acts nontrivially. -/
theorem mg_mirror_phase (s : Start Q e f o) (h : rf_law Q e o) :
    ∃ D, Bridge Q Q D ∧ D e e ∧
      (∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y) ∧
      ∃ i j, AxialPhase Q e f o i ∧ AxialPhase Q e f o j ∧ i ≠ j ∧
        Plus Q e f i j o ∧ D i j ∧ D j i := by
  have m := mg_mirror_axis s
  obtain ⟨i,ph⟩ := cx_phase h s
  obtain ⟨j,pj,ne,l,a,b⟩ := mg_mirror_skew s ph
  exact ⟨_,mg_mirror_grid s,gp_grid_axis s s m (gp_one m),
    fun r g => gp_grid_left s s m g r,i,j,ph,pj,ne,l,a,b⟩

#print axioms mg_mirror_axis
#print axioms mg_mirror_grid
#print axioms mg_mirror
#print axioms mg_mirror_skew
#print axioms mg_mirror_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
