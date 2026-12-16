import PolarSpectralResolution

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle RowsTurn
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- The spatial turn preserves its own graph, including
    when the intermediate points have different representatives. -/
theorem polar_spectral_turn_graph (p : Spine Q e f o)
    (xa : Cycle.Plane Q e f o x a) (yb : Cycle.Plane Q e f o y b)
    (xy : Cycle.Plane Q e f o x y) : Cycle.Plane Q e f o a b := by
  have same := (Cycle.plane_bridge p).same_row xa xy
  obtain ⟨_,_,ga⟩ := p.cover a
  obtain ⟨_,_,_,gy,neg,gb⟩ := yb
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves ga gy same
  exact ⟨_,_,_,ga,neg,gb⟩

/-- A single unchanged direction under the turn is already a common
    invariant direction of the entire centralizer of the turn.
    No orientation or scalar is part of the direction test. -/
theorem polar_spectral_direction (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    let Q := Links K
    let A := Cycle.Plane Q e f o
    (∃ y, A x y ∧ Area Q e f x y o) ↔
      ∀ D : X → X → Prop, Transport K D →
        (∀ a b c d, D a c → D b d → A a b → A c d) →
        ∀ z, D x z → Aligned Q x z := by
  intro Q A
  obtain ⟨p,_,ab,_⟩ := geometry law
  constructor
  · rintro ⟨y,xy,ar⟩ D tr comm z dx
    obtain ⟨i,sc⟩ := (rows_turn_zero_iff p ab nx).mp ar
    obtain ⟨j,h⟩ := scalar_of_ray law nx xy sc
    have ij := ((Cycle.output_iff law).mp h).1
    obtain ⟨u,gu⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.1
    obtain ⟨v,gv⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) ij.radial
    obtain ⟨_,sx⟩ := (ray_line law h gu x).mp ⟨y,xy,sc⟩
    have sz := polar_spectral_carry_line law tr comm h gu dx sx
    have nv := live_axis p gv
    have xv := (ray_polarity law (reversed law h) gv gu x).mpr ⟨_,sx⟩
    have zv := (ray_polarity law (reversed law h) gv gu z).mpr sz
    exact p.common_silent nv nx (axes_probe p nv (pair_zero_left p v) xv)
      (axes_probe p nv (pair_zero_left p v) zv)
  intro fixed
  obtain ⟨y,xy⟩ := Cycle.plane_total p x
  have line := fixed A (rows_turn_transport law)
    (fun _ _ _ _ => polar_spectral_turn_graph p) y xy
  exact ⟨y,xy,(rows_turn_zero_iff p ab nx).mpr (along_scale p nx line)⟩

/-- A phase exists exactly when the centralizer has a common fixed
    direction on the nonzero rows. -/
theorem polar_spectral_fixed_iff (law : ReturnsAt K e f o) :
    let Q := Links K
    let A := Cycle.Plane Q e f o
    CentreRoots K ↔ ∃ x, ¬ Origin Q x ∧
      ∀ D : X → X → Prop, Transport K D →
        (∀ a b c d, D a c → D b d → A a b → A c d) →
        ∀ z, D x z → Aligned Q x z := by
  intro Q A
  refine (rows_turn_spatial_iff law).trans ?_
  constructor
  · rintro ⟨x,y,nx,xy,ar⟩
    exact ⟨x,nx,(polar_spectral_direction law nx).mp ⟨y,xy,ar⟩⟩
  rintro ⟨x,nx,fix⟩
  obtain ⟨y,xy,ar⟩ := (polar_spectral_direction law nx).mpr fix
  exact ⟨x,y,nx,xy,ar⟩

#print axioms polar_spectral_turn_graph
#print axioms polar_spectral_direction
#print axioms polar_spectral_fixed_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
