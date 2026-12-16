import ReturnReadingClosure

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Cyclic invariance for one phase, x (i x*) = (i x*) x.
The only free scalar in the test is x. -/
def phl_cycle (Q : X → X → Prop) (e f i : X) :=
  ∀ {x y u}, Adjoint Q e f x y → Times Q e f i y u → CommutesAt Q e f x u

/-- Apply the same test at 1 + x, remove 1, and subtract the
reading at x. This proves centrality before any normality assumption. -/
theorem phl_centre (p : Spine Q e f o) (cy : phl_cycle Q e f i) :
    ScalarCentre Q e f i := by
  intro x z ix
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨ri,rx⟩ := product_axes ix
  obtain ⟨y,xy⟩ := adjoint_exists p rx
  obtain ⟨_,ex⟩ := ops.sum_exists p.origin (show Radial Q e e from .inl rfl) rx
  obtain ⟨_,ey⟩ := ops.sum_exists p.origin (show Radial Q e e from .inl rfl) xy.1
  obtain ⟨_,iy⟩ := p.product ri xy.1
  obtain ⟨_,iu⟩ := p.product ri ey.1
  have r := product_axis iu
  obtain ⟨_,ab,ba⟩ := cy ((adjoint_unit p).add p xy ex ey) iu
  obtain ⟨_,ux,xu⟩ := commute_remainder p ex
    ⟨_,p.unit_right r,p.unit_left r⟩ ⟨_,ba,ab⟩
  have sum := p.left_dist ey (p.unit_right ri) iy iu
  obtain ⟨_,xi,ix'⟩ := commute_remainder p (ops.commute p.origin sum)
    (cy xy iy) ⟨_,xu,ux⟩
  exact p.incidence.rays.single ix' ix ▸ xi

/-- The nonzero phase now cancels from the cyclic identity. -/
theorem phl_normal (p : Spine Q e f o) (ri : Radial Q e i)
    (live : ¬ Origin Q i) (cy : phl_cycle Q e f i)
    (xy : Adjoint Q e f x y) : CommutesAt Q e f x y := by
  obtain ⟨_,iy⟩ := p.product ri xy.1
  exact commute_factor p live iy (ScalarCentre.at_point p
    (fun t => phl_centre p cy t) ri xy.radial) (cy xy iy)

/-- Any nonreal scalar works, with no prescribed square or norm. -/
theorem phl_iff (p : Spine Q e f o) (ij : Adjoint Q e f i j) (ne : i ≠ j) :
    phl_cycle Q e f i ↔ Abelian Q e f := by
  constructor
  · intro cy
    have live : ¬ Origin Q i := by
      intro h
      obtain rfl := p.pin h
      exact ne (adjoint_unique p (adjoint_zero p) ij)
    have mix : MixedCommute Q e f o := fun a b c =>
      normal_mixed p (fun xy => phl_normal p ij.radial live cy xy) a b c
    exact fun {_ _ _} t => centre_abelian p (mixed_norms p mix) ij ne (fun u => phl_centre p cy u) t
  intro ab x y u xy iy
  obtain ⟨_,xu⟩ := p.product xy.radial (product_axis iy)
  exact ⟨_,xu,ab xu⟩

#print axioms phl_cycle
#print axioms phl_centre
#print axioms phl_normal
#print axioms phl_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
