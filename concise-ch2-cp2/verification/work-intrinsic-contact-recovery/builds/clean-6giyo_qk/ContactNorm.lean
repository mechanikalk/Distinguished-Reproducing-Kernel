import BinaryEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Contact
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- A loop at e makes a loop available on every ray by transport. Its
   diagonal pairing can only be e, the unique radial neighbour of e. -/
theorem loop_ray (p : Spine Q e f o) (ee : Q e e) (x : X) :
    ∃ u, ¬ Origin Q u ∧ Radial Q u x ∧ Projective.pairing Q e u u e := by
  obtain ⟨_,_,d,dx,ry⟩ := p.orbits.transitive x
  obtain ⟨u,du,_,ru⟩ := d.flip.ray dx (swap_radial ry)
  have loop : Q u u := (d.flip.edge du du).mp ee
  obtain ⟨_,rz,g,_⟩ := pair_value p u u
  have eq := ContactsTest.print_neighbour p rz (.inl rfl)
    (p.symmetric ((pair_hit p g).mp loop)) ee
  exact ⟨u,fun h => h _ loop,swap_radial ru,eq ▸ g⟩

theorem square_add (p : Spine Q e f o) (ee : Q e e)
    (l : SquareValue Q e f x) (r : SquareValue Q e f y) (s : Plus Q e f x y z) :
    SquareValue Q e f z := by
  obtain ⟨_,_,a,m⟩ := l
  obtain ⟨_,_,b,n⟩ := r
  obtain ⟨w,g⟩ := p.incidence.make p.moves a.radial b.radial
  have diag := pair_grid p g g a b m n s
  obtain ⟨_,live,ray,unit⟩ := loop_ray p ee w
  obtain ⟨_,sc⟩ := radial_scale p live ray
  obtain ⟨_,adj⟩ := adjoint_exists p sc.1
  obtain ⟨_,prod⟩ := p.product sc.1 adj.1
  exact ⟨_,_,adj,pair_unique p (square_scale p unit sc adj prod) diag ▸ prod⟩

theorem positive_marks (p : Spine Q e f o) (ee : Q e e) (m : Mark Q e x) :
    SquareValue Q e f x := by
  refine m (SquareValue Q e f) ?_ ?_
  · intro u hu
    obtain rfl := p.pin hu
    exact ⟨_,_,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
  intro a b sa step
  exact square_add p ee sa ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
    ((p.incidence.projective_plus p.moves _ _ _).mp step)

theorem next_live (p : Spine Q e f o) (ee : Q e e) (m : Mark Q e x)
    (s : Plus Q e f x e y) : ¬ Origin Q y := by
  obtain ⟨_,_,a,n⟩ := positive_marks p ee m
  exact fun h => p.unit (anisotropic p a (adjoint_unit p) n (p.unit_left (.inl rfl)) s h).2

#print axioms loop_ray
#print axioms square_add
#print axioms positive_marks
#print axioms next_live

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
