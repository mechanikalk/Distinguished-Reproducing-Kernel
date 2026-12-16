import BinaryForce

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

namespace Binary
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

/- Unit rotations commute by rigidity at the normal point. The Cayley
   transform handles skew parts, and mixed commutation handles traces.
   This argument requires no prescribed square or trace for i. -/
theorem normal_commutes (plane : PlaneTests Q e f o) (hi : Normal Q i) (ri : Radial Q e i)
    (rigid : RayRigidity Q e i) : Abelian Q e f := by
  have p := plane.geometry.spine
  obtain ⟨j,adj⟩ := adjoint_exists p ri
  obtain ⟨_,ij⟩ := p.product ri adj.1
  have unit : Times Q e f i j e :=
    pair_unique p (line_pair p ri adj ij) (normal_pair p plane.geometry.anchor hi) ▸ ij
  have skew {t x y} (rt : Radial Q e t) (a : Adjoint Q e f x y) (s : Plus Q e f x y o) :
      CommutesAt Q e f t x := by
    apply skew_commute p rt _ a s
    intro u v uv g
    obtain ⟨_,ut⟩ := p.product uv.radial rt
    exact ⟨_,rigid_units plane.geometry rigid adj unit uv g ut,ut⟩
  have mixed : MixedCommute Q e f o := fun a k s => skew a.radial k s
  have ops := Seed.moves p.incidence p.moves
  intro t x y tx
  obtain ⟨rt,rx⟩ := product_axes tx
  obtain ⟨_,a⟩ := adjoint_exists p rx
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,z,rest⟩ := skew_split p a tr double
  obtain ⟨_,v⟩ := p.product tr.1 rt
  have u := mixed_centre p mixed (a.add p (a.reverse p) tr (ops.commute p.origin tr)) v
  obtain ⟨_,tx',xt⟩ := skew_halve p rt double (skew_sum p rest ⟨_,u,v⟩ (skew rt bd z))
  exact p.incidence.rays.single tx' tx ▸ xt

theorem force_normal (plane : PlaneTests Q e f o) (hi : Normal Q i) (ri : Radial Q e i)
    (fixed : ∀ D, Bridge Q Q D → D e e → D i i → ∀ x, Radial Q e x → D x x) :
    DualTests Q e f o :=
  ⟨plane,(dilation_abelian plane.geometry.spine plane.geometry.anchor).mpr
    (normal_commutes plane hi ri (ray_of_fixed plane.geometry.spine fixed))⟩

#print axioms normal_commutes
#print axioms force_normal

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
