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

open Common (Restrict)

/- It is enough to reverse comparisons from a point that has no
   incidence on the second ray. The section test puts the first
   ray there, and parallel moves fixing the origin keep it there. -/
theorem local_sum (ho : Origin Q o)
    (sy : ∀ x y, (∀ t, Radial Q f t → ¬ Q x t) → Q x y → Q y x) (thin : Thin Q)
    (sec : TwoSections Q e f o) (ax : ExchangeAxes Q e f) (sweep : Sweep Q e)
    (ne : ¬ Origin Q e) (A : X → X → X → Prop) (sum : ProbeSum Q A) : Spine Q e f o := by
  obtain ⟨_,b,ef,_⟩ := id ax
  have nf : ¬ Origin Q f := fun h => ne ((b.origin ef).mpr h)
  have read := section_resolve ho ne nf sec ax
  have low {x} (rx : Radial Q e x) : Same Q f o x := fun t rt =>
    ⟨fun h => (ho _ h).elim,fun h => (sec.2.2 x t rx rt h).elim⟩
  have lo := low (x:=e) (.inl rfl)
  have rot : Rotation Q e o := by
    apply slice_normalize ho b ef ne read thin
    intro x c
    obtain ⟨_,_,g,t,ry⟩ := sweep x c
    exact ⟨_,_,g,t,low ry⟩
  refine derived_spine ⟨ho,?_,ax,rot,read⟩ ⟨e,ne,lo⟩ sum
  intro a x img
  apply sy a x
  have h : Same Q f o a := by
    rcases img with rfl|⟨_,m,mo,ma⟩
    · exact ident
    exact (m.compare nf mo ma).mp lo
  exact fun t rt hit => ho t ((h t rt).mpr hit)

#print axioms local_sum

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
