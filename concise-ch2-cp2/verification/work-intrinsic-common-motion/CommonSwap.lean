import EdgeEntry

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

namespace Common
open EdgeTest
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


/- The unit's axial neighbour cannot be a phase. Swapping the
   neighbour with a phase fixes the origin and unit but destroys
   an incidence. No evaluation function for the table is used. -/
theorem bad_swap (r : ReturnsAt K e f o) (h : ActionFrame.Focus K e o) :
    ∃ D : X → X → Prop, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧
      D o o ∧ D e e ∧ ¬ Transport K D ∧ ¬ Corresponds D K K := by
  have p := r.spine
  have d := r.source.diagonal.tests
  have a := d.1.geometry.anchor
  obtain ⟨_,tr⟩ := ActionFrame.report_trace h
  obtain ⟨i,j,star,ij,_⟩ := tr.1
  have ad := (conjugate_iff p a).mp ((projective_star_iff p).mp star)
  have ie : i≠e := by
    intro k
    subst i
    have je := adjoint_unique p ad (adjoint_unit p)
    exact Polar.clean p a e (je ▸ ij)
  have je : j≠e := by
    intro k
    subst j
    exact ie (adjoint_unique p (ad.reverse p) (adjoint_unit p))
  have io : i≠o := fun q => p.origin j (q ▸ ij)
  have ei : ¬ Links K e i := fun q =>
    je (Marks.unique d star.1 star.2.1 (.inl rfl) (.inl ij) (.inl (links_swap q)))
  obtain ⟨b,rb,tag⟩ := Marks.total d (x:=e) (.inl rfl)
  have eb := tag.resolve_right (fun z => p.unit z.1)
  have bo : b≠o := fun q => p.origin e (q ▸ links_swap eb)
  have be : b≠e := fun q => Polar.clean p a e (q ▸ eb)
  have bi : b≠i := fun q => ei (q ▸ eb)
  obtain ⟨D,c,m,inv,swap,fix⟩ := SymReturn.axis_swap p rb star.1 bi
  have doo := fix o (Ne.symm bo) (Ne.symm io)
  have dee := fix e (Ne.symm be) (Ne.symm ie)
  have fail : ¬ Bridge (Links K) (Links K) D := fun t => ei ((t.edge dee swap).mp eb)
  exact ⟨D,c,m,inv,doo,dee,fun t => fail (Transport.links t),
    fun g => fail ((SymmetryTest.graph_iff r).mp g).1⟩

#print axioms bad_swap

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
