import SurvivalCell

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

namespace Survival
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

/- Only the table S occurs here. A paired motion of S has an observable
   effect when its first leg acts alone. -/
def Coupled (S : X → X → X → Prop) :=
  ∃ M N, LinkedPair S M N ∧ ∃ x u y z, M x u ∧ S x y z ∧ ¬ S u y z

theorem move_pair (eq : Agree K L) (g : LinkedPair K M N) : LinkedPair L M N := by
  have h : Equivalent (Links K) (Links L) :=
    fun x y => or_congr (eq.edges x y) (eq.edges y x)
  have align (x y : X) : Aligned (Links K) x y ↔ Aligned (Links L) x y := by
    refine exists_congr fun z => and_congr (h.radial x z) ?_
    exact ⟨fun row a => (h z a).symm.trans ((row a).trans (h y a)),
      fun row a => (h z a).trans ((row a).trans (h y a).symm)⟩
  have motion {D : X → X → Prop} (a : LineMotion (Links K) D) : LineMotion (Links L) D :=
    ⟨a.1,a.2.1,fun {_ _} m k => (align k _).symm.trans ((a.2.2 m k).trans (align k _))⟩
  refine ⟨motion g.1,motion g.2.1,?_⟩
  intro x y u v a b z
  exact ⟨(eq x y z).symm.trans (((g.2.2 a b z).1).trans (eq u v z)),
    (eq y x z).symm.trans (((g.2.2 a b z).2).trans (eq v u z))⟩

/- Choose an incident axial partner of e. Moving e to it without
   moving the second input turns an incidence into a diagonal. -/
theorem coupled (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (eq : Agree (Entries F) K) :
    Coupled K := by
  obtain ⟨v,rv,z⟩ := redo_partner F r
  have edge := (zero_cell F r _ _).mp z
  have ne : v≠o := fun q => r.spine.origin e (q ▸ r.spine.symmetric edge)
  obtain ⟨M,N,g,m⟩ :=
    ((datum_axis_orbit r.datum).1 v ((r.spine.aligned_axis v).mpr rv)).resolve_left ne
  refine ⟨M,N,move_pair eq g,e,v,v,o,m,(eq e v o).mp z,?_⟩
  exact fun h => Polar.clean r.spine r.source.diagonal.tests.1.geometry.anchor _
    ((zero_cell F r v v).mp ((eq v v o).mpr h))

/- A visible action on S supplies two different first arguments with
   the same label. The second one is supplied by the paired action. -/
theorem two_inputs (h : Coupled K) :
    ∃ x u y v z, x ≠ u ∧ K x y z ∧ K u v z := by
  obtain ⟨M,N,g,x,u,y,z,m,k,bad⟩ := h
  obtain ⟨v,n⟩ := g.2.1.1 y
  exact ⟨x,u,y,v,z,fun eq => bad (eq ▸ k),k,(g.2.2 m n z).1.mp k⟩

theorem forces_meeting (r : ReturnsAt K e f o) (h : Coupled (Redo K e U)) :
    ∃ z, Intersects (Links K) e U z := by
  obtain ⟨x,u,y,v,z,ne,left,right⟩ := two_inputs h
  rcases nonzero_input r.spine x with a|a
  · exact redo_hit r right (.inl (fun b => ne ((r.spine.pin a).trans (r.spine.pin b).symm)))
  exact redo_hit r left (.inl a)

theorem coupled_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    Coupled (Redo K e U) ↔ Agree K (Redo K e U) := by
  intro K
  exact ⟨fun h => (full_iff F r cp read).mpr
    ((distinct_iff F r read).mpr (forces_meeting r h)),coupled F r⟩

#print axioms Coupled
#print axioms move_pair
#print axioms coupled
#print axioms two_inputs
#print axioms forces_meeting
#print axioms coupled_iff

end Survival
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
