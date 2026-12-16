import CommonInput
import CommonFixed
import CommonRigid
import CommonFrame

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

/- First identify the effect of *any* motion fixing the second mark.
   Even the reports that did not supply a conjugate stream suffice. -/
theorem actions (r : ReturnsAt K e f o) (h : Reporting K e o)
    (g : Corresponds D K K) (df : D f f) :
    (∀ x y, D x y → SameRow (Links K) x y) ∨
    ∀ x y, D x y → Twin (Links K) e f x y := by
  obtain ⟨i,_,gi,_⟩ := reported_phase r h
  apply action_cases r g df gi
  intro M m _ di
  exact fixed_or_edge r m (along_contact r h m gi di)

theorem mirror (r : ReturnsAt K e f o) (h : Reporting K e o)
    (g : Corresponds D K K) (df : D f f) (xy : D x y) (ne : y≠x) :
    ∀ u v, D u v → Twin (Links K) e f u v :=
  (actions r h g df).resolve_left (fun row => r.thin (row x y xy) (Ne.symm ne))

/- The action on one surviving first input suffices to supply partners
   for all emissions, even those unrelated to that input. -/
theorem extract (r : ReturnsAt K e f o) (h : Reporting K e o) (m : Moving K e f) :
    TwinRepresentative (Links K) e f ∧
    ∀ U, Script (Links K) e U → ∃ z, Intersects (Links K) e U z := by
  obtain ⟨J,inj,onto,df,pres,x,a,b,s,n⟩ := m
  have g := graph_action onto pres
  have t := mirror r h g df (x:=x) rfl n
  refine ⟨⟨J,inj,onto,df,fun y => t _ _ rfl⟩,?_⟩
  have nx : ¬ Origin (Links K) x := by
    intro z
    have p := r.spine
    have q : Origin (Links K) (J x) := ((((graph_iff r).mp g).1.origin
      (x:=x) (show J x = J x from rfl))).mp z
    exact n ((p.pin q).trans (p.pin z).symm)
  exact fun U sc => redo_hit r (s U sc) (.inl nx)

theorem moving_back (r : ReturnsAt K e f o) (h : Reporting K e o)
    (t : TwinRepresentative (Links K) e f)
    (back : ∀ U, Script (Links K) e U → Agree K (Redo K e U)) : Moving K e f := by
  obtain ⟨J,inj,onto,df,all⟩ := t
  have g := (mirror_graph r).1
  obtain ⟨i,j,_,adj,edge⟩ := reported_phase r h
  have ij := adjoint_unique r.spine ((all i).axis r.spine adj.radial) adj
  have ne : J i ≠ i := fun eq =>
    Polar.clean r.spine r.source.diagonal.tests.1.geometry.anchor i (ij.symm.trans eq ▸ edge)
  obtain ⟨z,cell⟩ := Escape.table_value r i j
  exact ⟨J,inj,onto,df,fun x y z => g.2 (all x) (all y) (all z),
    i,j,z,fun U sc => (back U sc i j z).mp cell,ne⟩

#print axioms actions
#print axioms mirror
#print axioms extract
#print axioms moving_back

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
