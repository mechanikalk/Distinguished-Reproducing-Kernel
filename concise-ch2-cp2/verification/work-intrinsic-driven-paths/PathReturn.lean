import PathFinish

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

namespace Driven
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

theorem reproduce (w : Conditions K e f o) (sc : Script (Links K) e U) :
    Agree K (Redo K e U) := by
  have r := (frame_returns.mp (conditions_frame w)).1
  obtain ⟨t,hit,rt,one⟩ := meet_script w sc
  obtain ⟨c,_,M,N,_,g,me,add⟩ := can_shift r rt
  obtain ⟨left,right⟩ := keep_pair g me add hit
  intro x y z
  refine ⟨?_,redo_sound r (fun a b i j => (one a i).trans (one b j).symm)⟩
  intro v
  obtain ⟨a,ma⟩ := g.1.1 x
  obtain ⟨b,nb⟩ := g.2.1.1 y
  exact ⟨c,a,b,left x a ma,right y b nb,(g.2.2 ma nb z).1.mp v⟩

theorem one_link (sc : Script (Links K) e U) (a : Agree K L) :
    ∃ x y, Links L x y := by
  obtain ⟨x,y,_,q,_⟩ := sc.1
  exact ⟨x,y,(or_congr (a.edges x y) (a.edges y x)).mp q⟩

theorem solution_iff : Persistent K e f o ↔ Conditions K e f o := by
  refine ⟨complete,fun w => ?_⟩
  have a := active_frame.mpr (conditions_frame w)
  exact ⟨a.1,a.2.1,a.2.2.1,fun _ t => one_link t (reproduce w t)⟩

/- Exact reproduction is a consequence of just one surviving incidence
   per script. The converse uses the phase incidence of the script. -/
theorem criterion (K : X → X → X → Prop) :
    Persistent K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
      ∀ U, Script (Links K) e U → Agree K (Redo K e U) := by
  constructor
  · intro p
    obtain ⟨r,m⟩ := (ActionFrame.criterion K).mp (active p)
    exact ⟨r,m,fun _ => reproduce (complete p)⟩
  rintro ⟨r,m,back⟩
  have a := (ActionFrame.criterion K).mpr ⟨r,m⟩
  exact ⟨a.1,a.2.1,a.2.2.1,fun _ t => one_link t (back _ t)⟩

#print axioms reproduce
#print axioms one_link
#print axioms solution_iff
#print axioms criterion

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
