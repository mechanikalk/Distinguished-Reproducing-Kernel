import ReturnPointCover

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

def pt_marked (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pt_cover Q e f M ∧ pt_forward Q M ∧
    pt_complete Q M o e ∧ sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ ls_grid Q e o M D

theorem pt_of_marked (w : ls_marked Q e o f M D) : pt_marked Q e o f M D := by
  obtain ⟨sym,m,oe,q,d,fe,step,g⟩ := w
  refine ⟨sym,⟨?_,?_⟩,?_,⟨o,e,oe,fun _ => Iff.rfl,fun _ => Iff.rfl⟩,q,d,fe,g⟩
  · intro x
    obtain ⟨u,xu⟩ := m.1 x
    exact ⟨x,u,xu,fun _ => Iff.rfl,step x u xu⟩
  · intro u
    obtain ⟨x,xu⟩ := m.2.1 u
    exact ⟨x,u,xu,fun _ => Iff.rfl⟩
  exact fun nk rt xu yv same => (m.2.2 nk xu yv same _ rt).mp

/-- The square test is evaluated on the original representative
    steps. The blank row and the two required names are pinned
    before that test is used, so completion adds no cycle premise. -/
theorem pt_restore (w : pt_marked Q e o f M D) :
    ls_marked Q e o f (pt_complete Q M) D := by
  obtain ⟨sym,c,h,oe,q,d,fe,g⟩ := w
  have m := pt_map c h
  have step := pt_step sym g.1 c h
  have base := wa_stage sym m oe (ls_axis g) q d fe step
  have zero := (ent_facts base).1
  refine ⟨sym,m,oe,q,d,fe,step,g.1,?_⟩
  intro a ra
  rcases g.2 a ra with eq|⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,cy,rep⟩
  · exact .inl eq
  refine .inr ⟨H,J,i,u,v,p,ei,ia,eu,iv,uv,?_,rep⟩
  rintro ⟨x,y,xy,ax,oy⟩
  have xa := g.1 ra (fun k => (ax k).symm)
  have yo := g.1 (zero_axis zero) (fun k => (oy k).symm)
  exact cy (xa ▸ yo ▸ xy)

theorem pt_iff :
    Concise.ContactInput.squares Q ↔ ∃ e o M f D, pt_marked Q e o f M D := by
  apply ls_literal.trans
  exact ⟨fun ⟨e,o,M,f,D,w⟩ => ⟨e,o,M,f,D,pt_of_marked w⟩,
    fun ⟨e,o,M,f,D,w⟩ => ⟨e,o,_,f,D,pt_restore w⟩⟩

#print axioms pt_marked
#print axioms pt_of_marked
#print axioms pt_restore
#print axioms pt_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
