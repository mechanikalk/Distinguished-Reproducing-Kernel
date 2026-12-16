import PathReturn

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

/- Only one output needs to occur again as an input of the response.
   No row, nonzero mark, fixed point or complete operation is asked for. -/
def Feedback (K : X → X → X → Prop) (e f o : X) :=
  ActionFrame.Focus K e o ∧ RawSwap K e f ∧ OrbitEquation K e f o ∧
  ∀ U, Script (Links K) e U → let S := Redo K e U
    ∃ x y z a b, S x y z ∧ (S z a b ∨ S a z b)

theorem reuse_hit (r : ReturnsAt K e f o) (v : Redo K e U x y z)
    (use : Redo K e U z a b ∨ Redo K e U a z b) :
    ∃ t, Intersects (Links K) e U t := by
  rcases nonzero_input r.spine x with zx|nx
  · obtain ⟨_,u,w,left,_,k⟩ := v
    obtain ⟨_,_,m,l⟩ := left o (.zero r.spine.origin)
    have eq := r.spine.pin ((m.1.zero l).mp zx)
    have ze := single r (show K o w z from eq ▸ k) (r.1.1 w)
    have nz : ¬ Origin (Links K) z := fun zero => r.spine.unit (ze ▸ zero)
    exact use.elim (fun h => redo_hit r h (.inl nz)) (fun h => redo_hit r h (.inr nz))
  exact redo_hit r v (.inl nx)

theorem feedback_iff : Feedback K e f o ↔ Persistent K e f o := by
  constructor
  · intro t
    have r := ActionFrame.local_return t.1 t.2.1 t.2.2.1
    have d := r.source.diagonal.tests
    have hits (U) (sc : Script (Links K) e U) : ∃ z, Intersects (Links K) e U z := by
      obtain ⟨_,_,_,_,_,v,u⟩ := t.2.2.2 U sc
      exact reuse_hit r v u
    have m : Fibres.Meets (Links K) e f := by
      refine ⟨?_,fun _ _ => ActionFrame.coverage r t.1,
        (germ_iff r).mp (ActionFrame.regular r t.1)⟩
      intro U run
      have tr := (MotionTest.trace_iff d).mpr ((axis_run d).mpr run)
      exact hits U ⟨tr.1,tr.2.1⟩
    exact solution_iff.mpr (complete_hits ((ActionFrame.criterion K).mpr ⟨r,m⟩) hits)
  intro p
  obtain ⟨r,_,back⟩ := (Driven.criterion K).mp p
  refine ⟨p.1,p.2.1,p.2.2.1,fun U sc => ?_⟩
  have v := (back U sc o e e).mp (r.1.1 e)
  exact ⟨o,e,e,o,e,v,.inr v⟩

theorem feedback_criterion (K : X → X → X → Prop) :
    Feedback K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
      ∀ U, Script (Links K) e U → Agree K (Redo K e U) :=
  feedback_iff.trans (Driven.criterion K)

theorem fixed_cell :
    Feedback K e f o ↔ ActionFrame.Focus K e o ∧ RawSwap K e f ∧ OrbitEquation K e f o ∧
      ∀ U, Script (Links K) e U → ∃ x y, Redo K e U x y y := by
  constructor
  · intro q
    obtain ⟨r,_,back⟩ := (feedback_criterion K).mp q
    exact ⟨q.1,q.2.1,q.2.2.1,fun U sc => ⟨o,e,(back U sc o e e).mp (r.1.1 e)⟩⟩
  rintro ⟨h,s,r,test⟩
  refine ⟨h,s,r,fun U sc => ?_⟩
  obtain ⟨x,y,v⟩ := test U sc
  exact ⟨x,y,y,x,y,v,.inr v⟩

#print axioms Feedback
#print axioms reuse_hit
#print axioms feedback_iff
#print axioms feedback_criterion
#print axioms fixed_cell

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
