import PencilMoments
import LiftCubic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

/-- Orthogonal frame change preserves reproduction without measure invariance. -/
theorem rotated_reproduction (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    let B := fun f : P3 F → F => A (fun v => f (Design.rotate (up v)))
    PosComb B ∧ Reproduces B := by
  intro B
  constructor
  · exact pos (fun C => PosComb (fun f => C (fun v => f (Design.rotate (up v)))))
      (fun x => .point _) (fun _ _ l r => .add l r) (fun c _ m => .scale c m)
  intro x y
  refine (Design.respects pos _ _ ?_).trans
    ((homogeneous pos law (Design.rotate x) (Design.rotate y)).trans (Design.rotate_kk x y))
  intro v
  dsimp only
  rw [Design.move_to_right x (up v),Design.move_to_right (up v) y]

/-- Cancellation also holds on both axes independently of inv at zero. -/
theorem pencil_weights (a b : F) :
    let w := a*a*b
    let t := inv a*b
    w*w†*𝟙 = w†*w ∧ w*w†*t = w†*(a*b*b) ∧ w*w†*(t*t) = w†*cu b := by
  dsimp only
  rcases Fld.dec a 𝟘 with e|ne
  · rw [e]
    exact ⟨by xring,by xring,by xring⟩
  refine ⟨by xring,?_,?_⟩
  · refine Eq.trans (b:=(a*inv a)*((a*a*b)†*(a*b*b))) ?_ ?_
    · xring
    rw [mulI ne,one_mul]
  refine Eq.trans (b:=(a*inv a)*(a*inv a)*((a*a*b)†*cu b)) ?_ ?_
  · xring [cu]
  rw [mulI ne,mul1,one_mul]

/-- Three moments are forced for the same chart functional. -/
theorem slice_moments (pos : Design.Positive A)
    (law : Design.AverageLaw compactPoint A) :
    slice A (fun _ => 𝟙) = four ∧ slice A (fun z => z) = 𝟘 ∧
    slice A (fun z => z*z) = 𝟘 := by
  obtain ⟨comb,rep⟩ := rotated_reproduction pos law
  obtain ⟨p,q,r⟩ := pencil_moments comb.linear rep
  have t (v : Pt F) := pencil_weights (Design.rotate (up v)).1 (Design.rotate (up v)).2.1
  have h0 := Design.respects pos _ _ (fun v => (t v).1)
  have h1 := Design.respects pos _ _ (fun v => (t v).2.1)
  have h2 := Design.respects pos _ _ (fun v => (t v).2.2)
  unfold slice
  refine ⟨?_,?_,?_⟩
  · refine (congrArg (fun a : F => two*six*a) h0).trans ?_
    dsimp only
    rw [mulA two six,p]
    rfl
  · exact (congrArg (fun a : F => two*six*a) (h1.trans q)).trans (mul_zero _)
  · exact (congrArg (fun a : F => two*six*a) (h2.trans r)).trans (mul_zero _)

#print axioms rotated_reproduction
#print axioms pencil_weights
#print axioms slice_moments
end Concise.FieldModel.AngularRead
