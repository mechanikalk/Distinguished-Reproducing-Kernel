import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B D' E F G H J N R S T U V W Y Z : X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Repeat the same measured column update, starting with the
    second column of the very first step. -/
def BQRepeat (Q : X → X → Prop) (e o p z k u h : X) : Prop :=
  ∀ S : X → X → X → Prop,
    (∀ a, SameRow Q a o → S a e e) →
    (∀ a b x i y j, S a x i → IntrinsicSum Q a e b → NormStep Q e o z p x i y j → S b y j) →
    S k u h

theorem bq_repeat (w : rw_marked Q e o f M D P) (rp : Aligned Q e p)
    (rz : Aligned Q e z) (hk : rc_count Q e o k) :
    ∃ u h, BQRepeat Q e o p z k u h := by
  refine rc_induct hk (fun k => ∃ u h, BQRepeat Q e o p z k u h)
    (fun a ao => ⟨e,e,fun _ base _ => base a ao⟩) ?_
  rintro a b _ ⟨x,i,old⟩ ab
  obtain ⟨y,j,next⟩ := norm_step_total w rz rp x i
  exact ⟨y,j,fun S base step => step a b x i y j (old S base step) ab next⟩

#print axioms BQRepeat
#print axioms bq_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
