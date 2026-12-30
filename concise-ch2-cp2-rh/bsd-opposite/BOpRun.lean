import BOpTogether
import BOpLine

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Simultaneous bounds on the original rows. In each interval the
    line is specified by the actual two running totals at its start. -/
def BOpRun (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (s m n a u : X) : Prop :=
  ∀ i G, BORepeat Q e o F i G → ¬ SameRow Q i o → Within Q e o i s →
    ∀ z j r, rc_count Q e o z → CongruentCount Q e o u z a →
      rc_count Q e o j → Within Q e o j n → IntrinsicSum Q z j r →
      (∀ x y k l, G r x → am_mul Q e o n n k → am_mul Q e o m k l →
        am_mul Q e o l x y → Box Q e o y r) ∧
      ∀ b c d h t v x, BOScan Q e o G o z b → BOTotal Q e o G z c →
        BOTotal Q e o G r d → am_mul Q e o j b h → IntrinsicSum Q c h t →
        IntrinsicSum Q t v d → am_mul Q e o m v x → Box Q e o x r

theorem bop_run (w : rw_marked Q e o f M D P) (src : BOData Q e o F)
    (slices : ∀ i G, BORepeat Q e o F i G → ¬ SameRow Q i o → BOpSlice Q e o F G i)
    (hg : rc_count Q e o g) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (hs : rc_count Q e o s) :
    ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      BOpRun Q e o F s m n a u := by
  obtain ⟨b,hb,nb⟩ := cd_mul w hn hn
  obtain ⟨l,hl,ml⟩ := cd_mul w hm hb
  obtain ⟨a,u,ha,hu,nu,sub,hit⟩ :=
    bop_together w src slices hg hk nk hl (aq_live w ml nm (aq_live w nb nn nn)) hn hs
  refine ⟨a,u,ha,hu,nu,sub,?_⟩
  intro i G path ni le z j r hz za hj jn zj
  have step := hit i G path ni le
  constructor
  · intro x y k' l' gx k₁ l₁ lx
    have eq := am_congr w l₁ ml am_refl (am_congr w k₁ nb am_refl am_refl)
    exact step z j r x y hz za hj jn zj gx (am_move w lx eq am_refl am_refl)
  intro B₁ C₁ D₁ h t v x slope left right jB Ch tv mv
  exact bop_line w (bo_layer w src path).2 hm hn nn nb ml hz
    (fun j r x y => step z j r x y hz za) hj jn zj slope left right jB Ch tv mv

#print axioms BOpRun
#print axioms bop_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
