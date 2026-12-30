import OPSoloSelect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- The unit case and the bounded simultaneous reading exclude
    one another. The construction decides which one occurs. -/
theorem op_solo_marks {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q)
    (apart : ∀ p r q i, S p → S r → OPNestRead Q e o d b p q →
      OPNestRead Q e o d b r i → (¬ SameRow Q p r) → CountCoprime Q e o q i) :
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPSoloWindow Q e o d v S) ∧
    ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPSoloWindow Q e o d v S) := by
  rcases op_solo_select w two prod pick apart with unit|plan
  · exact ⟨⟨op_solo_miss w,fun _ => unit⟩,.inl unit⟩
  have win := op_solo_apply w prod plan
  exact ⟨⟨op_solo_miss w,fun no => (no win).elim⟩,.inr win⟩

/-- In a family furnished by the bounded scan the same marks
    give the repeated readings and the decision. -/
theorem op_solo_gather {H W T R Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (family : OPLogFamily Q e o d b H W T R Z) :
    ∃ A B S V, rc_count Q e o A ∧ IntrinsicSum Q A W B ∧ OPRowProduct Q e o S H V ∧
      (∀ p, S p → ∃ q, OPClean Q e o q ∧ OPLogMark Q e o d b R Z A B p q ∧
        ∃ U y, OPRowProduct Q e o U T y ∧ ∀ r, U r → OPLogMark Q e o d b R Z o Z r q) ∧
      (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
        (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ↔ ¬ OPSoloWindow Q e o d V S) ∧
      ((∃ p, S p ∧ OPNestRead Q e o d b p e) ∨ OPSoloWindow Q e o d V S) := by
  obtain ⟨A,B,S,V,hA,aw,prod,each,apart⟩ := family
  refine ⟨A,B,S,V,hA,aw,prod,each,apart,op_solo_marks w two prod ?_ apart⟩
  intro p sp
  obtain ⟨q,clean,mark,_⟩ := each p sp
  obtain ⟨hp,hq,x,a,n,_,_,hx,bx,_,_,dx,xp,xx,ae,pn,_⟩ := mark
  exact ⟨q,⟨hp,hq,x,a,n,hx,bx,dx,xp,xx,ae,pn⟩,clean⟩

#print axioms op_solo_marks
#print axioms op_solo_gather
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
