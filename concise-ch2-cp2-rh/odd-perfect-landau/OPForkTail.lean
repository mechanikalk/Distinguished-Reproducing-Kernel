import OPForkHistory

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


/-- Remove only the least even root. Every remaining even root
    supplies a norm meeting every cofactor without a first mark. -/
theorem op_fork_tail {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m) (ne : ¬ SameRow Q m e)
    (hit : OPDivisorContact Q e o d b S m)
    (prod : OPRowProduct Q e o (fun x => OPForkRoot Q e o m x ∧ CountDvd Q e o d x) i u)
    (ni : ¬ SameRow Q i o) (je : IntrinsicSum Q j e i) :
    ∃ x R v, OPForkRoot Q e o m x ∧ CountDvd Q e o d x ∧
      OPRowProduct Q e o R j v ∧
      (∀ y, R y ↔ (OPForkRoot Q e o m y ∧ CountDvd Q e o d y) ∧ ¬ SameRow Q y x) ∧
      ∀ y, R y → Smaller Q e o x y ∧
        ∃ a n, am_mul Q e o y y a ∧ IntrinsicSum Q a e n ∧ CountDvd Q e o m n ∧
          OPDivisorContact Q e o d b S n ∧ OPForkHistory Q e o d y n := by
  obtain ⟨x,root,low⟩ := op_fork_first w prod (fun _ r => r.1.1) ni
  obtain ⟨R,k,v,drop,rest,ke,_⟩ := op_row_strip w prod root root.1.1
  have kj := rc_injective w ke je am_refl
  have rows := op_fork_row_move w rest kj
  refine ⟨x,R,v,root.1,root.2,rows,drop,?_⟩
  intro y ry
  obtain ⟨pick,diff⟩ := (drop y).mp ry
  obtain ⟨g,hg,xg⟩ := low y pick
  have xy : Smaller Q e o x y := ⟨g,hg,fun go' => diff (am_rev ((rc_add_zero w go').mp xg)),xg⟩
  obtain ⟨a,n,yy,ae,mn⟩ := pick.1.2.2
  exact ⟨xy,a,n,yy,ae,mn,op_fork_pass w hit mn,
    op_fork_history w two hm ne root.1 pick.1 root.2 pick.2 xy yy ae⟩

#print axioms op_fork_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
